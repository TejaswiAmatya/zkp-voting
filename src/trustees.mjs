// Threshold ElGamal trustees: Pedersen distributed key generation,
// partial decryption with Chaum–Pedersen proofs, and Lagrange combination.
import {
  G, L, P, IDENTITY, add, sub, mul, eq, mod, modInv, randomScalar, challenge, pedersenGenerator, ptToJson, ptFromJson, inSubgroup,
} from './crypto.mjs';
import { randomBytes } from 'node:crypto';
import { dealerProofContext, proveDealerKey, verifyDealerKey, verifyPedersenShare, resolveExtractionRound, resolveShareRound } from './dkg.mjs';

/**
 * Runs an in-process Pedersen DKG among n trustees with threshold t.
 * @param {{ ceremonyId?: string, transport?: import('./dkg.mjs').DKGTransport }} [options]
 * Returns the private trustee objects and the public transcript.
 */
export function runDKG(n, t, options = {}) {
  if (!Number.isSafeInteger(n) || !Number.isSafeInteger(t) ||
      t < 1 || t > n || 2 * (t - 1) >= n) throw new Error('bad threshold');
  const ceremonyId = options.ceremonyId ?? randomBytes(16).toString('hex');
  if (typeof ceremonyId !== 'string' || ceremonyId.length === 0) {
    throw new Error('invalid ceremony ID');
  }
  // Each dealer commits to secret and blinding polynomials before delivery.
  const polys = Array.from({ length: n }, () => Array.from({ length: t }, () => randomScalar()));
  const blinds = Array.from({ length: n }, () => Array.from({ length: t }, () => randomScalar()));
  const H = pedersenGenerator();
  const pedersenCommitments = freezeCommitments(polys.map((coeffs, i) =>
    coeffs.map((a, k) => add(mul(G, a), mul(H, blinds[i][k])))));
  const shares = polys.map((coeffs, i) => Array.from({ length: n }, (_, j) =>
    Object.freeze({
      dealer: i + 1,
      recipient: j + 1,
      s: evalPoly(coeffs, BigInt(j + 1)),
      r: evalPoly(blinds[i], BigInt(j + 1)),
    })));
  const shareRound = resolveShareRound(
    n, t, pedersenCommitments, shares, options.transport,
  );
  const { delivered, complaints } = shareRound;
  if (shareRound.qualified.length < t) throw new Error('fewer than t qualified trustees');

  const honestCommitments = freezeCommitments(polys.map((coeffs) =>
    coeffs.map((a) => mul(G, a))));
  const honestMessages = polys.map((coeffs, i) => ({
    dealer: i + 1,
    commitments: honestCommitments[i].map(ptToJson),
    proof: proveDealerKey(coeffs[0], honestCommitments[i][0],
      dealerProofContext(n, t, ceremonyId, i + 1)),
  }));
  const { accepted, keyProofs, extractionComplaints, reconstructions,
    extractionDisqualifications } =
    resolveExtractionRound(n, t, ceremonyId, pedersenCommitments, delivered,
      shareRound.qualified, honestMessages, options.transport);
  const extractionExcluded = new Set(extractionDisqualifications.map(({ dealer }) => dealer));
  const qualified = shareRound.qualified.filter((id) => !extractionExcluded.has(id));
  const disqualified = [...shareRound.disqualified, ...extractionExcluded].sort((a, b) => a - b);
  const commitments = honestCommitments.map((row, i) => accepted[i] ?? row);

  const trustees = qualified.map((j) => {
    let share = 0n;
    for (const dealer of qualified) {
      share = mod(share + delivered[dealer - 1][j - 1].s, L);
    }
    return { id: j, share };
  });

  const publicKey = qualified.reduce((acc, dealer) => add(acc, commitments[dealer - 1][0]), IDENTITY);
  return {
    trustees,
    transcript: {
      n,
      t,
      ceremonyId,
      publicKey: ptToJson(publicKey),
      commitments: commitments.map((c) => c.map(ptToJson)),
      pedersenCommitments: pedersenCommitments.map((c) => c.map(ptToJson)),
      complaints,
      extractionComplaints,
      extractionDisqualifications,
      reconstructions,
      keyProofs,
      qualified,
      disqualified,
    },
  };
}

function freezeCommitments(rows) {
  return Object.freeze(rows.map((row) => Object.freeze(row.map((point) => Object.freeze(point)))));
}

function evalPoly(coeffs, x) {
  let y = 0n;
  for (let k = coeffs.length - 1; k >= 0; k--) y = mod(y * x + coeffs[k], L);
  return y;
}

function feldmanEval(commits, x) {
  let acc = IDENTITY;
  let xk = 1n;
  for (const A of commits) {
    acc = add(acc, mul(A, xk));
    xk = mod(xk * x, L);
  }
  return acc;
}

/** Trustee j's public verification key s_j·G, derived only from public commitments. */
export function verificationKey(transcript, j) {
  const qualified = transcript.qualified ?? Array.from({ length: transcript.n }, (_, i) => i + 1);
  return qualified
    .map((dealer) => feldmanEval(transcript.commitments[dealer - 1].map(ptFromJson), BigInt(j)))
    .reduce((acc, p) => add(acc, p), IDENTITY);
}

/** Validate the published qualification decisions and extraction evidence. */
export function verifyDKGTranscript(transcript) {
  try {
    const { n, t, qualified, disqualified, commitments, pedersenCommitments,
      complaints, extractionComplaints, extractionDisqualifications,
      keyProofs, reconstructions, ceremonyId } = transcript;
    if (!Number.isSafeInteger(n) || !Number.isSafeInteger(t) || t < 1 || t > n ||
        2 * (t - 1) >= n || qualified.length < t) return false;
    if ([...qualified, ...disqualified].sort((a, b) => a - b)
      .some((id, i) => id !== i + 1)) return false;
    if (commitments.length !== n || pedersenCommitments.length !== n || keyProofs.length !== n) return false;
    const point = (json) => {
      const p = ptFromJson(json);
      if (p.some((v) => v < 0n || v >= P) || !inSubgroup(p)) throw new Error('invalid point');
      return p;
    };
    for (const row of [...commitments, ...pedersenCommitments]) {
      if (row.length !== t) return false;
      row.forEach(point);
    }
    const excludedByComplaint = new Set();
    const seenComplaints = new Set();
    const complaintCounts = Array(n).fill(0);
    for (const c of complaints) {
      if (!Number.isSafeInteger(c.dealer) || c.dealer < 1 || c.dealer > n ||
          !Number.isSafeInteger(c.recipient) || c.recipient < 1 || c.recipient > n ||
          !['corrected', 'false-complaint', 'unresolved', 'invalid-response',
            'threshold', 'disqualified'].includes(c.resolution)) return false;
      const pair = `${c.dealer}:${c.recipient}`;
      if (seenComplaints.has(pair)) return false;
      seenComplaints.add(pair);
      complaintCounts[c.dealer - 1]++;
      const alreadyExcluded = excludedByComplaint.has(c.dealer);
      if (alreadyExcluded !== (c.resolution === 'disqualified')) return false;
      if (c.resolution === 'threshold' && complaintCounts[c.dealer - 1] !== t) return false;
      if (c.resolution !== 'threshold' && !alreadyExcluded && complaintCounts[c.dealer - 1] >= t) return false;
      if (['threshold', 'unresolved', 'invalid-response'].includes(c.resolution)) {
        excludedByComplaint.add(c.dealer);
      }
    }
    const extractionExcluded = new Set();
    for (const item of extractionDisqualifications) {
      const { dealer, commitments: rejectedCommitments, proof } = item;
      if (!Number.isSafeInteger(dealer) || dealer < 1 || dealer > n ||
          excludedByComplaint.has(dealer) || extractionExcluded.has(dealer) ||
          !Array.isArray(rejectedCommitments) || rejectedCommitments.length !== t) return false;
      const points = rejectedCommitments.map(point);
      if (verifyDealerKey(points[0], proof,
        dealerProofContext(n, t, ceremonyId, dealer))) return false;
      extractionExcluded.add(dealer);
    }
    const allExcluded = new Set([...excludedByComplaint, ...extractionExcluded]);
    if (disqualified.some((id) => !allExcluded.has(id)) ||
        qualified.some((id) => allExcluded.has(id))) return false;
    const reconstructed = new Map();
    for (const r of reconstructions) {
      if (!qualified.includes(r.dealer) || reconstructed.has(r.dealer) || r.shares.length !== t) return false;
      const recipients = r.shares.map((s) => s.recipient);
      if (new Set(recipients).size !== t || recipients.some((id) => !qualified.includes(id))) return false;
      const shares = r.shares.map((s) => ({ recipient: s.recipient, s: BigInt(s.s), r: BigInt(s.r) }));
      if (shares.some((s) => s.s >= L || s.r >= L || !verifyPedersenShare(
        pedersenCommitments[r.dealer - 1].map(point), s.recipient, s.s, s.r))) return false;
      const coeffs = Array(t).fill(0n);
      for (const share of shares) {
        let basis = [1n];
        let denominator = 1n;
        for (const other of shares) {
          if (other === share) continue;
          const next = Array(basis.length + 1).fill(0n);
          basis.forEach((v, k) => {
            next[k] = mod(next[k] - v * BigInt(other.recipient), L);
            next[k + 1] = mod(next[k + 1] + v, L);
          });
          basis = next;
          denominator = mod(denominator * BigInt(share.recipient - other.recipient), L);
        }
        const scale = mod(share.s * modInv(denominator, L), L);
        basis.forEach((v, k) => { coeffs[k] = mod(coeffs[k] + v * scale, L); });
      }
      if (!coeffs.every((v, k) => eq(mul(G, v), point(commitments[r.dealer - 1][k])))) return false;
      reconstructed.set(r.dealer, r);
    }
    const complaintDealers = new Set(extractionComplaints.map((c) => c.dealer));
    const extractionPairs = extractionComplaints.map((c) => `${c.dealer}:${c.recipient}`);
    if (new Set(extractionPairs).size !== extractionPairs.length) return false;
    if (extractionComplaints.some((c) => !Number.isSafeInteger(c.dealer) ||
        !Number.isSafeInteger(c.recipient) || c.dealer < 1 || c.recipient < 1 ||
        c.dealer > n || c.recipient > n || c.resolution !== 'reconstructed' ||
        !qualified.includes(c.dealer) || !qualified.includes(c.recipient)) ||
        [...complaintDealers].some((id) => !reconstructed.has(id)) ||
        [...reconstructed.keys()].some((id) => !complaintDealers.has(id))) return false;
    for (let dealer = 1; dealer <= n; dealer++) {
      const proof = keyProofs[dealer - 1];
      if (qualified.includes(dealer) && !reconstructed.has(dealer)) {
        if (!verifyDealerKey(point(commitments[dealer - 1][0]), proof,
          dealerProofContext(n, t, ceremonyId, dealer))) return false;
      } else if (proof !== null) return false;
    }
    const key = qualified.reduce((acc, dealer) => add(acc, point(commitments[dealer - 1][0])), IDENTITY);
    return eq(key, point(transcript.publicKey)) && !eq(key, IDENTITY);
  } catch {
    return false;
  }
}

/** Partial decryption D = s·A with a proof that log_G(VK) = log_A(D). */
export function partialDecrypt(trustee, A) {
  const D = mul(A, trustee.share);
  const vk = mul(G, trustee.share);
  const w = randomScalar();
  const a1 = mul(G, w);
  const a2 = mul(A, w);
  const c = challenge('chaum-pedersen', G, vk, A, D, a1, a2);
  const z = mod(w + c * trustee.share, L);
  return { trustee: trustee.id, D: ptToJson(D), proof: { a1: ptToJson(a1), a2: ptToJson(a2), z: z.toString() } };
}

export function verifyPartial(transcript, A, partial) {
  if (!transcript.qualified?.includes(partial.trustee)) return false;
  const vk = verificationKey(transcript, partial.trustee);
  const D = ptFromJson(partial.D);
  const a1 = ptFromJson(partial.proof.a1);
  const a2 = ptFromJson(partial.proof.a2);
  const z = BigInt(partial.proof.z);
  const c = challenge('chaum-pedersen', G, vk, A, D, a1, a2);
  return eq(mul(G, z), add(a1, mul(vk, c))) && eq(mul(A, z), add(a2, mul(D, c)));
}

/** Lagrange coefficient at x=0 for trustee j among the given ids. */
export function lagrange(j, ids) {
  let num = 1n;
  let den = 1n;
  for (const m of ids) {
    if (m === j) continue;
    num = mod(num * BigInt(m), L);
    den = mod(den * (BigInt(m) - BigInt(j)), L);
  }
  return mod(num * modInv(den, L), L);
}

/** Recovers count·G = B − Σ λ_j·D_j from t partial decryptions. */
export function combine(B, partials) {
  const ids = partials.map((p) => p.trustee);
  if (new Set(ids).size !== ids.length) throw new Error('duplicate trustee');
  const S = partials.reduce((acc, p) => add(acc, mul(ptFromJson(p.D), lagrange(p.trustee, ids))), IDENTITY);
  return sub(B, S);
}
