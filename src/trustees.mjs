// Threshold ElGamal trustees: Pedersen distributed key generation,
// partial decryption with Chaum–Pedersen proofs, and Lagrange combination.
import {
  G, L, IDENTITY, add, sub, mul, eq, mod, modInv, randomScalar, challenge, pedersenGenerator, ptToJson, ptFromJson,
} from './crypto.mjs';
import { resolveShareRound } from './dkg.mjs';

/**
 * Runs an in-process Pedersen DKG among n trustees with threshold t.
 * @param {{ transport?: import('./dkg.mjs').DKGTransport }} [options]
 * Returns the private trustee objects and the public transcript.
 */
export function runDKG(n, t, options = {}) {
  if (!Number.isSafeInteger(n) || !Number.isSafeInteger(t) ||
      t < 1 || t > n || 2 * (t - 1) >= n) throw new Error('bad threshold');
  // Each dealer commits to secret and blinding polynomials before delivery.
  const polys = Array.from({ length: n }, () => Array.from({ length: t }, () => randomScalar()));
  const blinds = Array.from({ length: n }, () => Array.from({ length: t }, () => randomScalar()));
  const H = pedersenGenerator();
  const commitments = freezeCommitments(polys.map((coeffs) => coeffs.map((a) => mul(G, a))));
  const pedersenCommitments = freezeCommitments(polys.map((coeffs, i) =>
    coeffs.map((a, k) => add(mul(G, a), mul(H, blinds[i][k])))));
  const shares = polys.map((coeffs, i) => Array.from({ length: n }, (_, j) =>
    Object.freeze({
      dealer: i + 1,
      recipient: j + 1,
      s: evalPoly(coeffs, BigInt(j + 1)),
      r: evalPoly(blinds[i], BigInt(j + 1)),
    })));
  const { delivered, complaints, qualified, disqualified } = resolveShareRound(
    n, t, pedersenCommitments, commitments, shares, options.transport,
  );
  if (qualified.length < t) throw new Error('fewer than t qualified trustees');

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
      publicKey: ptToJson(publicKey),
      commitments: commitments.map((c) => c.map(ptToJson)),
      pedersenCommitments: pedersenCommitments.map((c) => c.map(ptToJson)),
      complaints,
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
