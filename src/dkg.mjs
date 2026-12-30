import {
  G,
  L,
  P,
  IDENTITY,
  add,
  mul,
  eq,
  inSubgroup,
  mod,
  modInv,
  randomScalar,
  challenge,
  pedersenGenerator,
  ptToJson,
  ptFromJson,
} from "./crypto.mjs";

const PROOF_DOMAIN = "zkf-voting:dealer-key:v1";
const decimal = /^(0|[1-9][0-9]*)$/;

/** Canonical ceremony and dealer identity bound into a dealer-key proof. */
export function dealerProofContext(n, t, ceremonyId, dealerId) {
  return JSON.stringify(["pedersen-dkg", 1, n, t, ceremonyId, dealerId]);
}

function validPoint(point) {
  if (!Array.isArray(point) || point.length !== 2) return false;
  if (!point.every((v) => typeof v === "bigint" && v >= 0n && v < P)) {
    return false;
  }

  try {
    return inSubgroup(point);
  } catch {
    return false;
  }
}

/** Check G·s + H·r = Σ commitments[k]·recipientId^k. */
export function verifyPedersenShare(commitments, recipientId, s, r) {
  if (!Array.isArray(commitments) || commitments.length === 0) return false;
  if (!commitments.every(validPoint)) return false;
  if (!Number.isSafeInteger(recipientId) || recipientId < 1) return false;
  if (typeof s !== "bigint" || s < 0n || s >= L) return false;
  if (typeof r !== "bigint" || r < 0n || r >= L) return false;

  const H = pedersenGenerator();
  const left = add(mul(G, s), mul(H, r));

  let right = IDENTITY;
  let power = 1n;
  const x = BigInt(recipientId);

  for (const commitment of commitments) {
    right = add(right, mul(commitment, power));
    power = mod(power * x, L);
  }

  return eq(left, right);
}

/**
 * @typedef {{ dealer: number, recipient: number, s: bigint, r: bigint }} DKGShareMessage
 * @typedef {{
 *   deliverShare?: (message: DKGShareMessage) => DKGShareMessage,
 *   complain?: (dealer: number, recipient: number, received: DKGShareMessage) => boolean,
 *   respond?: (dealer: number, recipient: number, expected: DKGShareMessage) => DKGShareMessage | null,
 *   publishExtraction?: (message: { dealer: number, commitments: string[][], proof: object }) => object,
 *   openExtractionShare?: (dealer: number, recipient: number, expected: DKGShareMessage) => DKGShareMessage | null,
 * }} DKGTransport
 */

/** Resolve complaints against commitments fixed before any shares are delivered. */
export function resolveShareRound(n, t, pedersenCommitments, shares, transport = {}) {
  const delivered = Array.from({ length: n }, () => Array(n));
  const complaints = [];
  const pending = Array.from({ length: n }, () => []);

  const valid = (dealer, recipient, message) =>
    message !== null && typeof message === "object" &&
    message.dealer === dealer && message.recipient === recipient &&
    verifyPedersenShare(pedersenCommitments[dealer - 1], recipient, message.s, message.r);

  // Complete private delivery before complaint collection or any opening.
  for (let dealer = 1; dealer <= n; dealer++) {
    for (let recipient = 1; recipient <= n; recipient++) {
      const expected = shares[dealer - 1][recipient - 1];
      const candidate = transport.deliverShare
        ? transport.deliverShare({ ...expected })
        : { ...expected };
      const received = candidate !== null && typeof candidate === "object"
        ? Object.freeze({ ...candidate })
        : candidate;
      delivered[dealer - 1][recipient - 1] = received;
    }
  }

  for (let dealer = 1; dealer <= n; dealer++) {
    for (let recipient = 1; recipient <= n; recipient++) {
      const received = delivered[dealer - 1][recipient - 1];
      const failed = !valid(dealer, recipient, received);
      const reported = transport.complain?.(dealer, recipient, received) ?? false;
      if (failed || reported) {
        // Each pair is visited once; the set guards against duplicate reports.
        if (!pending[dealer - 1].some((c) => c.recipient === recipient)) {
          pending[dealer - 1].push({ dealer, recipient, failed });
        }
      }
    }
  }

  const disqualified = [];
  for (let dealer = 1; dealer <= n; dealer++) {
    let excluded = false;
    const reports = pending[dealer - 1];
    for (let index = 0; index < reports.length; index++) {
      const { recipient, failed } = reports[index];
      let resolution;
      if (excluded) {
        resolution = "disqualified";
      } else if (index + 1 >= t) {
        // The tth distinct opening would reveal a degree-(t-1) polynomial.
        resolution = "threshold";
        excluded = true;
      } else {
        const expected = shares[dealer - 1][recipient - 1];
        const response = transport.respond?.(dealer, recipient, { ...expected }) ??
          (transport.respond ? null : { ...expected });
        if (valid(dealer, recipient, response)) {
          delivered[dealer - 1][recipient - 1] = response;
          resolution = failed ? "corrected" : "false-complaint";
        } else {
          resolution = response === null ? "unresolved" : "invalid-response";
          excluded = true;
        }
      }
      complaints.push({ dealer, recipient, resolution });
    }
    if (excluded) disqualified.push(dealer);
  }

  const excluded = new Set(disqualified);
  const qualified = Array.from({ length: n }, (_, i) => i + 1).filter((id) => !excluded.has(id));
  return { delivered, complaints, qualified, disqualified };
}

function evalCommitments(commitments, recipient) {
  let result = IDENTITY;
  let power = 1n;
  for (const point of commitments) {
    result = add(result, mul(point, power));
    power = mod(power * BigInt(recipient), L);
  }
  return result;
}

function publishedPoint(value) {
  if (!Array.isArray(value) || value.length !== 2 ||
      !value.every((v) => typeof v === "string" && decimal.test(v))) return null;
  const point = ptFromJson(value);
  return validPoint(point) ? point : null;
}

function multiplyPolynomials(a, b) {
  const product = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) {
      product[i + j] = mod(product[i + j] + a[i] * b[j], L);
    }
  }
  return product;
}

/** Interpolate the degree-(t-1) secret polynomial from t distinct verified openings. */
function interpolateCoefficients(openings) {
  const coefficients = Array(openings.length).fill(0n);
  for (const opening of openings) {
    let basis = [1n];
    let denominator = 1n;
    const x = BigInt(opening.recipient);
    for (const other of openings) {
      if (other.recipient === opening.recipient) continue;
      const y = BigInt(other.recipient);
      basis = multiplyPolynomials(basis, [mod(-y, L), 1n]);
      denominator = mod(denominator * (x - y), L);
    }
    const scale = mod(opening.s * modInv(denominator, L), L);
    for (let k = 0; k < basis.length; k++) {
      coefficients[k] = mod(coefficients[k] + scale * basis[k], L);
    }
  }
  return coefficients;
}

/** Check extraction broadcasts against delivered shares; reconstruct disputed dealers. */
export function resolveExtractionRound(n, t, ceremonyId, pedersenCommitments,
  delivered, qualified, honestMessages, transport = {}) {
  const announced = new Map();
  const keyProofs = Array(n).fill(null);
  const extractionComplaints = [];
  const reconstructions = [];
  const extractionDisqualifications = [];

  // Finish the broadcast phase before checking any recipient's share.
  for (const dealer of qualified) {
    const honest = honestMessages[dealer - 1];
    const outgoing = {
      dealer,
      commitments: honest.commitments.map((point) => [...point]),
      proof: { R: [...honest.proof.R], z: honest.proof.z },
    };
    const message = transport.publishExtraction?.(outgoing) ??
      (transport.publishExtraction ? null : outgoing);
    if (message === null || typeof message !== "object" ||
        message.dealer !== dealer || !Array.isArray(message.commitments) ||
        message.commitments.length !== t) {
      throw new Error(`invalid extraction broadcast from dealer ${dealer}`);
    }
    const points = message.commitments.map(publishedPoint);
    if (points.some((point) => point === null)) {
      throw new Error(`invalid extraction commitments from dealer ${dealer}`);
    }
    const context = dealerProofContext(n, t, ceremonyId, dealer);
    if (!verifyDealerKey(points[0], message.proof, context)) {
      // Keep the rejected broadcast so a verifier can check the reason for
      // exclusion. A malformed or missing broadcast has no usable evidence.
      if (!message.proof || typeof message.proof !== "object" ||
          !Array.isArray(message.proof.R) || message.proof.R.length !== 2 ||
          !message.proof.R.every((v) => typeof v === "string" && decimal.test(v)) ||
          typeof message.proof.z !== "string" || !decimal.test(message.proof.z)) {
        throw new Error(`malformed extraction proof from dealer ${dealer}`);
      }
      extractionDisqualifications.push({
        dealer, commitments: message.commitments.map((point) => [...point]),
        proof: { R: [...message.proof.R], z: message.proof.z },
      });
      continue;
    }
    announced.set(dealer, points);
    keyProofs[dealer - 1] = {
      R: [...message.proof.R],
      z: message.proof.z,
    };
  }

  const accepted = Array(n).fill(null);
  const rejected = new Set(extractionDisqualifications.map(({ dealer }) => dealer));
  const surviving = qualified.filter((dealer) => !rejected.has(dealer));
  if (surviving.length < t) throw new Error("fewer than t qualified trustees");
  for (const dealer of surviving) {
    const points = announced.get(dealer);
    const complaints = [];
    for (const recipient of surviving) {
      const share = delivered[dealer - 1][recipient - 1];
      if (!eq(mul(G, share.s), evalCommitments(points, recipient))) {
        complaints.push(recipient);
        extractionComplaints.push({ dealer, recipient, resolution: "reconstructed" });
      }
    }
    if (complaints.length === 0) {
      accepted[dealer - 1] = points;
      continue;
    }

    const openings = [];
    for (const recipient of surviving) {
      const expected = delivered[dealer - 1][recipient - 1];
      const opening = transport.openExtractionShare?.(dealer, recipient, { ...expected }) ??
        (transport.openExtractionShare ? null : { ...expected });
      if (opening === null || typeof opening !== "object" ||
          opening.dealer !== dealer || opening.recipient !== recipient ||
          !verifyPedersenShare(pedersenCommitments[dealer - 1], recipient,
            opening.s, opening.r)) continue;
      openings.push(opening);
      if (openings.length === t) break;
    }
    if (openings.length < t) {
      throw new Error(`fewer than t valid extraction shares for dealer ${dealer}`);
    }
    const coefficients = interpolateCoefficients(openings);
    const reconstructed = coefficients.map((value) => mul(G, value));
    // A disputed broadcast is replaced only if the reconstructed polynomial
    // explains every delivered share from a qualified recipient.
    for (const recipient of surviving) {
      const share = delivered[dealer - 1][recipient - 1];
      if (!eq(mul(G, share.s), evalCommitments(reconstructed, recipient))) {
        throw new Error(`inconsistent extraction reconstruction for dealer ${dealer}`);
      }
    }
    accepted[dealer - 1] = reconstructed;
    keyProofs[dealer - 1] = null;
    reconstructions.push({
      dealer,
      shares: openings.map(({ recipient, s, r }) =>
        ({ recipient, s: s.toString(), r: r.toString() })),
    });
  }
  return { accepted, keyProofs, extractionComplaints, reconstructions,
    extractionDisqualifications };
}

/** Schnorr proof that the dealer knows the scalar behind publicPoint. */
export function proveDealerKey(secret, publicPoint, context) {
  if (typeof secret !== "bigint" || secret <= 0n || secret >= L) {
    throw new Error("invalid dealer secret");
  }
  if (!validPoint(publicPoint) || eq(publicPoint, IDENTITY)) {
    throw new Error("invalid dealer public point");
  }
  if (typeof context !== "string" || context.length === 0) {
    throw new Error("invalid proof context");
  }
  if (!eq(publicPoint, mul(G, secret))) {
    throw new Error("secret does not match public point");
  }

  const w = randomScalar();
  const R = mul(G, w);
  const c = challenge(PROOF_DOMAIN, context, G, publicPoint, R);
  const z = mod(w + c * secret, L);

  return { R: ptToJson(R), z: z.toString() };
}

/** Verify the dealer's Schnorr proof using public data only. */
export function verifyDealerKey(publicPoint, proof, context) {
  if (!validPoint(publicPoint) || eq(publicPoint, IDENTITY)) return false;
  if (typeof context !== "string" || context.length === 0) return false;
  if (proof === null || typeof proof !== "object") return false;
  if (!Array.isArray(proof.R) || proof.R.length !== 2) return false;
  if (!proof.R.every((v) => typeof v === "string" && decimal.test(v))) {
    return false;
  }
  if (typeof proof.z !== "string" || !decimal.test(proof.z)) return false;

  const R = ptFromJson(proof.R);
  const z = BigInt(proof.z);
  if (!validPoint(R) || eq(R, IDENTITY) || z >= L) return false;

  const c = challenge(PROOF_DOMAIN, context, G, publicPoint, R);
  return eq(mul(G, z), add(R, mul(publicPoint, c)));
}
