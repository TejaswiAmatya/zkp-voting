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
