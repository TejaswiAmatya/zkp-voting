import { test } from "node:test";
import assert from "node:assert/strict";
import {
  G,
  IDENTITY,
  P,
  add,
  eq,
  inSubgroup,
  mul,
  onCurve,
  pedersenGenerator,
} from "../src/crypto.mjs";
import {
  dealerProofContext,
  proveDealerKey,
  verifyDealerKey,
  verifyPedersenShare,
} from "../src/dkg.mjs";

test("Pedersen generator is fixed and in the prime-order subgroup", () => {
  const H = pedersenGenerator();
  assert.deepEqual(H, pedersenGenerator());
  assert.ok(inSubgroup(H));
  assert.ok(!eq(H, IDENTITY));
  assert.ok(!eq(H, G));
});

test("Pedersen share verification accepts a matching share and rejects changes", () => {
  const H = pedersenGenerator();
  const commitments = [
    add(mul(G, 11n), mul(H, 7n)),
    add(mul(G, 5n), mul(H, 9n)),
  ];

  assert.ok(verifyPedersenShare(commitments, 3, 26n, 34n));
  assert.ok(!verifyPedersenShare(commitments, 3, 27n, 34n));
  assert.ok(!verifyPedersenShare(commitments, 3, 26n, 35n));
});

test("Pedersen share verification rejects invalid commitments", () => {
  assert.ok(!verifyPedersenShare([], 3, 26n, 34n));
  assert.ok(!verifyPedersenShare([[1n]], 3, 26n, 34n));

  const orderTwoPoint = [0n, P - 1n];
  assert.ok(onCurve(orderTwoPoint));
  assert.ok(!inSubgroup(orderTwoPoint));
  assert.ok(!verifyPedersenShare([orderTwoPoint], 3, 26n, 34n));
});

test("dealer proof is bound to the ceremony and dealer ID", () => {
  const publicPoint = mul(G, 11n);
  const context = dealerProofContext(5, 3, "ceremony-1", 2);
  const proof = proveDealerKey(11n, publicPoint, context);

  assert.ok(verifyDealerKey(publicPoint, proof, context));
  assert.ok(!verifyDealerKey(
    publicPoint,
    proof,
    dealerProofContext(5, 3, "ceremony-1", 3),
  ));
  assert.ok(!verifyDealerKey(mul(G, 12n), proof, context));
  assert.ok(!verifyDealerKey(
    publicPoint,
    { ...proof, z: (BigInt(proof.z) + 1n).toString() },
    context,
  ));
});
