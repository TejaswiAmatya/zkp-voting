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
  ptFromJson,
} from "../src/crypto.mjs";
import {
  dealerProofContext,
  proveDealerKey,
  verifyDealerKey,
  verifyPedersenShare,
} from "../src/dkg.mjs";
import { runDKG, verificationKey } from "../src/trustees.mjs";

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

for (const response of [null, "invalid"]) {
  test(`dealer 2 is excluded after a bad share and ${response} response`, () => {
    const { trustees, transcript } = runDKG(5, 3, {
      transport: {
        deliverShare: (message) => message.dealer === 2 && message.recipient === 1
          ? { ...message, s: message.s + 1n, r: message.r + 1n }
          : message,
        respond: (_dealer, _recipient, expected) => response === null
          ? null
          : { ...expected, s: expected.s + 1n },
      },
    });

    assert.ok(transcript.complaints.some((c) => c.dealer === 2 && c.recipient === 1));
    assert.ok(transcript.disqualified.includes(2));
    assert.ok(!transcript.qualified.includes(2));
    assert.ok(trustees.length >= 3);
    assert.ok(trustees.every((trustee) =>
      eq(mul(G, trustee.share), verificationKey(transcript, trustee.id))));
  });
}

test("a valid response repairs a share changed in transit", () => {
  const { trustees, transcript } = runDKG(5, 3, {
    transport: {
      deliverShare: (message) => message.dealer === 2 && message.recipient === 1
        ? { ...message, s: message.s + 1n }
        : message,
    },
  });

  assert.deepEqual(transcript.qualified, [1, 2, 3, 4, 5]);
  assert.deepEqual(transcript.disqualified, []);
  assert.deepEqual(transcript.complaints, [{ dealer: 2, recipient: 1, resolution: "corrected" }]);
  assert.ok(trustees.every((trustee) =>
    eq(mul(G, trustee.share), verificationKey(transcript, trustee.id))));
  assert.ok(!eq(ptFromJson(transcript.publicKey), IDENTITY));
});

test("a false complaint is recorded without excluding the dealer", () => {
  const { transcript } = runDKG(5, 3, {
    transport: { complain: (dealer, recipient) => dealer === 2 && recipient === 1 },
  });

  assert.deepEqual(transcript.qualified, [1, 2, 3, 4, 5]);
  assert.deepEqual(transcript.complaints, [{ dealer: 2, recipient: 1, resolution: "false-complaint" }]);
});

test("all shares are delivered before complaints and responses", () => {
  const calls = [];
  runDKG(3, 2, {
    transport: {
      deliverShare: (message) => {
        calls.push("deliver");
        return message;
      },
      complain: (dealer, recipient) => {
        calls.push("complain");
        return dealer === 2 && recipient === 1;
      },
      respond: (_dealer, _recipient, expected) => {
        calls.push("respond");
        return expected;
      },
    },
  });

  assert.deepEqual(calls.slice(0, 9), Array(9).fill("deliver"));
  assert.deepEqual(calls.slice(9, 18), Array(9).fill("complain"));
  assert.deepEqual(calls.slice(18), ["respond"]);
});

test("rejects thresholds where 2 * (t - 1) >= n", () => {
  assert.throws(() => runDKG(4, 3), /threshold/);
  assert.throws(() => runDKG(5, 4), /threshold/);
  assert.doesNotThrow(() => runDKG(5, 3));
});

test("t distinct complaints disqualify before the tth opening", () => {
  const opened = [];
  const { transcript } = runDKG(5, 3, {
    transport: {
      complain: (dealer, recipient) => dealer === 2 && recipient <= 3,
      respond: (dealer, recipient, expected) => {
        opened.push([dealer, recipient]);
        return expected;
      },
    },
  });

  assert.deepEqual(opened.filter(([dealer]) => dealer === 2), [[2, 1], [2, 2]]);
  assert.ok(transcript.disqualified.includes(2));
  assert.equal(transcript.complaints.filter((c) => c.dealer === 2).length, 3);
});

test("fails when fewer than t qualified trustees survive", () => {
  assert.throws(() => runDKG(5, 3, {
    transport: {
      deliverShare: (message) => message.dealer <= 3 && message.recipient === 1
        ? { ...message, s: message.s + 1n }
        : message,
      respond: (dealer) => dealer <= 3 ? null : undefined,
    },
  }), /fewer than t qualified trustees/);
});
