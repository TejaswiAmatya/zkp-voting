import { test } from "node:test";
import assert from "node:assert/strict";
import {
  G,
  IDENTITY,
  P,
  add,
  eq,
  encrypt,
  inSubgroup,
  mul,
  onCurve,
  pedersenGenerator,
  ptFromJson,
  ptToJson,
  smallDiscreteLog,
} from "../src/crypto.mjs";
import {
  dealerProofContext,
  proveDealerKey,
  verifyDealerKey,
  verifyPedersenShare,
} from "../src/dkg.mjs";
import { runDKG, verifyDKGTranscript, verificationKey, partialDecrypt, verifyPartial, combine } from "../src/trustees.mjs";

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
    assert.ok(verifyDKGTranscript(transcript));
    const expectedKey = transcript.qualified.reduce((sum, dealer) =>
      add(sum, ptFromJson(transcript.commitments[dealer - 1][0])), IDENTITY);
    assert.ok(eq(ptFromJson(transcript.publicKey), expectedKey));
    assert.ok(trustees.length >= 3);
    assert.ok(trustees.every((trustee) =>
      eq(mul(G, trustee.share), verificationKey(transcript, trustee.id))));

    const plaintext = 2;
    const ciphertext = encrypt(ptFromJson(transcript.publicKey), plaintext, 17n);
    const selected = trustees.slice(0, transcript.t);
    assert.equal(new Set(selected.map((trustee) => trustee.id)).size, transcript.t);
    const partials = selected.map((trustee) => partialDecrypt(trustee, ciphertext.c1));
    assert.ok(partials.every((partial) => verifyPartial(transcript, ciphertext.c1, partial)));
    assert.equal(smallDiscreteLog(combine(ciphertext.c2, partials), plaintext), plaintext);

    const excludedPartial = partialDecrypt({ id: 2, share: selected[0].share }, ciphertext.c1);
    assert.equal(verifyPartial(transcript, ciphertext.c1, excludedPartial), false);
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

test("public transcript rejects malformed complaint decisions", () => {
  const { transcript } = runDKG(3, 2, {
    transport: { complain: (dealer, recipient) => dealer === 2 && recipient === 1 },
  });
  assert.ok(verifyDKGTranscript(transcript));
  for (const change of [
    { dealer: 0 }, { recipient: 0 }, { resolution: "ignored" },
  ]) {
    const altered = structuredClone(transcript);
    Object.assign(altered.complaints[0], change);
    assert.equal(verifyDKGTranscript(altered), false);
  }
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

test("a dealer's conflicting unblinded constant is reconstructed before it enters the public key", () => {
  const ceremonyId = "conflicting-constant";
  const honestConstants = new Map();
  const forgedConstant = mul(G, 42n);
  const { trustees, transcript } = runDKG(5, 3, {
    ceremonyId,
    transport: {
      publishExtraction: (message) => {
        honestConstants.set(message.dealer, ptFromJson(message.commitments[0]));
        if (message.dealer !== 2) return message;
        return {
          ...message,
          commitments: [ptToJson(forgedConstant), ...message.commitments.slice(1)],
          proof: proveDealerKey(42n, forgedConstant,
            dealerProofContext(5, 3, ceremonyId, 2)),
        };
      },
    },
  });

  assert.equal(honestConstants.size, 5, "each dealer must broadcast its extraction commitments");
  assert.deepEqual(transcript.qualified, [1, 2, 3, 4, 5]);
  assert.ok(transcript.extractionComplaints.some((c) => c.dealer === 2));
  assert.ok(transcript.reconstructions.some((r) => r.dealer === 2));
  const honestKey = [...honestConstants.values()].reduce((sum, point) => add(sum, point), IDENTITY);
  assert.ok(!eq(honestConstants.get(2), forgedConstant));
  assert.ok(eq(ptFromJson(transcript.publicKey), honestKey));
  assert.ok(eq(ptFromJson(transcript.commitments[1][0]), honestConstants.get(2)));
  assert.equal(transcript.keyProofs[1], null);
  assert.ok([1, 3, 4, 5].every((dealer) => verifyDealerKey(
    ptFromJson(transcript.commitments[dealer - 1][0]),
    transcript.keyProofs[dealer - 1],
    dealerProofContext(5, 3, ceremonyId, dealer),
  )));
  assert.ok(trustees.every(({ id, share }) =>
    eq(mul(G, share), verificationKey(transcript, id))));
});

test("a dealer's bad Schnorr proof cannot enter the public key", () => {
  const { trustees, transcript } = runDKG(5, 3, {
    ceremonyId: "bad-proof",
    transport: {
      publishExtraction: (message) => message.dealer === 2
        ? { ...message, proof: { R: ptToJson(G), z: "0" } }
        : message,
    },
  });
  assert.deepEqual(transcript.disqualified, [2]);
  assert.deepEqual(transcript.qualified, [1, 3, 4, 5]);
  assert.deepEqual(trustees.map(({ id }) => id), [1, 3, 4, 5]);
  assert.equal(transcript.keyProofs[1], null);
  assert.equal(transcript.extractionDisqualifications[0].dealer, 2);
  assert.ok(verifyDKGTranscript(transcript));
  const tampered = structuredClone(transcript);
  tampered.extractionDisqualifications[0].proof = proveDealerKey(
    42n, mul(G, 42n), dealerProofContext(5, 3, "bad-proof", 2));
  tampered.extractionDisqualifications[0].commitments[0] = ptToJson(mul(G, 42n));
  assert.equal(verifyDKGTranscript(tampered), false);
  const partial = partialDecrypt({ id: 2, share: trustees[0].share }, G);
  assert.equal(verifyPartial(transcript, G, partial), false);
});

test("a valid extraction complaint reconstructs from enough Pedersen-verified shares", () => {
  let originalCoefficient;
  const opened = [];
  const { trustees, transcript } = runDKG(5, 3, {
    ceremonyId: "valid-extraction-complaint",
    transport: {
      publishExtraction: (message) => {
        if (message.dealer !== 2) return message;
        originalCoefficient = ptFromJson(message.commitments[1]);
        return {
          ...message,
          commitments: [message.commitments[0],
            ptToJson(add(originalCoefficient, G)), ...message.commitments.slice(2)],
        };
      },
      openExtractionShare: (dealer, recipient, expected) => {
        if (dealer !== 2) return expected;
        opened.push(recipient);
        if (recipient === 1) return { ...expected, s: expected.s + 1n };
        if (recipient === 3) return { ...expected, recipient: 2 };
        return expected;
      },
    },
  });

  assert.deepEqual(opened, [1, 2, 3, 4, 5]);
  assert.ok(transcript.extractionComplaints.some((c) => c.dealer === 2));
  const reconstruction = transcript.reconstructions.find((r) => r.dealer === 2);
  assert.deepEqual(reconstruction.shares.map((share) => share.recipient), [2, 4, 5]);
  const pedersenCommitments = transcript.pedersenCommitments[1].map(ptFromJson);
  assert.ok(reconstruction.shares.every(({ recipient, s, r }) =>
    verifyPedersenShare(pedersenCommitments, recipient, BigInt(s), BigInt(r))));
  assert.deepEqual(transcript.qualified, [1, 2, 3, 4, 5]);
  assert.ok(eq(ptFromJson(transcript.commitments[1][1]), originalCoefficient));
  assert.ok(trustees.every(({ id, share }) =>
    eq(mul(G, share), verificationKey(transcript, id))));
});

test("extraction aborts when fewer than t valid Pedersen shares can be opened", () => {
  assert.throws(() => runDKG(5, 3, {
    ceremonyId: "too-few-extraction-shares",
    transport: {
      publishExtraction: (message) => message.dealer === 2
        ? { ...message, commitments: [message.commitments[0],
          ptToJson(add(ptFromJson(message.commitments[1]), G)),
          ...message.commitments.slice(2)] }
        : message,
      openExtractionShare: (dealer, recipient, expected) =>
        dealer === 2 && recipient > 2 ? null : expected,
    },
  }), /fewer than t valid|insufficient.*shares|reconstruction/i);
});
