// Only what is asked from outside, and when, is left to test. No rule is tested here: those are proved.
import assert from "node:assert/strict";
import { test } from "node:test";
import { pay } from "./checkout.ts";

/** A shop with one order. Every step takes a moment, so that two payments can overlap. */
function shop(status, { paid = true, failingSaves = 0 } = {}) {
  let order = status && { id: "7", lines: [{ sku: "a", price: 20_00, quantity: 2 }], tier: "basic", country: "DE", status };
  const claimed = new Set(), charged = new Map(), log = [];
  const moment = () => new Promise((done) => setImmediate(done));
  return {
    log,
    change: (quantity) => { order = { ...order, lines: [{ ...order.lines[0], quantity }] }; },
    claim: async (id) => (await moment(), !claimed.has(id) && !!claimed.add(id)),
    release: async (id) => void claimed.delete(id),
    load: async () => (await moment(), order),
    save: async (o) => {
      await moment();
      if (failingSaves-- > 0) throw new Error("the database is gone");
      order = o;
      log.push(`save ${o.status}`);
    },
    charge: async (id, cents) => {
      await moment();
      if (paid && !charged.has(id)) { charged.set(id, cents); log.push(`charge ${cents}`); }
      return charged.get(id);
    },
    now: () => 0,
  };
}

test("charges first and saves then", async () => {
  const s = shop("cart");
  assert.equal((await pay("7", s)).ok, true);
  assert.deepEqual(s.log, ["charge 4490", "save paid"]);
});

test("saves nothing if the payment failed, and the order can be paid later", async () => {
  const s = shop("cart", { paid: false });
  assert.deepEqual(await pay("7", s), { ok: false, why: "payment failed" });
  assert.deepEqual(s.log, []);
  assert.equal(await s.claim("7"), true);
});

test("charges nothing for an order that is paid or unknown", async () => {
  for (const s of [shop("paid"), shop(undefined)]) {
    assert.equal((await pay("7", s)).ok, false);
    assert.deepEqual(s.log, []);
  }
});

test("two payments at the same time charge once", async () => {
  const s = shop("cart"), all = [];
  s.charge = async (_, cents) => (s.log.push(`charge ${cents}`), cents); // without help from the payment provider
  for (const r of await Promise.all([pay("7", s), pay("7", s)])) all.push(r.ok);
  assert.deepEqual(all.sort(), [false, true]);
  assert.deepEqual(s.log, ["charge 4490", "save paid"]);
});

test("paying again after a failed save does not charge again", async () => {
  const s = shop("cart", { failingSaves: 1 });
  await assert.rejects(pay("7", s));
  assert.equal((await pay("7", s)).ok, true);
  assert.deepEqual(s.log, ["charge 4490", "save paid"]);
});

test("a cart that grew after a failed save is not paid by the earlier charge", async () => {
  const s = shop("cart", { failingSaves: 1 });
  await assert.rejects(pay("7", s));
  s.change(5);
  assert.deepEqual(await pay("7", s), { ok: false, why: "another amount was paid" });
  assert.deepEqual(s.log, ["charge 4490"]);
});
