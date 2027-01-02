// Only the order of what is asked from outside is left to test. No rule is tested here: those are proved.
import assert from "node:assert/strict";
import { test } from "node:test";
import { pay } from "./checkout.ts";

const order = (status) => ({ id: "7", lines: [{ sku: "a", price: 20_00, quantity: 2 }], tier: "basic", country: "DE", status });
function outside(found, paid = true) {
  const log = [];
  return {
    log,
    load: async () => found,
    save: async (o) => void log.push(`save ${o.status}`),
    charge: async (id, cents) => (log.push(`charge ${cents}`), paid),
    now: () => 0,
  };
}

test("charges first and saves then", async () => {
  const o = outside(order("cart"));
  assert.equal((await pay("7", o)).ok, true);
  assert.deepEqual(o.log, ["charge 4490", "save paid"]);
});

test("saves nothing if the payment failed", async () => {
  const o = outside(order("cart"), false);
  assert.deepEqual(await pay("7", o), { ok: false, why: "payment failed" });
  assert.deepEqual(o.log, ["charge 4490"]);
});

test("charges nobody twice, and nobody for an unknown order", async () => {
  for (const found of [order("paid"), undefined]) {
    const o = outside(found);
    assert.equal((await pay("7", o)).ok, false);
    assert.deepEqual(o.log, []);
  }
});
