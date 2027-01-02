// What cannot be proved: loading, paying, saving. It decides nothing itself, so a few tests are enough.
import { type Coupon, type Country, type Line, type Quote, type Status, type Tier, nextStatus, quote } from "./rules.ts";

export interface Order { id: string; lines: Line[]; tier: Tier; coupon?: Coupon; country: Country; status: Status }

export interface Outside {
  /** Only one caller at a time gets `true` for an order, until it is released. */
  claim(id: string): Promise<boolean>;
  release(id: string): Promise<void>;
  load(id: string): Promise<Order | undefined>;
  save(order: Order): Promise<void>;
  /**
   * Gives what was taken for this order, or nothing if the payment failed. At most once for each
   * order: for one that was charged before, it takes nothing and gives the amount from then.
   */
  charge(id: string, cents: number): Promise<number | undefined>;
  now(): number;
}

export type Result = { ok: true; quote: Quote } | { ok: false; why: "busy" | "unknown order" | "cannot be paid" | "payment failed" | "another amount was paid" };

export async function pay(id: string, outside: Outside): Promise<Result> {
  // Before it is loaded: what was loaded earlier may be paid by now.
  if (!(await outside.claim(id))) return { ok: false, why: "busy" };
  try {
    return await payClaimed(id, outside);
  } finally {
    await outside.release(id);
  }
}

async function payClaimed(id: string, outside: Outside): Promise<Result> {
  const order = await outside.load(id);
  if (!order) return { ok: false, why: "unknown order" };
  const status = nextStatus(order.status, "pay");
  if (status === order.status) return { ok: false, why: "cannot be paid" };
  const seen = quote(order.lines, order.tier, order.coupon, order.country, outside.now());
  const taken = await outside.charge(id, seen.total);
  if (taken === undefined) return { ok: false, why: "payment failed" };
  // The cart was changed after an earlier charge that could not be saved. Somebody has to look at it.
  if (taken !== seen.total) return { ok: false, why: "another amount was paid" };
  await outside.save({ ...order, status });
  return { ok: true, quote: seen };
}
