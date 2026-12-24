import { type int, requires, ensures, idiv } from "../runtime/proofonce.ts";

// Off by one: the last page is lost when it is not full.
export function pageCount(items: int, size: int): int {
  requires(items >= 0 && items <= 1_000_000);
  requires(size >= 1 && size <= 1000);
  ensures(r => r * size >= items);
  ensures(r => (r - 1) * size < items);

  return idiv(items + size, size);
}

// Returns the wrong limit.
export function clamp(x: int, lo: int, hi: int): int {
  requires(lo <= hi);
  ensures(r => r >= lo && r <= hi);
  ensures(r => !(x >= lo && x <= hi) || r === x);

  if (x < lo) return lo;
  if (x > hi) return lo - 1;
  return x;
}

// Nobody said `people` can be zero.
export function share(total: int, people: int): int {
  requires(total >= 0);
  ensures(r => r <= total);

  return idiv(total, people);
}
