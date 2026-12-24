import { type int, requires, ensures, idiv } from "../runtime/proofonce.ts";

export function applyDiscount(price: int, percent: int): int {
  requires(price >= 0 && price <= 100_000_000);
  requires(percent >= 0 && percent <= 100);
  ensures(r => r >= 0 && r <= price);

  return price - idiv(price * percent, 100);
}
