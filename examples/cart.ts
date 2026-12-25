import { type int, requires, ensures } from "../runtime/proofonce.ts";

type Tier = "gold" | "silver" | "none";
interface Item { price: int; qty: int; inStock: boolean }

const PERCENT = { gold: 20, silver: 10, none: 0 };

/** Nobody writes an invariant here: that `sum` is a sum is found and proved. */
export function subtotal(items: Item[]): int {
  requires(items.length <= 1000);
  requires(items.every(i => i.price >= 0 && i.price <= 100_000 && i.qty >= 1 && i.qty <= 100));
  ensures(r => r === items.reduce((sum, i) => sum + i.price * i.qty, 0));
  ensures(r => r >= 0 && r <= 10_000_000_000);

  let sum = 0;
  for (const { price, qty } of items) {
    sum += price * qty;
  }
  return sum;
}

/** The percentage of the tier, rounded down. */
export function discount(amount: int, tier: Tier): int {
  requires(amount >= 0 && amount <= 10_000_000_000);
  ensures(r => r >= 0 && r <= amount);
  ensures(r => 100 * r <= amount * PERCENT[tier] && amount * PERCENT[tier] < 100 * (r + 1));

  return Math.floor((amount * PERCENT[tier]) / 100);
}

/** Only relies on what the two functions above promise. */
export function total(items: Item[], tier: Tier): int {
  requires(items.length <= 1000);
  requires(items.every(i => i.price >= 0 && i.price <= 100_000 && i.qty >= 1 && i.qty <= 100));
  ensures(r => r >= 0);
  ensures(r => tier !== "none" || r === items.reduce((sum, i) => sum + i.price * i.qty, 0));

  const amount = subtotal(items);
  return amount - discount(amount, tier);
}

export function canShip(items: Item[]): boolean {
  ensures(r => r === (items.length > 0 && !items.some(i => !i.inStock)));

  for (const item of items) {
    if (!item.inStock) return false;
  }
  return items.length > 0;
}
