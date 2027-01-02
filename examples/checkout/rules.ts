// All rules of a checkout: prices, discounts, taxes, instalments, states and permissions.
// Money is in cents. Every rule says what it promises, and that is proved for every input.
// None of them loads or saves anything: `checkout.ts` does that around them.
import { type int, requires, ensures, idiv } from "../../runtime/proofonce.ts";

export type Tier = "basic" | "silver" | "gold";
export type Country = "DE" | "FR" | "CH";
export type Role = "customer" | "support" | "admin";
export type Status = "cart" | "paid" | "shipped" | "delivered" | "cancelled" | "refunded";
export type Event = "pay" | "ship" | "deliver" | "cancel" | "refund";

export interface Line { sku: string; price: int; quantity: int }
export interface Coupon { percent: int; minimum: int; endsAt: int }
export interface Taxed { net: int; tax: int }
export interface Quote { goods: int; percent: int; discount: int; shipping: int; total: int }

const MAX_PRICE = 1_000_000_00; // one million per piece, far above anything in the shop
const MAX_QUANTITY = 1_000;
const MAX_LINES = 1_000;
const MAX_GOODS = MAX_PRICE * MAX_QUANTITY;
const FREE_SHIPPING_FROM = 50_00;
const REFUND_DAYS = 30;
const MOST_PERCENT = 50;

const TIER_PERCENT: Record<Tier, int> = { basic: 0, silver: 5, gold: 10 };
const SHIPPING: Record<Country, int> = { DE: 4_90, FR: 7_90, CH: 14_90 };
const NEXT: Record<Status, Partial<Record<Event, Status>>> = {
  cart: { pay: "paid", cancel: "cancelled" },
  paid: { ship: "shipped", cancel: "cancelled", refund: "refunded" },
  shipped: { deliver: "delivered" },
  delivered: { refund: "refunded" },
  cancelled: {},
  refunded: {},
};

/** What all lines cost together. */
export function goodsTotal(lines: readonly Line[]): int {
  requires(lines.length <= MAX_LINES);
  requires(lines.every(l => l.price >= 0 && l.price <= MAX_PRICE && l.quantity >= 1 && l.quantity <= MAX_QUANTITY));
  ensures(r => r === lines.reduce((sum, l) => sum + l.price * l.quantity, 0));
  ensures(r => r >= 0);

  let sum = 0;
  for (const line of lines) {
    sum += line.price * line.quantity;
  }
  return sum;
}

/** `percent` of an amount, rounded to the nearest cent. */
export function percentOf(amount: int, percent: int): int {
  requires(amount >= 0 && amount <= MAX_GOODS);
  requires(percent >= 0 && percent <= 100);
  ensures(r => 100 * r - 50 <= amount * percent && amount * percent < 100 * r + 50);
  ensures(r => r >= 0 && r <= amount);

  return idiv(amount * percent + 50, 100);
}

/** The coupon counts from its minimum on, and until it ends. */
export function couponPercent(coupon: Coupon | undefined, goods: int, now: int): int {
  requires(coupon === undefined || coupon.percent >= 0 && coupon.percent <= 100);
  ensures(r => r === 0 || coupon !== undefined && r === coupon.percent && goods >= coupon.minimum && now < coupon.endsAt);
  ensures(r => coupon === undefined || goods < coupon.minimum || now >= coupon.endsAt || r === coupon.percent);

  if (coupon === undefined) return 0;
  if (goods < coupon.minimum || now >= coupon.endsAt) return 0;
  return coupon.percent;
}

/** Tier and coupon add up, but never to more than half of the price. */
export function discountPercent(tier: Tier, coupon: int): int {
  requires(coupon >= 0 && coupon <= 100);
  ensures(r => r <= MOST_PERCENT && r >= 0);
  ensures(r => r === MOST_PERCENT || r === TIER_PERCENT[tier] + coupon);
  ensures(r => TIER_PERCENT[tier] + coupon > MOST_PERCENT || r === TIER_PERCENT[tier] + coupon);

  return Math.min(TIER_PERCENT[tier] + coupon, MOST_PERCENT);
}

/** Free from 50.00 on, but never to Switzerland. */
export function shippingFee(toPay: int, country: Country): int {
  ensures(r => (r === 0) === (toPay >= FREE_SHIPPING_FROM && country !== "CH"));
  ensures(r => r === 0 || r === SHIPPING[country]);

  if (country !== "CH" && toPay >= FREE_SHIPPING_FROM) return 0;
  return SHIPPING[country];
}

/** Takes the tax out of a price that has it in it. Not one cent is lost. */
export function taxIn(gross: int, rate: 7 | 19): Taxed {
  requires(gross >= 0 && gross <= 10 * MAX_GOODS);
  ensures(r => r.net + r.tax === gross);
  ensures(r => r.tax >= 0 && r.net >= 0);
  ensures(r => 2 * r.net * (100 + rate) <= 200 * gross + (100 + rate));
  ensures(r => 200 * gross - (100 + rate) < 2 * r.net * (100 + rate));

  const net = idiv(200 * gross + 100 + rate, 2 * (100 + rate));
  return { net, tax: gross - net };
}

/** What is paid in month `month`, counted from 0: the first ones take the cents that are left over. */
export function instalment(total: int, months: int, month: int): int {
  requires(total >= 0 && total <= 10 * MAX_GOODS);
  requires(months >= 1 && months <= 60);
  requires(month >= 0 && month < months);
  ensures(r => r * months >= total - months + 1 && r * months <= total + months - 1);
  ensures(r => r === idiv(total, months) + (month < total % months ? 1 : 0));

  const each = idiv(total, months);
  return month < total - each * months ? each + 1 : each;
}

/** The state after an event. What is not allowed changes nothing. */
export function nextStatus(status: Status, event: Event): Status {
  ensures(r => r !== "shipped" || status === "shipped" || status === "paid" && event === "ship");
  ensures(r => r !== "refunded" || status === "refunded" || (status === "paid" || status === "delivered") && event === "refund");
  ensures(r => r !== "paid" || status === "paid" || status === "cart" && event === "pay");
  ensures(r => r !== "delivered" || status === "delivered" || status === "shipped" && event === "deliver");
  ensures(r => status !== "cancelled" && status !== "refunded" || r === status);
  ensures(r => r !== "cancelled" || status === "cancelled" || event === "cancel" && (status === "cart" || status === "paid"));
  ensures(r => r !== "cart" || status === "cart");
  ensures(r => status !== "cart" || event !== "pay" || r === "paid");
  ensures(r => status !== "paid" || event !== "ship" || r === "shipped");
  ensures(r => status !== "shipped" || event !== "deliver" || r === "delivered");
  ensures(r => status !== "cart" && status !== "paid" || event !== "cancel" || r === "cancelled");
  ensures(r => status !== "paid" && status !== "delivered" || event !== "refund" || r === "refunded");

  return NEXT[status][event] ?? status;
}

/** Customers get their money back for 30 days, support decides until delivery, an admin always. */
export function mayRefund(role: Role, status: Status, days: int): boolean {
  requires(days >= 0);
  ensures(r => !r || status === "paid" || status === "delivered");
  ensures(r => role !== "admin" || r === (status === "paid" || status === "delivered"));
  ensures(r => role !== "support" || r === (status === "paid" || status === "delivered" && days <= 2 * REFUND_DAYS));
  ensures(r => role !== "customer" || r === (status === "delivered" && days <= REFUND_DAYS));

  if (status !== "paid" && status !== "delivered") return false;
  if (role === "admin") return true;
  if (role === "support") return status === "paid" || days <= 2 * REFUND_DAYS;
  return status === "delivered" && days <= REFUND_DAYS;
}

/** Everything that the customer sees before paying. */
export function quote(lines: readonly Line[], tier: Tier, coupon: Coupon | undefined, country: Country, now: int): Quote {
  requires(lines.length <= 100);
  requires(lines.every(l => l.price >= 0 && l.price <= 10_000_00 && l.quantity >= 1 && l.quantity <= 100));
  requires(coupon === undefined || coupon.percent >= 0 && coupon.percent <= 100);
  ensures(r => r.total === r.goods - r.discount + r.shipping);
  ensures(r => r.goods === lines.reduce((sum, l) => sum + l.price * l.quantity, 0));
  ensures(r => r.percent === Math.min(TIER_PERCENT[tier] + (coupon !== undefined && r.goods >= coupon.minimum && now < coupon.endsAt ? coupon.percent : 0), MOST_PERCENT));
  ensures(r => 100 * r.discount - 50 <= r.goods * r.percent && r.goods * r.percent < 100 * r.discount + 50);
  ensures(r => r.shipping === (r.goods - r.discount >= FREE_SHIPPING_FROM && country !== "CH" ? 0 : SHIPPING[country]));

  const goods = goodsTotal(lines);
  const percent = discountPercent(tier, couponPercent(coupon, goods, now));
  const discount = percentOf(goods, percent);
  const shipping = shippingFee(goods - discount, country);
  return { goods, percent, discount, shipping, total: goods - discount + shipping };
}
