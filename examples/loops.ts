import { type int, requires, ensures, invariant, decreases } from "../runtime/proofonce.ts";

/** 1 + 2 + ... + n, proved equal to the closed formula. */
export function sumTo(n: int): int {
  requires(n >= 0 && n <= 1_000_000);
  ensures(r => 2 * r === n * (n + 1));

  let total = 0;
  let i = 0;
  while (i < n) {
    invariant(() => i >= 0 && i <= n);
    invariant(() => 2 * total === i * (i + 1));
    decreases(() => n - i);

    i += 1;
    total += i;
  }
  return total;
}

/** How many numbers below n are divisible by three. */
export function countThirds(n: int): int {
  requires(n >= 0);
  ensures(r => r >= 0 && r <= n);

  let count = 0;
  let i = 0;
  while (i < n) {
    invariant(() => i >= 0 && i <= n);
    invariant(() => count >= 0 && count <= i);
    decreases(() => n - i);

    if (i % 3 === 0) count++;
    i++;
  }
  return count;
}

/** Euclid's algorithm. The contract bounds the result; it does not say "greatest". */
export function gcd(a: int, b: int): int {
  requires(a >= 0 && b >= 0);
  ensures(r => r >= 0 && r <= Math.max(a, b));

  let x = a;
  let y = b;
  while (y !== 0) {
    invariant(() => x >= 0 && x <= Math.max(a, b));
    invariant(() => y >= 0 && y <= Math.max(a, b));
    decreases(() => y);

    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}
