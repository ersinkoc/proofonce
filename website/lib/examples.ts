/** Real functions with what `@proofonce/cli` 0.5.11 prints about them. */
export const examples = [
  {
    id: "percent",
    name: "A hidden zero",
    about: "The input that breaks it was run, so it is not a guess. The fix was proved before it was shown.",
    code: `export function percent(used: int, total: int): int {
  requires(used >= 0 && used <= total && total <= 1_000_000);
  ensures(r => r >= 0 && r <= 100);

  return Math.floor((used * 100) / total);
}`,
    output: `✗ percent: 2 proved, 1 not proved
  7:10  division by zero
    | return Math.floor((used * 100) / total);
    counterexample (executed): used = 0, total = 0
  fix (proved):
    1. same result on 77 of 77 inputs
       that already worked
      + if (used === 0) return 0;`,
  },
  {
    id: "highest",
    name: "A loop",
    about: "Proofs about loops usually need an invariant. For common loops proofonce finds it by itself and tells you which one.",
    code: `export function highest(scores: int[]): int {
  requires(scores.length > 0);
  ensures(r => scores.every(s => s <= r));
  ensures(r => scores.includes(r));

  let best = scores[0];
  for (const s of scores) {
    if (s > best) best = s;
  }
  return best;
}`,
    output: `✓ highest: 16 obligations proved
  found 9:27  \`best\` is the largest value so far`,
  },
  {
    id: "cheapest",
    name: "Sorting",
    about: "True for a list of any length, with any prices.",
    code: `export function cheapest(offers: Offer[]): Offer {
  requires(offers.length > 0);
  ensures(r => offers.every(o => r.price <= o.price));

  return offers.toSorted((a, b) => a.price - b.price)[0];
}`,
    output: `✓ cheapest: 3 obligations proved`,
  },
  {
    id: "discount",
    name: "Errors on purpose",
    about: "throws says exactly when the function throws. Verified callers then have to show that they never cause it. The warning is about the contract: it does not say what the discount is.",
    code: `export function discount(price: int, percent: int): int {
  requires(price >= 0 && price <= 1_000_000);
  throws(percent < 0 || percent > 100);
  ensures(r => r >= 0 && r <= price);

  if (percent < 0 || percent > 100) throw new RangeError(\`not a percentage: \${percent}\`);
  return price - Math.floor((price * percent) / 100);
}`,
    output: `✓ discount: 6 obligations proved
  warning  weak contract: a body of just \`return 0\`
           or \`return price\` after the \`throw\`
           would pass too`,
  },
  {
    id: "remaining",
    name: "Starting without contracts",
    about: "proofonce add writes the first contract. A draft is proved, but only you know whether it is what you meant.",
    code: `export function remaining(total: int, used: int): int {
  requires(used >= total || isInt(total - used));
  draft(r => r >= 0);

  if (used >= total) return 0;
  return total - used;
}`,
    output: `+ remaining
      requires(used >= total || isInt(total - used));
      draft(r => r >= 0);

✓ remaining: 3 obligations proved
  draft  1 not confirmed: rename \`draft\` to \`ensures\`
         if it is what you want, or delete it`,
  },
];
