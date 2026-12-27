/** Real functions with what `@proofonce/cli` 0.5.20 prints about them. */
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
    id: "progress",
    name: "29 percent is 28",
    about: "JavaScript computes 29 / 100 * 100 as 28.999999999999996. Up to 100 this goes wrong for three numbers: 29, 57 and 58. A test with 25, 50 and 100 passes.",
    code: `export function progress(done: int): int {
  requires(done >= 0 && done <= 100);
  ensures(r => r === done);

  return Math.floor((done / 100) * 100);
}`,
    output: `✗ progress: 2 proved, 1 not proved
  6:10  \`ensures r === done\` does not hold
    | return Math.floor((done / 100) * 100);
    counterexample (executed): done = 29
      ->  returns 28
  fix (proved):
    1. same result on 8 of 8 inputs
       that already worked
      + return done;`,
  },
  {
    id: "order",
    name: "States",
    about: "One wrong line in the table lets a finished order be paid again. The rule is checked for every state and every event.",
    code: `const NEXT: Record<State, Partial<Record<Event, State>>> = {
  draft: { pay: "paid" },
  paid: { ship: "shipped" },
  shipped: { deliver: "done" },
  done: { pay: "paid" },
};

export function next(state: State, event: Event): State {
  ensures(r => state !== "done" || r === "done");

  return NEXT[state][event] ?? state;
}`,
    output: `✗ next: 0 proved, 1 not proved
  15:10  \`ensures state !== "done" || r === "done"\`
         does not hold
    | return NEXT[state][event] ?? state;
    counterexample (executed):
      state = "done", event = "pay"
      ->  returns "paid"
  no single edit was found that can be proved`,
  },
  {
    id: "may",
    name: "Permissions",
    about: "Only an admin can delete, nothing changes while the document is locked, and an admin can do everything else. Those are the rules, and they hold for every role.",
    code: `const ALLOWED: Record<Role, readonly Action[]> = {
  viewer: ["read"],
  editor: ["read", "write"],
  admin: ["read", "write", "delete"],
};

export function may(role: Role, action: Action, locked: boolean): boolean {
  ensures(r => action !== "delete" || !r || role === "admin");
  ensures(r => !locked || !r || action === "read");
  ensures(r => role !== "admin" || locked || r);

  if (locked && action !== "read") return false;
  return ALLOWED[role].includes(action);
}`,
    output: `✓ may: 6 obligations proved`,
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

/** What `proofonce diff` prints after somebody took out the line with `filter`. */
export const change = {
  code: `export function initials(name: string): string {
  return name
    .split(" ")
    .map(word => word[0].toUpperCase())
    .join("");
}

export function badge(user: User): string {
  return user.admin ? "★" : initials(user.name);
}`,
  output: `✗ initials: not the same
    name = ""
    ->  before: "", now: uses a value that is missing
✗ badge: not the same
    user = { name: "", admin: false }
    ->  before: "", now: uses a value that is missing`,
};

/** What `proofonce split` finds in a component. */
export const inside = {
  code: `const left = Math.max(
  0,
  limit - Math.floor((now - startedAt) / 1000),
);
return <p>{left}</p>;`,
  output: `4  in \`Timer\`
   could be  computeLeft(limit, now, startedAt)`,
};
