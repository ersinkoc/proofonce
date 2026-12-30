# @proofonce/cli

The `proofonce` command: proves TypeScript functions against contracts written inside them, for every input, and proves the fixes it suggests.

```sh
npm install proofonce                # requires, ensures and the rest, used by your code
npm install --save-dev @proofonce/cli

npx proofonce add src/pricing.ts     # write contracts for functions that have none
npx proofonce split src/order.ts     # rules in large functions that could be proved on their own
npx proofonce diff                   # which functions and methods do something else than in the last commit? needs no contracts, reads JSX and classes
npx proofonce same old.ts new.ts     # do both versions do the same? needs no contracts
npx proofonce src/pricing.ts         # verify
npx proofonce agents                 # tell AI coding tools how to write functions that can be proved (AGENTS.md, CLAUDE.md)
```

For example, this is proved for every cart that `requires` allows, without a test:

```ts
import { type int, requires, ensures } from "proofonce";

interface Item { price: int; qty: int }

export function total(items: Item[]): int {
  requires(items.length <= 1000);
  requires(items.every(i => i.price >= 0 && i.price <= 100_000 && i.qty >= 1 && i.qty <= 100));
  ensures(r => r === items.reduce((sum, i) => sum + i.price * i.qty, 0));

  let sum = 0;
  for (const { price, qty } of items) {
    sum += price * qty;
  }
  return sum;
}
```

Without `i.qty <= 100` it is not: the sum could leave the range in which JavaScript counts exactly, and the command shows a cart that does.

It also finds values that nobody checked. After `const item = items.find(i => i.qty > 5)`, using `item!.price` gives

```text
the value may be missing here
  counterexample (executed): items = [{ price: 0, qty: 0 }]
```

It covers whole numbers, booleans, texts, objects, tuples, unions with a `kind`, lists, functions that throw on purpose, optional values, `null` and `undefined`, constants, loops and calls across files. Early prototype. See the [documentation](https://github.com/ersinkoc/proofonce#readme) for what it can verify and what a proof rests on.

Ready-made binaries exist for Windows x64, macOS 13.3 or newer (Apple Silicon and Intel) and Linux x64 and arm64 with glibc 2.28 or newer. Nothing is downloaded or run during installation; npm picks the package for your system.

## License

MIT. The binaries contain [Z3](https://github.com/Z3Prover/z3) and other open source software; their licenses are in `THIRD-PARTY-LICENSES.txt` next to the binary.
