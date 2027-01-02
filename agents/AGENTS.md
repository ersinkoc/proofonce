<!-- proofonce:start -->
## Contracts and proofs (proofonce)

Some TypeScript functions here carry contracts: calls to `requires`, `throws`, `ensures`, `invariant` and `decreases` imported from `proofonce`. The `proofonce` command proves them for all inputs. They take the place of unit tests for those functions.

- After changing a function with a contract, or one it calls, run `npx proofonce --json <file>`. Exit code 0 means that everything with a contract is proved, 1 that something is not, 2 that a file could not be verified or no file had a contract.
- **Never make a proof pass by changing what is promised.** Do not delete or loosen an `ensures`, change a `throws`, add or tighten a `requires` in a function that has a contract, or remove an `assert` or a whole contract, unless the user asked for that. If the contract itself looks wrong or leaves a choice, show the user the counterexample and ask. If they cannot answer now, leave the function failing and say so.
- **Never rename `draft` to `ensures` yourself.** A draft says what the code does now. Only the user knows whether that is what they want.
- `"type": "counterexample"` was found by running the function: fix the body. `"type": "not_ruled_out"` usually means that an `invariant` or the `ensures` of a called function says too little, not that the code is wrong.
- `npx proofonce split <file>` shows rules inside of large functions that could be proved on their own.
- After a rewrite that must not change what a function does, run `npx proofonce same <old copy> <file>`. It needs no contracts. Only `same` and `unchanged` are proofs.
- After every change run `npx proofonce diff`. It compares all functions that changed since the last commit, and those that use them, also where nothing can be proved, methods of classes (`Cart.add`, or `Cart.static add` if there are two with that name, run on an object after a few other calls; `wait(500)` lets time pass, and timers go off; without `await` the next call came while that one was still running; `o.api.add("a")` calls what the class hands out in a field, and `result = o.on("a", a function); result()` what a method gave; `result = o.add("b"); o.toggle(result.id)` hands back what it gave, `the earlier result[0]` if something else is there by then, and `result` alone at the end is how that looks after the other calls), functions that give objects of your classes (`result.isOpen(1440)` calls a method of what was given), functions with a cache or a counter in the file (`w = 8, h = 7; area(8, 0.5)` is what the second call gave), functions that give functions (`result.take(1); result.take(0)` calls what `limiter(3)` gave, and `result2 = result.subscribe(f); result2()` what `subscribe` gave then), and React components and hooks of your own (`onClick of <button> "add"`, `onChange of <input>: "a"`, `onChange of <Toggle>: true` or `value.add of <Cart.Provider>: "a"` for a function that a component inside or a context gets, `again with { id: 2 }` for other props, `the address is now "/docs"` for another page, `it is removed`). Calls to the outside are compared by what they are asked, not made. If one is `not the same` and nobody asked for that, the change is wrong. `something is different, but only together with others` and `it differs only after calls of others` mean that a class does something else, too, and what it does is shown under the name of the class (`seen` with `--json`); `explained by` names the methods that are the reason. `no difference in 1000 trial runs` is no proof, and `calls of ... were left out` names methods that could not be run with it. In a new file there is nothing to compare. It tries texts and numbers of the tests that name a function, so give a parser a test with a real example before you change it.
- `proofonce --fix <file>` writes proved fixes and missing invariants, but nothing where several fixes behave differently. `proofonce add <file>` writes contracts for functions that have none. Add `--int`, which turns `number` into `int`, only after the user has said that the numbers in that file are whole. Read the diff afterwards.
- Do not edit `proofonce.ts` or the installed `proofonce` package.
- Functions listed under `not_checked` have no contract, so nothing is known about them, even with exit code 0.
- Call something proved only if its status is `proved`, and say what the contract promises.
### Writing new functions

Here a contract takes the place of unit tests, so a new function that computes or decides something gets one in the same change, also if nobody asked for it. Functions that only load, save, draw or hand on need none.

```ts
import { type int, ensures, isInt, requires } from "proofonce";

/** All of the price until 48 hours before the start, then half of it, nothing after the start. */
export function refundFor(priceCents: int, hoursLeft: int): int {
  requires(isInt(priceCents, hoursLeft));
  requires(priceCents >= 0 && priceCents <= 1_000_000_000_000); // far above any real price
  ensures(r => hoursLeft < 48 || r === priceCents);
  ensures(r => hoursLeft < 0 || hoursLeft >= 48 || 2 * r === priceCents || 2 * r === priceCents + 1);
  ensures(r => hoursLeft >= 0 || r === 0);

  if (hoursLeft < 0) return 0;
  return hoursLeft >= 48 ? priceCents : Math.round(priceCents / 2);
}

export async function refund(store: Store, id: string): Promise<void> {
  const ticket = await store.load(id);
  const hoursLeft = Math.floor((ticket.startsAt - Date.now()) / 3_600_000);
  await store.pay(id, refundFor(ticket.priceCents, hoursLeft));
}
```

- **Keep the rule apart from the outside.** The function with the contract gets the time, random numbers, settings and loaded data as parameters, and gives back a result instead of changing what it was given. A thin function around it does the loading and saving. Do not cut further than that: one rule is one function, not five.
- **`ensures` says what the result is**, taken from the task and not from your code. `r >= 0 && r <= priceCents` is not enough, because `return 0` would pass, too. For a rounded value write how far it may be off, as in `100 * r - 50 <= x && x < 100 * r + 50`.
- **`requires` throws when it is broken**, so it must let everything through that can really come. Set limits only where the proof needs them and far above real values: a cart limit of 100 lines is a bug. What the task calls an error is a `throw` in the function, with `throws(...)` for when. Tell the user which limits you chose.
- Put it into a `.ts` file: a file with JSX cannot be checked. Import from where the other files do; if the project has a `proofonce.ts`, that is its relative path. Ask before you install the package.
- Use exact types: `int` for whole numbers and money in cents, `"gold" | "silver"` instead of `string`, never `any`. In code that is there already, ask before a `number` becomes an `int`.
- Finish with `npx proofonce --strict --json <file>`. If it calls a contract of yours too weak, say more in `ensures`. Leave no `draft` in a function that you wrote: promise it, or tell the user about it. Never add a promise only to satisfy it, such as `r.includes(".")`: if only a part of the rule can be proved, write a test for the rest and tell the user which part that is. If you do not know whether something can be proved, look at "What can be verified" in `.claude/skills/proofonce/SKILL.md`. If a rule cannot be proved at all, keep the simple code, and test it.
<!-- proofonce:end -->
