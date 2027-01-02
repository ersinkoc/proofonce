---
name: proofonce
description: Prove TypeScript functions against contracts with the proofonce command instead of writing unit tests. Use when writing a new TypeScript function that computes or decides something in a project that has proofonce (in package.json or as proofonce.ts), when a file imports from "proofonce" or "./proofonce.ts", when code contains requires, throws, ensures, draft, invariant or decreases calls, when the user asks to prove, verify or add contracts to a function, and before saying that a function with a contract works.
---
<!-- proofonce:start -->

# proofonce

proofonce proves that a TypeScript function meets the contract written inside it, for every input the contract allows. You change code, it tells you whether the promise still holds.

## Rules

1. **Never make a proof pass by changing what is promised.** In a function that has a contract, do not delete or loosen an `ensures`, do not add or tighten a `requires`, do not change a `throws`, and do not remove an `assert` or the contract itself, unless the user asked for that. Each of these makes a counterexample disappear without fixing anything.
2. **Never rename `draft` to `ensures` yourself.** A draft describes what the code does now, which may be the bug. Show it to the user and let them decide.
3. **If the contract looks wrong or leaves a choice, ask.** Show the function, the promise, the counterexample and the options. If the user cannot answer now, leave that function failing and say so. A failing check is better than a guess that looks proved.
4. **Only `proved` is proved.** Report `not_proved` and `undecided` as they are, and say what the contract promises. A proof is worth as much as its contract.
5. **Leave the library alone.** Do not edit `proofonce.ts` or `node_modules/proofonce`, and do not get around the checker with `any`.

## Commands

| Command | Use |
|---|---|
| `proofonce --json <file.ts>...` | Check. Start here and end here. |
| `proofonce --strict --json <file.ts>` | For CI: weak contracts and unconfirmed drafts are errors too. |
| `proofonce --fix --json <file.ts>` | Write proved fixes and missing invariants. Contracts are not touched, and where several fixes behave differently none is written, so it is safe on any file. |
| `proofonce split --json <file.ts>` | Rules in functions that cannot be verified as a whole, each as a function with a contract. Changes nothing. |
| `proofonce diff --json [commit]` | Which functions do something else than in the last commit, or in `commit`. Needs no contracts. |
| `proofonce same --json <old.ts> <new.ts>` | Whether functions still do the same after a rewrite. Needs no contracts. |
| `proofonce add --json <file.ts>` | Write contracts for functions that have none: `requires` as needed, `throws` for errors that the function throws on purpose, facts about the result as `draft`. Functions that use `number` are listed in `added.whole_numbers_unclear`, not changed. `added.whole_numbers_unclear_in` lists other files with types that they need. |
| `proofonce add --int --json <file.ts>` | The same, and turn `number` into `int`. **Only after the user has said that the numbers in these files are whole.** Name the files from `whole_numbers_unclear_in` too, and ask about them; other files are never changed. `added.types_changed_in` lists the files whose types were changed; tell the user. |

Exit code: `0` everything with a contract is proved, `1` something is not, `2` a file could not be verified or no file had a contract. The command usually comes from npm, so run it as `npx proofonce ...` in the project. If it is missing, tell the user how to get it: `npm install --save-dev @proofonce/cli`. Do not fall back to claiming that the code is correct.

## Workflow

1. Run `proofonce --json <file>`.
2. Look at `files[].functions[]`, and act on `status`:

| `status` | Meaning | What to do |
|---|---|---|
| `proved` | Holds for every allowed input | Look at the hints below, then go on |
| `refuted` | A real failure was executed | Fix the body, using `problems[].evidence.arguments` |
| `not_proved` | No failure was seen, but no proof either | See `not_ruled_out` below |
| `contradictory_requires` | No input is allowed at all | Ask the user which condition is wrong |

If `fix_applied` is true, the file was changed and the entry describes it as it is now. Read the file again before you edit it, and tell the user what was changed.

3. Run it again after every change, until the exit code is 0.
4. Then run the project's own type check. proofonce expects code that passes `tsc --strict`.

### Evidence

- **`counterexample`:** these arguments make the function fail, and `returned` is what it gave back. Work out why before editing.
- **`not_ruled_out`:** the solver only knows what the invariants and the contracts of called functions say, and those allow `loop_state`. The code may well be right. Add an `invariant`, or strengthen the `ensures` of the called function if its body supports it. That is allowed: it promises more, not less.
- **`undecided`:** too hard for the solver. Try smaller steps: name an intermediate value, add an `assert`, or split the function.

### After rewriting code

When a function loads, saves or draws something, its rules can still be proved. `proofonce split --json` lists some in `parts`: the `code` at `line`, the `function` it could be, and the `call` that replaces it. Take out only the rules that matter, name them after what they mean, replace `draft` with what the user wants, and run `tsc` and the proof. `requires` in there is no bug report: look whether the code around it already makes sure of it. Do not take out what can be a fraction (`number_taken_for_whole`).

When you change how a function is written, but not what it does, prove it: save the old version next to the file (`git show HEAD:src/a.ts > src/a.before.ts`), run `proofonce same --json src/a.before.ts src/a.ts`, and delete the copy. `status` is `same` or `unchanged` (proved), `different` (with `arguments`, `before` and `now` from real runs), `not_proved` (no difference was seen, which is not a proof) or `not_compared`. If it is `different` and the user did not ask for that, your rewrite is wrong. This also checks code that you took out into a function of its own in the same file. Say what `left_out` and `number_taken_for_whole` mean for the user's code.

For everything that changed since the last commit there is `proofonce diff --json`, which needs no copy. It also runs functions that cannot be proved with many arguments (Node 22.13 or newer), made from their types and from the texts and numbers in tests that name them, so for a parser have a test with a real example before you change it; also functions that give functions, or an object with some: these are called, too, and `arguments` is then `max = 1; result.take(2); result.take(0)`. The same goes for an object of a class that a function returns: its public methods and getters are used, as in `result.isOpen(1440)`, and what is private in it is no difference by itself ("it gives an object that is not the same in what is private" means that no call showed it: look at it yourself). A function that leaves something behind for its next call, in a cache or a counter of the file, is called several times: in `w = 8, h = 7; area(8, 0.5)`, `before` and `now` are what the last call gave. One that gives nothing itself is not compared: "it only leaves something behind for other functions" means that you have to look at those that read it. What such a call gives is called in turn: `result2 = result.subscribe(f); result2(); result.set(7)`, or handed back: `result2 = result.add("b"); result.toggle(result2.id)`, also to objects of classes (`the earlier result[0]` if something else is there by then, and `what it was given is ... then` for what the call did to it). With `result` alone at the end, as in `result = o.all(); o.add("a"); result`, `before` and `now` are how that looks after the other calls: one version hands out its own list or changes an object in its place, and the other does not. Write types at them, or in the type of the result, or they cannot be called. Also React components, whose `before` and `now` are then written as JSX, and hooks of your own. They are used after the first drawing, and `arguments` says how: `argument 1 = { step: 2 }; onClick of <button> "0"; again with { step: 3 }; wait(1000); it is removed`. `useNavigate`, `useLocation`, `useParams` and `useSearchParams` of `react-router` and `next/navigation` work, with `the address = "/docs"` and `the address is now "/"` in `arguments` and `calls navigate("/login")` in the result. Hooks of other packages, `window`, `document` and functions with parameters that are given to a component of a package, a generic one or one without types are not compared; for others `arguments` says `onChange of <Toggle>: true` or `value.add of <Cart.Provider>: "a"`. Classes from `clsx`, `cva` and `twMerge` are shown before merging; their order does not count. Methods of classes that changed are run on objects and named `Cart.add`; `arguments` is then the calls that lead to the difference, such as `o = new Cart(2); o.add(1); o.total` (`result = o.on("a", a function); result()` calls what a method gave, `wait(500)` among them lets 500 milliseconds pass, with all timers that go off in them, and a promise without `await` is one that nobody waited for before the next call, as in `result = o.load("a"); await o.load("b"); await result; o.items`, where the answer for `b` came first), and only what a caller can see is compared, never private fields. A class whose changed parts are all named like that is not in `changed_as_well`, and new or removed methods are in `new` and `removed`. Objects of the project's classes are written as `Point { x: 1 }`, other fields of an error or a list as `new Error("no") & { code: 1 }`, and an argument that could only be handed on as `HTMLElement(item.el)`. `localStorage`, `sessionStorage`, `performance.now` and `crypto.randomUUID` work and are the same for both versions. Other calls to the outside are not made: `not_called` names those that were only written down, so nothing is known about what they give. `not_run` names methods of the class that could not be run, for example because they use `process`: what happens after a call of one of them was not tried. `Money.static add` is the `static` method if objects have an `add` of their own. `explained_by` names other changed methods that explain what the class does differently, so this one is not the reason. `1 after save("a") failed` is what happens when such a call, or a function that was given, throws or is rejected, and `nobody takes care of the failure of save("a")` means that an `await` or a `.catch` is missing for it. `functions` of each file have a `status` as above, or `no_difference_seen`, which is no proof. Run it when you are done with a change. For every function that is `different`, also those that you did not touch, compare `before` and `now` with what the user asked for, and tell the user about differences that were not asked for. `not_compared_but_use_what_changed` names functions, also in other files, that nothing is known about: look at them yourself. So do for `not_compared`, whose `reason` says why, such as "it uses `Row`, which may do something else now", "it uses `process`" (at least one run came to it, and the others were alike), "it depends on `start`, which cannot be run" (one may change what the other one uses), "it may depend on `set`, whose parameters have other types now" or, for methods, "something is different, but only together with others that have changed as well" and "it differs only after calls of others that have changed as well": there a difference was seen, `exit_code` is 1, `seen` has the calls with `before` and `now`, and you have to find out which of the changed methods makes it; or "it differs by no more than rounding may do".

### Suggestions in the output

- `fixes.body` holds edits that pass the full proof. If `contract_does_not_say_which` is true, they behave differently from each other. Ask the user which one is meant.
- `fixes.narrower_requires` moves the problem to the callers. Do not apply it without asking.
- `missing_invariants` can be added as they are; `--fix` does it.

### Hints on proved functions

- `unconfirmed_drafts`: list them for the user and ask. If a function promises nothing else, do not present it as guaranteed.
- `also_satisfied_by`: the contract is so weak that this body would pass too. Mention it.
- `found_about_loops`: facts about loops over lists that nobody wrote, and that were proved unless one of `problems` says otherwise.
- `says_nothing_about_result`: only the absence of failures is proved.
- `requires_can_be_met` is `null`: the solver could not tell whether any input is allowed. Simplify the conditions.
- `only_holds_once_proved`: the proof relies on functions that are not proved yet.

With `--strict`, `too_weak` lists which of these hints made the check fail, and a file with no other failure has the status `too_weak`. In a contract that was there before, making it pass is not your decision: propose a stronger `ensures` that says what the user wants, or ask about the draft. In a function that you wrote yourself for this task, say in `ensures` what the task asks for. Never write an `ensures` only to satisfy `--strict`.

Objects appear in `arguments` as objects, and lists as arrays; a value that cannot be written out, such as a very long list, is `{ "only_described": "a list with 5000 items" }`, and a `Map` or `Set` is `{ "code": "new Map([[\"a\", 1]])" }`. Fields that the function never reads are left out, so add them when you call it yourself. A parameter without a name, as in `{ a }: T`, is called `argument 1` after its position.

Functions in `not_checked`, next to `functions`, have no contract. Nothing is known about them, even when the exit code is 0. Never count them as proved, and say so if one of them used to have a contract.

## Writing contracts

A new function that computes or decides something gets a contract in the same change. The function with the contract gets the time, random numbers, settings and loaded data as parameters and gives back a result; a thin function without a contract does the loading and saving around it. One rule is one function: do not cut further than that. If a rule cannot be proved, keep the simple code, write a test, and say so. Put rules into `.ts` files: a file with JSX cannot be checked. If the project has a `proofonce.ts`, import from there, and ask before you install the package.

```ts
import { type int, requires, ensures, invariant, decreases, idiv } from "proofonce";

export function sumTo(n: int): int {
  requires(n >= 0 && n <= 1_000_000);
  ensures(r => 2 * r === n * (n + 1));

  let total = 0;
  for (let i = 1; i <= n; i++) {
    invariant(() => 2 * total === i * (i - 1));
    total += i;
  }
  return total;
}
```

- `requires`, `throws` and `ensures` come first in the function. `requires` also runs, so breaking it throws.
- `throws(n < 0)` is for a function that checks its arguments itself and throws, such as `if (n < 0) throw new Error(...)`. It must be the exact condition, and verified callers have to avoid it. It needs `proofonce` 0.2.1 or newer (`npm install proofonce@latest`). Do not remove such a check to make a proof pass.
- `requires(list.every(...))` looks at every item in each call. Mention that if the list can be long.
- `invariant` and `decreases` come first in the loop body and take `() => ...`. An invariant holds before the first iteration, after each one, and when the loop ends.
- A `for` loop that counts by one needs no `decreases` and no range for its counter. `for (const item of list)` takes no `decreases`, and usually needs no `invariant`: run the check first. Every other loop needs `decreases`: a number that shrinks and never drops below zero.
- An exported function can be called with `0.5`, because `int` is only an alias of `number`. `requires(isInt(x))` guards against that; suggest it for functions that unverified code calls.
- Say what the result means, not how it is computed. `ensures(r => r * size >= items)` is a promise; repeating the body is not. Bounds alone, such as `r >= 0`, are too little if `return 0` keeps them. For a rounded value write how far it may be off: `ensures(r => 100 * r - 50 <= x && x < 100 * r + 50)`.
- In a function you write yourself, use `ensures` for what the user asked for. Tell the user what else you noticed about it instead of leaving a `draft`, which fails with `--strict`.
- Take limits from the user or from the code. If a new function needs a limit that nobody gave you, choose one far above any real value, mark it with a comment, and tell the user, because `requires` throws beyond it: a cart that may have only 100 lines is a bug.

## What can be verified

- Top-level functions and `const f = (...) => { ... }`, with `int`, `boolean`, `string` and texts such as `"gold" | "silver"` for parameters, results and locals; texts can only be compared with `===` and `!==`, measured with `.length`, asked with `startsWith`, `endsWith`, `includes` and `indexOf`, read with `s[i]` if the place is proved to be in the text, or `s.charAt(i)`, cut with `s.slice(0, n)`, `s.slice(-4)` and `s.substring(a, b)`, changed with `replace("a", "b")` and `replaceAll` for texts that are written there, `repeat(n)`, taken apart and put together with `split(",")` and `list.join(", ")` where the separator is written there, `trim`, `toUpperCase`, `toLowerCase`, `padStart(2, "0")` and `padEnd`, put together from texts, whole numbers and booleans (`` `item-${n}` ``, `a + b`, `String(n)`), assigned, passed on and returned
- Whole numbers as a type, `rate: 7 | 19`: callers have to prove it, and results are checked against it. An `enum` with whole numbers is only an `int`, so write a `default` or a `requires`; an `enum` with texts is like `"on" | "off"`. `FEES[level]` and `Unit[unit]` work if the number is proved to be one of the names. The function still needs a `requires` or `ensures` to be checked
- Small functions inside of such a function, without a contract: `const line = (i: Item) => i.price * i.count;`, also with `const`, `if` and `return` in braces, or as `function line(...) { ... }`. Every call is proved as if the body were written there. Define them above the first call; `list.map(line)` and `list.filter(isOpen)` work. They cannot call themselves, take or return a list, or assign to names around them
- Unions of object types with a field that tells them apart: `{ kind: "card"; fee: int } | { kind: "cash"; paid: int }`, or `ok: true` and `ok: false`. Check that field first with `if`, `switch` or `?:`, also in contracts: `requires(p.kind !== "card" || p.fee >= 0)`
- `Record<Plan, int>` with known keys (not `Record<string, ...>`), `Partial`, `Required`, `Pick`, `Omit`, `Readonly`; `limits[plan]` and `limits[plan].price` if the type of `plan` lists the keys
- Tuples such as `[int, string]`: `p[0]`, `const [a, b] = p`, `pairs.filter(([k, n]) => n > 0)`, and `[a, b]` where a type says that it is one. Without `?`, `...` and the methods of lists
- Parameters that are objects of an `interface` or `type`, in the same file or imported from another file of the project: read their fields, take them apart, pass them on
- Values that may be missing: `discount?: int`, `size?: int` for a parameter, `int | null`, `User | undefined`. Check with `=== undefined`, `=== null`, `if (!user)` for objects, or use `??` and `?.`. `x!` is accepted if the value is proved to be there. `if (x)`, `!x` and `x || 5` are computed as in JavaScript, so `0` and `""` count as `false`: use `??` or `=== undefined` if only a missing value is meant. They are refused for types that a text fits, such as `{ length: int }`. Functions can return such values, as in `User | undefined`; say in `ensures` when the result is missing: `ensures(r => (r === undefined) === (n < 0))`. Not for lists, and not both `null` and `undefined`
- Returning objects, with contracts such as `ensures(r => r.net + r.tax === gross)`; `const s = f(x)`, `f(x).net`, `{ ...s, tax: 0 }` with `...` first; write out a field called `length`. `let best = items[0]` and `best = item` work for objects without lists, `best.price = 5` does not
- `switch`, if every `case` with statements ends with `break`, `return`, `throw` or `continue`, and `default` comes last
- `let`, `const`, `if`, `while`, `for (...; ...; ...)` with braces, `break` and `continue` without labels, `do { ... } while (...)` without them, `const [a, b] = list` if the list is long enough, `return`, `throw new Error(...)` (which must be unreachable unless `throws` says when it runs)
- `+ - * %`, comparisons with `===`, `&& || !`, `?:`, `idiv(a, b)`
- Top-level `const` with a whole number, a boolean or a text, such as `24 * 60` or `PREFIX + "-"`, in the same file or imported by name
- Lists as parameters: `length`, `every`, `some` and `filter(...).length`, with a condition written in place such as `s => s.size > 0`, which in code can call contracted functions, and sums with `reduce((sum, i) => sum + i.price, 0)`, also in contracts. The largest value is `reduce((most, i) => Math.max(most, i.price), 0)`, or `xs.reduce((a, b) => (a > b ? a : b))` for a list of whole numbers that is proved not to be empty; `Math.max(...list)` is refused. A condition can ask a second list with `every`, `some` or `includes`: `wanted.every(id => known.includes(id))`. Also `find(...)`, whose result may be missing, `findIndex(...)`, and for lists of plain values `indexOf(x)` and `includes(x)`. `filter(...)` can come before `length`, `every`, `some`, `find`, `reduce` and `filter`; `list.at(-1)` may be missing
- New lists with `const rows = list.map(item => ...)`, `list.filter(...)`, `[a, ...list]`, `list.concat(more)` or `list.slice(1, 3)`. An empty one needs a type: `const xs: int[] = []`. `push` only for such a list in the same block, in an `if` there that does nothing else (`if (name === "") errors.push("name")`), or as the last thing in a loop that does nothing else: `for (const x of xs) { if (x > 0) out.push(x); }`. Functions can return lists: say `ensures(r => r.length === list.length)` first, and then what holds for `r[0]` or, with the type for `tsc`, `ensures((r: Row[]) => r.every(x => x.cost >= 0))`
- The same items in another order: `list.toSorted((a, b) => a.price - b.price)` (or `b.price - a.price`) and `list.toReversed()`. `sort(...)` and `reverse()` only for a list that the function makes: `[...list].sort((a, b) => a - b)`. Always with such a function, never `sort()`.
- `for (const item of list) { ... }` over such a list, or `list.forEach((item, i) => { ... })` with only `return;` in it. Sums, counts, largest values, flags, searches and keeping the best item (`let best: Item | undefined; ... if (best === undefined || item.price > best.price) best = item;`) need no `invariant`. A sum needs limits in `requires`: for `list.length`, and with `every` for what each item adds
- `list[i]` and `list[i].price`, if the place is proved to be in the list: guard with `if (list.length === 0) ...` or `requires(i >= 0 && i < list.length)`. `list[i]!` is fine as well. A loop with `let i = 0`, `i < ...` and `i++` that reads `list[i]` needs no `invariant` for the same things. In other loops, say what holds so far with `list.slice(0, i)`, as in `invariant(() => xs.slice(0, i).every(x => x <= max))`; contracts can use no other `slice`
- `get`, `has` and `size` of a `Map` or `Set` that is a parameter: `prices.get(id) ?? 0`, `requires(users.has(id))`. They cannot be passed on or returned yet. In a function, `const done = new Set(list)` works with `done.has(x)`, also in `filter`; in the contract, write `list.includes(x)`
- Tables for states and permissions: `NEXT[state][event] ?? state`, `ALLOWED[role].includes(action)`, and `OPEN.has(x)` for a constant `new Set(["a", "b"])`. A key without an entry gives `undefined`, which the code has to handle
- Constant objects and lists: `RATES.gold`, `RATES[tier]` if the type of `tier` lists the keys, `ORDER.indexOf(x)`, `ORDER.includes(x)`, `ORDER.some(o => o === x)`, `every`, `ORDER.length`, `ORDER[0]`, `DAYS[month - 1]` if the place is proved to be in the list, and `["a", "b"].includes(x)` in place. If something else in the file uses the object, or it is exported, wrap it in `Object.freeze({ ... })`
- `&`, `|`, `^`, `~`, `<<`, `>>`, `>>>` with the 32 bits of JavaScript, for example for permissions: `(mask & Can.Write) !== 0`. Limits such as `requires(mask >= 0 && mask < 16)` keep results in a range
- `Math.min`, `max`, `abs`, and `Math.floor`, `ceil`, `round` or `trunc` of `a / b` and of sums with fractions such as `Math.round(cents * (1 - percent / 100))` or `Math.round(net * (1 + VAT))` with `const VAT = 0.2`, with limits in `requires`; default values of parameters that are constants
- Calls to contracted functions, in the same file or imported by name from another file of the project; those are proved as well and listed under `called_in_other_files`

Not supported: `number`, fractions that are not rounded in the same expression, regular expressions, changing a `Map` or `Set` or looping over one, `Record<string, ...>`, lists in lists, changing a field of an object or an item of a list, `try`, anything from packages, recursion. Keep such code outside, in functions without a contract. Changing `number` to `int` claims that the value is always whole, and the `requires(isInt(...))` that comes with it throws for `9.99`. Ask the user first, for example: "Are the amounts in this file in cents?"

<!-- proofonce:end -->
