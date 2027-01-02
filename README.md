# proofonce

**Write the contract inside the function, prove it once, and stop re-running tests for it.**

[proofonce.oxog.dev](https://proofonce.oxog.dev) shows the idea in one picture that you can click on.

proofonce checks TypeScript functions against contracts written in the code. It does not try examples. It asks the [Z3](https://github.com/Z3Prover/z3) solver whether *any* input can break the function, and there are three possible answers:

- **Proved:** no input within the contract breaks it.
- **Refuted:** here is an input that does, and it was executed to make sure.
- **Undecided:** neither could be shown. This never counts as proved.

When a function is wrong, proofonce looks for a small edit that fixes it and only shows edits that pass the full proof.

> **Status: early prototype.** It verifies a small subset of TypeScript, listed [below](#what-it-can-verify). Code outside the subset is an error, never silently skipped.

## Example

```ts
import { type int, requires, ensures, idiv } from "proofonce";

export function pageCount(items: int, size: int): int {
  requires(items >= 0 && items <= 1_000_000);
  requires(size >= 1 && size <= 1000);
  ensures(r => r * size >= items);
  ensures(r => (r - 1) * size < items);

  return idiv(items + size, size);
}
```

```text
  ✗ pageCount: 3 proved, 1 not proved
    9:10  `ensures (r - 1) * size < items` does not hold
      | return idiv(items + size, size);
      counterexample (executed): items = 0, size = 10  ->  returns 1
    fix (proved):
      1. same result on 55 of 55 inputs that already worked
        - return idiv(items + size, size);
        + return idiv(items + size - 1, size);
```

The file stays ordinary TypeScript. Editors and `tsc` need no plugin, and Node 23.6 or newer runs it directly.

A larger one is [`examples/checkout`](examples/checkout): all rules of a checkout in `rules.ts` (coupons, tax, shipping, instalments, states, refunds), each proved, and a thin `checkout.ts` that loads, charges and saves, with the six tests that are left: a proof says nothing about two payments at the same time. 94 changes were made to the rules, one at a time. One of them changes no result; of the other 93, which are mistakes, the proofs noticed all, and ten ordinary unit tests 64. At first the proofs noticed 84; for the other nine, what the rule promises had not been written down. A proof finds only what its contract says.

## Getting started

In your project, with Node 18 or newer:

```sh
npm install proofonce                  # requires, ensures and the rest, used by your code
npm install --save-dev @proofonce/cli  # the proofonce command

npx proofonce add src/pricing.ts    # write contracts for functions that have none
npx proofonce src/pricing.ts        # verify
npx proofonce --fix src/pricing.ts
```

`proofonce` is tiny and makes contracts runnable. `@proofonce/cli` proves them and belongs to development only. The command only accepts versions of the package that it knows, because a different `idiv` would make its proofs meaningless. It says which one to install if yours does not fit.

Without the `proofonce` package, `proofonce init src` writes the same functions to `src/proofonce.ts`. Import that file by its plain path, `./proofonce.ts`. `tsconfig.json` then needs `rewriteRelativeImportExtensions`, or `allowImportingTsExtensions` if `tsc` only checks types.

| Command | Effect |
|---|---|
| `proofonce <file.ts>...` | Prove every function with a contract. |
| `proofonce diff [commit]` | [Which functions do something else](#what-did-i-change) than in a commit, without contracts. |
| `proofonce same <old.ts> <new.ts>` | [Whether two versions do the same](#is-it-still-the-same), without contracts. |
| `proofonce split <file.ts>...` | [Show rules in large functions](#rules-inside-of-large-functions) that could be proved on their own. |
| `proofonce add <file.ts>...` | [Write contracts](#letting-proofonce-write-them) for functions that have none. |
| `proofonce agents [directory]` | Write [instructions for AI coding tools](#using-it-with-ai-coding-tools): how to write functions that can be proved, and what not to do. |
| `proofonce init [directory]` | Write the runtime file `proofonce.ts`, for projects without the package. |

| Option | Effect |
|---|---|
| `--fix` | Write proved fixes, missing invariants and their import to the file. Contracts are never changed. If several different fixes are possible, none is written. |
| `--int` | With `add`: the numbers in these files are whole, so turn `number` into `int`. |
| `--strict` | For CI: weak contracts and unconfirmed drafts are errors too. |
| `--no-repair` | Do not look for fixes or invariants. |
| `--no-cache` | Prove everything again. |
| `--no-run` | With `diff`: only prove, run no code. |
| `--json` | Print one JSON document instead of text. |

Exit codes: `0` everything with a contract is proved, `1` something is not, or is too weak for `--strict`, `2` a file could not be verified or no file had a contract.

## Contracts

| Call | Meaning | At run time |
|---|---|---|
| `requires(cond, ...)` | Must hold when the function is called | Checked, because unverified code may call in |
| `throws(cond, ...)` | The function throws if one of these holds, and only then; needs `proofonce` 0.2.1 | Does nothing |
| `ensures(r => cond)` | Holds for the returned value `r` | Does nothing |
| `draft(r => cond)` | An `ensures` that nobody has confirmed yet; it is proved, but callers do not rely on it | Does nothing |
| `assert(cond)` | Holds at this point | Does nothing |
| `invariant(() => cond)` | Holds whenever the loop condition is evaluated | Does nothing |
| `decreases(() => n)` | Shrinks in every iteration and never drops below zero, so the loop ends | Does nothing |
| `isInt(x, ...)` | `x` is a safe integer; use it inside `requires` | Checked |
| `idiv(a, b)` | Integer division, truncating toward zero | Computes the result |

Without being asked, proofonce also proves that nothing divides by zero, that `Math.round(a / b)` is exact (it can be off by one beyond 2^52), that arithmetic stays within ±(2^53 - 1), that a `throw` only runs when [`throws`](#functions-that-throw) says so, and that every path returns.

It warns about branches no input can reach, and about weak contracts: if a body of just `return 0` would pass too, the contract does not say much. With [`--strict`](#in-ci) weak contracts are errors.

### Functions that throw

A function that refuses some arguments says which ones with `throws`:

```ts
export function discount(price: int, percent: int): int {
  requires(price >= 0 && price <= 1_000_000);
  throws(percent < 0 || percent > 100);
  ensures(r => r >= 0 && r <= price);

  if (percent < 0 || percent > 100) throw new RangeError(`not a percentage: ${percent}`);
  return price - Math.floor((price * percent) / 100);
}
```

This is proved to be exact: the function throws for these arguments and for no others. `ensures` is about what it returns, so it can rely on none of them. Callers in verified code have to show that they never pass such arguments, just as with `requires`, since `try` is not supported.

The difference to `requires` is who does the checking. `requires` is checked when the function is called, with an error of its own. `throws` describes the check that the code already has and changes nothing about it. Without `throws`, a `throw` has to be unreachable.

### Letting proofonce write them

`proofonce add` starts from functions without a contract:

```ts
export function remaining(total: int, used: int): int {
  if (used >= total) return 0;
  return total - used;
}
```

```ts
export function remaining(total: int, used: int): int {
  requires(used >= total || isInt(total - used));
  draft(r => r >= 0);

  if (used >= total) return 0;
  return total - used;
}
```

- **`requires` is written for you.** It follows from the code: without it some step can fail. It never contains invented limits, and it is not written if it would forbid a sampled call that works today. Since `requires` runs, a call that used to return `NaN` now throws.
- **`throws` keeps your errors.** A function that throws on purpose gets `throws(...)` with the exact condition, so it still throws what it did before. With an installed `proofonce` older than 0.2.1, or if no exact condition is found, it is a `requires` instead. That is also so if making the message calls a function that proofonce does not know.
- **`draft` waits for you.** The code only says what it does, not what it should do. If a draft is what you want, rename it to `ensures`. If it surprises you, you may have found a bug.
- **Loop invariants** that the proof needs are added too.

Functions that cannot be handled are left alone, with the reason.

#### From `number` to `int`

Most code says `number`, which may be `9.99`. Only you know whether the numbers in a file are whole, so `add` lists such functions and leaves them alone. If they are whole, say so:

```sh
proofonce add --int src/cart.ts
```

```ts
export function lineTotal(price: int, count: int): int {
  requires(isInt(price, count));
  requires(isInt(price * count));

  return price * count;
}
```

- Functions with a trace of fractions keep `number`: `net * 1.2`, `a / b`, or a call such as `f(9.5)` or `f(x / 100)`, also through variables, fields like `{ weight: 1.5 }`, parameters, items of tuples and results. This works across the files you name, but goes by names, so it can see a fraction where there is none. It misses calls of methods such as `this.f(x / 2)`, functions that are handed on, as in `.then(f)`, numbers that only get too large while the code runs, and values from outside, such as an option set to `Infinity`.
- Fields of object types are converted if a function with a new contract reads them. The type may be used elsewhere, so your word covers those places as well.
- Only the files you name are changed. If a type is in another file, `add` prints the command that names both: `proofonce add --int src/types.ts src/cart.ts`. Name the files that use the type as well, and their fractions are noticed.
- `requires(isInt(...))` stops other values at the border. It is written where unverified code can call the function at that moment: when it is exported, or used by code in the file that is not verified. If you export a function later, add the line yourself. **Calls with a fraction now throw**, also from files that `add` has not seen.
- Functions that take a list with numbers are left alone, because fractions are not followed into lists. Write `int` there yourself.
- Amounts kept as `9.99` do not fit. Keep cents instead.

### Rules inside of large functions

Most functions also load, save or draw something, so they cannot be verified as a whole. The rule that matters is often one line in there. `proofonce split` finds such lines and shows the function each of them could be, with the contract that `add` would write. It changes nothing, and it reads `.tsx` as well.

```sh
npx proofonce split src/timer.tsx
```

```
src/timer.tsx

  52  in `handleModeEnd`
      newCount > 0 && newCount % settings.longBreakInterval === 0
      could be  checkHandleModeEnd(newCount, settings.longBreakInterval)

      function checkHandleModeEnd(newCount: int, longBreakInterval: int): boolean {
        requires(isInt(newCount, longBreakInterval));
        requires(newCount <= 0 || longBreakInterval !== 0);

        return newCount > 0 && newCount % longBreakInterval === 0;
      }

1 suggestion; nothing was changed
`number` was taken for whole numbers; leave out what can be a fraction
```

- `requires` says what the code around it has to make sure of. It may already do that; look there before you call it a bug.
- Give the function a better name, replace the `draft` lines with what you mean, and run `tsc`. It also notices if the call now reads a field of an object that may be missing, but not for `any`. The contract throws for fractions, where the old code went on.
- It shows remainders, divisions by a name, limits with `Math.min` and `Math.max`, and conditions with several parts. It leaves out what is simple, what has fractions, what looks like places or colours on a screen, and what it cannot be sure about: types that the expression does not show, `?.`, `??`, and fields that are only read after a test of the object.
- Only expressions are found, not loops or several lines together.
- Afterwards, [`same`](#is-it-still-the-same) compares the functions around it, if they can be compared: not `async` ones and methods.

### Is it still the same?

`proofonce same` compares two versions of a file. It needs no contracts and changes nothing, so it also works for code that knows nothing about proofonce:

```sh
git show HEAD:src/shipping.ts > before.ts
npx proofonce same before.ts src/shipping.ts
```

```
before.ts -> src/shipping.ts
  ✓ shipping: the same for every input
  ✗ discount: not the same
      total = -1, percent = 0  ->  before: -1, now: 0
  ? active: no difference in 864 runs, but not proved
  - load: not compared; now: an `async` function cannot be verified
```

- **`✓`** is a proof, for every input. `unchanged` means that only comments or the layout changed, if anything did.
- **`✗`** comes with arguments for which both versions were run.
- **`?`** is no proof. Loops that became `reduce`, `some` or `filter(...).length` are usually proved, and so are lists from `filter`, `map` and `toSorted` with other words for the same condition. A loop that does nothing but `push` counts as `filter` and `map`. Lists that are made in several steps are often not proved, nor is arithmetic in the condition of `some`, `every` and `find`.
- `number` is taken for whole numbers, and it says so. Nothing is known about fractions, `NaN` and `Infinity`.
- Inputs for which the old version divides by zero, reads something that is not there, repeats a text less than 0 times or leaves the range of exact whole numbers are left out. One of them is shown; if none was found but there may be some, it says "if there are any".
- An error has to be thrown for the same inputs, but its message is not compared. A list counts as the same if it has the same items, even if it is another list, `-0` counts as `0`, and a field that is `undefined` counts as one that is not there.
- `requires` counts, because it throws: a function without it does something else for the inputs that it refused. What `ensures`, `invariant` and `assert` say does not.
- Functions are matched by their names. Parameters can be renamed, but not added.
- Calls are followed into functions of the same file, so code that was taken out into a function of its own can be compared. Not yet: functions that call themselves or return a list, and functions without a contract from other files. Where something is called for each item, as in `xs.some(x => isOpen(x))`, or in the condition of a loop, the function has to be a single expression, or `if`s with one in each branch.

The exit code is 0 if everything that was compared is the same, 1 if something is not or is not certain, and 2 if nothing could be compared. `--json` prints it for tools. If types are imported, put the old version into the same folder.

### What did I change?

`proofonce diff` looks at every function and every method of a class that changed since the last commit, or since another one, as in `proofonce diff main`. It needs no contracts, and it also says something about functions that cannot be proved:

```
since HEAD (ba349f6c48)

src/cart.tsx
  ✗ Title: not the same
      p = { name: "", tags: [""] }  ->  before: <h1 className="title" />, now: <h1 className="title">-</h1>
      seen in 406 of 1000 trial runs

src/price.ts
  ✓ shipping: the same for every input
  ✗ discount: not the same
      total = 1, percent = 1  ->  before: 0, now: 1
  ✗ label: not the same
      name = "", tags = new Set([""])  ->  before: "", now: "-"
      seen in 355 of 1000 trial runs
  ~ initials: no difference in 1000 trial runs, which is no proof
  ✗ save: not the same
      total = 8  ->  before: a promise of fetch("/api/cart?total=8"), now: a promise of fetch("/api/cart?sum=8")
      seen in 950 of 1000 trial runs; `fetch` only written down, not called

these use something that changed, and were not compared:
  src/cart.tsx: Cart

functions: 4 not the same, 1 proved to be the same, 1 without a difference, but not proved

`number` was taken for whole numbers; fractions were only tried
```

- **`✓`** and **`?`** mean the same as [above](#is-it-still-the-same). **`✗`** always comes with arguments for which both versions were run.
- **`~`** is weaker than a proof: both versions were run 1000 times with arguments made from the types of the parameters and from the numbers and texts in the code and in your tests, and nothing was different. A slow function is run less often, but if not even 100 runs are done in time, it says so instead. A mistake that needs a rare input can still be there.
- Only functions whose code changed are listed, not those where only comments or the layout did. A function that did not change itself is looked at as well if it uses something that did, also through other files. It is listed if it does something else now. Methods are only looked at if they changed themselves.

**Trial runs** need Node 22.13 or newer. Your modules are never loaded: the function is cut out together with the helpers, constants and classes that it needs, also from other files, and runs in a process of its own that may not read files or start programs. A run that comes to `process`, `import(...)` or other things outside of the language ends there and says nothing. If a difference was seen in other runs, it is told. If not, the function counts as not compared as soon as one run came to such a name: "it uses `process`". Functions are left alone if they use `yield`, or look into an object of a class or of the browser that they are given. A function that uses `this` is left alone unless it belongs to a class. Default exports without a name are left out as well. This keeps accidents away, but it is no protection against code that was written to do harm: do not use `diff` on a repository whose code you would not run.

**Methods of classes** are run on an object, the way a program would do it: it is made with `new`, asked for this and that, then for the method that has changed, and then for a few more things. The calls that lead to a difference are printed:

```
src/cache.ts
  ✗ Cache.trim: not the same
      o = new Cache(1); o.set("3.5", 1); o.set("b3.5", 0); o.has("3.5")  ->  before: false, now: true
      seen in 25 of 963 trial runs
  ~ Cache.get: no difference in 1000 trial runs, which is no proof
```

- Only what a caller can see is compared: what the calls give, public fields and getters, what is thrown, and which functions that were given are called. Another name for a private field, or a new one, is no difference. What a method gives is asked as well, as in `o.add(3).text()`.
- Methods that are `private` or `protected`, or start with `#` or `_`, are never called from outside. They are reached through the others, and only runs that reach them count. If there are not 100 of them, it says "it was hardly ever reached" or "no call that was tried came to it".
- Functions that a method, a getter or a public field gives, as `off` in `const off = bus.on("a", f)`, are called at some time after that, never, once or more often, between the other calls: `result = o.on("a", a function); result(); o.emit("a")`. So it is seen if `off` takes the wrong one out, or if something is no longer remembered. The rules are those for functions that give functions, below, but one with several signatures is not called, and neither is what comes out of such a call. One that the method gives without types is not called, and then only a difference can be reported. So it is with one that takes what depends on a type parameter with several choices, as `(v: State[K]) => void` of `setter<K extends keyof State>(k: K)`, or on a conditional type. Functions that are given to a class never call what they get, so a `next` of a middleware is not tried.
- What a method gave is handed back to the object in about half of the runs, as somebody does who got it: `result = o.add("b"); o.toggle(result.id); o.toggle(result.id)`, or `o.release(result)` for `result = o.get()`. It has to fit the type of the parameter. A text or a number out of an object also has to have the name of the parameter there, or `id` for one like `userId`. What a call gives is handed back after it is done, and as it was then: if a later call put something else there, the example says `o.remove(the earlier result[0])`, or has the text or the number itself. What a call does to a value that was handed to it is shown, as `and what it was given is { busy: false, id: 1 } then`.
- At the end of a run, every object and every list that a call gave is looked at once more, because whoever got it still has it. `o = new Shelf(); result = o.all(); o.add("a"); result` shows that `all` hands out the list itself and not a copy, and the same goes for a later call that changes an object in its place instead of putting a new one there. This is not done if calls overlap, for what is longer than 30,000 characters when it is written down, for other objects of the class, or for what was read from a field: `this.items.push(x)` is no difference from `this.items = [...this.items, x]`. Private fields do not count there. A part that somebody took out of it, as `row = o.find(1).row`, is looked at only as long as it is still in there. What the caller does to such an object is not tried.
- Neither a function that the class gave is handed back to it, nor something new with it inside, as `{ target: result }` or a list of ids.
- Methods that the class hands out in a public field, as in `this.api = { add: this.add.bind(this) }`, are called there: `o.install(); o.api.add("a")`. A method that sets what the changed one reads, such as `init()`, comes first in half of the runs. Functions that get there in another way, as with `Object.assign`, are not called. The type of the field says how they are called; if it does not, as for `api: Api<Item>`, that is said. Another method that cannot be called, because its parameters have other types now or come from a package, is left out, and what may depend on it is not compared. Fields that anybody can write to are read, but nothing is put there. Of a method with overloads, the parameters of its body count. A method that is there in only one of the versions is listed as new or removed, and not called.
- A constructor, a getter, a setter, a `static` method and the value of a field are compared in the same way, as `Cache.constructor` or `Cache.limit`. If a class has a `static` method and its objects have one of the same name, the first is called `Money.static add` and the other `Money.add`. A getter that is a field now, or a field that is a getter, is read in both versions; if that gives the same, it still counts as not compared, because `Object.keys(o)` and `{ ...o }` show a field but not a getter (of one with `#` nobody sees that).
- If several methods of a class have changed, a method is not blamed for what the others do: the runs are done once more with only that one as it was, and functions and private methods that it needs come along, also if only one of the versions has them. If the others make the difference, it says "no difference", and "the class does something else now, but that is explained by `week`" (`explained_by` with `--json`). If that does not settle it, because a field that it uses has another name now, say, or because something new in the class makes the difference, they count as not compared: "it differs only after calls of others that have changed as well". "something is different, but only together with others that have changed as well" means that no single one of them makes the difference, as if two methods both turn a text into capitals now. In both cases a difference was seen, so the exit code is 1, and what the class does now is shown: under the name of the class if none of its parts is said to make a difference, as in `✗ Queue: not the same` with the calls and both answers, and with `--json` in `seen` for each of these parts. A method that calls a changed one, and so gives something else itself, is listed.
- If only the class itself may use its constructor, objects come from its `static` methods and fields, as in `o = Email.parse("a@b.co"); o.domain()`, but not out of a list or another object that these give. An argument that is given twice has a name: `o.on(x1 = a function); o.off(x1)`.
- Not seen: that the caller could change a list inside of the object because it is handed out itself, if nothing in the class changes it later, what a function does that another method gives back, and what takes more than a handful of calls to happen. If nothing that can be read depends on a method, it says so: "nothing that a caller can see depends on it". A method or a function that threw each time counts as not compared, unless all that it has in both versions is the same `throw new Error("...")`, as what a class leaves to those that extend it: then there is nothing else to see.
- **Time passes** if the class sets timers, looks at the time or has something to do with promises, so that what nobody waits for, as in `void this.load()`, is done as well: `wait(1999)` in the printed calls means that so many milliseconds go by. Timers go off in that time, one after the other, and `Date.now()` shows it, so an entry that is thrown away too early or a timer that is not stopped is found:

  ```
    ✗ Session.fresh: not the same
        o = new Session(); o.put("1"); wait(1999); o.fresh("1")  ->  before: false, now: true
  ```
- **Calls overlap** in a quarter of the runs, if there are promises: nobody waits for a call before the next one, as with two clicks, and what the class asks of functions that it was given is answered later: first what is needed for the call that somebody waits for, so that a later call may be done before an earlier one. So a lock that was taken out is seen, a request that is made twice, and an older answer that wins:

  ```
    ✗ Account.deposit: not the same
        o = new Account(a function); o.deposit(2); await o.deposit(2)  ->  before: a promise of false, now: a promise of true
  ```

  Without `await` somebody made that call and did not wait for it, and after `result = o.open(1); o.open(2); await result` they did so later. So `result = o.open(1); await o.open(2); await result` means that the answer for the second call came first. `wait(5000) /* without an answer */` lets timers go off while the class still waits for what it asked. If the class sets timers, answers also take some time in half of these runs, and the example says so at the end: `// load(1) takes 170 ms, load(2) 7 ms`. `a promise that is never done` is one that nothing brings to its end, as for somebody who waits for a lock that they hold themselves. If that happens, and no other call was seen that ends such a wait, nothing is said about the method unless a difference was seen. Which of two calls asks first may be chance, so it is no difference if two requests are made at once instead of one after the other, unless timers are in play. A second request that is made although the first one failed is one. That a lock lets people in in another order is only seen in what they get. All that a call does at once is done before the next one begins, so an `await` more or less changes nothing. What `fetch` or a package gives takes no time.
- A method that uses `process` cannot be run, but the others are compared without it, and it is said which ones were left out: "calls of `start` were left out: they cannot be run here" (`not_run` with `--json`). If one of them may change a field or a variable of the file that the other one uses, or hands on `this` as a whole, nothing is said about the method that has changed unless a difference was seen: "it depends on `start`, which cannot be run". Reading a number or a text changes nothing (what the types say is believed), and neither does `this.items.length` or `this.items.has(key)`; a list or an object that is handed on, or has no type, may be changed. If that happens only after the call, in something that goes on, it is not known which call it was: "something goes on after a call that cannot be run". The same goes for a constructor that comes to such a name in some runs. If it always does, no method can be compared. Not noticed: two fields, or a field and a variable of the constructor, that hold the same object, a third method that carries something from one field to another or registers a listener, and a mark on an argument that its type does not name. Methods of an abstract class are left out unless they are `static`, and so are classes that extend one of a package. Of a class that extends `Map`, `Array`, `Error` and the like, all that is in it is read as well. Nothing is proved about methods.

**Functions that give functions**, as `debounce(save, 300)`, or an object with some, as a plugin or `createCounter()`, are compared by calling those as well, also `cancel` of a function that has one. First comes what the function itself does and gives, then up to six calls, the same with the same arguments in both versions, now and then with time in between or before a promise has come. The example says how: `max = 1; result.take(2); result.take(0)`. `await` is written where a promise was waited for, and `the same` before an object that was given before. What a call does to its arguments counts, too, and so does how long a promise takes. `private` fields of an object that such a call gives are not shown and are no difference by themselves: if nothing else is not the same, it says "it gives an object that is not the same in what is private", and the function counts as not compared. What they take is read from the type of the result or, if that says too little, from the types that are written at the functions themselves. Of several signatures in a type all are tried. A function without such types, or whose types have changed, is not called. One that comes out of such a call is, as `off` of `off = store.subscribe(f)` or `end` of `row = list.row(3)`, at some time after that, once or more often: `result2 = result.subscribe(f); result2(); result.set(7)`. What comes out of that in turn, as the last one in `f(1)(2)(3)(4)`, is not. Then, if one of them nearly always throws, or if it gives a promise that only a later call fulfils, as a lock does, nothing is said about the whole unless a difference was seen. Time passes between the calls if one of them sets a timer or looks at the clock. A function that is given to it never calls what it gets, as a middleware would its `next`, and says the same each time it gets the same, so a `now` that is given never goes on. What one of these calls gave is handed back to the others in about half of the runs, with the rules that are written for methods above: `result2 = result.on(f); result.off(result2)`. Each of them is looked at once more at the end, unless somebody did not wait for a call: `result2 = result.add(); result.save(result2.id); result2`. A function is not, and neither is what was there before the first call, such as the `id` of an item that is in the arguments.

**Your tests give the inputs**: a random text is never a patch, a page or a date in your own format, but the texts in your tests are. `diff` takes texts and numbers from tests that name the function, or else something from the same file, and tries them as they are, with a part that is missing, there twice or replaced, and together with each other. Nothing of a test is run. Tests are files with `.test.` or `.spec.` in the name or in a folder `__tests__`, in TypeScript, as they are now and as they were before. For a method, texts and numbers from all tests that use its class are taken. So a change of a parser, which looks harmless with random texts, is seen if one test has an example for it. Whole objects and texts that a test puts together from variables or reads from a file are not taken. If no test has one, texts are also made from the regular expressions in the code, as `12ms` for `/^(\d+)(ms|s)$/`, and where it uses `Number(...)`, `JSON.parse` or `decodeURIComponent`, some of them are numbers, JSON or have parts such as `%20`.

**Timers** of functions go off as well, also after the function has come to its end, and nobody waits for real: `after 100 ms; f()` says when something was called, and how long a promise takes is compared, too. `setTimeout`, `setInterval`, `setImmediate`, those that stop them, `queueMicrotask` and `requestAnimationFrame`, every 16 ms, are known, but not as `window.setTimeout` or from `node:timers`, and a run that comes to the number of a timer ends there. A run in which more than 1000 go off is left out, so a sweep every second is not tried with an entry that lives for a day. If the function of a timer throws, the others go on, as in a browser. A promise that fails and is only waited for after a timer is not told from one that somebody takes care of at once.

**What a browser keeps**: `localStorage` and `sessionStorage` work, with something in them that is the same for both versions: nothing for some names, for others a text, often one that `JSON.parse` can read. The example shows what was found there, as in `localStorage = { theme: "a" }; id = 1`, where names with nothing are left out. What is put there can be read again, and what counts is what has changed in there when something else is asked, when time passes and at the end, not in which order or how often it was written. If there is a `try`, `setItem` fails now and then, as if it were full. What is stored seldom looks like what your code expects: a list with an item that was given is tried, but hardly ever a date that is just over. `performance.now()` goes on with the same clock as `Date.now()`, and `crypto.randomUUID()` and `getRandomValues` give the same to both versions, in the order in which each of them is asked for. They are always there, so what the code does where they are missing, as on a server, is not tried. `crypto` from Node is another one.

**Calls to the outside**, such as `fetch`, `prisma.user.findMany` or a function of a package, are never made. What they are asked is written down and compared, so `format(d, "yyyy-MM-DD")` instead of `format(d, "yyyy-MM-dd")` is found, and the result names them: "`format` only written down, not called". This works only where nothing depends on the answer: the function returns it, ignores it, or hands it to another call to the outside or to a function that it was given. As soon as it looks at the answer, as in `if (res.ok)` or `format(d, "P") + "!"`, or hands it to a function of yours that might, as in `check(user)`, it counts as not compared. So it does if it hands over a function that is written there, as in `setTimeout(() => ..., 100)`. A call that asks for something else counts as a difference, also if the package would have given the same. Where one version has such an answer and the other a value of its own, as in `{ id: "1" }` instead of `{ id: nanoid() }`, it counts as not compared. `Math.random` gives the same numbers to both versions, in the order in which they are asked for.

**Calls that fail**: if there is an `await`, `try`, `catch` or `.then` in the code, calls to the outside and to functions that were given fail in one of five runs. So a missing `await` or another `catch` is seen, as in `1 after save("a") failed`. An error that nobody takes care of any more, as without `.catch(...)`, counts as well, also if your code made it. The error has texts and numbers from the code as its `message`, `name`, `code`, `status` and in its `response`, but it is always a plain `Error`: what is done only for a class of errors, as in `e instanceof NotFound`, is not tried. If a missing `await` changes nothing but the moment at which the function is done, that is not seen either. Whether a function of a package gives a promise is not known, so an `await` before one that gives none counts, too.

**React components**, also in `forwardRef(...)` and `memo(...)`, are compared by what they give back: the tags, their props and the texts, written as in the example. What draws the same page counts as the same, so other line breaks, `{open && <b />}` instead of `{open ? <b /> : null}`, or a fragment more make no difference. A line break inside of `className="..."` counts as one space, as in Babel. Components inside of it, such as `<Row />`, are not run. Which one it is and what it is given is compared, and if `Row` itself may do something else now, nothing is said about those that use it. Functions that were given as props are told apart, as in `onClick={onSave}`. Other functions are called where that is possible, as told below; where it is not, as with `onPick={id => save(id)}` of a `<Row />`, the component is only listed with `✗` or as not compared. The same goes for changes that draw the same page but may count for a component inside, such as `{String(n)}` instead of `{n}`. Names are what counts: a component with a new name is another one. Not yet: code that looks into an element, such as `children.props`.

**Hooks**: a component is not only drawn, it is used. `useState`, `useReducer`, `useRef`, `useMemo`, `useCallback`, `useId`, `useEffect`, `useLayoutEffect`, `useImperativeHandle` and `useContext` do what they do in React, which is not loaded. After the first drawing the effects run, and then some of these things happen, one after the other: a click, a text that is typed, or another event at a tag that has a handler for it, also at one inside of it; a function that a component inside was given, as in `<Modal onClose={() => setOpen(false)} />`, `<Toggle onChange={v => save(v)} />` or `<Cart.Provider value={{ items, add }}>`, which is shown as `value.add of <Cart.Provider>: "a"`; the same component with other props, or with something else in a context; time that passes; and at the end it is taken away, so that a missing clean-up is seen. The example says what was done:

```
✗ Counter: not the same
    argument 1 = {}; onClick of <button> "0"  ->  before: <button onClick={a function}>{1}</button>, now: <button onClick={a function}>{2}</button>
```

Hooks of your own, such as `useToggle`, are drawn in the same way, and the functions that they give are called: `start = true; result.toggle(); result.toggle()`. Now and then one is called twice before anything is drawn, which tells `setN(n + 1)` from `setN(n => n + 1)`. What this does not do: components inside are not run, so nobody knows whether they call what they are given. What a function with parameters is called with comes from the type of the props of that component, or from `createContext<T>`; where a component comes from a package, is generic or has no types, such a function is not called, and no difference is not claimed. An argument called `id` or `userId` is the one that the component was given, if there is any; a difference that is only there with another one is not claimed, and neither is that there is none: "it differs only if a component inside gives back another `id`". Any other argument is some value that its type allows, so `onOpen={() => go(props.slug)}` instead of `onOpen={slug => go(slug)}` counts as different, also if the component would never give anything else. What such a function gives is compared, unless its type says `void`: also what `renderItem` draws, but handlers in there are not used. If it changes what it was given, or a state in place so that nothing is drawn again, that counts as well. A `key` counts, as everywhere. A `ref` has something in it that only notes what it is asked to do, as in `<input>.focus()`; who reads a number from it, such as `scrollTop`, or listens to it with `addEventListener`, is not compared. `window`, `document` and hooks of other packages than those of a router are not there yet. What needs many steps, such as the button that comes after 20 rows, is seldom reached, and what is there only for an instant, as between `useLayoutEffect` and `useEffect`, is not seen. If a handler that is drawn could hardly ever be used, as at a button that is always `disabled`, no difference is not claimed. A context of which neither its type nor `createContext(...)` says what is in it is not compared.

**Where a page is**: `useLocation`, `useNavigate`, `useParams`, `useSearchParams` and `createSearchParams` of `react-router` and `react-router-dom`, and `usePathname`, `useRouter`, `useParams` and `useSearchParams` of `next/navigation`, work without these packages being loaded. Each run begins at some address, made from the paths and names in your code, and now and then somebody follows a link: `the address = "/docs"; onClick of <button> "Menu"; the address is now "/"`. Where the code goes is written down, as in `navigate("/login", { replace: true })`, and the component is drawn again there. `navigate({ pathname: "/a" })` is the same as `navigate("/a")`, and what stays on the page is written with its path, so `setSearchParams({ q: "a" })` is `navigate("/docs?q=a")` on `/docs`. Where a relative path such as `".."` leads to depends on your routes, which are not known, so some address comes after it. Who goes somewhere while it is still being drawn, or looks at all that `useParams` gives instead of one name, is not compared. `URLSearchParams` works everywhere, also outside of React.

**Class names** are compared as a set, because their order and repetitions change nothing on a page. `clsx`, `classnames`, `cva` and `twMerge` can be used: what they do is built in, and the packages are not loaded. Which class `twMerge` takes out, as in `p-2 p-4`, is for the package to say, so classes are shown as they were given to it. If a difference may be one that it takes out, or if only one of the versions merges, the function counts as not compared. The same goes for another order in what a component is given. Icons and other components from packages can also be handed on as values, as in `{ icon: Star }`, and so can other values of a package if a component is all that gets them, as in `<Code style={oneDark} />`. A class of a CSS module is called after its file, so `styles.box` of `Card.module.css` is `Card_box`; the file itself is not read, so a change in there is not seen. One that is looked up, as in `styles[size]`, is missing now and then. A picture, as in `import logo from "./logo.svg"`, is known by its path; whoever asks for its `typeof` or looks into it is not compared, because that depends on what builds the page.

Some things to know:

- The time is the start of 2026 and stands still, but for timers and `wait(...)`, and every run starts as if the files had just been loaded. If a function leaves something behind for its next call, as a counter or a cache of the file, or a regular expression with `g`, it is called up to six times more in the same run: `w = 8, h = 7; area(8, 0.5)  ->  before: 4, now: 56` says what the second call gave, where the key of the cache lost its `h`. The functions and methods of what a later call gave are called, too: `result2 = createNamer("0"); result(); result2()`. This is not done for components, hooks and functions that give a promise, and other functions that read the same counter are not called: one that gives nothing itself is not compared, because "it only leaves something behind for other functions".
- `NaN` and `Infinity` are not tried, so nothing is said if only a check such as `Number.isNaN(n)` was taken out.
- What is compared is the result, what happens to the arguments, and which functions among them are called, and with what. That something is thrown is compared, but not what. The order of the fields of an object does not count. Fractions count as the same if only rounding tells them apart, because `a + b + c` and `c + b + a` round in different ways. Where that can grow, as in `a - b` of large numbers, or where such a number is put into a text, as in `` `${part / all * 100}%` ``, it is not compared if there is no other difference: "it differs by no more than rounding may do".
- A new field that nobody has to give, such as another optional prop, is left out of the arguments, so the runs say whether everything is as before for those who do not use it. A field that is gone is still given: if it did something, that is a difference.
- If the type of a parameter has changed, only what both types allow is tried: for `string` that is now `"a" | "b"`, those two. What nobody could leave out before is always given, also if it has a default now. A new field that everybody has to give makes the two impossible to compare.
- Objects of your classes are compared by their class and their fields, shown as `Point { x: 1 }`. If a function gives one, as `openSession(...)` or a parser does, its public methods are called, its getters are read and its setters get values, up to six of them one after the other, and up to 16 if only what is private is not the same: `user = "1", start = 9, remember = false; result.isOpen(1440)  ->  before: true, now: false`. What is private in it is no difference by itself; if only that is not the same, and no call shows it, the function counts as not compared: "it gives an object that is not the same in what is private". For this the object has to be what the function returns, by its type or as `return new Session(...)`; of one in a list, in a field or in a promise only the fields are compared. Methods that take an object of a class are left out, and so are those with several signatures. If nothing else is seen, and the class, or something that it uses, does something else now, the function counts as not compared. The same goes for a class with fields such as `#x`, which cannot be seen from outside, and for one whose methods read a variable that the function changes.
- Files may import each other. A type that contains itself many times, such as a `Color` whose methods give another `Color`, is only filled to some depth. Trees, such as comments with replies or a menu with items, are about ten levels deep at most and end with empty lists, so what goes through all of them can be compared; what happens only further down is not seen. A type that cannot end, as `{ next: Loop }`, counts as not compared if the code goes through all of it.
- What is put on a function, as in `Card.Row = Row`, is not part of a call. If that has changed and nothing else is seen, the function counts as not compared. `displayName` is ignored.
- An object of a class or of the browser may be part of an argument as long as the function only hands it on or asks whether it is there. It is shown as `HTMLElement(item.el)`. If the function looks into it, it counts as not compared. So it does if it reads a field whose type comes from a package.
- Arguments with which the old version takes long, such as a loop with a million rounds, are left out. What counts is the time that the code has a processor, so a busy computer gives the same answers as a free one, only later. If others need it so much that even four times as long is not enough, the function counts as not compared.
- The arguments fit the types, but may be ones that your program never uses, such as a negative length. Then a difference is real, but may not matter.

Imports are followed if they are relative or start with `@/` or `~/`, but not `import(...)`, other names from `paths` in `tsconfig.json`, packages or git submodules: a change there is not noticed. Functions that import from a `.json` or `.js` file that changed are named. Tests (`*.test.ts`, `*.spec.ts`, `__tests__`) and declaration files are left out. It reads git and your files, and changes nothing.

The exit code is 1 if a function or a method does something else, 2 if git could not be asked, and 0 otherwise, so also if functions could not be compared. With `--strict` it is 1 as well if anything is not proved to be the same; for numbers a proof for whole ones is enough. `--no-run` leaves out the trial runs, so that no code is run at all.

### Using it with AI coding tools

```sh
npx proofonce agents    # in the root of your project
```

This writes a [skill](agents/SKILL.md) for Claude Code to `.claude/skills/proofonce/` and adds a [section](agents/AGENTS.md) to `AGENTS.md`, which many other tools read. Claude Code reads it only since version 2.1.277, and not if there is a `CLAUDE.md` or `CLAUDE.local.md` in the project or in a folder above it. So a `CLAUDE.md` in the project gets the same section, unless it imports the other file with `@AGENTS.md`. Run it again after an update; it only touches what it wrote itself.

The section also says how to write new functions so that they can be proved: the rule apart from the clock, the store and the screen, a contract in the same change that says what the result is, limits far above real values, and no cutting into pieces beyond that.

The most important part is about proofs that fail: the shortest way to a passing proof is to weaken the contract. The instructions tell the tool not to do that, not to confirm a `draft` on its own, and to ask when the contract looks wrong. They are instructions, not a guarantee, so review changes to `requires` and `ensures` yourself.

`--json` prints the same results as one JSON document, with the arguments of every counterexample, proved fixes, missing invariants, and what was found out about loops.

### In CI

```sh
npx proofonce --strict src/pricing.ts src/cart.ts
```

A proof is only worth as much as its contract. With `--strict`, a proved function fails too if

- it has no `ensures`,
- its contract is weak, so that a trivial body would pass as well,
- it has a `draft` that nobody confirmed.

Functions without any contract are listed but do not fail. The cache is not part of the project; to keep it between runs, set `PROOFONCE_CACHE_DIR` and save that folder with the cache of your CI. Do not commit it: whoever can change the cache can fake a proof.

### Loops

A loop can run any number of times, so proofonce proves one arbitrary iteration instead. You say what stays true between iterations and which number shrinks. Both go first in the loop body. `decreases` cannot be left out unless the loop is a plain counter: a loop that never ends would "prove" anything.

```ts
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

Only the interesting fact is written down. For a plain counter, proofonce works out the range of `i` and the end of the loop by itself, and proves both. A plain counter moves by one towards its bound, and the loop body changes neither the counter nor the bound. A loop over a [list](#lists) needs neither. Every other loop says it all:

```ts
while (y !== 0) {
  invariant(() => x >= 0 && y >= 0);
  decreases(() => y);

  const t = x % y;
  x = y;
  y = t;
}
```

`break` leaves the loop with the values of that place, where the loop condition may still be true. `continue` ends an iteration, so the invariants have to hold there too.

Often you do not have to write invariants either. When the proof only lacks simple ones, or what `ensures` says about the result already holds for the variable in every iteration, proofonce finds them, and `--fix` adds them to the loop:

```text
    suggestion (proved): say what stays true in the loop
        8:32 + invariant(() => count >= 0);
        8:32 + invariant(() => count <= i);
```

They become part of the source, so a later change that breaks one is easy to understand. Simple means comparing two variables, or a variable with a constant. A formula like the one above is yours to write.

If the code is right but an invariant says too little, proofonce shows the situation the invariants fail to rule out, instead of calling it a bug. It never edits code that it has not seen failing.

## Why "once"

A test runs again on every build. A proof stays valid until the question changes, so proofonce remembers it under a hash of the exact question put to the solver.

| Change | Proved again? |
|---|---|
| Comments, formatting, names | No |
| The body of a function you call | Not the caller |
| The contract of a function you call | Yes |
| The value of a constant you use | Yes |
| The Z3 version | Yes |

Proofs are kept in your user cache directory, or in `PROOFONCE_CACHE_DIR`. Keep that directory out of the repository: a cache that travels with the source would let a pull request bring its own fake proofs. The [CI workflow](.github/workflows/ci.yml) of this project shows a setup in which pull requests read the main branch's cache and never save one.

## What it can verify

**Functions:** top-level `function` declarations and `const f = (...) => { ... }`, with default values such as `size: int = 20` (which also take the place of an argument that is `undefined`), and [calls](#calls) to other contracted functions, also in other files. The body can assign to a parameter; the contract is always about the value that was passed.

**Values**

- `int` and `boolean`, [numbers such as `7 | 19`, and `enum`](#numbers-as-types-and-enum)
- [Texts](#texts-and-switch) such as `"gold" | "silver"`, and `string`: compared, measured and put together
- [Objects](#objects) as parameters, results and locals, [tuples](#tuples), [unions with a `kind`](#unions-with-a-kind), and [`Record`, `Partial` and the like](#record-partial-pick)
- [Lists](#lists): `items[i]`, `length`, `find`, `includes`, `every`, `some`, `forEach`, `at`, sums with `reduce`, and new ones with `map`, `filter`, `push`, `slice`, `[...a, b]`, `toSorted`, `toReversed` and `split`; `join` makes a text of one
- [`Map` and `Set`](#maps-and-sets) as parameters: `get`, `has` and `size`
- [Values that may be missing](#missing-values): optional fields and parameters, `int | null`, `User | undefined`, with `??` and `?.`
- [Constants](#constants), and [constant objects and lists](#constant-objects-and-lists) such as `PRICES[plan]`, also from other files

**Statements:** `let`, `const`, assignment, `if`, [`switch`](#texts-and-switch), `return`, [`throw`](#functions-that-throw), and [loops](#loops) with `while`, `for (...; ...; ...)` and `for (const item of list)`, with `break` and `continue` but without labels. `do { ... } while (...)` works without `break` and `continue`; its `invariant` only has to hold once the body ran. `const [a, b] = list` needs a list that has these items.

**Expressions:** `+ - * %`, comparisons, `&& || !`, `?:`, `idiv`, `Math.min`, `max` and `abs`, and `Math.floor`, `ceil`, `round` or `trunc` of `a / b` and of [other sums with fractions](#percentages-and-other-fractions). [`& | ^ ~ << >> >>>`](#bits). `Number(flag)` is 1 or 0. `as const` and `satisfies T` can be written after a value.

Not yet: changing a `Map` or `Set` or looping over one, lists in lists, lists that may be missing, regular expressions, `try`, fractions that are not rounded, and recursion.

### Calls

A call is proved with the contract of the function, never with its body. The function can be in another file of the project:

```ts
import { split } from "./tax.ts";
```

- What is called is proved as well, even if its file is not named on the command line. So `proofonce src/cart.ts` only succeeds if `split` keeps its promises too. For the reasons of a failure, and for `--fix`, name its file.
- `--strict` applies to what is called too.
- Re-exports and `import { split as cut }` are followed. A `.d.ts` file is not enough: it only describes the code that runs.
- Not yet: functions from packages, path aliases, default exports, `import * as tax`, and two files that call each other's functions.

### Constants

```ts
const DAY = 24 * 60 * 60;

export function fullDays(seconds: int): int {
  requires(isInt(seconds) && seconds >= 0);
  ensures(r => r * DAY <= seconds && seconds < (r + 1) * DAY);

  return idiv(seconds, DAY);
}
```

- A top-level `const` can be used if its value is a text, a boolean or a whole number, written with literals, `+`, `-`, `*`, templates such as `` `${PREFIX}-` `` and constants above it. Contracts can use it too.
- The value is part of the proof: when it changes, the functions that use it are proved again.
- `add` writes the value into the contracts it makes, not the name.
- Constants of other files work too: `import { DAY } from "./time"`.

### Numbers as types, and `enum`

```ts
enum Unit { Piece, Box, Pallet = 10 }

export function tax(net: int, rate: 7 | 19): int {
  requires(net >= 0 && net <= 1_000_000);
  ensures(r => r <= net);

  return Math.floor((net * rate) / 100);
}

export function pieces(unit: Unit): int {
  ensures(r => r >= 1);

  switch (unit) {
    case Unit.Pallet: return 480;
    case Unit.Box: return 12;
    default: return 1;
  }
}
```

- `rate: 7 | 19` is an `int` with a contract: the body can rely on it, and every verified call has to prove it. As a return type, it is proved like an `ensures`. The function still needs a `requires` or `ensures` of its own, because functions without one are not checked at all. This holds for parameters, results and the fields of objects in them. In lists, unions, values that may be missing and parameters that are taken apart, it is only an `int`.
- An `enum` with numbers is an `int` as well, and nothing more is known about it, because TypeScript lets every `number` be one. Write `default` in a `switch`, or `requires` if other numbers must not come in.
- An `enum` with texts, such as `enum Mode { On = "on", Off = "off" }`, is like `"on" | "off"`.
- The values have to be written there, as texts or whole numbers, also as `1 << 2`, `Read | Write` and `All & ~Admin`, or left out. `Unit.Box`, `Unit[10]`, the type `Unit.Box`, `const enum` and an `enum` from another file work too.
- `Unit[unit]` gives the name, if the number is proved to be one of the `enum`: `requires(unit === Unit.Box || unit === Unit.Pallet)`.
- Where TypeScript refuses `unit !== 5` because no unit is 5, `add` writes `unit < 5 || unit > 5`. It does not know everything that TypeScript finds out about such types, so run `tsc` after `add` and `--fix`.
- Not yet: other computed values, an `enum` with numbers and texts, and `declare enum`.
- Node does not run files with an `enum` by itself; they have to be compiled first, for example with `tsc`.

### Percentages and other fractions

A fraction can be used inside of `Math.round`, `floor`, `ceil` or `trunc`, where it becomes a whole number again:

```ts
import { type int, requires, ensures } from "proofonce";

export function percentOf(part: int, all: int): int {
  requires(part >= 0 && part <= all && all < 1_000_000);
  ensures(r => r >= 0 && r <= 100);
  return all === 0 ? 0 : Math.round((part / all) * 100);
}

export function withDiscount(cents: int, percent: int): int {
  requires(cents >= 0 && cents < 1_000_000_000 && percent >= 0 && percent <= 100);
  ensures(r => r >= 0 && r <= cents);
  return Math.round(cents * (1 - percent / 100));
}
```

JavaScript rounds every step of such a calculation, and proofonce takes that into account. `Math.floor((n / 100) * 100)` looks like `n`, but it is 28 for 29, and proofonce finds that:

```text
      counterexample (executed): n = 29  ->  returns 28
```

- Fractions are written like `0.2`, with at most 12 digits, or are a constant such as `const VAT = 0.2` or `-0.2`. Tables with fractions are not supported yet. `+ - * /` can be used, up to 16 steps. What is divided by can be a number or a product, but not a sum with fractions.
- The numbers have to be small enough for the result to be exact, except at the place where the rounding changes. Give them a limit in `requires`.
- `a * 20 / 100` and `a * 0.2` can differ by one where the exact result is right in the middle. Prefer whole numbers up to one last division, as in `Math.round(a * 20 / 100)`.

### Bits

`&`, `|`, `^`, `~`, `<<`, `>>` and `>>>` work as in JavaScript, which only looks at the last 32 bits of each number. So rules about permissions can be proved for every combination:

```ts
import { type int, requires, ensures } from "proofonce";

const WRITE = 1 << 1;
const ADMIN = 1 << 3;

export function revoke(mask: int, what: int): int {
  ensures(r => (r & what) === 0);
  return mask & ~what;
}

export function mayDelete(mask: int, own: boolean): boolean {
  ensures(r => !r || (mask & ADMIN) !== 0 || own);
  return (mask & ADMIN) !== 0 || (own && (mask & WRITE) !== 0);
}
```

- `mask | what` can be a negative number, and does not keep what a larger number has beyond 32 bits. If the result has to stay in a range, say so for what comes in: `requires(mask >= 0 && mask < 16)`.
- `|=`, `&=`, `<<=` and the like work too.

### Constant objects and lists

```ts
type Plan = "free" | "starter" | "pro";

const PRICES = { free: 0, starter: 900, pro: 2900 };
const ORDER = ["free", "starter", "pro"];

export function upgradeCost(from: Plan, to: Plan): int {
  requires(ORDER.indexOf(from) <= ORDER.indexOf(to));
  ensures(r => from === to ? r === 0 : r > 0);

  return PRICES[to] - PRICES[from];
}
```

If somebody makes `starter` more expensive than `pro`, this proof fails.

- Of an object: `PRICES.pro`, `PRICES[plan]`, and `PLANS[plan].price` for objects in objects. The type of `plan` has to say which keys there are; a plain `string` is refused. `plan` can also choose a field of an object that is a parameter.
- With numbers as names: `FEES[level]` for `const FEES = { 1: 500, 2: 900 }`, if `level` is proved to be one of them, for example by its type `1 | 2`.
- Of a list: `ORDER.indexOf(x)`, `ORDER.includes(x)`, `SCHEMES.some(s => url.startsWith(s))` and `every` for up to 64 items (128 combinations if one is in the other), `ORDER.length`, `ORDER[0]` and `DAYS[month - 1]`, where the place is proved to be in the list. Lists can also be written in the function itself, or right where they are used: `["gold", "silver"].includes(tier)`.
- `const` does not protect what is inside. So every use in the file has to be one that only reads a value. Is it something else, such as `show(PRICES)`? Then write `Object.freeze({ ... })`, also around the objects and lists in it. A file that could replace a part of `Object` or `Array` themselves cannot use tables.
- With `export`, `as const` or `Object.freeze` is needed. `as const` only counts if the variable has no written type, because `const PRICES: Record<Plan, number> = ...` allows changes again; use `satisfies` instead.
- `const p = PLANS[plan]` gives the object with that key, for a table with `Object.freeze`, also inside.
- A list in the function itself can only have constants in it.
- A key without an entry gives `undefined`, as in JavaScript: write `LABEL[state] ?? state`, or prove that the key is there. This is not known for names that every object has, such as `toString`.

### States and permissions

Which step may follow which, and who may do what, is often kept in a table. Then rules such as "a finished order never changes" can be proved for every state and every event:

```ts
import { ensures } from "proofonce";

type State = "draft" | "paid" | "shipped" | "done";
type Event = "pay" | "ship" | "deliver";
type Role = "viewer" | "editor" | "admin";

const NEXT: Record<State, Partial<Record<Event, State>>> = {
  draft: { pay: "paid" },
  paid: { ship: "shipped" },
  shipped: { deliver: "done" },
  done: {},
};
const ALLOWED: Record<Role, readonly string[]> = {
  viewer: ["read"],
  editor: ["read", "write"],
  admin: ["read", "write", "delete"],
};
const LOCKED = new Set(["shipped", "done"]);

export function next(state: State, event: Event): State {
  ensures(r => state !== "done" || r === "done");
  ensures(r => r !== "shipped" || state === "shipped" || (state === "paid" && event === "ship"));
  return NEXT[state][event] ?? state;
}

export function mayEdit(role: Role, state: State): boolean {
  ensures(r => role !== "viewer" || !r);
  ensures(r => state !== "done" || !r);
  return ALLOWED[role].includes("write") && !LOCKED.has(state);
}
```

- `ALLOWED[role]` can be asked with `includes`, `indexOf`, `some`, `every` and `length`.
- Of `new Set([...])` with constants in it, only `has` is supported, and nothing else in the file may use the set in another way. With `export`, it needs the type `ReadonlySet<...>`, with which TypeScript refuses changes in other files, but not through another name or `any`.
- A `switch`, [unions with a `kind`](#unions-with-a-kind) and [bit masks](#bits) work as well.

### Functions in a function

```ts
export function latest(a: int, b: int, c: int): int {
  ensures(r => r >= a && r >= b && r >= c);
  ensures(r => r === a || r === b || r === c);

  const later = (x: int, y: int) => x > y ? x : y;
  return later(a, later(b, c));
}
```

- A small function in another one needs no contract: each call is proved as if its body were written there. `const f = (x: int) => value`, `const f = (x: int) => { ... }` and `function f(x: int) { ... }` work. The body can have `const`, `if` and `return`.
- It can use the names around it, and sees the values that they have when it is called. It cannot change them.
- Lists take it by its name: `items.filter(isOpen)`, `items.map(line)`.
- Write it above the first call. It cannot call itself, take or return a list, or have default values. If it looks through a list, it cannot be called for each item of one.

### Unions with a `kind`

```ts
type Payment =
  | { kind: "card"; amount: int; fee: int }
  | { kind: "cash"; amount: int; paid: int };

export function toCollect(p: Payment): int {
  requires(p.amount >= 0 && p.amount <= 1_000_000);
  requires(p.kind !== "card" || (p.fee >= 0 && p.fee <= 1000));
  requires(p.kind !== "cash" || (p.paid >= 0 && p.paid <= p.amount));
  ensures(r => p.kind === "card" ? r >= p.fee : r + p.paid === p.amount);

  switch (p.kind) {
    case "card": return p.amount + p.fee;
    case "cash": return p.amount - p.paid;
  }
}
```

- One field has to tell the types apart, with other texts in each of them, or `true` and `false`, as in `{ ok: true; value: int } | { ok: false; error: string }`.
- `p.fee` can only be read where `p.kind` is proved to be `"card"`. That goes further than TypeScript: a condition in `requires` or something known from a loop counts as well.
- A field that only some of the types have cannot be a list or optional yet, and a field that several have needs the same type in all of them.

### `Record`, `Partial`, `Pick`

```ts
type Plan = "free" | "pro";

export function seats(limits: Partial<Record<Plan, int>>, plan: Plan): int {
  ensures(r => r === (plan === "free" ? limits.free ?? 1 : limits.pro ?? 1));
  return limits[plan] ?? 1;
}
```

- `Record<K, T>` with known keys, `Partial<T>`, `Required<T>`, `Pick<T, K>`, `Omit<T, K>` and `Readonly<T>` are object types like others. `Record<string, T>` is not supported yet.
- `limits[plan]` finds the entry for a key, if the type of `plan` says which keys there are. That can be a plain value, an object, or something that may be missing.

### Tuples

```ts
export function minMax(a: int, b: int): [int, int] {
  requires(Math.abs(a) <= 1_000_000 && Math.abs(b) <= 1_000_000);
  ensures(r => r[0] <= r[1]);
  ensures(([low, high]) => low + high === a + b);

  return a < b ? [a, b] : [b, a];
}
```

- `[int, string]` has a fixed number of items, each with its own type. Read them with `pair[0]`, or take them apart: `const [low, high] = minMax(a, b)`, in a parameter, `([low, high]: [int, int])`, and in lists of them, `pairs.filter(([key, count]) => count > 0)`.
- What is written as `[a, b]` is a tuple only where a type says so, as in TypeScript: `const p: [int, int] = [a, b]`.
- Not yet: `[int, int?]`, `[int, ...int[]]`, and methods of lists such as `pair.map(...)`.

### Texts and `switch`

```ts
type Tier = "gold" | "silver" | "none";

export function discount(tier: Tier, total: int): int {
  requires(total >= 0 && total <= 1_000_000);
  ensures(r => r >= 0 && r <= total);
  ensures(r => tier !== "none" || r === 0);

  switch (tier) {
    case "gold": return Math.floor((total * 20) / 100);
    case "silver": return Math.floor((total * 10) / 100);
    case "none": return 0;
  }
}
```

- The type says which texts there are, so a `switch` without `default` is fine if it has a `case` for each. If a new one is added to `Tier`, the proof fails until it is handled.
- Texts can be compared with `===` and `!==`, assigned, passed on and returned. A `string` can be any text. `name.length` is its length as JavaScript counts it, so `"😀".length` is 2, and it is known that only `""` has the length 0.
- `name[0]` or `name[i]` is one letter, and the place is proved to be in the text. `name.charAt(i)` gives `""` outside of it.
- `name.slice(1)`, `slice(0, n)`, `slice(-4)` and `substring` work, also with places outside of the text, as in JavaScript. It is known how long the result is and where it is from, and that `s.slice(0, n) + s.slice(n)` is `s` again:

  ```ts
  export function truncate(text: string, max: int): string {
    requires(max >= 1);
    ensures(r => r.length <= max && (text.length > max || r === text));
    return text.length <= max ? text : text.slice(0, max - 1) + "…";
  }
  ```
- `text.indexOf(part)` is -1 exactly if `includes` says no. What is there and what comes before it is known, too:

  ```ts
  export function user(email: string): string {
    ensures(r => !email.includes("@") || !r.includes("@") && email.startsWith(r));
    const at = email.indexOf("@");
    return at === -1 ? email : email.slice(0, at);
  }
  ```
- `text.repeat(n)` is proved to get no number below 0, because it throws then.
- `text.replaceAll("-", "_")`, and `replace` for the first one, take two texts that are written there, without `$`, and no regular expression. It is known how much longer the result can be, that nothing changes if the old text is not in there, and that none is left if it is a single letter that the new one does not have.
- `text.split(",")` makes a list, and `list.join(", ")` a text of one. What is between the parts has to be written there. It is known that there is always a first part, that no part has the separator in it, and that `split(",")` and `join(",")` give the same text again:

  ```ts
  export function day(time: string): string {
    ensures(r => time.startsWith(r) && !r.includes("T"));
    return time.split("T")[0]!;
  }

  export function tags(line: string): string[] {
    ensures(r => r.every(t => t !== ""));
    return line.split(",").map(t => t.trim()).filter(t => t !== "");
  }
  ```

  Numbers become texts first: `ids.map(id => String(id)).join(", ")`.
- `String(n).padStart(2, "0")` and `padEnd` work if the text that fills it is written there, in plain letters, digits and signs. It is known how long the result is, also because `String(n)` has as many digits as `n` needs.
- `trim`, `trimStart`, `trimEnd`, `toUpperCase` and `toLowerCase` work. It is known that doing it twice changes nothing more, that trimming never makes a text longer, and that `toUpperCase` can: `"ß".toUpperCase()` is `"SS"`. Which letters change is only known for texts in the source, without letters such as `ß`.
- `url.startsWith("https://")`, `endsWith` and `includes` can be asked, in code and in contracts:

  ```ts
  export function folder(path: string): string {
    ensures(r => r.endsWith("/"));
    return path.endsWith("/") ? path : path + "/";
  }
  ```

  It is known what two parts written in the source say about each other, so a text that starts with `"https://"` also starts with `"http"` and not with `"ftp"`, and what the pieces of a text that is put together say about the whole. Not everything is: that `a + b` can have `"ab"` in it because of where `a` ends is only tried out. A second argument, as in `startsWith("a", 1)`, is not supported.
- Texts are put together with `first + " " + last`, `` `item-${n}` `` or `out += line`, from texts, whole numbers and booleans. `String(n)` and `n.toString()` make a text of one value. How long the result is follows from its parts, two results are equal if their parts are, and `` `k${a}` === `k${b}` `` is known to mean `a === b`. Whether two different ways to put a text together give the same one is not always found out.
- A text can only go where all its possible values are allowed. Checking `if (tier !== "none")` first does not change that.
- Every `case` with statements has to end with `break`, `return`, `throw` or `continue`, and `break` cannot be anywhere else in it. Going on with the next one is not supported. `default` comes last, and variables need braces: `case 1: { const x = ...; break; }`.
- One file can mention 127 different texts, counting those of the functions that it calls.

### Objects

```ts
interface Line { price: int; count: int; name: string }

export function lineTotal(line: Line): int {
  requires(isInt(line.price, line.count, line.price * line.count));
  ensures(r => r === line.price * line.count);

  return line.price * line.count;
}
```

- The type is an `interface` or `type`, written in place, in the same file, or in another file of the project: `import type { Line } from "./types"`. Re-exports are followed. Objects in objects, `extends`, `Readonly<T>`, `{ price, count }: Line` and `const { price } = line` work too.
- A field of another type, such as a `Date`, can be there but not be used. 
- An object can be passed on to a contracted function. Fields are matched by name.
- Fields cannot be changed. The same object may have another name, and writing to one would change the other. Make a new one instead: `{ ...line, count: 0 }`. A variable can get another object: `let best = items[0]`, and later `best = item` or `best = { ...best, count: 0 }`. This is not possible for an object with a list in it. `let best: Item | undefined;` starts as `undefined`, and `let size: int;` can get its value later: reading it before is an error, with an input that shows it. A field called `length` has to be written out, because `...` does not copy the one of a list.
- Fields cannot have names that every object has, such as `constructor` or `toString`.

A function can also return an object, and its contract can say how the fields belong together:

```ts
interface Split { net: int; tax: int }

export function split(gross: int, percent: int): Split {
  requires(gross >= 0 && gross <= 1_000_000);
  requires(percent >= 0 && percent <= 100);
  ensures(r => r.net + r.tax === gross);
  ensures(({ net, tax }) => net >= 0 && tax >= 0);

  const tax = Math.round((gross * percent) / 100);
  return { net: gross - tax, tax };
}
```

- Use the result with `const s = split(...)`, `const { net } = split(...)` or `split(...).net`.
- Every field of the returned type needs a supported type. `add` writes `requires` for such functions, but no drafts yet.
- `...` copies an object that has a name. It has to come first and only once, because an object can have more fields than its type says, and they would replace what comes before.
- Not yet: types from packages, path aliases such as `@/types`, default exports, and `import * as types`.

### Missing values

```ts
interface Product { price: int; discount?: int }

export function finalPrice(p: Product): int {
  requires(p.price >= 0 && p.price <= 1_000_000);
  requires(p.discount === undefined || (p.discount >= 0 && p.discount <= p.price));
  ensures(r => r >= 0 && r <= p.price);

  return p.price - (p.discount ?? 0);
}
```

A value that may be missing can be a field (`discount?: int`), a parameter (`size?: int`), or anything with the type `int | null` or `int | undefined`. Wherever it is used, proofonce proves that it is there:

```ts
export function discountOf(p: Product): int {
  ensures(r => true);
  return p.discount!;
}
```

```
✗ discountOf: 1 proved, 1 not proved
  the value may be missing here
    counterexample (executed): p = { discount: undefined }
```

- Check with `=== undefined`, `=== null` or `== null`, or use `??`. `if`, `&&`, `||`, `?:` and an early `return` count as checks. TypeScript trusts `!`; proofonce proves it.
- Objects can be missing as well, such as `user: User | null` or `address?: Address`. `if (!user) return 0;` counts as a check, and `user?.address?.zip ?? 0` needs none. If a text or a number has everything that the type asks for, as in `{ length: int } | null`, write `user === null`: TypeScript also takes `""` for such a type, and that counts as `false`.
- `p.discount === 5` works without a check. It is `false` if the value is missing.
- `0`, `""` and what is missing count as `false`, as in JavaScript: `if (!n)`, `n || 5` and `list.length ? a : b` are computed that way. If you meant only a missing value, as in `discount || 5`, you get a counterexample with `0`; write `discount ?? 5`.
- An object can have more in it than its type says. If the type does not mention `discount` at all, TypeScript still accepts the object as a `Product`. proofonce does as well, unless the function that gets it reads `discount`.
- Not yet: types with both `null` and `undefined`, lists that may be missing, taking apart an object in place that may be missing, and changing such a variable.

A function can also return such a value. Its contract says when it is missing, and callers have to check:

```ts
export function half(n: int): int | undefined {
  ensures(r => (r === undefined) === (n % 2 !== 0));
  ensures(r => r === undefined || 2 * r === n);

  return n % 2 === 0 ? idiv(n, 2) : undefined;
}

export function halfOrZero(n: int): int {
  ensures(r => 2 * r === n || r === 0);

  return half(n) ?? 0;
}
```

### Lists

```ts
interface Ship { size: int; isSunk: boolean }

export function remaining(ships: Ship[]): int {
  ensures(r => r >= 0 && r <= ships.length);
  ensures(r => (r === 0) === ships.every(s => s.isSunk));

  return ships.filter(s => !s.isSunk).length;
}
```

- `length`, `every`, `some` and `filter(...).length` of a parameter, or of a field of one, in code and in contracts. The items are `int`, `boolean`, texts, or objects with such fields.
- The condition is written in place, as `item => condition`, `({ size }) => condition`, `(item, i) => condition` or `item => { ... }` with `const`, `if` and `return`. It can use parameters and local variables.
- In code, the condition can call contracted functions: `ships.some(s => sameShip(s, ship))`, or `ships.every(isValid)` if `isValid` takes one item. What such a function promises with `ensures` is all that is known about it.
- `filter(...)` can come before `every`, `some`, `find`, `reduce` and another `filter`: `items.filter(i => i.on).reduce((sum, i) => sum + i.price, 0)`.
- `items.at(-1)` is the last item, or `undefined`.
- `items.forEach(item => { ... })` and `items.forEach((item, i) => { ... })` are like `for (const item of items)`. `return;` goes on with the next item.
- `items.map(item => ...)` makes a new list, with plain values or objects: `const rows = items.map(i => ({ id: i.id, cost: i.price }))`. `items.filter(...)` makes one with some of the items, in the same order; its condition can ask about another list: `items.filter(i => !gone.includes(i.id))`. `[a, ...items, b]`, `items.concat(more)` and `items.slice(1, 3)` work as well. Give the new list a name with `const`, or return it.
- Functions can take and return lists. Say what the caller needs to know, first the length: `ensures(rows => rows.length === items.length)`, and then `ensures((rows: Row[]) => rows.every(r => r.cost >= 0))`. The type is only needed for `tsc`, if there is another function inside. Each `ensures` can rely on those before it.
- `push` works for a list that the function makes itself, as long as it has no other name: `const out: int[] = []; for (const x of xs) { if (x > 0) out.push(x); }`. So does `if (name === "") errors.push("name");`, also with `else` and `else if`, if the `if` does nothing but add to one list and stands in the same block as the list. In a loop with `push` there can only be `const`, `if (...) continue;` and one `push` at the end. The list can be [sorted and reversed](#lists-in-another-order) too. Changing one item, as in `out[0] = 1`, is not supported.
- `requires(ships.every(...))` looks at every item in each call when the code runs. Leave it out where that is too slow, or check it once at the border.
- Not yet: lists in lists.

`find`, `findIndex`, `indexOf` and `includes` work too. What `find` gives [may be missing](#missing-values), and is the first item that fits:

```ts
interface Product { id: int; price: int }

export function priceOf(products: Product[], id: int): int {
  ensures(r => r === 0 || products.some(p => p.id === id && p.price === r));

  const p = products.find(p => p.id === id);
  if (!p) return 0;
  return p.price;
}
```

For each item, another list can be asked with `every`, `some` or `includes`: `wanted.every(id => known.includes(id))`. That does not work inside `reduce`, while a new list is made, or a third time inside of it.

`indexOf` and `includes` are for lists of numbers, booleans and texts. With objects they compare whether it is the same object, so use `findIndex` or `some` there.

`list[i]` is proved to exist. In JavaScript, a place outside the list gives `undefined`, which the type does not mention:

```ts
export function first(xs: int[]): int {
  ensures(r => true);
  return xs[0];
}
```

```
✗ first: 1 proved, 1 not proved
  the list may have no item at this place
    counterexample (executed): xs = []
```

A search can promise both what it finds and what it means to find nothing:

```ts
export function indexOf(xs: int[], a: int): int {
  ensures(r => r === -1
    ? !xs.some(x => x === a)
    : r >= 0 && r < xs.length && xs[r] === a);

  for (let i = 0; i < xs.length; i++) {
    if (xs[i] === a) return i;
  }
  return -1;
}
```

- Projects with `noUncheckedIndexedAccess` write `xs[i]!`, which works too. TypeScript trusts the `!`; proofonce proves that the item exists.
- A loop with `let i = 0`, `i < ...` and `i++` that reads `list[i]` needs no `invariant` for sums, counts, largest values and searches, like `for (const item of list)`.
- For other loops, `list.slice(0, i)` in an `invariant` says what holds so far, followed by `every`, `some`, `reduce` or `filter(...).length`: `invariant(() => xs.slice(0, i).every(x => x <= max))`. Contracts can use no other `slice`.
- In a condition about all items, the place cannot depend on the item: `xs.every(x => x >= xs[0])` works, `xs.every(x => xs[x] > 0)` does not.

#### Maps and sets

```ts
interface Item { price: int; stock: int }

export function total(items: Map<string, Item>, onSale: Set<string>, id: string, count: int): int {
  requires(items.has(id) && count >= 0 && count <= 1000);
  requires(items.get(id)!.price >= 0 && items.get(id)!.price <= 1_000_000);
  ensures(r => r >= 0 && r <= items.get(id)!.price * count);

  const price = items.get(id)?.price ?? 0;
  return onSale.has(id) ? Math.floor((price * count) / 2) : price * count;
}
```

- `get`, `has` and `size` of a `Map`, `ReadonlyMap`, `Set` or `ReadonlySet` that is a parameter, or a field of one. `get` gives `undefined` for a key that is not there, and the code has to handle that or prove that the key is there.
- Keys are `int`, `boolean` or texts. Values can also be objects, but not lists or something that may be missing itself.
- `const done = new Set(list)` in a function has what the list has at that time, and is only for `has`: `items.filter(i => !done.has(i.id))`. The list can also be made there, as in `new Set(items.map(i => i.id))`. A contract says the same with the list: `ensures(r => r.every(i => !list.includes(i.id)))`.
- Not yet: `size` of such a set, `set`, `add` and `delete`, loops over them, returning them or passing them on. An object with any `string` as its key, `Record<string, int>`, is not supported either, because `prices["toString"]` is there in every object. Use a `Map`.

#### Lists in another order

```ts
interface Offer { price: int; days: int }

export function cheapest(offers: Offer[]): int {
  requires(offers.length > 0);
  ensures(r => offers.every(o => o.price >= r));
  ensures(r => offers.some(o => o.price === r));

  return offers.toSorted((a, b) => a.price - b.price)[0].price;
}
```

- `toSorted((a, b) => a.price - b.price)` makes a new list with the smallest first, and `b.price - a.price` one with the largest first. `toReversed()` turns the order around. The items stay the same ones, so `includes`, `every` and `length` give what they gave before.
- `sort` and `reverse` change the list itself. They are for a list that the function makes: `[...offers].sort((a, b) => a.price - b.price)`, or `out.sort(...)` and `return out.sort(...)` after `const out: int[] = [];`. A list that was passed in belongs to the caller.
- Items are compared by a whole number. If it may be missing, as in `a.size!.width - b.size!.width`, it is proved to be there.
- `sort()` without a function is refused: JavaScript then compares texts, and `10` comes before `9`.

#### Sums

Add things up with a loop or with `reduce`:

```ts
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

```text
  ✓ total: 12 obligations proved
    found 10:39  `sum` is a sum over the items so far, and each adds 0 to 10000000
```

- `for (const item of list)` needs no `decreases`, and often no `invariant`. proofonce finds sums and counts, the largest or smallest value, flags such as `ok = ok && ...`, searches that leave the loop, and the item that was kept, as in `if (best === undefined || item.price > best.price) best = item;`. It proves what it finds like an invariant that you write, and says so in the output.
- Other variables that change in the loop need an `invariant` for what you want to know about them afterwards.
- A sum has to stay in the safe range, so it needs limits for the items: 1000 items of at most 10,000,000 are fine. Without any limit for the length, a list can have 4,294,967,295 items.
- `reduce` is for sums, `(sum, item) => sum + ...`, and for the largest or smallest value, `(most, item) => Math.max(most, item.price)` or `most > item.price ? most : item.price`, with a start value. For a list of whole numbers itself it can be left out if the list is proved not to be empty, because `reduce` throws then: `xs.reduce((a, b) => (a > b ? a : b))`. Everything else is refused, also putting texts together; use a loop with `out += x` for that. `Math.max(...list)` is refused as well, because it throws for long lists.

## What "proved" rests on

- **The contract.** A proof shows that the code meets the contract, not that the contract is what you meant.
- **`tsc`.** The file is expected to pass a strict type check.
- **Integers at the border.** `int` is an alias of `number`. If unverified code calls in, guard the function with `requires(isInt(x))`.
- **Texts at the border.** Nothing checks that a caller really passes `"gold"` or `"silver"`. If the value comes from outside, guard the function with `requires(tier === "gold" || tier === "silver")`.
- **Plain data in objects.** Reading a field twice is expected to give the same value. TypeScript also accepts an object with a getter or a proxy there, which can answer differently each time, or an instance of a class, whose inherited getters are not copied by `...`. Such a class is only noticed in the files that are read. Such code, and values that do not have the type they claim, such as the result of `JSON.parse(...) as Order`, are not noticed; `requires(isInt(order.price))` stops a missing or fractional number.
- **Exact numbers in contracts.** The proof computes contracts with exact integers, while a `requires` that runs uses JavaScript numbers. They can differ when a contract itself computes something beyond ±(2^53 - 1). Naming each step, as in `isInt(a + b, a + b - c)`, avoids that.
- **Unmodified built-ins.** Replacing `Math.abs` is rejected in the file being checked, but not noticed when another module does it, or when it happens through `globalThis`. Replacing `Object.freeze`, `toString`, `String`, `Number` or methods of lists such as `indexOf`, and adding fields to `Object.prototype`, and replacing a part of `Map` or `Set`, is looked for in the file and in those whose functions or constants its verified functions use. Other modules are not read, such as one that is only there as `import "./setup"` or for code outside of these functions, and names that are only put together when the code runs, as in `x[a + b]`, are not noticed.
- **A loaded file.** Calling a function while its file is still being loaded, before a constant that it uses, throws a `ReferenceError`. This is not noticed.
- **Errors that can be made.** What `throw new NotFound(id)` runs to make the error is not looked at, so a constructor that never ends is not noticed.
- **Enough memory.** JavaScript stops with an error when there is no memory left, or when a text gets longer than the engine allows (about 537 million characters in Node). A proof is about runs in which that does not happen.
- **Lists without holes.** `Array(3)` and `[1, , 2]` have places without an item, which TypeScript does not notice.
- **Constant objects that are left alone.** proofonce reads the file that has a constant object and the file that uses it, but not all others. After `as const` TypeScript refuses `PRICES.pro = 0` there, but not a change through another name or `any`. `Object.freeze` stops every change when the code runs.
- **Plain module resolution.** `proofonce` is looked up the way Node does it. `paths`, `rootDirs` and `moduleSuffixes` in `tsconfig.json`, bundler aliases and `--preserve-symlinks` can point the import elsewhere. Types, functions and constants in other files are found the way `tsc` finds them without such settings. So `./tax.js` means `tax.ts` if there is one, and a `tax.js` next to it is expected to be compiled from it.
- **proofonce and Z3 themselves.** Neither is verified. The test suite generates random functions, runs the proved ones looking for failures, and compares its own interpreter with Node.

Proofs replace unit tests of pure logic. They do not replace tests of databases, networks or user interfaces.

## Development

You need Rust 1.93 or newer, CMake, Python 3 and a C++ compiler. The first build compiles Z3 from source, which takes several minutes. The same goes for installing the command from source, on systems without a ready-made binary:

```sh
cargo install --locked --git https://github.com/ersinkoc/proofonce
```

```sh
cargo test    # needs Node 23.6 or newer on the PATH
```

| File | Role |
|---|---|
| [`runtime/`](runtime) | The npm package; `proofonce.js` and `proofonce.d.ts` are generated with `tsc -p runtime` |
| [`npm/`](npm) | The packages of `@proofonce/cli`; built and tried on every system by the [Binaries workflow](.github/workflows/binaries.yml) |
| [`src/front.rs`](src/front.rs) | TypeScript to the verified subset; rejects everything else |
| [`src/fractions.rs`](src/fractions.rs) | Signs that a number is not always whole, for `add --int` |
| [`src/types.rs`](src/types.rs) | Object types, in this file and the ones it imports from |
| [`src/table.rs`](src/table.rs) | Constant objects and lists, and whether anything could change them |
| [`src/found.rs`](src/found.rs) | What a loop over a list computes, as invariants |
| [`src/ast.rs`](src/ast.rs) | The subset itself |
| [`src/vc.rs`](src/vc.rs) | Turns a function into solver questions |
| [`src/smt.rs`](src/smt.rs) | Talks to Z3 and remembers proofs |
| [`src/interp.rs`](src/interp.rs) | Runs functions to confirm counterexamples |
| [`src/verify.rs`](src/verify.rs) | Combines the answers into a verdict |
| [`src/add.rs`](src/add.rs), [`src/needs.rs`](src/needs.rs) | Write contracts for functions that have none |
| [`src/suggest.rs`](src/suggest.rs) | Finds missing loop invariants |
| [`src/text.rs`](src/text.rs), [`src/json.rs`](src/json.rs) | Output for people and for programs |
| [`src/repair.rs`](src/repair.rs) | Finds edits and proves them |
| [`agents/`](agents) | Instructions for AI coding tools |

## License

[MIT](LICENSE)
