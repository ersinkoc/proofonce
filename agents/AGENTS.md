<!-- proofonce:start -->
## Contracts and proofs (proofonce)

Some TypeScript functions here carry contracts: calls to `requires`, `throws`, `ensures`, `invariant` and `decreases` imported from `proofonce`. The `proofonce` command proves them for all inputs. They take the place of unit tests for those functions.

- After changing a function with a contract, or one it calls, run `npx proofonce --json <file>`. Exit code 0 means that everything with a contract is proved, 1 that something is not, 2 that a file could not be verified or no file had a contract.
- **Never make a proof pass by changing what is promised.** Do not delete or loosen an `ensures`, change a `throws`, add or tighten a `requires` in a function that has a contract, or remove an `assert` or a whole contract, unless the user asked for that. If the contract itself looks wrong or leaves a choice, show the user the counterexample and ask. If they cannot answer now, leave the function failing and say so.
- **Never rename `draft` to `ensures` yourself.** A draft says what the code does now. Only the user knows whether that is what they want.
- `"type": "counterexample"` was found by running the function: fix the body. `"type": "not_ruled_out"` usually means that an `invariant` or the `ensures` of a called function says too little, not that the code is wrong.
- Put rules and limits into small functions of their own, apart from code that loads, saves or draws, so that they can be proved. `npx proofonce split <file>` shows some that are there.
- After a rewrite that must not change what a function does, run `npx proofonce same <old copy> <file>`. It needs no contracts. Only `same` and `unchanged` are proofs.
- After every change run `npx proofonce diff`. It compares all functions that changed since the last commit, and those that use them, also where nothing can be proved, methods of classes (`Cart.add`, or `Cart.static add` if there are two with that name, run on an object after a few other calls; `wait(500)` lets time pass, and timers go off; `o.api.add("a")` calls what the class hands out in a field), functions that give objects of your classes, and React components without hooks. Calls to the outside are compared by what they are asked, not made. If one is `not the same` and nobody asked for that, the change is wrong. `something is different, but only together with others` and `it differs only after calls of others` mean that a class does something else, too; `explained by` names the methods that are the reason. `no difference in 1000 trial runs` is no proof, and `calls of ... were left out` names methods that could not be run with it. It tries texts and numbers of the tests that name a function, so give a parser a test with a real example before you change it.
- `proofonce --fix <file>` writes proved fixes and missing invariants, but nothing where several fixes behave differently. `proofonce add <file>` writes contracts for functions that have none. Add `--int`, which turns `number` into `int`, only after the user has said that the numbers in that file are whole. Read the diff afterwards.
- Do not edit `proofonce.ts` or the installed `proofonce` package.
- Functions listed under `not_checked` have no contract, so nothing is known about them, even with exit code 0.
- Call something proved only if its status is `proved`, and say what the contract promises.
<!-- proofonce:end -->
