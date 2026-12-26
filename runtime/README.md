# proofonce

Contracts for TypeScript functions, written inside the function and proved ahead of time by the [proofonce verifier](https://github.com/ersinkoc/proofonce).

```sh
npm install proofonce
```

```ts
import { type int, requires, ensures, idiv } from "proofonce";

export function pageCount(items: int, size: int): int {
  requires(items >= 0 && items <= 1_000_000);
  requires(size >= 1 && size <= 1000);
  ensures(r => r * size >= items);
  ensures(r => (r - 1) * size < items);

  return idiv(items + size - 1, size);
}
```

**This package proves nothing by itself.** It makes contracts runnable. The proof comes from the verifier, a separate command line tool; see its [getting started guide](https://github.com/ersinkoc/proofonce#getting-started). Both are early prototypes.

| Export | Meaning | At run time |
|---|---|---|
| `requires(cond, ...)` | Must hold when the function is called | Throws if it does not |
| `throws(cond, ...)` | The function throws if one of these holds, and only then | Does nothing |
| `ensures(r => cond)` | Holds for the returned value `r` | Does nothing |
| `draft(r => cond)` | An `ensures` written by the verifier that nobody has confirmed yet | Does nothing |
| `assert(cond)` | Holds at this point | Does nothing |
| `invariant(() => cond)` | Holds whenever the loop condition is evaluated | Does nothing |
| `decreases(() => n)` | Shrinks in every iteration and never drops below zero | Does nothing |
| `isInt(x, ...)` | `x` is a safe integer | Checked |
| `idiv(a, b)` | Integer division, truncating toward zero | Computes the result |
| `int` | Type of whole numbers within ±(2^53 - 1); an alias of `number` | |

`throws`, `ensures`, `draft`, `assert`, `invariant` and `decreases` do nothing on purpose. Without the verifier, nothing checks them.

ES modules only. No dependencies.

## License

MIT
