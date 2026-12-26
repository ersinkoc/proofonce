// Runtime side of the contracts. The `proofonce` tool gives these names their
// logical meaning; this file only makes the same code runnable.

/** A whole number within ±(2^53 - 1). TypeScript itself cannot enforce this. */
export type int = number;

/** Precondition. Still checked at run time, because unverified code may call in. */
export function requires(...conditions: boolean[]): void {
  for (const ok of conditions) if (!ok) throw new Error("requires violated");
}

/** The function throws if one of these holds, and only then. Proved ahead of time; callers have to avoid it. */
export function throws(..._conditions: boolean[]): void {}

/** Postcondition. Proved ahead of time, so it costs nothing here. */
export function ensures(_predicate: (result: any) => boolean): void {}

/** A postcondition that nobody has confirmed yet. Rename it to `ensures` if it is what you want. */
export function draft(_predicate: (result: any) => boolean): void {}

/** A fact that must hold at this point. Proved ahead of time. */
export function assert(_condition: boolean): void {}

/** Holds every time the loop condition is evaluated. Proved ahead of time. */
export function invariant(_condition: () => boolean): void {}

/** Gets smaller in every iteration and never drops below zero, so the loop ends. */
export function decreases(_measure: () => int): void {}

/** True for whole numbers in the safe range; use in `requires` at untyped boundaries. */
export function isInt(...values: number[]): boolean {
  return values.every(Number.isSafeInteger);
}

/** Integer division, truncating toward zero. Exact for every pair of safe integers. */
export function idiv(a: int, b: int): int {
  return (a - (a % b)) / b;
}
