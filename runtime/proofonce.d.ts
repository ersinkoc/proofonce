/** A whole number within ±(2^53 - 1). TypeScript itself cannot enforce this. */
export type int = number;
/** Precondition. Still checked at run time, because unverified code may call in. */
export declare function requires(...conditions: boolean[]): void;
/** The function throws if one of these holds, and only then. Proved ahead of time; callers have to avoid it. */
export declare function throws(..._conditions: boolean[]): void;
/** Postcondition. Proved ahead of time, so it costs nothing here. */
export declare function ensures(_predicate: (result: any) => boolean): void;
/** A postcondition that nobody has confirmed yet. Rename it to `ensures` if it is what you want. */
export declare function draft(_predicate: (result: any) => boolean): void;
/** A fact that must hold at this point. Proved ahead of time. */
export declare function assert(_condition: boolean): void;
/** Holds every time the loop condition is evaluated. Proved ahead of time. */
export declare function invariant(_condition: () => boolean): void;
/** Gets smaller in every iteration and never drops below zero, so the loop ends. */
export declare function decreases(_measure: () => int): void;
/** True for whole numbers in the safe range; use in `requires` at untyped boundaries. */
export declare function isInt(...values: number[]): boolean;
/** Integer division, truncating toward zero. Exact for every pair of safe integers. */
export declare function idiv(a: int, b: int): int;
