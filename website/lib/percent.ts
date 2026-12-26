/** The function that the scene is about, as it is written on the page. */
export const MOST = 140;

export function percent(used: number, total: number): number {
  return Math.floor((used * 100) / total);
}

/** With the line that proofonce suggests. */
export function repaired(used: number, total: number): number {
  if (used === 0) return 0;
  return Math.floor((used * 100) / total);
}

export const holds = (result: number) => result >= 0 && result <= 100;

export interface Input {
  used: number;
  total: number;
}

/** Every input with `0 <= used <= total <= MOST`. */
export const inputs: Input[] = [];
for (let total = 0; total <= MOST; total++) {
  for (let used = 0; used <= total; used++) inputs.push({ used, total });
}

export const indexOf = ({ used, total }: Input) => (total * (total + 1)) / 2 + used;
