import { readFileSync } from "node:fs";
import { join } from "node:path";

/** The version of the command that this site is about. */
export const version = /^version = "([^"]+)"/m.exec(readFileSync(join(process.cwd(), "../Cargo.toml"), "utf8"))?.[1] ?? "";
if (!version) throw new Error("Cargo.toml has no version");
