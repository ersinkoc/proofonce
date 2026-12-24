// Installs packed packages into an empty project and uses them like a user.
//
//   node npm/try.mjs <folder with the .tgz files>

import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const folder = resolve(process.argv[2]);
const target = `${process.platform}-${process.arch}`;
const cliVersion = readdirSync(folder).map((f) => f.match(/^proofonce-cli-(\d.*)\.tgz$/)?.[1]).find(Boolean);
const tarballs = readdirSync(folder)
  .filter((f) => f === `proofonce-cli-${cliVersion}.tgz` || f === `proofonce-cli-${target}-${cliVersion}.tgz` || /^proofonce-\d/.test(f))
  .map((f) => join(folder, f));
if (tarballs.length !== 3) throw new Error(`expected 3 packages, found ${tarballs}`);

const app = mkdtempSync(join(tmpdir(), "proofonce-try-"));
// npm and npx are scripts on Windows, which only start through a shell.
const start = (command, args, options) =>
  process.platform === "win32"
    ? spawnSync([command, ...args.map((a) => `"${a}"`)].join(" "), { cwd: app, shell: true, ...options })
    : spawnSync(command, args, { cwd: app, ...options });
const run = (args) => {
  const r = start("npx", ["--no-install", "proofonce", ...args], { encoding: "utf8" });
  return { code: r.status, json: r.stdout, out: r.stdout + r.stderr };
};
const check = (what, ok, detail) => {
  console.log(`${ok ? "ok  " : "FAIL"} ${what}`);
  if (!ok) {
    console.log(detail);
    process.exitCode = 1;
  }
};

writeFileSync(join(app, "package.json"), '{ "name": "app", "private": true, "type": "module" }\n');
// Only the packages under test; the other systems' packages are not needed.
const install = start("npm", ["install", "--no-audit", "--no-fund", "--loglevel=error", ...tarballs], { stdio: "inherit" });
if (install.status !== 0) throw new Error("npm install failed");

writeFileSync(
  join(app, "a.ts"),
  `export function pages(items: number, size: number): number {
  return Math.ceil(items / size);
}
export function count(rows: number): number {
  let n = 0;
  for (let i = 0; i < rows; i++) {
    if (i % 3 === 0) n++;
  }
  return n;
}
`,
);
const added = run(["add", "--int", "a.ts"]);
const text = readFileSync(join(app, "a.ts"), "utf8");
check("add writes contracts", added.code === 0 && text.includes("requires(size !== 0);") && text.includes("invariant("), added.out);
const json = run(["--json", "a.ts"]);
check("the file is proved", json.code === 0 && JSON.parse(json.json).files[0].status === "proved", json.out);
writeFileSync(join(app, "a.ts"), text.replace("requires(size !== 0);", ""));
const broken = run(["--no-repair", "a.ts"]);
check("a failure gives exit code 1", broken.code === 1 && broken.out.includes("division by zero"), broken.out);
check("wrong usage gives exit code 2", run(["--nonsense"]).code === 2);
if (!process.exitCode) rmSync(app, { recursive: true, force: true });
