// Builds the npm packages of the command into npm/dist.
//
//   node npm/build.mjs cli                    the package people install
//   node npm/build.mjs <target> <binary>      the binary for one system
//
// The version comes from Cargo.toml, so that all packages always agree.

import { execFileSync } from "node:child_process";
import { chmodSync, copyFileSync, cpSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const root = join(here, "..");
const targets = JSON.parse(readFileSync(join(here, "targets.json"), "utf8"));
const runtime = JSON.parse(readFileSync(join(root, "runtime/package.json"), "utf8"));
const version = readFileSync(join(root, "Cargo.toml"), "utf8").match(/^version = "(.+)"$/m)[1];

const common = {
  version,
  homepage: "https://github.com/ersinkoc/proofonce#readme",
  bugs: "https://github.com/ersinkoc/proofonce/issues",
  repository: { type: "git", url: "git+https://github.com/ersinkoc/proofonce.git", directory: "npm" },
  license: "MIT",
  author: "Ersin KOÇ",
};

function start(name, manifest) {
  const dir = join(here, "dist", name);
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, "package.json"), JSON.stringify(manifest, null, 2) + "\n");
  copyFileSync(join(root, "LICENSE"), join(dir, "LICENSE"));
  return dir;
}

function buildCli() {
  const names = Object.keys(targets).map((t) => [`@proofonce/cli-${t}`, version]);
  const dir = start("cli", {
    name: "@proofonce/cli",
    description: "Proves TypeScript functions against contracts written inside them",
    keywords: ["typescript", "formal-verification", "contracts", "proof", "z3", "cli"],
    ...common,
    bin: { proofonce: "bin/proofonce.js" },
    files: ["bin"],
    engines: { node: ">=18" },
    optionalDependencies: Object.fromEntries(names),
    // The command refuses any other version. Optional, because `proofonce init`
    // writes the same functions to a file instead.
    peerDependencies: { [runtime.name]: runtime.version },
    peerDependenciesMeta: { [runtime.name]: { optional: true } },
  });
  cpSync(join(here, "cli"), dir, { recursive: true });
}

function buildTarget(target, binary) {
  const [os, cpu] = target.split("-");
  const file = os === "win32" ? "proofonce.exe" : "proofonce";
  if (os === "win32") {
    const missing = readFileSync(binary, "latin1").match(/(MSVCP|VCRUNTIME)\d+(_\d)?\.dll/gi);
    if (missing) throw new Error(`needs ${[...new Set(missing)]}, which not every machine has`);
  }
  const dir = start(`cli-${target}`, {
    name: `@proofonce/cli-${target}`,
    description: `The proofonce command for ${target}, installed by @proofonce/cli`,
    ...common,
    os: [os],
    cpu: [cpu],
    ...(targets[target].libc ? { libc: [targets[target].libc] } : {}),
    files: [file, "THIRD-PARTY-LICENSES.txt"],
  });
  copyFileSync(binary, join(dir, file));
  chmodSync(join(dir, file), 0o755);
  writeFileSync(join(dir, "THIRD-PARTY-LICENSES.txt"), licenses());
  writeFileSync(
    join(dir, "README.md"),
    `# @proofonce/cli-${target}\n\nThe binary of [@proofonce/cli](https://www.npmjs.com/package/@proofonce/cli) for ${target}. Install that package instead.\n`,
  );
}

/** License texts of everything that is compiled in, each text once. */
function licenses() {
  const metadata = JSON.parse(
    execFileSync("cargo", ["metadata", "--format-version", "1", "--locked"], {
      cwd: root,
      encoding: "utf8",
      maxBuffer: 1 << 28,
    }),
  );
  const texts = new Map();
  for (const p of metadata.packages.filter((p) => p.source)) {
    const dir = dirname(p.manifest_path);
    // The Z3 sources are in a folder of the crate that builds them.
    const files = [dir, join(dir, "z3")].filter(existsSync).flatMap((d) =>
      readdirSync(d)
        .filter((f) => /^(license|licence|copying|notice|unlicense)/i.test(f))
        .map((f) => join(d, f)),
    );
    const found = files.filter((f) => !readdirSafe(f));
    // Some projects keep the license in their repository only.
    const kept = p.name === "oxc_index" ? "oxc_index.txt" : "oxc.txt";
    if (found.length === 0 && p.name.startsWith("oxc_")) found.push(join(here, "licenses", kept));
    if (found.length === 0) throw new Error(`${p.name} ships no license file; add its text to npm/licenses`);
    for (const f of found) {
      const text = readFileSync(f, "utf8").replace(/\r\n/g, "\n").trim();
      if (!text) throw new Error(`${f} is empty`);
      texts.set(text, [...(texts.get(text) ?? []), `${p.name} ${p.version}`]);
    }
  }
  if (![...texts].some(([, used]) => used.some((u) => u.startsWith("z3-src ")))) {
    throw new Error("the license of Z3 is missing");
  }
  const line = "=".repeat(78);
  const parts = [...texts].map(([text, used]) => `${line}\n${[...new Set(used)].join(", ")}\n${line}\n\n${text}\n`);
  return `The proofonce binary contains the following open source software.\n\n${parts.join("\n")}`;
}

function readdirSafe(path) {
  try {
    return readdirSync(path);
  } catch {
    return null;
  }
}

const [what, binary] = process.argv.slice(2);
if (what === "cli") buildCli();
else if (Object.hasOwn(targets, what) && binary) buildTarget(what, binary);
else throw new Error(`usage: build.mjs cli | <${Object.keys(targets).join("|")}> <binary>`);
