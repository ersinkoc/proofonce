#!/usr/bin/env node
// Starts the binary for this system, which npm installed as its own package.
"use strict";

const { spawnSync } = require("node:child_process");

const target = `${process.platform}-${process.arch}`;
const name = `@proofonce/cli-${target}`;
const file = process.platform === "win32" ? "proofonce.exe" : "proofonce";

function fail(message) {
  console.error(`proofonce: ${message}`);
  process.exit(2);
}

/** Alpine and others use musl, where the Linux binaries do not start. */
function isMusl() {
  return process.platform === "linux" && !process.report.getReport().header.glibcVersionRuntime;
}

function binary() {
  const known = require("../package.json").optionalDependencies;
  if (!(name in known) || isMusl()) {
    fail(
      `there is no ready-made binary for ${target}${isMusl() ? " with musl" : ""}. ` +
        "Build it with: cargo install --locked --git https://github.com/ersinkoc/proofonce",
    );
  }
  try {
    return require.resolve(`${name}/${file}`);
  } catch {
    return fail(`${name} is not installed. Reinstall without --omit=optional or --no-optional.`);
  }
}

const run = spawnSync(binary(), process.argv.slice(2), { stdio: "inherit" });
if (run.error) fail(run.error.message);
// Killed by a signal: neither a proof nor a refutation.
process.exit(run.status ?? 2);
