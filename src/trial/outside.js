// One comparison in a process of its own, which has no permission for anything.
"use strict";
const vm = require("node:vm"), { stripTypeScriptTypes } = require("node:module"), { types } = require("node:util"), { stdin, stdout } = process;
// `node:vm` is no wall. Whoever gets over it should find nothing of use.
for (const name of ["binding", "_linkedBinding", "getBuiltinModule", "dlopen", "mainModule", "kill", "env"]) {
  try { Object.defineProperty(process, name, { value: undefined, configurable: false, writable: false }); } catch { delete process[name]; }
}
for (const name of ["require", "module", "exports", "fetch", "WebSocket", "EventSource"]) delete globalThis[name];
// Errors of this side can get inside, but nothing can be changed through them.
stripTypeScriptTypes("");
for (const C of [Object, Function, Array, String, Number, Boolean, RegExp, Date, Promise, Map, Set, Error, TypeError, RangeError, SyntaxError, ReferenceError, JSON, Math, Reflect]) {
  Object.freeze(C);
  if (C.prototype) Object.freeze(C.prototype);
}
const RUNS = 1000, AT_ONCE = 50, PATIENCE = 1500, SURE = 5000, TOTAL = 4000;
let input = "";
stdin.on("data", d => input += d).on("end", () => {
  let out;
  try { out = compare(JSON.parse(input)); } catch (e) { out = { refused: e instanceof Refused ? e.message : late(e) ? "it takes too long" : "it does not run on its own" }; }
  stdout.write(JSON.stringify(out));
});
class Refused extends Error {}
// What was thrown inside must not run anything out here, as a getter would.
const late = e => types.isNativeError(e) && Object.getOwnPropertyDescriptor(e, "code")?.value === "ERR_SCRIPT_EXECUTION_TIMEOUT";
const text = v => { if (typeof v !== "string") throw new Refused("it does not run on its own"); return v; };
function start(job, code) {
  const c = vm.createContext(Object.create(null), { microtaskMode: "afterEvaluate", codeGeneration: { strings: false, wasm: false } });
  vm.runInContext(job.inside, c);
  // As in a module, everything is strict.
  vm.runInContext(stripTypeScriptTypes(`globalThis.__load = () => { "use strict";\n${code}};`), c, { timeout: SURE });
  vm.runInContext("__load()", c, { timeout: SURE });
  const rest = JSON.stringify({ parameters: job.parameters, literals: job.literals });
  return {
    runs(from, count = AT_ONCE, timeout = PATIENCE) {
      vm.runInContext(`__run(${rest}, ${from}, ${from + count})`, c, { timeout });
      return JSON.parse(text(vm.runInContext("__out()", c, { timeout: PATIENCE })));
    },
    input: i => text(vm.runInContext(`__input(${rest}, ${i})`, c, { timeout: PATIENCE })),
  };
}
// Numbers may differ by what rounding does, as in `a + b + c` and `a + (b + c)`.
const PARTS = /"(?:\\.|[^"\\])*"|-?\d+n|-?\d+(?:\.\d+)?(?:e[+-]?\d+)?|[^"\d]/g;
function close(a, b) {
  if (a === b) return true;
  const x = a.match(PARTS) ?? [], y = b.match(PARTS) ?? [];
  // Whole numbers are exact.
  const near = (p, q) => p[0] !== '"' && !(Number.isSafeInteger(+p) && Number.isSafeInteger(+q)) && Math.abs(p - q) <= 1e-9 * Math.max(Math.abs(p), Math.abs(q));
  return x.length === y.length && x.every((p, i) => p === y[i] || near(p, y[i]));
}
const same = (a, b) => a[0] === b[0] && close(a[1], b[1]) && close(a[2], b[2]) && close(a[3], b[3]);
function said([how, result, after, calls], other) {
  const main = how === "throws" ? "throws" : how === "rejects" ? "a promise that is rejected" : how === "endless" ? "calls itself without an end" : how === "resolves" ? `a promise of ${result}` : result;
  if (how !== other[0] || !close(result, other[1])) return main;
  if (!close(after, other[2])) return `${main}, and the arguments are ${after ? after + " afterwards" : "as before"}`;
  return `${main}, and it calls the function with ${calls || "nothing"}`;
}
function compare(job) {
  const old = start(job, job.before), again = start(job, job.before);
  let now;
  try { now = start(job, job.now); } catch { throw new Refused("before it could be loaded on its own, and now it cannot"); }
  const begin = Date.now(), results = new Set(), differ = [];
  let runs = 0, threw = 0, hidden = false;
  for (let from = 0; from < RUNS && Date.now() - begin < TOTAL; from += AT_ONCE) {
    const a = old.runs(from), b = again.runs(from);
    let c;
    try { c = now.runs(from); } catch (e) {
      if (!late(e)) throw e;
      // One of these does not end any more.
      const fresh = start(job, job.now);
      for (let i = 0; i < AT_ONCE; i++) {
        try { fresh.runs(from + i, 1, SURE); } catch (e) {
          if (!late(e)) throw e;
          return { runs: runs + i + 1, threw, differ: 1, input: old.input(from + i), before: said(a[i], ["", "", "", ""]), now: `not done after ${SURE / 1000} seconds` };
        }
      }
      throw new Refused("it takes too long");
    }
    for (let i = 0; i < AT_ONCE; i++) {
      if (!same(a[i], b[i])) throw new Refused("it gives something else each time");
      for (const x of [a[i], c[i]]) {
        if (x[0] === "lost") throw new Refused("it uses something that is not there, or not yet");
        if (x[0] === "waits") throw new Refused("it waits for something that never comes");
        if (x[4]) hidden = true;
      }
      runs++;
      if (a[i][0] === "throws" || a[i][0] === "rejects") threw++;
      if (results.size < 2) results.add(a[i].slice(0, 4).join("\u0000"));
      if (!same(a[i], c[i])) differ.push([from + i, a[i], c[i]]);
    }
  }
  if (!differ.length) {
    if (hidden) throw new Refused("it returns a function, or something else that cannot be compared");
    if (runs === 0) throw new Refused("it takes too long");
    if (threw === runs) throw new Refused("it threw for all arguments that were tried");
    return { runs, threw, constant: results.size === 1 && job.parameters.length > 0 };
  }
  // The one that is read most easily.
  let best;
  for (const [i, a, c] of differ.slice(0, 300)) {
    const x = { input: old.input(i), before: said(a, c), now: said(c, a) };
    const long = x.input.length + x.before.length + x.now.length;
    if (!best || long < best.long) best = { ...x, long };
  }
  const { input, before, now: after } = best;
  return { runs, threw, differ: differ.length, input, before, now: after };
}
