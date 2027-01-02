// One comparison in a process of its own, which has no permission for anything.
"use strict";
const vm = require("node:vm"), { stripTypeScriptTypes } = require("node:module"), { types } = require("node:util"), { stdout } = process;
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
const LARGE = "the type of a parameter is too large", MANY = "it sets too many timers";
const RUNS = 1000, AT_ONCE = 50, FEW = 100, BRIEF = 100, PATIENCE = 1500, SURE = 5000, TOTAL = 4000;
// Limits are in time that this process had a processor for itself. If others need it as well, what
// passes meanwhile may be up to `MOST` times as long.
const MOST = 4, sum = t => (t.user + t.system) / 1000, worked = () => sum(process.cpuUsage());
// Without what cleans up the memory meanwhile, where Node knows that.
const alone_worked = () => process.threadCpuUsage ? sum(process.threadCpuUsage()) : worked();
const passed = () => performance.now(), since = { passed: passed(), worked: worked() };
// How long this has worked so far.
const clock = () => { const p = passed() - since.passed; return Math.max(Math.min(p, worked() - since.worked), p / MOST); };
// How much more time passes than is worked, as last seen.
let slack = 1, seen = { ...since };
const input = globalThis.__given;
delete globalThis.__given;
setImmediate(async () => {
  let out;
  try { out = await compare(JSON.parse(input)); } catch (e) { out = { refused: e instanceof Refused ? e.message : late(e) ? "it takes too long" : "it does not run on its own", example: e.example }; }
  stdout.write(JSON.stringify(out));
});
class Refused extends Error {}
// What was thrown inside must not run anything out here, as a getter would.
const late = e => types.isNativeError(e) && Object.getOwnPropertyDescriptor(e, "code")?.value === "ERR_SCRIPT_EXECUTION_TIMEOUT";
// It was cut off although it had no processor for most of that time, so nothing is known.
class Starved extends Error {}
// Even with all the time that it may have.
class Busy extends Refused {}
function timed(ms, f) {
  const p = passed(), w = worked(), own = alone_worked();
  if (p - seen.passed > 200) {
    const ratio = (p - seen.passed) / Math.max(w - seen.worked, 1);
    slack = ratio > 1.3 ? ratio * 1.1 : 1;
    seen = { passed: p, worked: w };
  }
  // Short ones may take longer than that, as it does not matter for them.
  const most = (ms === SURE ? 2 : 1) * MOST * Math.max(ms, PATIENCE), limit = Math.ceil(Math.min(ms * slack, most));
  try { return f(limit); } catch (e) {
    // That something never ends is a difference, so this has to be certain.
    const had = ms === SURE ? alone_worked() - own : worked() - w;
    if (!late(e) || had > (ms === SURE ? .95 : .7) * ms) throw e;
    if (limit >= most) throw new Busy("it takes too long on a computer that is this busy");
    slack = Math.max(1.5, 1.2 * ms / Math.max(had, 1)) * limit / ms;
    seen = { passed: passed(), worked: worked() };
    throw new Starved();
  }
}
const text = v => { if (typeof v !== "string") throw new Refused("it does not run on its own"); return v; };
// One limit for many parts, because each limit costs more than a run.
const begin_all = new vm.Script("__parts()");
// Which parts of an address are lists, always or in some runs, as in `useParams<{ slug: string[] }>()`.
function lists_in(code, source) {
  const out = {}, list = /\[\]|\bArray\s*</, kind = t => list.test(t) ? /(^|\|)\s*string\s*(\||$)/.test(t) ? "some" : "all" : "none";
  const members = t => { for (const [, name, type] of t.matchAll(/([\w$]+)["']?\??\s*:\s*([^;,}\n]+)/g)) out[name] ??= kind(type); };
  for (const [, inside, name] of code.matchAll(/\buseParams\s*(?:<\s*|\(\s*\)!?\s*(?:as\s+unknown\s+)?as\s+)(?:\{([^}]*)\}|([\w$]+))/g)) {
    if (inside !== undefined) members(inside);
    else members(new RegExp(`\\b(?:type\\s+${name.replaceAll("$", "\\$")}\\s*=|interface\\s+${name.replaceAll("$", "\\$")}\\b)\\s*\\{([^}]*)\\}`).exec(source)?.[1] ?? "");
  }
  // Nothing says it there, but the code does.
  for (const name of new Set(code.match(/[A-Za-z_$][\w$]*/g))) {
    if (name in out) continue;
    const own = name.replaceAll("$", "\\$"), cast = new RegExp(`\\b${own}\\b\\)?\\s+as\\s+([^;,)\\n]+)`).exec(code)?.[1];
    if (cast) out[name] = kind(cast.replace(/\|\s*undefined/, ""));
    else if (new RegExp(`(?:Array\\.isArray\\(|\\btypeof\\s+\\(?)[\\w$.?]*\\b${own}\\b`).test(code)) out[name] = "some";
  }
  return Object.fromEntries(Object.entries(out).filter(([, k]) => k !== "none"));
}
// What `useId` gives says nothing but where the same one stands.
function ids_in_order(x) {
  const all = new Map(), one = t => t.replace(/:r\d+r:[\w-]*/g, id => { if (!all.has(id)) all.set(id, `:r${all.size + 1}:`); return all.get(id); });
  if (x[1].includes("r:") || x[3].some(c => c.includes("r:"))) { x[1] = one(x[1]); x[3] = x[3].map(one); if (x[6] !== undefined) x[6] = one(x[6]); }
  for (const i of [17, 21]) if (x[i]) ids_in_order(x[i]);
}
function limited(f, timeout) {
  globalThis.__parts = f;
  try { begin_all.runInThisContext({ timeout }); } finally { delete globalThis.__parts; }
}
// Whatever was cut off for no reason of its own begins anew, with more time.
function start(job, code) {
  const fresh = () => { for (;;) try { return loaded(job, code); } catch (e) { if (!(e instanceof Starved)) throw e; } };
  let v = fresh();
  const met = new Set(), tries = new Map(), known = { lists: false, not_listed: 0 };
  const add = (to, [name, [good, all]]) => { const t = to.get(name) ?? [0, 0]; return to.set(name, [t[0] + good, t[1] + all]); };
  const again = f => {
    for (;;) try { return f(); } catch (e) {
      if (!(e instanceof Starved || e instanceof Busy)) throw e;
      // What was seen in there still counts.
      for (const m of v.met()) met.add(m);
      for (const t of v.tries()) add(tries, t);
      known.lists ||= v.lists();
      known.not_listed += v.not_listed();
      v = fresh();
      if (e instanceof Busy) throw e;
    }
  };
  return {
    get last() { return v.last; },
    get from() { return v.from; },
    whose: e => v.whose(e),
    runs: (...of) => again(() => v.runs(...of)),
    once_more: i => v.once_more(i),
    where: () => v.where(),
    reached: () => v.reached(),
    lists: () => known.lists || v.lists(),
    not_listed: () => known.not_listed + v.not_listed(),
    stuck: () => v.stuck(),
    tries: () => [...v.tries().reduce(add, new Map(tries))],
    met: () => [...new Set([...met, ...v.met()])],
    input: (...of) => again(() => v.input(...of)),
  };
}
function loaded(job, code) {
  const c = vm.createContext(Object.create(null), { microtaskMode: "afterEvaluate", codeGeneration: { strings: false, wasm: false } });
  vm.runInContext(job.inside, c);
  // As in a module, everything is strict.
  timed(SURE, timeout => vm.runInContext(stripTypeScriptTypes(`globalThis.__load = () => { "use strict";\n${code}};`), c, { timeout }));
  let error;
  try { timed(SURE, timeout => vm.runInContext("__load()", c, { timeout })); } catch (e) {
    if (e instanceof Starved || e instanceof Refused) throw e;
    error = [e];
  }
  const missed = vm.runInContext("__missed()", c);
  if (typeof missed === "string" && missed) throw new Refused(missed);
  if (error) throw error[0];
  const rest = JSON.stringify({ parameters: job.parameters, literals: job.literals, examples: job.examples, fields: job.fields, fails: job.fails, draws: job.draws, timers: job.timers, types: job.types, gives: job.gives, hinted: job.hinted, object: job.object, quiet: job.quiet, play: job.play, hands: job.hands, router: job.router, styled: job.styled, arrays: job.arrays, patterns: job.patterns, decodes: job.decodes, counts: job.counts, parses: job.parses, contexts: job.contexts, storages: job.storages, queries: job.queries, lists: job.lists, forwards: job.forwards, session: job.session });
  timed(SURE, timeout => vm.runInContext(`__job(${rest})`, c, { timeout }));
  const whose = vm.runInContext("__whose", c);
  // Timers go off one by one, and what waits for something goes on in between.
  const tick = new vm.Script("__tick()"), pass = () => { while (job.timers && tick.runInContext(c) === true); };
  return {
    last: [], from: 0,
    // Whose failure it is. It may be something that the code made.
    whose: e => { const w = whose(e); return typeof w === "string" ? w : ""; },
    runs(from, count = AT_ONCE, patience = PATIENCE) {
      this.last = [];
      this.from = from;
      // What waits for something goes on after that, so nothing else may have begun.
      const parts = [];
      for (let i = from, to; i < from + count; i = to) {
        to = from + count;
        if (job.fails || job.alone || job.timers === true) to = i + 1;
        // Every fourth run lets time pass.
        else if (job.timers) to = i % 4 === 3 ? i + 1 : Math.min(to, i - i % 4 + 3);
        parts.push(new vm.Script(`__run(${i}, ${to}, ${from})`));
      }
      timed(patience, timeout => limited(() => { for (const part of parts) { part.runInContext(c); pass(); } }, timeout));
      const rows = JSON.parse(text(timed(PATIENCE, timeout => vm.runInContext("__out()", c, { timeout }))));
      // What is left out in the middle comes back as `null`.
      const back = x => x.forEach((v, i) => { if (v === null) x[i] = undefined; else if (i === 17 || i === 21) back(v); });
      if (job.gives.length || job.play || job.quiet) rows.forEach(back);
      if (job.play) rows.forEach(ids_in_order);
      return this.last = rows;
    },
    // It has come to an end before, so it needs no limit.
    once_more: i => { vm.runInContext(`__run(${i}, ${i + 1})`, c); pass(); },
    where: () => vm.runInContext("__where()", c),
    reached: () => vm.runInContext("__reached()", c) === true,
    // Whether somebody asked for all that is in a storage.
    lists: () => vm.runInContext("__lists()", c) === true,
    not_listed: () => +vm.runInContext("__not_listed()", c),
    // Whether what was changed waits for something that nothing else brings.
    stuck: () => vm.runInContext("__stuck()", c, { timeout: MOST * PATIENCE }) === true,
    // How the functions did that it gives: how often they came to an end, and how often that was seen.
    tries: () => Object.entries(JSON.parse(text(vm.runInContext("__tries()", c, { timeout: MOST * PATIENCE })))),
    met: () => JSON.parse(text(vm.runInContext("__met()", c, { timeout: MOST * PATIENCE }))),
    input: (i, upto = -1, chained = []) => text(timed(PATIENCE, timeout => vm.runInContext(`__input(${i}, ${upto}, ${JSON.stringify(chained)})`, c, { timeout }))),
  };
}
// Only what was rounded has that many digits. `1.10` and `1.1` in a text are not the same.
const whole = p => /^-?\d+$/.test(p);
const long = (p, most = 14) => whole(p) ? Math.abs(p) > 2 ** 53 : /[.e]/.test(p) && p.replace(/e.*|\D/g, "").replace(/^0+/, "").length > most;
// Numbers may differ by what rounding does, as in `a + b + c` and `a + (b + c)`.
const PARTS = /"(?:\\.|[^"\\])*"|-?\d+n|-?\d+(?:\.\d+)?(?:e[+-]?\d+)?|[^"\d]/g;
function close(a, b) {
  if (a === b) return true;
  const x = a.match(PARTS) ?? [], y = b.match(PARTS) ?? [];
  const near = (p, q) => p[0] !== '"' && (long(p) || long(q)) && Math.abs(p - q) <= (whole(p) && whole(q) ? 1e-14 : 1e-12) * Math.max(Math.abs(p), Math.abs(q));
  return x.length === y.length && x.every((p, i) => p === y[i] || near(p, y[i]));
}
// What `a - b` leaves of large numbers is not that exact, and neither is a rounded number
// in a text. Whether such a difference counts is not known.
const NUMBER = /(-?\d+(?:\.\d+)?(?:e[+-]?\d+)?)/;
function perhaps(a, b, largest) {
  if (a === b) return true;
  const x = a.split(NUMBER), y = b.split(NUMBER), some = 4 * Number.EPSILON * Math.max(1, largest) ** 2;
  const near = (p, q) => (long(p, 9) || long(q, 9)) && Math.abs(p - q) <= Math.max(some, 1e-12 * Math.max(Math.abs(p), Math.abs(q)));
  return x.length === y.length && x.every((p, i) => p === y[i] || i % 2 === 1 && near(p, y[i]));
}
const noise = (a, b) => a[0] === b[0] && [1, 2].every(i => perhaps(a[i], b[i], a[8])) && perhaps(list(a[3]), list(b[3]), a[8]) && a[5] === b[5] && !classes(a[7], b[7]) && listed(a[7], b[7]);
const list = calls => calls.join("; ");
const lacks = (a, b) => a.sure.some(c => !b.all.includes(c));
// Which classes there are for sure. Their order counts for nothing on a page.
const classes = (a = [], b = []) => a.length !== b.length || a.some((x, i) => lacks(x, b[i]) || lacks(b[i], x));
const listed = (a = [], b = []) => a.every((x, i) => x.merged === b[i].merged && x.pairs.join() === b[i].pairs.join() && (x.order || b[i].order ? x.all.join() === b[i].all.join() : [...x.all].sort().join() === [...b[i].all].sort().join()));
// A text that only one of them had merged. Which classes that takes out is not known.
const once = (a, b) => a[1] === "." && a[7]?.length === 1 && b[1] !== "." && b[1][0] === '"';
const plainly = x => { const all = [...new Set(JSON.parse(x[1]).trim().split(/\s+/))]; return [x[0], ".", x[2], x[3], x[4], x[5], x[6] ?? x[1], [{ all, sure: all, pairs: [], order: true, merged: false }]]; };
const paired = (a, b) => once(a, b) ? [a, plainly(b)] : once(b, a) ? [plainly(a), b] : [a, b];
// `{5}` and `5` look the same.
const CLASS = /\uFDD4[^\uFDD5]*\uFDD5/g;
// What was asked from outside and is part of something else that counts, and all the rest.
const plain_call = c => c.replace(/\uFDD7[^]*$/, "").replace(/\uFDD6\d+/g, "");
function others(x) {
  // Who gets the answer may still take care of its failure.
  const all = x[3].map(c => plain_call(c.replace(/^\uFDD8(?=\uFDD4)/, ""))), given = (x[1] + x[2] + (x[6] ?? "")).replace(/\uFDD6\d+/g, "");
  return x[3].filter((c, i) => !ID.test(c.replace(/^\uFDD8/, "")) || !given.includes(all[i]) && !all.some(o => o !== all[i] && o.includes(all[i])));
}
// A text without what something from outside gives.
const HOLE = "\uFDD9";
function holes(t) {
  let out = "", i = 0;
  for (const m of t.matchAll(ASKED)) {
    if (m.index < i) continue;
    out += t.slice(i, m.index);
    let deep = 0, k = t.indexOf("(", m.index + m[0].length);
    for (; k < t.length; k++) {
      if (t[k] === '"') { for (k++; k < t.length && t[k] !== '"'; k++) if (t[k] === "\\") k++; }
      else if (t[k] === "(") deep++;
      else if (t[k] === ")" && --deep === 0) break;
    }
    i = k + 1 + (/^\uFDD6\d+/.exec(t.slice(k + 1, k + 12))?.[0].length ?? 0);
    out += HOLE;
  }
  return out + t.slice(i);
}
// Whether `b` has values of its own where `a` has what something from outside gives, and
// nothing else is different.
function instead(a, b) {
  const all = x => [x[0], x[1], x[2], ...others(x).map(c => c.replace(ID, m => JSON.parse(m.slice(1, -1)).slice(0, 2).join("/")))].join("\n");
  const x = holes(all(a)), y = all(b);
  if (!x.includes(HOLE)) return false;
  const m = new RegExp("^" + x.split(HOLE).map(p => p.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("([^]+?)") + "$").exec(y);
  return !!m && m.slice(1).some(v => !v.match(ASKED) && !/^(?:undefined|null)$/.test(v));
}
// Which function outside a call goes to.
const goes_to = c => c.slice(0, c.indexOf("(", ID.exec(c)[0].length));
const ID = /^\uFDD4[^\uFDD5]*\uFDD5/, ASKED = /\uFDD4\["(?:[^"\\]|\\.)*","(?:[^"\\]|\\.)*",1\]\uFDD5/g;
const ids = x => x[1].match(CLASS) ?? [];
const alike = (a, b) => close(a[1], b[1]) || typeof a[6] === "string" && a[6] === b[6] && ids(a).join() === ids(b).join();
const differs = (a, b) => a[0] !== b[0] || !alike(a, b) || !close(a[2], b[2]) || classes(a[7], b[7]);
const same = (a, b) => !differs(a, b) && close(list(a[3]), list(b[3])) && a[5] === b[5] && listed(a[7], b[7]) && (a[7]?.length > 0 || close(a[6] ?? "", b[6] ?? ""));
// On a page it seldom counts how often and in which order something is asked for, and
// whether a component is given `false` or `null`.
const none = x => [x[0], x[1].replaceAll("={false}", "={null}"), x[2]];
// A function that is written there may do the same as one that was given. Both have marks
// around them, with the name of the one that was given in between.
const FUNCTION = /\uFDD2([^]*?)\uFDD3/;
// A `ref` that is written there may pass on the one that was given, or none.
const REF = / ref=\{\uFDD2[^\uFDD3]*\uFDD3\}/g;
const without_ref = (a, b) => (a + b).includes(" ref={\uFDD2\uFDD3}") ? [a, b].map(x => x.replace(REF, "")) : [a, b];
function handed(a, b) {
  const x = a.split(FUNCTION), y = b.split(FUNCTION);
  return x.length !== y.length ? a : x.map((p, i) => i % 2 ? `\uFDD2${p && y[i] ? p : y[i]}\uFDD3` : p).join("");
}
// What was given before: its name, the way to it, what it was, and where it is handed back.
const HANDED = /\uFDDF([^\uFDDF]*)\uFDDF([^\uFDDF]*)\uFDDF([^\uFDDF]*)\uFDDF([^\uFDDF]*)\uFDDF/g;
// Something that was given before is only looked at once more, after all of the calls.
const LOOK = /^\uFDDF[^\uFDDF]*\uFDDF\uFDDF\uFDDF-\uFDDF/;
const unmarked = text => text.replace(/\uFDDE[^\uFDDE]*\uFDDE/g, "").replace(HANDED, (_, name, path) => name + path).replace(/\uFDD4([^\uFDD5]*)\uFDD5/g, (_, id) => { const [from, name] = JSON.parse(id); return name === "default" ? from : name; }).replace(/\uFDD6/g, "#").replace(/\uFDD2([^]*?)\uFDD3/g, (_, name) => name || "a function");
// Why it is not known whether these are the same, if it is not.
function unknown(job, a, b) {
  // Whether something from outside gives a promise is not known, if that is what it gives.
  const both = a[1] + b[1], soon = { returns: "resolves", throws: "rejects" };
  if ((soon[a[0]] === b[0] || soon[b[0]] === a[0]) && (/^throws|^rejects/.test(a[0]) ? [...a[3], ...b[3]].some(t => ID.test(t)) : holes(a[1]) === HOLE) && same(a, b.with(0, a[0]))) return "one of them always gives a promise, and whether the other does is not known";
  // The same things from another package, or as `_.map` and not as `map`.
  const change = (x, f) => [x[0], f(x[1]), f(x[2]), x[3].map(f), x[4], x[5], undefined, ...x.slice(7)];
  const by_name = t => t.replace(ASKED, m => `\uFDD4["","${JSON.parse(m.slice(1, -1))[1]}",1]\uFDD5`), direct = t => t.replace(/","default",1\]\uFDD5\.([\w$]+)/g, '","$1",1]\uFDD5');
  if (same(change(a, by_name), change(b, by_name))) return "it asks another package now";
  if (same(change(a, direct), change(b, direct))) return "it takes the same from a package in another way";
  if (instead(a, b) || instead(b, a)) return "only one of them gives what something from outside gives";
  const once = x => [x[0], x[1].replace(/\uFDD6\d+/g, ""), x[2].replace(/\uFDD6\d+/g, ""), x[3].map(c => c.replace(/\uFDD6\d+/g, "")), x[4], x[5], undefined, ...x.slice(7)];
  if (/\uFDD6/.test(both + a[2] + b[2] + list(a[3]) + list(b[3])) && same(once(a), once(b))) return "it gives another answer of the same call";
  if (same(once(a).with(3, others(a)), once(b).with(3, others(b)))) return "it asks for the same in another order, or not as often";
  // Objects with the same fields, but of a class with another name or from another file.
  const no_class = t => t.replace(CLASS, m => m.match(ASKED) ? m : "");
  if (a[0] === b[0] && ids(a).length === ids(b).length && ids(a).join() !== ids(b).join() && close(no_class(a[1]), no_class(b[1])) && close(a[2], b[2])) return "it gives an object of another class now";
  if (noise(a, b)) return "it differs by no more than rounding may do";
  const [own, other] = without_ref(a[1], b[1]);
  if (own !== a[1] || other !== b[1]) return unknown(job, a.with(1, own), b.with(1, other)) ?? (close(own, other) ? "it returns a function, or something else that cannot be compared" : undefined);
  const result = handed(a[1], b[1]), calls = a[3].length === b[3].length ? a[3].map((c, i) => handed(c, b[3][i])) : a[3];
  const functions = result !== a[1] || list(calls) !== list(a[3]), page = job.draws || a[7]?.length > 0;
  if (!functions && !page) return;
  const [x, y] = [[a[0], result, a[2]], b].map(v => [...page ? none(v) : v.slice(0, 3)]);
  const all = c => list(page ? [...new Set(c)].sort() : c);
  if (differs([...x, , , , a[6], a[7]], [...y, , , , b[6], b[7]]) || !close(all(calls), all(b[3]))) return;
  if (functions && !page) return "it returns a function, or something else that cannot be compared";
  return job.draws ? "it draws the same, but in another way that may count" : "it gives other classes, and which of them count is not known";
}
function said([how, drawn, after, heard, , parts, plain, lists, ...rest], other) {
  const time = / after \d+ ms$/.exec(parts ?? "")?.[0] ?? "";
  const until = rest[7] ? ` in ${rest[7]} ms` : "";
  const bad = heard.find(c => c.includes("\uFDD7") && c[0] !== "\uFDD8") ?? rest[11], told = c => unmarked(c.replace(/^\uFDD8$/, "nobody takes care of an error").replace(/^\uFDD8([^]*)/, "nobody takes care of the failure of $1").replace(/\uFDD7[^]*/, ""));
  const failed = bad ? ` after ${unmarked(bad.replace("\uFDD7", " failed").replace("\uFDDA", ""))}` : "";
  const result = plain ?? drawn, calls = heard.map(told).join("; ");
  const main = (how === "throws" ? "throws" : how === "rejects" ? "a promise that is rejected" : how === "endless" ? "calls itself without an end" : how === "resolves" ? `a promise of ${result}` : result) + (time && !(other[5] ?? "").endsWith(time) ? time : "") + failed;
  if (time && !(other[5] ?? "").endsWith(time) || how !== other[0] || !close(drawn, other[1]) || classes(lists, other[7])) return main;
  if (!close(after, other[2])) return `${main}, and the arguments are ${after ? after + " afterwards" : "as before"}`;
  return `${main}, and it calls ${calls || `no function${until}`}`;
}
// The first step of a session that is not the same. -1 if all of them are.
const STEP = "\uFDDB", LOST = "\uFDDD";
function first_step(a, b) {
  const x = a[1].split(STEP), y = b[1].split(STEP);
  for (let i = 0; i < Math.max(x.length, y.length); i++) if (x[i] === undefined || y[i] === undefined || !close(x[i], y[i]) && unmarked(x[i]) !== unmarked(y[i])) return i;
  return -1;
}
// What both versions do at that step.
function said_at(a, b, k) {
  if (k < 0) return [said(a.with(1, "the same").with(6, undefined), b.with(1, "the same")), said(b.with(1, "the same").with(6, undefined), a.with(1, "the same"))];
  const one = x => {
    const bad = x[3].find(c => c.includes("\uFDD7") && c[0] !== "\uFDD8") ?? x[19];
    return unmarked(x[1].split(STEP)[k] ?? "nothing") + (bad ? ` after ${unmarked(bad.replace("\uFDD7", " failed").replace("\uFDDA", ""))}` : "");
  };
  return [one(a), one(b)];
}
// How the calls went, with what is not there any more in one of the versions.
function both_gone(a, b) {
  const all = a[11]?.at?.(-1), other = b[11]?.at?.(-1);
  return Array.isArray(all) && Array.isArray(other) ? a[11].with(-1, all.map(x => other.some(y => y[0] === x[0] && y[1] === x[1] && y[5]) ? x.with(5, true) : x)) : a[11];
}
// The same for the functions that it gives: how they are called up to the first difference, and
// what comes of that.
function said_of_given(a, b, last_of = []) {
  // Only names of classes are not the same.
  if (first_step(a, b) < 0 && classes(a[7], b[7]) && (a[6] ?? a[1]) !== (b[6] ?? b[1])) [a, b] = [a, b].map(v => v.with(1, v[6] ?? v[1]));
  // Another function may do the same, so what comes later says more, if there is something.
  const x_of = a[1].split(STEP), y_of = b[1].split(STEP), later = x_of.length === y_of.length ? x_of.findIndex((s, i) => !close(handed(s, y_of[i]), y_of[i]) && unmarked(s) !== unmarked(y_of[i])) : -1;
  const k = later < 0 ? first_step(a, b) : later, part = (x, i) => (x?.split(STEP)[i] ?? "").split("\uFDDC"), [x, y] = [a, b].map(v => v.with(1, part(v[1], 0)[0]).with(6, v[6] === undefined ? undefined : part(v[6], 0)[0]));
  // It may be called with something that is not the same any more.
  if (k > 0 && part(a[1], k)[0] && part(b[1], k)[0] && part(a[1], k)[0] !== part(b[1], k)[0]) {
    const [then, , , short_in = unmarked] = said_of_given(...[a, b].map(v => v.with(1, v[1].split(STEP).slice(0, k).join(STEP))), [a, b].map(v => part(v[1], k)[0])), one = v => { const [call, ...more] = part(v[1], k); return [short_in(call), ...more.map(unmarked)].join(" gives "); };
    return [then, one(a), one(b)];
  }
  // What is not there any more in one of them, and how it is written then.
  const moved = new Set([...a[28] ?? [], ...b[28] ?? []]);
  // What one of them gave has a name if it is used after that.
  const all = a[1].split(STEP), names = all.map(s => /\uFDDC\uFDDE([^\uFDDE]*)\uFDDE/.exec(s)?.[1]), until = k < 0 ? all.length : k + 1, used = (name, n) => all.slice(n + 1, until).filter((s, m) => !LOOK.test(s) || n + 1 + m === k).concat(last_of).some(s => [...s.split("\uFDDC")[0].matchAll(HANDED)].some(m => m[1] === name && !(moved.has(m[4]) && m[3])) || (s = unmarked(s.split("\uFDDC")[0]).replace(/^await /, "")).startsWith(name) && /^[.[(]/.test(s.slice(name.length)));
  // Those that are used are counted without the others.
  const kept = names.map((name, n) => name && used(name, n) ? name : undefined), short = new Map(kept.filter(x => x).map((name, n) => [name, name.replace(/\d+$/, n + 2)]));
  const called_as = s => { const [, before, name] = /^(await )?(\w+)(?=[.[(])/.exec(s) ?? []; return short.has(name) ? (before ?? "") + short.get(name) + s.slice((before ?? "").length + name.length) : s; };
  // The same goes for one that is handed back.
  const back_as = s => s.replace(HANDED, (_, name, path, was, at) => moved.has(at) && was || (moved.has(at) ? "the earlier " : "") + (short.get(name) ?? name) + path);
  const steps = all.slice(0, until).map((s, n) => n && (!LOOK.test(s) || n === k) ? (kept[n] ? `${short.get(kept[n])} = ` : "") + called_as(unmarked(back_as(s.split("\uFDDC")[0]))) : "").filter(s => s), last = k > 0 && part(b[1], k)[0];
  if (k > 0 && !part(a[1], k)[0] && last) steps.push(called_as(unmarked(back_as(last))));
  const then = steps.map(s => `; ${s}`).join("");
  // Whatever it gives is the same, but not what it calls.
  if (k < 0) return [then, ...said_at(x, y, -1), s => called_as(unmarked(back_as(s)))];
  if (k === 0) return ["", said(x, y), said(y, x)];
  return [then, ...[a, b].map(v => unmarked(part(v[1], k)[1] ?? "") || "nothing else happens")];
}
// Of two long texts, what is around the first and the last difference.
function shorter(a, b) {
  if (a.length < 300 && b.length < 300) return [a, b];
  let from = 0, to = 0;
  while (from < a.length && a[from] === b[from]) from++;
  while (to < Math.min(a.length, b.length) - from && a.at(-1 - to) === b.at(-1 - to)) to++;
  const start = Math.max(0, from - 80), end = Math.max(0, to - 80);
  return [a, b].map(x => (start ? "... " : "") + x.slice(start, x.length - end) + (end ? " ..." : ""));
}
// Where nobody waits for anything or takes care of errors, nothing is gained if calls fail.
const FAILS = /\b(?:async|await|try|catch|finally|allSettled)\b|\.then\b/;
// A promise of the code that is rejected while nobody waits for it.
let alone = [];
process.on("unhandledRejection", e => { alone.push(e); });
const nobody = (x, call) => { if (!x[3].includes(`\uFDD8${call}`)) x[3].push(`\uFDD8${call}`); };
// Which errors nobody took care of, in all of the versions. Node says so later.
async function abandoned(versions) {
  const later = () => new Promise(done => setImmediate(done));
  await later();
  const all = alone.splice(0), left = all.filter(e => !versions.some(v => {
    const [, i, call] = /^(\d+) ([^]*)$/.exec(v.whose(e)) ?? [], x = call && v.last[i - v.from];
    if (x) nobody(x, call);
    return x;
  }));
  // Errors that the code made do not say where they come from, so all is run again, one by one.
  if (left.length) for (const v of versions) {
    for (let i = 0; i < v.last.length; i++) {
      v.once_more(v.from + i);
      await later();
      if (alone.splice(0).some(e => !v.whose(e))) nobody(v.last[i], "");
    }
  }
  // In which order they are told does not matter.
  for (const v of versions) for (const x of v.last) if (x[3].some(c => c[0] === "\uFDD8")) x[3] = [...x[3].filter(c => c[0] !== "\uFDD8"), ...x[3].filter(c => c[0] === "\uFDD8").sort()];
}
const TOGETHER = "something is different, but only together with others that have changed as well";
const OTHERS = "it differs only after calls of others that have changed as well";
// Runs the class as it is now, but with only this part as it was. Where that does the same as
// now, the difference comes from the others. Where it does not, it comes from this part, and
// the step is given at which that is seen.
async function blamed(job, all, until) {
  const out = { others: new Set(), own: new Map(), open: 0 };
  if (!job.mixed) return { ...out, open: all.length };
  let mixed;
  try { mixed = start(job, job.mixed); } catch { return { ...out, open: all.length }; }
  const batches = new Map();
  for (const d of all) {
    const from = d[2] ? d[0] - d[0] % AT_ONCE : -1 - d[0];
    batches.set(from, [...batches.get(from) ?? [], d]);
  }
  const judge = ([i, before, now], x) => {
    if (x === undefined || now === undefined) return x === now ? out.others.add(i) : out.open++;
    if (x[0] !== "returns") return out.open++;
    if (same(x, now)) return out.others.add(i);
    if (unknown(job, x, now)) return out.open++;
    if (!job.session.fits) return out.open++;
    const k = first_step(x, now);
    // Only what was done before says that it is from here. Its text may not fit any more.
    if (k >= 0 && x[1].split(STEP)[k] === before[1].split(STEP)[k]) out.own.set(i, k);
    else if (k < 0) out.own.set(i, undefined);
    else out.open++;
  };
  const one = async d => {
    if (clock() > until) return out.open++;
    try {
      const [x] = mixed.runs(d[0], 1, d[2] ? PATIENCE : BRIEF);
      if (job.fails) await abandoned([mixed]);
      judge(d, x);
    } catch (e) {
      if (e instanceof Busy) return out.open++;
      if (!late(e)) throw e;
      mixed = start(job, job.mixed);
      judge(d, undefined);
    }
  };
  for (const [from, some] of batches) {
    let rows;
    if (from >= 0 && some.length > 1 && clock() < until) try {
      rows = mixed.runs(from);
      if (job.fails) await abandoned([mixed]);
    } catch (e) {
      if (!late(e) && !(e instanceof Busy)) throw e;
      if (late(e)) mixed = start(job, job.mixed);
    }
    for (const d of some) rows ? judge(d, rows[d[0] - from]) : await one(d);
  }
  return out;
}
// Of these, where this part alone in the class as it was makes the same difference, at the same
// step. Then it does not matter which of the others it stands among.
async function follows(job, all, steps, until) {
  let placed;
  try { placed = start(job, job.placed); } catch { return []; }
  const out = [];
  for (const d of all) {
    if (clock() > until) break;
    const [i, before, now] = d, k = steps.get(i);
    try {
      const [x] = placed.runs(i, 1, PATIENCE);
      if (job.fails) await abandoned([placed]);
      if (x[0] === "returns" && first_step(before, x) === k && x[1].split(STEP)[k] === now[1].split(STEP)[k]) out.push(d);
    } catch (e) {
      if (e instanceof Busy) break;
      if (!late(e)) throw e;
      placed = start(job, job.placed);
    }
  }
  return out;
}
const PRIVATE = "it gives an object that is not the same in what is private";
// An object of a class that a function gives is asked for what its class has. If that says
// nothing, only what can be read of it is compared.
async function compare(job) {
  if (!job.object && !job.repeat) return judged(job);
  const first = { ...job }, { literals, object } = job;
  // What an earlier call left there may show only then.
  if (job.repeat) job.gives = first.gives = [...job.gives, { path: [`${job.repeat}()`], params: job.parameters, back: null, own: job.repeat }];
  try {
    const out = await judged(job);
    if (!out.hints) return out;
    // All of this together has to come to an end in time.
    if (clock() > 2 * TOTAL) throw Object.assign(new Refused(PRIVATE), { seen: true });
    // What is private is not the same. These numbers and texts, or more calls, may bring that to light.
    return await judged({ ...first, hinted: true, literals: [...literals, ...out.hints] });
  } catch (e) {
    // A difference was seen, but not whether it counts.
    if (!(e instanceof Refused) || e.seen || clock() > 4 * TOTAL) throw e;
    // First without the calls of the function itself, and only then without those of what it gives.
    if (job.repeat) return compare({ ...first, gives: first.gives.filter(g => !g.own), repeat: null, stays: true });
    return judged({ ...first, gives: [], quiet: true, object: { ...object, whole: false } });
  }
}
async function judged(job) {
  // 2 if something may also catch what is thrown at once. Comments and texts say nothing.
  const code = [job.before, job.now].join("\n").replace(/"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'|\/\/.*|\/\*[^]*?\*\//g, " ");
  job.fails = /\btry\b|\.(?:catch|then)\b/.test(code) ? 2 : FAILS.test(code) ? 1 : 0;
  // Something that waits goes on later.
  job.alone = !!job.session && /\bPromise\b/.test(code) || job.gives.length > 0 || !!job.play;
  if (job.router) job.arrays = lists_in(code, job.source);
  job.decodes = /\bdecodeURI/.test(code);
  job.counts = /\b(?:Number|parseInt|parseFloat)\(|[=(,?:&|]\s*\+[a-z_$]/i.test(code);
  job.parses = /\bJSON\.parse\b/.test(code);
  job.queries = /\bURLSearchParams\b/.test(code);
  job.storages = /\b(?:local|session)Storage\b/.test(code);
  // Calls can overlap only while time passes. What is done at once has no order to rely on.
  if ((job.gives.length || job.play) && /\bPromise\b|\basync\b|\.then\b/.test(code)) job.timers = true;
  // What nobody waits for, as in `void this.load()`, is only done if some time passes.
  if (job.session && !job.timers && /\bPromise\b|\basync\b|\.(?:then|catch|finally)\b/.test(code)) job.timers = job.session.time = "some";
  if (job.session) job.session.waits = /\bPromise\b|\basync\b/.test(code);
  let old = start(job, job.before), again = start(job, job.before), now;
  try { now = start(job, job.now); } catch (e) { throw e instanceof Refused ? e : new Refused("before it could be loaded on its own, and now it cannot"); }
  const begin = clock(), results = new Set(), differ = [];
  // Functions from outside whose answers are part of the result.
  const useful = new Set();
  let runs = 0, early = 0, threw = 0, short = new Map(), hidden = false, stuck = false, lost = false, unsure, visible = false;
  // Runs that differ after something else was asked that has changed as well.
  const others_too = [], hints = new Set();
  // Whether what is private in an object was not the same.
  let apart = false;
  // Whether it gave nothing and did nothing that somebody could see.
  let silent = !!(job.repeat || job.stays);
  const nothing = x => x[0] === "returns" && !x[2] && !x[3].length && x[1].split(STEP).every((s, n) => ["", "undefined"].includes(n ? s.split("\uFDDC").slice(1).join("") : s));
  // Other parts of the class that could not be run, and the first that matters here.
  const left = new Set();
  let near, first;
  // How many at once: one by one as soon as some take long, as with a million rounds of a
  // loop. Those are left out.
  let step = AT_ONCE, slow = 0;
  // Slow ones get more time, up to a few runs.
  let from = 0;
  // What is known by then is enough, or a difference was seen.
  const enough = e => e instanceof Busy && (runs >= FEW || differ.length > 0);
  // One by one they may fit.
  const too_many = e => e instanceof Busy && step > 1 && (from -= step = 1, true);
  for (; from < (job.session && runs < FEW ? 4 : 1) * RUNS && clock() - begin < (runs < FEW ? 3 : 1) * TOTAL; from += step) {
    let a, b, c;
    try { [a, b] = [old, again].map(x => x.runs(from, step, step === 1 ? BRIEF : PATIENCE)); } catch (e) {
      if (too_many(e)) continue;
      if (enough(e)) break;
      if (!late(e)) throw e;
      // What was cut off would go on in there.
      if (job.fails) [old, again] = [start(job, job.before), start(job, job.before)];
      if (step === 1) slow++;
      else from -= step = 1;
      continue;
    }
    try { c = now.runs(from, step, job.session && step === 1 ? BRIEF : PATIENCE); } catch (e) {
      if (too_many(e)) continue;
      if (enough(e)) break;
      // Below it gets much more time.
      if (!late(e) && !(e instanceof Busy && !job.session)) throw e;
      if (job.session && step > 1) {
        // One by one, to know what was asked.
        now = start(job, job.now);
        from -= step = 1;
        continue;
      }
      if (job.session && (a[0][12] || !now.reached())) {
        // Only if it came to it, it may be the reason.
        if (now.reached()) others_too.push([from, a[0]]);
        now = start(job, job.now);
        continue;
      }
      // One of these does not end any more.
      const fresh = start(job, job.now);
      for (let i = 0; i < step && clock() - begin < 15000; i++) {
        try { fresh.runs(from + i, 1, SURE); } catch (e) {
          if (!late(e)) throw e;
          // It may be one of the calls after that which has no end.
          const then = job.gives.length && !job.session && !job.play ? said_of_given(a[i], a[i])[0] : "";
          return { runs: runs + i + 1, threw, differ: 1, input: (old.input(from + i, job.session ? fresh.where() : -1, a[i][11]) + then).replace(/^; /, ""), before: job.session || then ? "done" : said(a[i], ["", "", "", []]), now: `not done after ${SURE / 1000} seconds` };
        }
      }
      throw new Refused("it takes too long");
    }
    // Then only names that are listed may be in there, also for the version that asks for one.
    if (job.storages && !job.lists && (old.lists() || now.lists())) return judged(Object.assign(job, { lists: true }));
    if (job.fails) await abandoned([old, again, now]);
    for (let i = 0; i < step; i++) {
      if (!same(a[i], b[i])) throw new Refused("it gives something else each time");
      if (job.gives.length || job.play) {
        // What it gives itself comes first, and then what the functions in it do. If these are
        // not the same ones, nothing is known about them.
        // If the effects of one cannot be run, it is what was drawn before that.
        const ended = [a[i], c[i]].some(x => ["cut", "looks", "lost"].includes(x[0])), early = ended && [a[i], c[i]].some(x => x[21] && JSON.stringify(x[17]) === JSON.stringify(x[21])), [x, y] = [a[i], c[i]].map(x => early && x[21] ? x[21] : x[17] ?? x);
        if (!same(x, y) || !ended && a[i][16] !== c[i][16]) {
          // Up to where something else can be called they had the same calls.
          const p = a[i][16]?.split("\n") ?? [], q = c[i][16]?.split("\n") ?? [], d = p.findIndex((t, n) => t !== q[n]), upto = v => {
            const m = v[22][d], cut = t => t?.split(STEP).slice(0, m[0] + 1).join(STEP);
            return v.with(1, cut(v[1])).with(6, cut(v[6])).with(3, v[3].slice(0, m[1])).with(7, v[7].slice(0, m[2])).with(4, m[3]);
          };
          if (same(x, y) && !ended && d >= 0 && a[i][22]?.[d] && c[i][22]?.[d] && !same(upto(a[i]), upto(c[i]))) [a[i], c[i]] = [upto(a[i]), upto(c[i])];
          else {
            if (same(x, y)) hidden = true;
            [a[i], c[i]] = [x, y];
          }
        }
      }
      const blame = (all, why) => { for (const [name, is_near, late] of all) { left.add(name); if (is_near) near ??= late ? `something goes on after a call that cannot be run${why}` : `it depends on \`${name}\`, which cannot be run${why}`; } };
      for (const x of [a[i], c[i]]) {
        if (x[0] === "void" && x[1]) { first ??= x[1]; blame(JSON.parse(x[2]), `: ${x[1]}`); }
        else if (x[14]) blame(x[14], "");
      }
      // Something could only be read in one of them.
      if (a[i][14] && c[i][14] && a[i][14].join() !== c[i][14].join()) continue;
      // Nothing is known about it if no call came to it.
      if (job.session && (a[i][0] === "void" || c[i][0] === "void" || a[i][0] !== "cut" && c[i][0] !== "cut" && a[i][0] !== "lost" && c[i][0] !== "lost" && a[i][9] < 0 && c[i][9] < 0)) continue;
      if (a[i][0] === "cut" || c[i][0] === "cut") {
        const why = a[i][0] === "cut" ? a[i][1] : c[i][1];
        short.set(why, (short.get(why) ?? 0) + 1);
        continue;
      }
      // Nothing is known about this one, but another one may show a difference.
      if (a[i][0] === "waits" || c[i][0] === "waits") { stuck = true; continue; }
      for (const x of [a[i], c[i]]) {
        if (x[0] === "lost") throw new Refused("it uses something that is not there, or not yet");
        if (x[0] === "looks") throw new Refused("it looks inside of an element, or of a component that is not run");
        if (x[4]) hidden = true;
        if (x[1].includes(LOST)) lost = true;
      }
      const both = same(a[i], c[i]), k = job.session && !both ? first_step(a[i], c[i]) : -1, hit = job.session ? Math.min(...[a[i][9], c[i][9]].filter(n => n >= 0)) : -1;
      // Until then it was something else that is not the same.
      if (k >= 0 && k < hit) { early++; continue; }
      runs++;
      silent &&= nothing(a[i]) && nothing(c[i]);
      if (a[i][0] === "throws" || a[i][0] === "rejects" || a[i][10]) threw++;
      if (results.size < 2 && !(job.fails && (from + i) % 5 === 4)) results.add(JSON.stringify(job.session ? a[i][1].split(STEP).slice(a[i][9]) : [...a[i].slice(0, 4), a[i][7]]));
      if (job.fails) for (const x of [a[i], c[i]]) {
        const rest = new Set(others(x));
        for (const call of x[3]) if (ID.test(call) && !rest.has(call)) useful.add(goes_to(call));
      }
      visible ||= job.session && (a[i][10] || a[i][2] !== "" || a[i][3].length > 0 || a[i][1].split(STEP).slice(a[i][9]).some(t => !["", "undefined", "itself", "made", "a promise", "a promise of undefined", "a function"].includes(unmarked(t))));
      if (both) {
        if (a[i][29] && hints.size < 12 && a[i][29].join() !== c[i][29]?.join() && (apart = true)) for (const x of [...a[i][29], ...c[i][29] ?? []]) if (!job.literals.includes(x)) hints.add(x);
        if (a[i][23] !== c[i][23]) unsure ??= "a function that it gives to a component gives something else, and whether that counts is not known";
        if (a[i][25] !== c[i][25]) unsure ??= "something that a component is given is changed in place, and whether anybody sees that is not known";
        if ((a[i][13] ?? 0) !== (c[i][13] ?? 0)) unsure ??= PRIVATE;
        continue;
      }
      if (a[i][24] || c[i][24]) {
        unsure ??= "it differs only if a component inside gives back another `id` than the one it was given";
        continue;
      }
      if (a[i][12] || c[i][12]) {
        others_too.push([from + i, a[i], c[i]]);
        continue;
      }
      // One of them came to something that is not there, and what it would have done is not known.
      if (a[i][1].includes(LOST) || c[i][1].includes(LOST)) {
        const at = first_step(a[i], c[i]);
        if (at < 0 || [a[i], c[i]].some(x => x[1].split(STEP).slice(0, at + 1).some(s => s.includes(LOST)))) continue;
      }
      [a[i], c[i]] = paired(a[i], c[i]);
      const why = unknown(job, a[i], c[i]);
      if (why) unsure ??= why;
      else differ.push([from + i, a[i], c[i]]);
    }
  }
  // Where one gave up before it asked for something that it only needs for its result, as if
  // two lines had changed their places, nobody may notice.
  if (useful.size) {
    const early = x => /^throws|^rejects/.test(x[0]) ? x.with(3, x[3].filter(c => { const call = c.replace(/^\uFDD8/, ""); return !ID.test(call) || !useful.has(goes_to(call)); })) : x;
    // The same goes for what such a function throws at once: what comes after it is not asked.
    const at_once = x => /^throws|^rejects/.test(x[0]) && x[3].some(c => c.includes("\uFDDA") && useful.has(goes_to(c)));
    const left = differ.filter(([, a, c]) => !same(early(a), early(c)) && !at_once(a) && !at_once(c));
    if (left.length < differ.length) unsure ??= "it asks for the same in another order, or not as often";
    differ.splice(0, differ.length, ...left);
  }
  // The object may not be the same from the beginning, or somebody else asked for it later.
  // What the method itself gives has changed, wherever that comes from.
  let shared = false;
  // Whoever waits for all of this does so for 20 seconds, or `MOST` times that if others need the processor.
  const until = Math.min(clock() + 2 * TOTAL, begin + 15000);
  // The one that is read most easily. Those first where it is seen in what this part does.
  const clearest = differ => {
    let best;
    if (job.session) differ.sort((a, b) => (a[3] === undefined) - (b[3] === undefined));
    for (const [i, a, c, step] of differ.slice(0, 300)) {
      if (best && step === undefined && differ[0][3] !== undefined) break;
      const k = job.session ? step ?? first_step(a, c) : -1, [then, before, now] = job.session ? ["", ...said_at(a, c, k)] : job.gives.length || job.play ? said_of_given(a, c) : ["", said(a, c), said(c, a)];
      // What any of them found in a storage.
      const all = new Map();
      for (const [name, text] of [...a[18] ?? [], ...c[18] ?? []].sort((x, y) => x.join() < y.join() ? -1 : 1)) all.set(name, (all.get(name) ?? new Set()).add(text));
      const found = [...all].map(([name, some]) => { const has = [...some].filter(t => t).join(", "); return `${name} = {${has && ` ${has} `}}`; }).join(", "), given = (old.input(i, k, both_gone(a, c)) + then).replace(/^; /, "");
      // How long each of them takes, if the calls overlap.
      const takes = [...new Map([...a[26] ?? [], ...c[26] ?? []].filter(([n]) => n <= k).map(x => [x[1], x])).values()], lasts = (new Set(takes.map(x => x[2])).size > 1 || takes.length && job.timers === true) && takes.length < 7 ? ` // ${takes.map(([, call, ms], n) => `${call} ${n ? "" : "takes "}${ms} ms`).join(", ")}` : "";
      const x = { input: found ? given ? `${found}; ${given}` : found : given + lasts, before, now };
      // That one of them puts there what is there already says little.
      const long = x.input.length + x.before.length + x.now.length + (job.storages && /it calls no function/.test(before + now) ? 200 : 0);
      if (!best || long < best.long) best = { ...x, long };
    }
    const { input } = best, [before, after] = shorter(best.before, best.now);
    return { input, before, now: after };
  };
  // What both versions of the class do, if it is not known which part of it makes that. Only
  // what would count as a difference if nothing else had changed.
  const at_first = [...differ], witness = () => {
    const all = [...at_first], sure = x => x[0] === "returns" && !x[4] && !x[1].includes(LOST);
    for (const d of others_too) if (all.length < 50 && d[2] && sure(d[1]) && sure(d[2]) && first_step(d[1], d[2]) >= 0 && !unknown(job, d[1], d[2])) all.push(d);
    return all.length ? clearest(all) : undefined;
  };
  // If nothing else has changed, there is nobody else.
  if (job.session && !job.only) {
    const far = differ.filter(([, a, c]) => !job.session.asked || job.timers === true || first_step(a, c) !== a[9]), clean = far.length ? await blamed(job, far, until) : undefined, cleared = [];
    if (clean) {
      const told = differ.filter(d => !far.includes(d) || clean.own.has(d[0]));
      cleared.push(...far.filter(d => clean.others.has(d[0])));
      if (!told.length && clean.open) unsure ??= OTHERS;
      differ.splice(0, differ.length, ...told.map(([i, a, c]) => [i, a, c, clean.own.has(i) ? clean.own.get(i) : first_step(a, c) === a[9] ? a[9] : undefined]));
    }
    if (!differ.length && others_too.length) {
      const b = await blamed(job, others_too, until);
      // Each of them can stand among the others only if both know the same parts.
      const own = others_too.filter(d => b.own.get(d[0]) >= 0);
      differ.push(...(job.session.alone ? own : job.placed ? await follows(job, own.slice(0, 50), b.own, until) : []).map(d => [...d, b.own.get(d[0])]));
      if (!differ.length && (b.own.size || b.open)) unsure ??= OTHERS;
      cleared.push(...others_too.filter(d => b.others.has(d[0])));
    }
    shared = cleared.length > 0;
    if (job.explain && shared && !differ.length && !unsure) {
      const known = job.explained ? await blamed({ ...job, mixed: job.explained }, cleared, until) : undefined;
      // Nothing that is only there now may do it by itself.
      const nothing = known?.others.size === cleared.length ? await blamed({ ...job, mixed: job.bare }, cleared.map(([i, a]) => [i, a, a]), until) : undefined;
      if (nothing?.others.size !== cleared.length) unsure = TOGETHER;
    }
  } else if (job.session) differ.push(...others_too.filter(d => d[2]));
  if (!differ.length) {
    if (stuck) throw new Refused("it waits for something that never comes");
    if (apart && job.gives.length && !job.hinted) return { hints: [...hints].slice(0, 12) };
    if (hidden) throw new Refused("it returns a function, or something else that cannot be compared");
    if (job.session && !job.only && runs < FEW && early >= FEW) unsure ??= OTHERS;
    if (unsure) throw Object.assign(new Refused(unsure), { seen: true, example: [OTHERS, TOGETHER].includes(unsure) ? witness() : undefined });
    for (const [why, times] of short) if (why !== LARGE && (why !== MANY || runs < FEW) || why === LARGE && times > runs) throw new Refused(why);
    if (near) throw new Refused(near);
    for (const { name, type } of job.contexts ?? []) if (!type) throw new Refused(`nothing says what \`${name.split(" ")[1]}\` may have in it`);
    if (job.session?.gone.length) throw new Refused(job.session.gone[0]);
    if (job.session && runs < FEW && first) throw new Refused(first);
    if (runs === 0 && !job.session || (slow || from < RUNS) && runs < FEW) throw new Refused("it takes too long");
    if (job.session && runs < FEW) throw new Refused(runs ? "it was hardly ever reached" : "no call that was tried came to it");
    if (threw === runs && !job.throws) throw new Refused("it threw for all arguments that were tried");
    if (silent) throw new Refused("it only leaves something behind for other functions");
    if (job.lists && old.not_listed() > runs / 2) throw new Refused("it asks a storage for names that are hardly ever tried, because all names in it are listed somewhere");
    if (lost) throw new Refused("what it gives uses something that is not there, or not yet");
    const given = old.tries();
    for (const [name, [good]] of given) if (good < 10) throw new Refused(job.session ? `what \`${name}\` gives threw nearly each time, or was hardly ever there` : name ? `\`${name.split("\n")[0].replace(/^\./, "")}\`${job.play === "page" ? "" : " of what it gives"} threw nearly each time, or was hardly ever there` : "the function that it gives threw nearly each time");
    if (given.length && job.play !== "page" && given.every(([, [, seen]]) => seen < 10)) throw new Refused("nothing that a caller can see depends on the functions that it gives");
    // Nobody has seen what ends that.
    if (job.session && (old.stuck() || now.stuck())) throw new Refused("it waits for something that never comes");
    if (job.session && !visible) throw new Refused("nothing that a caller can see depends on it");
    return { runs, threw, shared, example: shared ? witness() : undefined, left: [...left].sort(), constant: results.size === 1 && (job.session !== null || job.parameters.length > 0), met: [...new Set([...old.met(), ...now.met()])].map(m => JSON.parse(m)).filter(m => JSON.stringify(m) !== JSON.stringify(job.session?.id)) };
  }
  return { runs, threw, differ: differ.length, ...clearest(differ) };
}
