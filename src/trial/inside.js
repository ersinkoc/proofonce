// Runs inside of an empty context: makes arguments, calls the function, and writes down
// what came out. Nothing here can reach files, the network or the time of day.
(() => {
  // Stack traces lead to the functions outside.
  Object.defineProperty(Error, "prepareStackTrace", { value: undefined, writable: false, configurable: false });
  Object.defineProperty(Error, "stackTraceLimit", { value: 0, writable: false, configurable: false });
  Error.captureStackTrace = () => {};
  const RealDate = Date, NOW = 1767225600000;
  globalThis.Date = function Date(...a) { return new.target ? Reflect.construct(RealDate, a.length ? a : [NOW], new.target) : new RealDate(NOW).toString(); };
  Object.setPrototypeOf(Date, RealDate);
  Date.prototype = RealDate.prototype;
  Date.now = () => NOW;
  RealDate.prototype.constructor = Date;
  const Format = Intl.DateTimeFormat.prototype, format = Object.getOwnPropertyDescriptor(Format, "format").get, toParts = Format.formatToParts;
  Object.defineProperty(Format, "format", { configurable: true, get() { const f = format.call(this); return d => f(d === undefined ? NOW : d); } });
  Format.formatToParts = function formatToParts(d) { return toParts.call(this, d === undefined ? NOW : d); };
  globalThis.console = new Proxy({}, { get: () => () => {} });
  let seed, numbers, texts, some, calls, functions;
  const random = () => {
    seed = seed + 0x6D2B79F5 | 0;
    let t = Math.imul(seed ^ seed >>> 15, 1 | seed);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
  const below = n => Math.floor(random() * n);
  const pick = a => a[below(a.length)];
  const number = () => {
    const r = random();
    if (r < .45) return below(12) - 2;
    if (r < .7 && numbers.length) return pick(numbers) + pick([-1, 0, 0, 1]);
    if (r < .85) return below(2000) - 500;
    if (r < .95) return Math.round(random() * 1000) / 100;
    return pick([1e6, -1e6, .5, NOW]);
  };
  const WORDS = ["", "a", "b", "abc", "A b", " ", "x-y", "1", "42", "0", "-3", "3.5", "true", "2024-01-15", "2024-02-30T10:00:00Z", "#ff0000", "#0af", "a@b.co", "https://a.co/p?q=1", "Hello World", "äß", "a.b.c", "a,b", "<b>", "\n"];
  const text = () => {
    const r = random();
    if (r < .5 && texts.length) return r < .3 ? pick(texts) : r < .4 ? pick(texts) + pick(WORDS) : pick(WORDS) + pick(texts);
    return r < .6 ? pick(WORDS) + pick(WORDS) : pick(WORDS);
  };
  const many = (deep, n, make) => Array.from({ length: deep > 5 ? 0 : below(n) }, make);
  const make = (t, deep) => {
    switch (t.k) {
      case "number": return number();
      case "string": return text();
      case "boolean": return random() < .5;
      case "is": return t.v;
      case "null": return null;
      case "undefined": return undefined;
      case "bigint": return BigInt(below(100) - 20);
      case "any": {
        const r = random();
        if (r < .25) return number();
        if (r < .5) return text();
        if (r < .6) return random() < .5;
        if (r < .7) return r < .65 ? null : undefined;
        if (deep > 3) return 0;
        if (r < .85) return many(deep, 4, () => make(t, deep + 1));
        const o = {};
        for (let i = below(4); i > 0; i--) o[pick(["a", "b", "c", "id", "name", ...texts.slice(0, 6)])] = make(t, deep + 1);
        return o;
      }
      // The same kind of value wherever the type parameter is written.
      case "some": return some === 0 ? number() : some === 1 ? text() : { id: number(), name: text() };
      case "list": return many(deep, 6, () => make(t.of, deep + 1));
      case "tuple": return t.of.map(x => make(x, deep + 1));
      case "or": return make(pick(t.of), deep);
      case "object": {
        const o = {};
        for (const [name, field, optional] of t.fields) if (!optional || deep <= 5 && random() < .6) o[name] = make(field, deep + 1);
        return o;
      }
      case "record": {
        const o = {};
        for (let i = deep > 5 ? 0 : below(4); i > 0; i--) o[pick(["a", "b", "c", ...texts.slice(0, 8)])] = make(t.of, deep + 1);
        return o;
      }
      case "map": return new Map(many(deep, 5, () => [make(t.key, deep + 1), make(t.of, deep + 1)]));
      case "set": return new Set(many(deep, 5, () => make(t.of, deep + 1)));
      case "date": return new Date(NOW + Math.floor((random() - .5) * pick([1e5, 1e8, 1e10, 1e12])));
      case "regexp": return pick([/a/, /\d+/g, /^x/i]);
      case "error": return new Error(text());
      case "bytes": return Uint8Array.from({ length: below(8) }, () => below(256));
      case "promise": return Promise.resolve(make(t.of, deep + 1));
      case "function": {
        const start = below(1e9);
        // Gives the same for the same arguments.
        const f = (...a) => {
          const w = show(a);
          if (calls.length < 60) calls.push(w);
          let h = start;
          for (let i = 0; i < w.length; i++) h = Math.imul(h ^ w.charCodeAt(i), 16777619);
          const keep = seed;
          seed = h;
          const v = make(t.of, deep + 1);
          seed = keep;
          return v;
        };
        return f;
      }
    }
    throw new Error("kind " + t.k);
  };
  const word = name => /^[A-Za-z_$][\w$]*$/.test(name) ? name : "Object";
  const key = k => /^[A-Za-z_$][\w$]*$/.test(k) ? k : JSON.stringify(k);
  // As it could be written in the source. `functions` counts what cannot be compared.
  const show = (v, seen = []) => {
    if (typeof v === "string") return JSON.stringify(v);
    if (typeof v === "number") return Object.is(v, -0) ? "0" : String(v);
    if (typeof v === "bigint") return v + "n";
    if (typeof v === "function" || typeof v === "symbol") { functions++; return "a " + typeof v; }
    if (v === null || typeof v !== "object") return String(v);
    if (seen.includes(v)) return "itself";
    if (seen.length > 12) { functions++; return "..."; }
    const inside = [...seen, v], all = x => Array.from(x, y => show(y, inside)).join(", ");
    if (Array.isArray(v)) return `[${all(v)}]`;
    if (v instanceof RealDate) return `new Date(${isNaN(v) ? "NaN" : JSON.stringify(v)})`;
    if (v instanceof RegExp) return String(v);
    if (v instanceof Error) return `new ${word(v.name)}(${show(v.message, inside)})`;
    if (v instanceof Map) return `new Map([${all(v)}])`;
    if (v instanceof Set) return `new Set([${all(v)}])`;
    if (ArrayBuffer.isView(v) && v.length !== undefined) return `new ${word(v.constructor?.name)}([${Array.from(v).join(", ")}])`;
    if (v instanceof Promise || v instanceof WeakMap || v instanceof WeakSet || v instanceof ArrayBuffer) { functions++; return "..."; }
    // Private fields, getters of a class and what an iterator gives cannot be seen.
    const type = Object.getPrototypeOf(v);
    if (type !== null && type !== Object.prototype || Object.getOwnPropertySymbols(v).length) functions++;
    const fields = Object.keys(v).sort().filter(k => v[k] !== undefined).map(k => `${key(k)}: ${show(v[k], inside)}`);
    return fields.length ? `{ ${fields.join(", ")} }` : "{}";
  };
  const take = (job, i) => {
    seed = i * 7919 + 13; some = i % 3; calls = []; functions = 0;
    numbers = job.literals.filter(x => typeof x === "number");
    texts = job.literals.filter(x => typeof x === "string");
    const a = [];
    for (const p of job.parameters) {
      if (p.rest) { const l = make(p.type, 1); a.push(...Array.isArray(l) ? l : []); break; }
      a.push(p.optional && random() < .3 ? undefined : make(p.type, 0));
    }
    return a;
  };
  let out;
  globalThis.__run = (job, from, to) => {
    out = [];
    for (let i = from; i < to; i++) {
      const a = take(job, i), before = show(a), heard = calls;
      functions = 0;
      const end = (how, v) => {
        const result = how === "throws" || how === "rejects" ? "" : show(v), odd = functions, after = show(a);
        // What it returns, what it made of its arguments, and how it called those that are functions.
        out[i - from] = [how, result, after === before ? "" : after, heard.join("; "), odd];
      };
      let r;
      // Every run starts as if the file had just been loaded.
      try { r = globalThis.__load()(...a); } catch (e) {
        end(e instanceof ReferenceError ? "lost" : e instanceof RangeError && /call stack/.test(e.message) ? "endless" : "throws");
        continue;
      }
      if (r instanceof Promise) r.then(v => end("resolves", v), e => end(e instanceof ReferenceError ? "lost" : "rejects"));
      else end("returns", r);
    }
  };
  globalThis.__out = () => JSON.stringify(Array.from(out, x => x || ["waits", "", "", "", 0]));
  globalThis.__input = (job, i) => {
    const a = take(job, i), last = job.parameters.at(-1);
    const parts = a.slice(0, job.parameters.length - (last?.rest ? 1 : 0)).map((v, n) => `${job.parameters[n].name} = ${typeof v === "function" ? "a function" : show(v)}`);
    if (last?.rest) parts.push(`${last.name} = ${show(a.slice(job.parameters.length - 1))}`);
    return parts.join(", ");
  };
})();
