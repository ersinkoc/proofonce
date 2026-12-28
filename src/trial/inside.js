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
  let seed, numbers, texts, fields, some, calls, functions, looked, given, kinds, label, labels, origin, plainly = false;
  // Elements are written down as they are, and not drawn. Code that looks into one is found out.
  const elements = new WeakMap(), components = new WeakMap(), names = new WeakMap();
  const stop = () => { looked = true; throw new Error("it looks inside of an element"); };
  const closed = { get: (_, k) => k === "then" || k === Symbol.isConcatSpreadable ? undefined : stop(), has: stop, ownKeys: stop, getPrototypeOf: stop, getOwnPropertyDescriptor: stop, set: stop, defineProperty: stop, deleteProperty: stop, apply: stop, construct: stop, isExtensible: stop, preventExtensions: stop, setPrototypeOf: stop };
  // What is drawn: no `null` and `false`, lists and fragments without their borders, texts in one.
  const drawn = (all, out = []) => {
    for (const v of all) {
      const e = v !== null && typeof v === "object" ? elements.get(v) : undefined;
      if (v === null || v === undefined || typeof v === "boolean" || v === "") continue;
      if (Array.isArray(v)) drawn(v, out);
      else if (e && e.tag === null && !Object.keys(e.props).length) drawn(e.children, out);
      else if (typeof v === "string" || typeof v === "number" || typeof v === "bigint") {
        if (typeof out.at(-1) === "string") out[out.length - 1] += String(v);
        else out.push(String(v));
      } else out.push(v);
    }
    return out;
  };
  const LITERAL = /^(aria-|data-|(contentEditable|draggable|spellCheck|focusable|preserveAlpha|externalResourcesRequired|autoReverse)$)/;
  // These make a field one that React keeps, even as `false`.
  // Numbers without `px`.
  const UNITLESS = /^(--.*|animationIterationCount|aspectRatio|borderImage(Outset|Slice|Width)|box(Flex|FlexGroup|OrdinalGroup)|columnCount|columns|flex|flex(Grow|Positive|Shrink|Negative|Order)|grid(Area|Row|RowEnd|RowSpan|RowStart|Column|ColumnEnd|ColumnSpan|ColumnStart)|fontWeight|lineClamp|lineHeight|opacity|order|orphans|scale|tabSize|widows|zIndex|zoom|fillOpacity|floodOpacity|stopOpacity|stroke(Dasharray|Dashoffset|Miterlimit|Opacity|Width))$/;
  const css = (k, v) => typeof v !== "string" ? v : UNITLESS.test(k) || v === "0" ? number_or(v) : /^-?[\d.]+px$/.test(v) && String(parseFloat(v)) === v.slice(0, -2) ? parseFloat(v) : v;
  const KEPT = /^(checked|defaultChecked)$/;
  // Numbers and texts look the same on the page.
  const number_or = v => typeof v === "string" && String(+v) === v ? +v : v;
  const jsx = (tag, { children: own, ...props }, children) => {
    if (typeof tag === "string") {
      // What does not get into the page.
      for (const k of Object.keys(props)) if (props[k] === null || props[k] === false && !LITERAL.test(k) && !KEPT.test(k)) delete props[k];
        else if (LITERAL.test(k) && (props[k] === "true" || props[k] === "false")) props[k] = props[k] === "true";
        else props[k] = number_or(props[k]);
      const style = props.style;
      if (style !== null && typeof style === "object" && !elements.has(style) && Object.getPrototypeOf(style) === Object.prototype) {
        const kept = Object.entries(style).filter(([, v]) => v !== undefined && v !== null && typeof v !== "boolean" && v !== "").map(([k, v]) => [k, css(k, v)]);
        props.style = kept.length ? Object.fromEntries(kept) : undefined;
      }
      if (typeof props.className === "string") props.className = props.className.trim().split(/\s+/).join(" ") || undefined;
    }
    if (props.key !== undefined) props.key = number_or(props.key);
    const e = new Proxy({}, closed), raw = children.length ? children : [own];
    // A component may do something with `true`, and tell a number from a text.
    const only = raw.length === 1 && typeof tag !== "string" && tag !== null ? raw[0] : undefined;
    elements.set(e, { tag, props, children: only === true ? [true] : drawn(raw), number: typeof only === "number" });
    return e;
  };
  Object.defineProperty(globalThis, "__jsx", { value: jsx });
  const element = (e, inside) => {
    const { tag, props, children } = e;
    let name = tag;
    kinds += e.number ? "n" : ".";
    // `margin` and `marginTop`: the last one wins.
    const style = typeof tag === "string" && props.style !== null && typeof props.style === "object" && !elements.has(props.style) ? Object.keys(props.style) : [];
    kinds += style.filter(k => style.some(o => o !== k && (o.startsWith(k) || k.startsWith(o)))).join();
    if (tag === null) name = "Fragment";
    else if (Array.isArray(tag)) name = tag[0];
    else if (typeof tag !== "string") name = components.get(tag) ?? (functions++, "Component");
    const all = Object.keys(props).sort().filter(k => props[k] !== undefined).map(k => props[k] === true ? ` ${k}` : typeof props[k] === "string" && !/["\\\n&]/.test(props[k]) ? ` ${k}="${props[k]}"` : ` ${k}={${show(props[k], inside)}}`).join("");
    return children.length ? `<${name}${all}>${children.map(c => piece(c, inside)).join("")}</${name}>` : `<${name}${all} />`;
  };
  const piece = (c, inside) => typeof c === "string" ? /^[^\s<>{}&"]([^<>{}&"\n]*[^\s<>{}&"])?$/.test(c) ? c : `{${JSON.stringify(c)}}` : elements.has(c) ? show(c, inside) : `{${show(c, inside)}}`;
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
        // Those that the code asks for.
        if (deep < 3) for (const name of fields) if (random() < .4) o[name] = make(t, deep + 1);
        return o;
      }
      // The same kind of value wherever the type parameter is written.
      case "some": return some === 0 ? number() : some === 1 ? text() : { id: number(), name: text() };
      case "list": return many(deep, 6, () => make(t.of, deep + 1));
      case "tuple": return t.of.map(x => make(x, deep + 1));
      case "or": return make(pick(t.of), deep);
      case "object": {
        const o = {};
        for (const [name, field, optional] of t.fields) if (field.k === "more") {
          for (const name of fields) if (!t.fields.some(f => f[0] === name) && !field.not?.includes(name) && random() < .3) { label = name; o[name] = /^on[A-Z]/.test(name) ? make({ k: "function", of: { k: "undefined" } }, deep + 1) : random() < .6 ? text() : number(); }
        } else if (!optional || deep <= 5 && random() < .6) { label = name; o[name] = make(field, deep + 1); }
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
      case "node": {
        const r = random();
        return r < .4 ? text() : r < .5 ? number() : r < .6 ? null : r < .9 ? jsx("i", {}, [text()]) : [jsx("i", {}, [text()]), text()];
      }
      case "element": return jsx("i", {}, [text()]);
      case "component": {
        const c = new Proxy(function () {}, closed);
        components.set(c, `Given${++given}`);
        return c;
      }
      case "function": {
        const start = below(1e9);
        const full = origin === undefined ? label : label === "" ? origin : `${origin}.${label}`;
        const name = labels[full] ? `${full}#${++labels[full]}` : (labels[full] = 1, full);
        // Gives the same for the same arguments.
        const f = (...a) => {
          const w = show(a);
          const call = `${name}(${w.slice(1, -1)})`;
          if (calls.length < 60) calls.push(call);
          let h = start;
          for (let i = 0; i < w.length; i++) h = Math.imul(h ^ w.charCodeAt(i), 16777619);
          const keep = [seed, label, labels, origin];
          // What a function gives is called after the call.
          [seed, label, labels, origin] = [h, "", Object.create(null), call];
          const v = make(t.of, deep + 1);
          [seed, label, labels, origin] = keep;
          return v;
        };
        names.set(f, name);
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
    if (typeof v === "function" && components.has(v)) return components.get(v);
    if (typeof v === "function" && names.has(v)) return plainly ? "a function" : names.get(v);
    if (typeof v === "function" || typeof v === "symbol") { functions++; return "a " + typeof v; }
    if (v === null || typeof v !== "object") return String(v);
    if (seen.includes(v)) return "itself";
    if (seen.length > 12) { functions++; return "..."; }
    if (elements.has(v)) return element(elements.get(v), seen);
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
    seed = i * 7919 + 13; some = i % 3; calls = []; functions = 0; looked = false; given = 0; kinds = ""; labels = Object.create(null); origin = undefined;
    numbers = job.literals.filter(x => typeof x === "number");
    texts = job.literals.filter(x => typeof x === "string");
    fields = job.fields;
    const a = [];
    for (const p of job.parameters) {
      label = p.name;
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
        if (looked) how = "looks";
        kinds = "";
        // `null`, `false` and a fragment around it may count for whoever uses this, but not on a page.
        const some = how === "returns" || how === "resolves", object = v !== null && typeof v === "object" && !Array.isArray(v) && !elements.has(v);
        const loose = some && job.draws && !(job.draws === 1 && object), result = !some ? "" : loose ? (job.draws === 1 && v === true ? "true" : drawn([v]).map(c => piece(c, [])).join("") || "nothing") : show(v), parts = kinds + (v === true ? "t" : ""), count = functions;
        const plain = loose && job.draws === 1 ? show(v) : undefined;
        functions = count;
        const odd = functions, after = show(a);
        // What it returns, what it made of its arguments, and how it called those that are functions.
        out[i - from] = [how, result, after === before ? "" : after, heard, odd, parts, plain];
      };
      let r;
      // Every run starts as if the file had just been loaded.
      try { r = globalThis.__load()(...a); } catch (e) {
        end(e instanceof ReferenceError ? "lost" : e instanceof RangeError && /call stack/.test(e.message) ? "endless" : "throws");
        continue;
      }
      if (!elements.has(r) && r instanceof Promise) r.then(v => end("resolves", v), e => end(e instanceof ReferenceError ? "lost" : "rejects"));
      else end("returns", r);
    }
  };
  globalThis.__out = () => JSON.stringify(Array.from(out, x => x || ["waits", "", "", [], 0, ""]));
  globalThis.__input = (job, i) => {
    const a = take(job, i), last = job.parameters.at(-1);
    plainly = true;
    const parts = a.slice(0, job.parameters.length - (last?.rest ? 1 : 0)).map((v, n) => `${job.parameters[n].name} = ${typeof v === "function" ? "a function" : show(v)}`);
    if (last?.rest) parts.push(`${last.name} = ${show(a.slice(job.parameters.length - 1))}`);
    plainly = false;
    return parts.join(", ");
  };
})();
