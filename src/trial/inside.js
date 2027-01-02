// Runs inside of an empty context: makes arguments, calls the function, and writes down
// what came out. Nothing here can reach files, the network or the time of day.
(() => {
  // Code may have a name for it that ends a run.
  const world = globalThis;
  // Stack traces lead to the functions outside.
  Object.defineProperty(Error, "prepareStackTrace", { value: undefined, writable: false, configurable: false });
  Object.defineProperty(Error, "stackTraceLimit", { value: 0, writable: false, configurable: false });
  Error.captureStackTrace = () => {};
  const RealDate = Date, NOW = 1767225600000;
  // How many milliseconds have passed, and what goes off later.
  let clock = 0, timers = [], order = 0, gone = 0, said_at = 0, took = "", over = false, ending, since = 0;
  const time = () => NOW + clock;
  globalThis.Date = function Date(...a) { return new.target ? Reflect.construct(RealDate, a.length ? a : [time()], new.target) : new RealDate(time()).toString(); };
  Object.setPrototypeOf(Date, RealDate);
  Date.prototype = RealDate.prototype;
  Date.now = () => time();
  RealDate.prototype.constructor = Date;
  const Format = Intl.DateTimeFormat.prototype, format = Object.getOwnPropertyDescriptor(Format, "format").get, toParts = Format.formatToParts;
  Object.defineProperty(Format, "format", { configurable: true, get() { const f = format.call(this); return d => f(d === undefined ? time() : d); } });
  Format.formatToParts = function formatToParts(d) { return toParts.call(this, d === undefined ? time() : d); };
  globalThis.console = new Proxy({}, { get: () => () => {} });
  let seed, numbers, texts, told, counted, fields, some, calls, functions, looked, given, kinds, lists, merged, merges, bare, within = false, label, labels, origin, plainly = false, marked = false, ended, largest, types = {}, opened, pool, quiet = 0, asks, run, dice, dice0, failing = false;
  // Elements are written down as they are, and not drawn. Code that looks into one is found out.
  const elements = new WeakMap(), components = new WeakMap(), names = new WeakMap();
  const stop = () => { looked = true; throw new Error("it looks inside of an element"); };
  // What is said about one that is only known by its name.
  const component = name => {
    let c = known.get(name);
    if (!c) {
      c = new Proxy(function () {}, closed);
      components.set(c, name);
      known.set(name, c);
    }
    return c;
  };
  const known = new Map();
  // `Slot`, of which only `Slot.Root` and the like are used.
  const holder = parts => new Proxy(Object.freeze({}), { ...closed, get: (_, k) => Object.hasOwn(parts, k) ? parts[k] : stop() });
  // A value of a package that is only handed on, or the address of a picture. Whoever looks at
  // it is found out.
  const things = new Map();
  Object.defineProperty(globalThis, "__thing", { value: name => {
    if (!things.has(name)) { const p = new Proxy({}, guard(`it looks at \`${name}\``)); beyond.set(p, name); things.set(name, p); }
    return things.get(name);
  } });
  // The classes of a CSS module are called after the file. One that is only looked up, as in
  // `styles[size]`, may not be there.
  Object.defineProperty(globalThis, "__styles", { value: file => {
    const other = () => never(`it looks at all classes of \`${file}.module\``), p = new Proxy({}, { ...Object.fromEntries(Object.keys(closed).map(k => [k, other])), get: (_, k) => typeof k !== "string" || k === "then" ? undefined : job?.styled?.[file]?.includes(k) || hash(`${file} ${k}`, run + 17) % 5 ? `${file}_${k}` : undefined });
    beyond.set(p, `${file}.module`);
    return p;
  } });
  // For an object that cannot be made, or would be too large. It can be handed on and told
  // from others, but a run that looks at it is of no use.
  const beyond = new WeakMap(), guards = Object.create(null);
  const guard = why => {
    const stop = () => { ended = why; throw new Error("not made"); };
    return { ...Object.fromEntries(Object.keys(closed).map(k => [k, stop])), get: (_, k) => k === "then" ? undefined : stop() };
  };
  const deeper = (why, name, group = /^(EventTarget|Node|Element|(HTML|SVG)\w*Element)$/.test(name) ? "dom" : name) => {
    // Now and then the same one again.
    if (name && pool[group]?.length && random() < .3) return pick(pool[group]);
    const p = new Proxy({}, guards[why] ??= guard(why));
    beyond.set(p, name ? `${name}(${named()})` : "...");
    if (name) (pool[group] ??= []).push(p);
    return p;
  };
  // What a browser keeps, with something in it that is the same for both versions. Whoever puts
  // something there gets it back. What counts is what is in there when something else is asked,
  // when time passes and at the end, not how it came there.
  let changes = new Map(), changed_in, lists_all = false, own_json = [], own_words = [], not_listed = 0;
  const settled = [];
  const flush = () => {
    if (!changes.size) return;
    const all = [...changes.values()].sort(), into = changed_in;
    changes = new Map();
    settled.forEach(f => f());
    for (const c of all) note(into, c);
  };
  Object.defineProperty(globalThis, "__lists", { value: () => lists_all });
  // In how many runs somebody asked for one that is not among those that are listed.
  Object.defineProperty(globalThis, "__not_listed", { value: () => not_listed });
  // Calls are written down up to some number, and then counted. Gives where it stands.
  const MOST = 300;
  const note = (into, call) => {
    if (changes.size && into === changed_in) flush();
    // When it is asked counts as well, if time has passed.
    if (into === calls && clock !== said_at && !overlapping) { said_at = clock; note(into, `after ${clock} ms`); }
    if (into.length < MOST) return into.push(call) - 1;
    into.more = (into.more ?? 0) + 1;
    // A number for all of them, so that no change among them is missed.
    into.sum = hash(call, into.sum ?? 1);
    into[MOST] = `${into.more} more (all in one number: ${into.sum}), the last of them ${call}`;
    return -1;
  };
  const hash = (w, h) => {
    for (let i = 0; i < w.length; i++) h = Math.imul(h ^ w.charCodeAt(i), 16777619);
    return (h ^ h >>> 15) >>> 0;
  };
  // An error with something that the code may look for, and how it is written.
  const failure = h => {
    const pick = (type, h) => { const all = [undefined, ...job.literals.filter(x => typeof x === type)]; return all[h % all.length]; };
    const t = pick("string", h >>> 3), other = h >>> 9 & 1 ? pick("string", h >>> 11) : t, n = pick("number", h >>> 7), e = new Error(t ?? "failed");
    if (t !== undefined) e.name = t;
    if (other !== undefined) e.code = other;
    if (n !== undefined) e.status = e.statusCode = n;
    if (n !== undefined || t !== undefined) e.response = { status: n ?? 500, data: { message: t ?? "refused", error: other ?? "not done", code: other } };
    const said = [...new Set([t, other])].filter(x => x !== undefined).map(x => JSON.stringify(x)).concat(n ?? []).join(" and ");
    return [e, `\uFDD7${said && ` with ${said}`}`];
  };
  // In which run, and which call, so that it can be said if nobody takes care of it.
  const failures = new WeakMap(), of_failure = failures.get.bind(failures);
  Object.defineProperty(globalThis, "__whose", { value: e => typeof e === "object" && e !== null ? of_failure(e) ?? "" : "" });
  const rejection = (e, call) => { failures.set(e, `${run} ${call}`); return Promise.reject(e); };
  const rejected = new WeakMap();
  // Something from outside, as `fetch` or a function of a package. It is only written down
  // what it is asked, and nobody may look at what it gives.
  const outside = ([from, name]) => {
    const way = path => new Proxy(function () {}, {
      ...closed,
      // `window.fetch` is `fetch`, and `dates.format` is `format` of that package.
      get: (_, k) => typeof k !== "string" ? stop() : path === "" && from === "" && name === "window" && Object.hasOwn(kept_there, k) ? kept_there[k] : path === "" && (name === "*" || from === "" && name === "window") ? outside([from, k]) : way(`${path}.${k}`),
      apply(_, self, args) {
        const had = marked;
        marked = true;
        const call = `\uFDD4${JSON.stringify([from, name, 1])}\uFDD5${path}(${show(args).slice(1, -1)})`;
        marked = had;
        // The same call may give something else the next time, or not fail again.
        const times = (asks.get(call) ?? 0) + 1, h = hash(call, dice0 + times), bad = failing && h % 2 === 0;
        asks.set(call, times);
        // Either at once, if something may catch that, or as a promise that is rejected, which
        // only those see who wait for it.
        const now = bad && job.fails > 1 && h % 4 === 0;
        const [e, how] = bad ? failure(h) : [], shown = how && call + how + (now ? "\uFDDA" : "");
        note(calls, shown ?? call);
        if (now) throw e;
        const why = `it looks at what \`${name === "default" ? from : name}\` gives`, all = guards[why] ??= guard(why);
        const q = bad && rejection(e, shown);
        const p = new Proxy({}, bad ? { ...all, get: (_, k) => k === "then" ? (yes, no) => q.then(yes, no) : all.get(_, k) } : all);
        if (bad) rejected.set(p, q);
        beyond.set(p, call + (times > 1 ? `\uFDD6${times}` : ""));
        return p;
      },
    });
    return way("");
  };
  Object.defineProperty(globalThis, "__outside", { value: outside });
  // Names that nothing is known about, as `process`. Whoever comes to one of them has come to
  // an end, also with `typeof`, or if the error is caught.
  const closed_names = new Set(), reasons = new Set();
  // Whether it was something that went on after the call.
  let late = false, came = 0;
  const never = why => { reasons.add(why); ended = why; came++; late ||= !sessions.is_busy(); throw new Error("not made"); };
  Object.defineProperty(globalThis, "__never", { value: never });
  Object.defineProperty(globalThis, "__far", { value: names => {
    for (const name in names) if (!closed_names.has(name)) {
      closed_names.add(name);
      Object.defineProperty(world, name, { get: () => never(names[name]), set: () => never(names[name]) });
    }
  } });
  // What was missing while all of it was loaded.
  Object.defineProperty(globalThis, "__missed", { value: () => { const why = reasons.has(ended) ? ended : ""; ended = undefined; return why; } });
  // Timers go off when time passes, one by one. What they give can be kept, stopped and
  // asked for what Node has, but its number is not known.
  const MANY = "it sets too many timers", kept = f => function () { f(this); return this; };
  const known_timers = new WeakMap(), of_handle = h => (typeof h === "object" && h !== null ? known_timers.get(h) : undefined) ?? {};
  const queue = t => { timers = timers.filter(o => o !== t); t.at = clock + t.ms; t.n = ++order; timers.push(t); };
  const handle = Object.freeze({
    ref: kept(h => { of_handle(h).loose = false; }), unref: kept(h => { of_handle(h).loose = true; }), hasRef() { return !of_handle(this).loose; }, close: kept(h => clear(h)),
    // One that has gone off starts again, but none that was stopped.
    refresh: kept(h => { const t = of_handle(h); if (t.f && !t.stopped) queue(t); }),
    [Symbol.toPrimitive]: () => never("it looks at the number of a timer"),
  });
  const clear = h => { const t = of_handle(h); t.stopped = true; timers = timers.filter(o => o !== t); };
  const later = (f, ms, args, every) => {
    const t = { f, ms, args, every, handle: Object.create(handle) };
    queue(t);
    known_timers.set(t.handle, t);
    beyond.set(t.handle, "a timer");
    return t.handle;
  };
  // Time that passes between two calls: all that is to go off until then comes first.
  const passes = (f, ms) => { known_timers.get(later(f, ms, [], false)).last = true; };
  const timer = (every, soon) => (f, ...rest) => {
    if (typeof f !== "function") throw new TypeError("The \"callback\" argument must be of type function.");
    const ms = soon ? 0 : +rest.shift();
    return later(f, soon ? 0 : ms >= 1 && ms <= 2147483647 ? Math.trunc(ms) : 1, rest, every);
  };
  for (const [name, value] of Object.entries({
    setTimeout: timer(false), setInterval: timer(true), setImmediate: timer(false, true), clearTimeout: clear, clearInterval: clear, clearImmediate: clear,
    // The next picture, sixty times in a second. It is known by its number.
    requestAnimationFrame: f => {
      if (typeof f !== "function") throw new TypeError("parameter 1 is not of type 'Function'");
      const h = later(() => f(clock + 5000.5), 16 - clock % 16, [], false), n = ++frame;
      frames.set(n, h);
      return n;
    },
    cancelAnimationFrame: n => { if (frames.has(n)) clear(frames.get(n)); },
    queueMicrotask: f => { Promise.resolve().then(() => go_off({ f, args: [] })); },
  })) Object.defineProperty(world, name, { value, configurable: true });
  let frame = 0;
  // Calls of an object that overlap, and how long it takes then what others promise.
  let overlapping = false, promised = 0, takes = new Map(), lasts = 0;
  // Answers come one by one, first those for the call that somebody waits for. So it does not
  // count how often a call asks for something, or whether it asks for two things at once. Only
  // for code with timers they take their time in half of these runs.
  let in_turn = false, turn = -1, at_once = false, to_come = [];
  const in_time = (go, ms) => { if (!in_turn) later(go, ms, [], false); else if (at_once) later(go, 0, [], false); else to_come.push({ turn, go }); };
  const bring = (whose, is_done) => new Promise(done => { passes(done, 0); }).then(() => {
    if (is_done()) return;
    if (!to_come.length) { at_once = true; return; }
    // If nobody waits for any of them, it is the oldest or the newest call.
    const own = to_come.some(x => x.turn === whose) ? whose : (run >> 3) % 2 ? Math.max(...to_come.map(x => x.turn)) : to_come[0].turn;
    const [x] = to_come.splice(to_come.findIndex(x => x.turn === own), 1);
    turn = x.turn;
    x.go();
    return bring(whose, is_done);
  });
  const took_so_long = (call, ms) => { if (!in_turn && !takes.has(call)) takes.set(call, [recent?.steps?.length ?? 0, ms]); };
  const LATE = [7, 40, 170, 900];
  const frames = new Map();
  const go_off = t => {
    try { t.f.apply(t.handle, t.args); } catch (e) { if (ended === undefined && !looked) note(calls, "an error that nobody catches"); }
  };
  // Lets the next one go off. `true` if there may be more.
  Object.defineProperty(world, "__tick", { value: () => {
    if (job.session ? !recent || recent.done_with : ending === null) return false;
    const next = timers.reduce((a, b) => !a || b.at < a.at || b.at === a.at && (!b.last === !a.last ? b.n < a.n : a.last) ? b : a, undefined);
    // Some time after the end is looked at as well.
    const until = [1000, 100000, 1e7, 3e9, 30, 1000, 100000, 3e9][run % 8];
    if (!next || ending && next.at - since > until || ++gone > (ending ? 200 : 1000)) {
      if (gone > (ending ? 200 : 1000)) over = true;
      if (over && job.session) recent.over = true;
      else if (over) { out[begun[0]] = ["cut", MANY, "", [], 0, ""]; waiting = []; ending = null; return false; }
      else if (next && out[begun[0]]?.length > 8) out[begun[0]][15] = until;
      ending?.();
      ending = null;
      return false;
    }
    if (next.at > clock) flush();
    clock = Math.max(clock, next.at);
    timers = timers.filter(t => t !== next);
    go_off(next);
    // It may have been stopped, or started again.
    if (next.every && !next.stopped && !timers.includes(next)) queue(next);
    return true;
  } });
  // The same numbers in both versions, in the order in which they are asked for.
  Math.random = () => {
    dice = Math.imul(dice ^ dice >>> 15, 0x2C1B3C6D) + 0x9E3779B9 | 0;
    return ((dice ^ dice >>> 13) >>> 0) / 4294967296;
  };
  // A field with something that cannot be made. Whoever reads it is noticed.
  const unread = Object.freeze({});
  const closed_field = (o, name, why) => Object.defineProperty(o, name, {
    enumerable: true, configurable: true,
    get() { if (quiet) return unread; ended = why; throw new Error("not made"); },
    set(value) { Object.defineProperty(o, name, { value, enumerable: true, configurable: true, writable: true }); },
  });
  // What something is called by where it stands, as in `item.save` or `item.save#2`.
  const named = () => {
    const full = origin === undefined ? label : label === "" ? origin : `${origin}.${label}`;
    return labels[full] ? `${full}#${++labels[full]}` : (labels[full] = 1, full);
  };
  const closed = { get: (_, k) => k === "then" || k === Symbol.isConcatSpreadable ? undefined : stop(), has: stop, ownKeys: stop, getPrototypeOf: stop, getOwnPropertyDescriptor: stop, set: stop, defineProperty: stop, deleteProperty: stop, apply: stop, construct: stop, isExtensible: stop, preventExtensions: stop, setPrototypeOf: stop };
  // Marks around numbers in a text, and around the names of functions. Nobody writes these.
  const mark = name => marked ? `\uFDD2${name}\uFDD3` : name || "a function";
  const unmarked = (text, f) => text.replace(/\uFDD4([^\uFDD5]*)\uFDD5/g, (_, id) => { const [from, name] = JSON.parse(id); return name === "default" ? from : name; }).replace(/\uFDD6/g, "#").replace(/\uFDD2([^]*?)\uFDD3/g, (_, name) => f ?? (name || "a function"));
  // What is drawn: no `null` and `false`, lists and fragments without their borders, texts in one.
  const drawn = (all, out = []) => {
    for (const v of all) {
      const e = v !== null && typeof v === "object" ? elements.get(v) : undefined;
      if (v === null || v === undefined || typeof v === "boolean" || v === "") continue;
      if (Array.isArray(v)) drawn(v, out);
      else if (e && e.tag === null && !Object.keys(e.props).length) drawn(e.children, out);
      else if (typeof v === "string" || typeof v === "number" || typeof v === "bigint") {
        const s = typeof v === "number" ? `\uFDD0${v}\uFDD1` : String(v);
        if (typeof out.at(-1) === "string") out[out.length - 1] += s;
        else out.push(s);
      } else out.push(v);
    }
    return out;
  };
  const LITERAL = /^(aria-|data-|(contentEditable|draggable|spellCheck|focusable|preserveAlpha|externalResourcesRequired|autoReverse)$)/;
  // These make a field one that React keeps, even as `false`.
  // Numbers without `px`.
  const UNITLESS = /^(--.*|animationIterationCount|aspectRatio|borderImage(Outset|Slice|Width)|box(Flex|FlexGroup|OrdinalGroup)|columnCount|columns|flex|flex(Grow|Positive|Shrink|Negative|Order)|grid(Area|Row|RowEnd|RowSpan|RowStart|Column|ColumnEnd|ColumnSpan|ColumnStart)|fontWeight|lineClamp|lineHeight|opacity|order|orphans|scale|tabSize|widows|zIndex|zoom|fillOpacity|floodOpacity|stopOpacity|stroke(Dasharray|Dashoffset|Miterlimit|Opacity|Width))$/;
  // The names that browsers put in front change nothing about that.
  const short = k => k.replace(/^(Webkit|Moz|ms|O)([A-Z])/, (_, own, c) => c.toLowerCase());
  // Of `border` and `borderTopColor`: which box, which sides, and what about them.
  const box = k => /^(margin|padding|border|inset|scrollMargin|scrollPadding)((?:Top|Right|Bottom|Left|Inline|Block)?)(?:Start|End)?((?:Width|Style|Color)?)$/.exec(k) ?? (/^(top|right|bottom|left)$/.test(k) ? [k, "inset", k[0].toUpperCase() + k.slice(1), ""] : null);
  const FAMILIES = [/^(font|lineHeight)/, /^(gap|rowGap|columnGap)$/, /^(place|align|justify)(Items|Content|Self)$/, /^grid(Area|Row|Column)/, /^column(s|Count|Width)$/, /^flex(Flow|Direction|Wrap)$/, /^border.*Radius$/, /^(width|height|inlineSize|blockSize)$/, /^(min|max)(Width|Height|InlineSize|BlockSize)$/];
  // Whether both say something about the same, so that the last one wins.
  const meet = (a, b) => {
    [a, b] = [short(a), short(b)];
    if (a === "all" || b === "all" || a.startsWith(b) || b.startsWith(a)) return true;
    const x = box(a), y = box(b), written = s => /^(Inline|Block)$/.test(s);
    if (x && y) return x[1] === y[1] && (x[2] === "" || y[2] === "" || x[2] === y[2] || written(x[2]) !== written(y[2])) && (x[3] === "" || y[3] === "" || x[3] === y[3]);
    return FAMILIES.some(f => f.test(a) && f.test(b));
  };
  const css = (k, v) => typeof v !== "string" ? v : UNITLESS.test(short(k)) || v === "0" ? number_or(v) : /^-?[\d.]+px$/.test(v) && String(parseFloat(v)) === v.slice(0, -2) ? parseFloat(v) : v;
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
  Object.defineProperty(globalThis, "__component", { value: component });
  Object.defineProperty(globalThis, "__holder", { value: holder });
  const storage = name => {
    const id = `\uFDD4${JSON.stringify(["", name, 1])}\uFDD5`;
    let all = new Map(), begun_with = new Map(), cleared = false, api = {}, names, mine, missed = false;
    // Names that are in there as far as somebody can know who asks for all of them.
    const some = () => {
      if (mine) return mine;
      // Also those that are made of what was given, as `user/${id}/name`.
      const parts = texts.slice(0, 60), starts = ["", ...parts.filter(t => /[:._/-]$/.test(t)).slice(0, 6)], ends = ["", ...parts.filter(t => /^[:._/-]/.test(t)).slice(0, 4)];
      return mine = new Set([...always(), ...own_words.flatMap(w => starts.flatMap(s => ends.map(e => s + w + e)))]);
    };
    const always = () => names ??= new Set(["a", ...[...texts].sort((a, b) => /[:._/-]$/.test(b) - /[:._/-]$/.test(a)).slice(0, 60).flatMap(t => [t, `${t}a`, `${t}b1`])]);
    const value = k => {
      if (!job || cleared || job.lists && !some().has(k)) return null;
      const had = [seed, label, labels, origin, largest, recalled];
      [seed, label, labels, origin, recalled] = [hash(`${name} ${k}`, run + 7), "", Object.create(null), undefined, null];
      const r = random(), v = r < .35 ? null : r < .5 || r < .65 && !own_json.length ? JSON.stringify(make({ k: "any" }, 0)) ?? null : r < .65 ? pick([() => pick(own_json), () => `[${pick(own_json)}]`, () => `[${pick(own_json)},${pick(own_json)}]`])() : text();
      [seed, label, labels, origin, largest, recalled] = had;
      return v;
    };
    const first = (k, reads) => {
      if (all.has(k)) return;
      const v = value(k);
      if (reads && job?.lists && !cleared && !missed && !some().has(k)) { missed = true; not_listed++; }
      all.set(k, v);
      begun_with.set(k, v);
      // What was found there belongs to what was given.
      if (reads && calls) (calls.reads ??= new Map()).set(`${name} ${k}`, [name, k, v]);
    };
    const change = (k, v) => {
      first(k);
      all.set(k, v);
      if (!calls) return;
      changed_in = calls;
      if (begun_with.get(k) === v) changes.delete(`${name} ${k}`);
      else changes.set(`${name} ${k}`, v === null ? `${id}.removeItem(${JSON.stringify(k)})` : `${id}.setItem(${JSON.stringify(k)}, ${JSON.stringify(v)})`);
    };
    const names_in = () => {
      lists_all = true;
      if (job) some().forEach(k => first(k, true));
      return [...all.keys()].filter(k => all.get(k) !== null).sort();
    };
    const renew = () => { api = {
      getItem(k) { k = String(k); first(k, true); return all.get(k); },
      setItem(k, v) {
        [k, v] = [String(k), String(v)];
        const call = `${id}.setItem(${JSON.stringify(k)}, ${JSON.stringify(v)})`, times = (asks?.get(call) ?? 0) + 1, h = hash(call, dice0 + times);
        asks?.set(call, times);
        first(k);
        // It may be full, which is thrown at once. What comes of that is compared, and not that.
        if (failing && job.fails > 1 && h % 4 === 0 && all.get(k) !== v) { const [e, how] = failure(h); (calls.full ??= []).push(call + how); throw e; }
        change(k, v);
      },
      removeItem(k) { change(String(k), null); },
      clear() {
        if (job?.lists) some().forEach(k => first(k));
        for (const k of [...all.keys()]) change(k, null);
        if (!job?.lists && !cleared && calls) { for (const k of all.keys()) changes.delete(`${name} ${k}`); changes.set(name, `${id}.clear()`); begun_with = new Map(all); changed_in = calls; cleared = true; }
      },
      key: n => names_in()[n] ?? null,
      get length() { return names_in().length; },
    }; };
    settled.push(() => { begun_with = new Map(all); });
    renew();
    const whole = () => never(`it uses \`${name}\` in another way`);
    const at = k => typeof k === "string" && names_in().includes(k) ? { value: all.get(k), writable: true, enumerable: true, configurable: true } : undefined;
    const p = new Proxy({}, { get: (_, k) => typeof k !== "string" || k === "then" ? undefined : k in api ? api[k] : at(k)?.value, has: (_, k) => k in api || at(k) !== undefined, ownKeys: names_in, getOwnPropertyDescriptor: (_, k) => at(k), set: (_, k, v) => { api.setItem(k, v); return true; }, deleteProperty: (_, k) => { api.removeItem(k); return true; }, defineProperty: whole, getPrototypeOf: () => api });
    beyond.set(p, name);
    return [p, () => { all = new Map(); begun_with = new Map(); cleared = missed = false; mine = undefined; renew(); }];
  };
  const [for_long, empty_local] = storage("localStorage"), [for_now, empty_session] = storage("sessionStorage");
  // Each has numbers of its own, so that it does not matter which one is asked first.
  const sequence = salt => {
    let s = 0;
    return { again() { s = hash(salt, run + 11); }, next() { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return (t ^ t >>> 14) >>> 0; } };
  };
  const for_ids = sequence("ids"), for_bytes = sequence("bytes");
  const hex = n => Array.from({ length: n }, () => (for_ids.next() % 16).toString(16)).join("");
  let own_parts;
  const with_rest = name => new Proxy({}, { ...closed, get: (_, k) => typeof k !== "string" || k === "then" ? undefined : Object.hasOwn(own_parts[name], k) ? own_parts[name][k] : outside(["", name])[k] });
  const kept_there = { localStorage: for_long, sessionStorage: for_now, performance: with_rest("performance"), crypto: with_rest("crypto") };
  const renew_browser = () => {
    empty_local(); empty_session(); for_ids.again(); for_bytes.again();
    own_parts = {
      performance: { now: () => clock + 5000.5 },
      crypto: {
        randomUUID: () => `${hex(8)}-${hex(4)}-4${hex(3)}-${"89ab"[for_ids.next() % 4]}${hex(3)}-${hex(12)}`,
        getRandomValues(a) { const big = typeof a[0] === "bigint"; for (let i = 0; i < a.length; i++) a[i] = big ? BigInt(for_bytes.next()) << 32n | BigInt(for_bytes.next()) : for_bytes.next(); return a; },
      },
    };
  };
  // What stands behind the `?` of an address, as a browser has it.
  const word_of = t => String(t).toWellFormed(), queries = new WeakSet(), said_as = t => encodeURIComponent(word_of(t)).replace(/%20/g, "+").replace(/[!'()~]/g, c => `%${c.charCodeAt(0).toString(16).toUpperCase()}`);
  const read_as = t => t.replace(/\+/g, " ").toWellFormed().replace(/(?:%[0-9a-f]{2})+/gi, all => {
    const bytes = all.slice(1).split("%").map(x => parseInt(x, 16));
    let out = "";
    for (let i = 0; i < bytes.length;) {
      const b = bytes[i++], more = b < 0x80 ? 0 : b >= 0xC2 && b < 0xE0 ? 1 : b >= 0xE0 && b < 0xF0 ? 2 : b >= 0xF0 && b < 0xF5 ? 3 : -1;
      let code = more <= 0 ? b : b & 0x3F >> more, n = 0;
      for (let from = b === 0xE0 ? 0xA0 : b === 0xF0 ? 0x90 : 0x80, to = b === 0xED ? 0x9F : b === 0xF4 ? 0x8F : 0xBF; n < more && bytes[i] >= from && bytes[i] <= to; [from, to] = [0x80, 0xBF]) { code = code << 6 | bytes[i++] & 0x3F; n++; }
      out += more < 0 || n < more ? "\uFFFD" : String.fromCodePoint(code);
    }
    return out;
  });
  const Query = class URLSearchParams {
    #all = []; #fixed = false;
    constructor(init = "") {
      queries.add(this);
      if (init !== null && (typeof init === "object" || typeof init === "function")) {
        if (typeof init[Symbol.iterator] === "function") for (const pair of init) {
          const both = [...pair];
          if (both.length !== 2) throw new TypeError("Each query pair must be an iterable [name, value] tuple");
          this.#all.push(both.map(word_of));
        }
        else for (const k of Object.keys(init)) this.set(k, init[k]);
      } else for (const part of String(init).replace(/^\?/, "").split("&")) if (part) { const at = part.indexOf("="); this.#all.push([at < 0 ? part : part.slice(0, at), at < 0 ? "" : part.slice(at + 1)].map(read_as)); }
    }
    static fixed(q) { q.#fixed = true; return q; }
    #change() { if (this.#fixed) throw new Error("Method unavailable on `ReadonlyURLSearchParams`."); }
    get size() { return this.#all.length; }
    get(k) { k = word_of(k); return this.#all.find(x => x[0] === k)?.[1] ?? null; }
    getAll(k) { k = word_of(k); return this.#all.filter(x => x[0] === k).map(x => x[1]); }
    has(k, v) { k = word_of(k); return this.#all.some(x => x[0] === k && (v === undefined || x[1] === word_of(v))); }
    append(k, v) { this.#change(); this.#all.push([k, v].map(word_of)); }
    set(k, v) { this.#change(); [k, v] = [k, v].map(word_of); const at = this.#all.findIndex(x => x[0] === k); if (at < 0) this.#all.push([k, v]); else { this.#all[at] = [k, v]; this.#all = this.#all.filter((x, n) => n <= at || x[0] !== k); } }
    delete(k, v) { this.#change(); k = word_of(k); this.#all = this.#all.filter(x => x[0] !== k || v !== undefined && x[1] !== word_of(v)); }
    sort() { this.#change(); this.#all.sort((a, b) => a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0); }
    forEach(f, on) { for (const [k, v] of this) f.call(on, v, k, this); }
    *entries() { for (let n = 0; n < this.#all.length; n++) yield [...this.#all[n]]; }
    *keys() { for (const [k] of this) yield k; }
    *values() { for (const [, v] of this) yield v; }
    [Symbol.iterator]() { return this.entries(); }
    toString() { return this.#all.map(([k, v]) => `${said_as(k)}=${said_as(v)}`).join("&"); }
  };
  const fixed = Query.fixed;
  delete Query.fixed;
  Object.defineProperty(Query.prototype, Symbol.toStringTag, { value: "URLSearchParams", configurable: true });
  const createSearchParams = (init = "") => new Query(typeof init === "string" || Array.isArray(init) || queries.has(init) ? init : Object.keys(init).flatMap(k => Array.isArray(init[k]) ? init[k].map(v => [k, v]) : [[k, init[k]]]));
  // What is random here has numbers of its own, so that nothing else depends on it.
  const apart = (salt, f) => {
    const had = [seed, label, labels, origin, largest, recalled];
    [seed, label, labels, origin, recalled] = [hash(salt, run + 23), "", Object.create(null), undefined, null];
    try { return f(); } finally { [seed, label, labels, origin, largest, recalled] = had; }
  };
  const address_part = () => {
    const simple_words = texts.filter(t => /^[\w.-]{1,30}$/.test(t)), r = random();
    if (r < .45 && simple_words.length) return pick(simple_words);
    if (r < .65) return String(random() < .5 ? number() : below(100));
    return pick(["a", "1", "42", "b-c", "a-b-c", "x y", "A", "100%", "a%20b", "\u00e9", "2024-01-15", "abcde-fghij-klmno-pqrst-uvwxyz", "1b4e28ba-2fa1-41d2-883f-0016d3cca427", "abcdefghijklmnopqrstuvw"]);
  };
  // Also those that begin with something, as `utm_`.
  const query_name = () => { const all = texts.filter(t => /^[\w.-]{1,30}$/.test(t)), t = random() < .8 && all.length ? pick(all) : pick(["a", "b", "1"]); return /[_.-]$/.test(t) ? t + pick(["a", "b"]) : t; };
  // Where the page is. Each run begins somewhere, and what goes to another page is written down.
  let here, moves = 0, watched;
  const whole_address = () => `${here.pathname}${here.search}${here.hash}`;
  const somewhere = (first = false) => apart(`address ${moves++}`, () => {
    const one = pick, part = address_part, step = () => encodeURIComponent(part());
    const named = job.patterns.map(fitting).flatMap(t => t[0] === "/" ? /[\s?#]/.test(t) ? [] : [t, t, `${t}y`, `${t}/${step()}`] : /^[\w-]+\//.test(t) ? [`/${t}`] : []);
    const paths = [...texts.filter(t => /^\/[^\s?#]*$/.test(t)).map(t => t.replace(/:\w+\??|\*/g, step)), ...named], r = random(), deep = () => Array.from({ length: 1 + below(5) }, () => `/${step()}`).join("");
    let pathname = r < .3 || !paths.length ? one([() => "/", () => "/", deep, deep, () => one(["/en", "/en/a", "/entry"])])() : r < .8 ? one(paths) : one(paths).replace(/\/$/, "") + deep();
    if (random() < .06) pathname = pathname.replace(/\/?$/, "/");
    let k = query_name();
    const pairs = random() < .35 ? [] : Array.from({ length: 1 + below(random() < .2 ? 6 : 3) }, () => [k = random() < .3 ? k : query_name(), random() < .2 ? text() : job.parses && random() < .4 ? JSON.stringify(make({ k: "any" }, 0)) ?? "" : random() < .1 ? "" : part()]), query = new Query(pairs).toString();
    const hashes = texts.filter(t => /^#\S+$/.test(t)), state = random() < .7 ? null : make({ k: "any" }, 0) ?? null;
    return { pathname, search: query && `?${query}`, hash: random() < .75 ? "" : hashes.length && random() < .5 ? one(hashes) : `#${part()}`, state, key: first ? "default" : `k${moves}` };
  });
  const moved = to => { here = to; if (watched && !watched.gone) changed_state(watched); };
  // A page that is asked while it is drawn has not come there yet.
  const go_to = (what_is_called, to, { replace, state, ...more } = {}, how = "") => {
    if (root?.drawing) never("it goes to another page while it is drawn");
    const given = Object.keys(more).sort().filter(k => more[k] !== undefined && (k === "scroll" ? more[k] === false : more[k] !== false) && !(k === "relative" && more[k] === "route"));
    const options = [replace && "replace: true", state !== undefined && state !== null && `state: ${show(state)}`, ...given.map(k => `${k}: ${show(more[k])}`)].filter(x => x);
    if (typeof to === "object" && to !== null && !beyond.has(to)) {
      const { pathname = "", search = "", hash = "" } = to, q = queries.has(search) ? search.toString() : search;
      to = `${pathname ?? ""}${q && q !== "?" ? q[0] === "?" ? q : `?${q}` : ""}${hash && hash !== "#" ? hash[0] === "#" ? hash : `#${hash}` : ""}`;
      if (!pathname && !to) to = "?";
    }
    // `true` for `scroll` and `route` for `relative` is what happens anyway.
    // What begins with `?` or `#` stays on the page. Next keeps what stands behind `?` before `#`.
    let pathname, search, end;
    if (typeof to === "string") {
      [, pathname, search = "", end = ""] = /^([^?#]*)(\?[^#]*)?(#[^]*)?$/.exec(to);
      if (!pathname && to) { pathname = here.pathname; if (!search && what_is_called !== "navigate") search = here.search; }
      // Neither says anything if it is alone.
      if (search === "?") search = "";
      if (end === "#") end = "";
      pathname = pathname.replace(/^(?:\.\/)+(?=.)/, "") || ".";
      to = pathname + search + end;
    }
    const had = marked;
    marked = true;
    const what = typeof to === "string" ? JSON.stringify(to) : show(to);
    marked = had;
    note(calls, `${what_is_called}(${what}${options.length ? `, { ${options.join(", ")} }` : ""})`);
    if (typeof to !== "string") return moved(somewhere());
    // Where `edit` or `..` lead to depends on the routes.
    if (pathname[0] !== "/") return moved(somewhere());
    moved({ pathname, search, hash: end, state: state ?? null, key: `k${++moves}` });
  };
  const called_so = (name, f) => { names.set(f, name); return f; };
  const in_drawing = () => { if (!root?.drawing) slot(); watched = root; };
  const by_address = next => {
    const at = here.pathname, values = Object.create(null), own = next ? () => encodeURIComponent(address_part()) : address_part, lists = k => next && Object.hasOwn(job.arrays, k) && (job.arrays[k] === "all" || random() < .4);
    const value = k => {
      if (!(k in values)) {
        values[k] = apart(`param ${k} ${at}`, () => random() < .1 ? undefined : k === "*" ? Array.from({ length: below(4) }, own).join("/") : lists(k) ? Array.from({ length: 1 + below(4) }, own) : own());
        if (calls) (calls.reads ??= new Map()).set(`params ${at} ${k}`, ["useParams()", k, values[k] ?? null]);
      }
      return values[k];
    };
    const whole = () => never("it looks at all that `useParams` gives");
    const p = new Proxy({}, { ...Object.fromEntries(Object.keys(closed).map(k => [k, whole])), get: (_, k) => typeof k !== "string" || k === "then" ? undefined : value(k), has: (_, k) => value(k) !== undefined });
    beyond.set(p, "useParams()");
    return p;
  };
  const router = {
    useLocation: () => { in_drawing(); return here; },
    useNavigate: () => { in_drawing(); return kept_value(() => called_so("navigate", (to, options) => { go_to("navigate", to, options); }), []); },
    useParams: () => { in_drawing(); return kept_value(() => by_address(false), [here.pathname]); },
    useEncodedParams: () => { in_drawing(); return kept_value(() => by_address(true), [here.pathname]); },
    useSearchParams: begins => {
      in_drawing();
      const all = slot(() => ({}));
      const params = kept_value(() => {
        const q = new Query(here.search);
        if (begins !== undefined && !all.set) { const more = createSearchParams(begins); for (const k of new Set(more.keys())) if (!q.has(k)) for (const v of more.getAll(k)) q.append(k, v); }
        return q;
      }, [here.search]);
      return [params, kept_value(() => called_so("setSearchParams", (next, options) => { all.set = true; go_to("navigate", `?${createSearchParams(typeof next === "function" ? next(new Query(params)) : next)}`, options); }), [params])];
    },
    usePathname: () => { in_drawing(); return here.pathname; },
    useReadonlySearchParams: () => { in_drawing(); return kept_value(() => fixed(new Query(here.search)), [here.search]); },
    useRouter: () => {
      in_drawing();
      const says = name => called_so(`router.${name}`, (...a) => { if (root?.drawing) never("it goes to another page while it is drawn"); note(calls, `router.${name}(${a.filter(x => x !== undefined).map(x => show(x)).join(", ")})`); }), goes = name => called_so(`router.${name}`, (to, options) => go_to(`router.${name}`, to, options)), leaves = name => { const f = says(name); return called_so(`router.${name}`, () => { f(); moved(somewhere()); }); };
      return kept_value(() => ({ push: goes("push"), replace: goes("replace"), back: leaves("back"), forward: leaves("forward"), refresh: says("refresh"), prefetch: says("prefetch") }), []);
    },
  };
  // What React does with a component or a hook, as far as somebody can see it: it draws, runs the
  // effects, and draws again after a state has changed.
  let root, around_it = [];
  const contexts = new Map();
  Object.defineProperty(globalThis, "__context", { value: (c, name) => { contexts.set(name, c); } });
  const around_anew = () => (job.contexts ?? []).filter(c => c.type).map(({ name, type }, n) => { label = name; const there = around_it[n]?.[1] ?? random() < .75; return [name, there, make(type, 0)]; });
  const contexts_now = () => new Map(around_it.filter(([name, there, v]) => there && contexts.has(name) && v !== undefined).map(([name, , v]) => [contexts.get(name), { value: v }]));
  const refs = new WeakMap(), setters = new WeakMap(), fenced = new WeakSet(), parents = new WeakMap();
  const slot = make_one => {
    if (!root?.drawing) throw new Error("Invalid hook call. Hooks can only be called inside of the body of a function component.");
    return root.slots[root.at++] ??= make_one();
  };
  const same_list = (a, b) => a !== undefined && b !== undefined && a.length === b.length && a.every((x, i) => Object.is(x, b[i]));
  const soon = (f, n = 5) => { if (job.timers) later(f, 0, [], false); else if (n) Promise.resolve().then(() => soon(f, n - 1)); else f(); };
  const changed_state = r => {
    if (r.gone) return;
    r.dirty = true;
    // All that is done at once is drawn once.
    if (!r.drawing && !r.busy && !r.soon) { r.soon = true; soon(() => { r.soon = false; if (r.dirty && !r.gone) redraw(r); }); }
  };
  const redraw = r => {
    const had = root;
    root = r;
    try { draw_all(r); } catch (e) {
      if (e instanceof ReferenceError) { r.lost = true; }
      r.broken = true; r.tree = undefined;
      try { leave(r); } catch {}
    } finally { root = had; }
  };
  const draw = r => {
    for (let n = 0; n <= 25; n++) {
      Object.assign(r, { at: 0, effects: [], dirty: false, drawing: true });
      r.times = (r.times ?? 0) + 1;
      try { r.tree = r.f(...r.args); } finally { r.drawing = false; }
      // Without any hooks React forgets what was there, and says nothing.
      if (r.count > 0 && r.at !== r.count && r.at > 0) throw new Error(`Rendered ${r.at > r.count ? "more" : "fewer"} hooks than during the previous render.`);
      if (r.at === 0) { r.slots = []; r.effects = []; }
      r.count = r.at;
      if (!r.dirty) return;
    }
    throw new Error("Too many re-renders.");
  };
  const clean_up = all => { for (const s of all) { const f = s.clean; s.clean = undefined; if (typeof f === "function") f(); } };
  const draw_all = (r, drawn_already) => {
    for (let n = 0; ; n++) {
      // React has no such limit for `useEffect`, but nobody would see anything. With a large
      // number it may come to an end later.
      if (n > 1100 && largest > 1000) never("it draws again and again");
      if (n > 1100) throw new Error("Maximum update depth exceeded.");
      if (n || !drawn_already) draw(r);
      r.busy++;
      try {
        // What an effect depends on counts only for what is really shown.
        const due = r.effects.filter(e => e.slot.first || !same_list(e.slot.list, e.list));
        for (const e of r.effects) Object.assign(e.slot, { first: false, list: e.list });
        const [now, then] = [true, false].map(w => due.filter(e => e.at_once === w));
        clean_up(now.map(e => e.slot));
        set_refs(r);
        for (const e of now) e.slot.clean = e.f();
        clean_up(then.map(e => e.slot));
        for (const e of then) e.slot.clean = e.f();
      } finally { r.busy--; }
      if (!r.dirty) return;
    }
  };
  // Nobody sees it any more.
  const leave = r => {
    if (r.gone) return;
    r.gone = true;
    const all = r.slots.filter(s => typeof s?.clean === "function");
    clean_up(all.filter(s => s.at_once));
    r.tree = undefined;
    set_refs(r);
    clean_up(all.filter(s => !s.at_once));
  };
  // All tags of a page in what was drawn, and the components in it.
  const simple = v => v !== null && typeof v === "object" && !elements.has(v) && !beyond.has(v) && !refs.has(v) && Object.getPrototypeOf(v) === Object.prototype;
  const everywhere = (v, out = [], seen = new Set(), up) => {
    if (v === null || typeof v !== "object" || seen.has(v)) return out;
    seen.add(v);
    if (Array.isArray(v)) v.forEach(x => everywhere(x, out, seen, up));
    else if (elements.has(v)) {
      const e = elements.get(v);
      if (e.tag !== null) { out.push(e); parents.set(e, up); }
      const from = out.length;
      // Such as `footer={<button />}`.
      if (typeof e.tag !== "string") for (const k of Object.keys(e.props).sort()) everywhere(e.props[k], out, seen, e);
      everywhere(e.children, out, seen, e.tag === null ? up : e);
      if (e.tag === "fieldset" && e.props.disabled) for (const x of out.slice(from)) fenced.add(x);
    } else if (out.length && simple(v)) for (const k of Object.keys(v).sort()) everywhere(v[k], out, seen, up);
    return out;
  };
  const called_as = e => typeof e.tag === "string" ? e.tag : unmarked(Array.isArray(e.tag) ? e.tag[0] : components.get(e.tag) ?? "Component");
  // All tags of a page in what was drawn, not those inside of other components.
  const on_page = (v, out = []) => {
    if (Array.isArray(v)) v.forEach(x => on_page(x, out));
    else if (elements.has(v)) {
      const e = elements.get(v);
      if (typeof e.tag === "string") out.push(e);
      if (typeof e.tag === "string" || e.tag === null) on_page(e.children, out);
    }
    return out;
  };
  // The same tag at the same place stays the same thing on the page.
  const set_refs = r => {
    const now = new Map(), count = Object.create(null), probes = r.probes ??= new Map();
    const probe = (name, n) => { const k = `${name} ${n}`; if (!probes.has(k)) probes.set(k, outside(["", name])); return probes.get(k); };
    const put = (ref, name) => { if (is_ref(ref) && !now.has(ref)) now.set(ref, r.shown?.get(ref) ?? outside(["", name])); };
    for (const e of everywhere(r.tree)) {
      const name = `<${called_as(e)}>`, n = count[name] = (count[name] ?? 0) + 1;
      for (const k of typeof e.tag === "string" ? ["ref"] : Object.keys(e.props)) {
        const ref = e.props[k];
        if (k === "ref" && own_function(ref)) now.set(ref, probe(name, n));
        else if (is_ref(ref) && !now.has(ref)) now.set(ref, probe(name, n));
      }
    }
    // Whoever calls a hook puts a `ref` that it gives somewhere.
    if (r.attach) for (const [k, ref] of refs.has(r.tree) ? [["result", r.tree]] : Array.isArray(r.tree) || simple(r.tree) ? Object.entries(r.tree) : []) if (refs.get(ref)) put(ref, k === "result" ? k : /^\d/.test(k) ? `result[${k}]` : `result.${k}`);
    const shown = r.shown ?? new Map();
    r.shown = now;
    for (const [ref] of shown) if (!now.has(ref)) {
      if (typeof ref !== "function") ref.current = null;
      else if (r.undo?.has(ref)) { const f = r.undo.get(ref); r.undo.delete(ref); f(); }
      else ref(null);
    }
    for (const [ref, p] of now) if (!shown.has(ref)) {
      if (typeof ref !== "function") { ref.current = p; continue; }
      const undo = ref(p);
      if (typeof undo === "function") (r.undo ??= new Map()).set(ref, undo);
    }
  };
  const is_ref = ref => ref !== null && typeof ref === "object" && refs.has(ref);
  // One that is written there. It is called, as React does.
  const own_function = f => job.play === "page" && !job.forwards && typeof f === "function" && !names.has(f) && !beyond.has(f) && !components.has(f);
  const effect = at_once => (f, list) => { root.effects.push({ slot: slot(() => ({ first: true, at_once })), f, at_once, list }); };
  const kept_value = (f, list) => {
    const s = slot(() => ({ first: true }));
    if (s.first || !same_list(s.list, list)) s.value = f();
    s.first = false; s.list = list;
    return s.value;
  };
  const reducer = (step, x, init) => {
    const s = slot(() => {
      const r = root, s = { value: init ? init(x) : x };
      // What goes wrong in `setN(n => ...)` goes wrong when it is drawn.
      s.send = a => { let v; try { v = s.step(s.value, a); } catch (e) { s.bad ??= { e }; changed_state(r); return; } if (!Object.is(v, s.value)) { s.value = v; changed_state(r); } };
      if (init === whole) setters.set(s.send, s);
      return s;
    });
    s.step = step;
    if (s.bad) throw s.bad.e;
    return [s.value, s.send];
  };
  const whole = v => typeof v === "function" ? v() : v, next_of = (v, a) => typeof a === "function" ? a(v) : a;
  const hooks = {
    useState: x => reducer(next_of, x, whole),
    useReducer: reducer,
    useRef: x => slot(() => { const ref = { current: x }; refs.set(ref, x === null || x === undefined); return ref; }),
    useMemo: kept_value, useCallback: (f, list) => kept_value(() => f, list),
    useId: () => { const r = root; return slot(() => ({ id: `:r${r.ids = (r.ids ?? 0) + 1}r:` })).id; },
    useEffect: effect(false), useLayoutEffect: effect(true), useDebugValue: () => {},
    useImperativeHandle: (ref, f, list) => effect(true)(() => { const r = root; r.handle = f(); return () => { r.handle = null; }; }, list && [...list, ref]),
    // Without a provider around it there is what it begins with, and with one something of its type.
    createContext: value => ({ value }),
    useContext: c => { if (!root?.drawing) slot(); const own = root.contexts?.get(c); return own ? own.value : c.value; },
  };
  // Classes of the project. What their objects do is known by the class and by the fields.
  const made = new WeakMap(), met = new Set();
  const BASIC = new Set([Object, Array, Map, Set, RealDate, RegExp, Error, EvalError, RangeError, ReferenceError, SyntaxError, TypeError, URIError, AggregateError].map(C => C.prototype));
  const known_class = v => {
    const p = Object.getPrototypeOf(v), c = p === null ? undefined : made.get(p), up = c && Object.getPrototypeOf(p);
    return c && (BASIC.has(up) || made.has(up)) ? c : undefined;
  };
  // Whether two of them do the same if their fields are the same.
  const sure_of = v => { for (let p = Object.getPrototypeOf(v), c; c = made.get(p); p = Object.getPrototypeOf(p)) if (!c.sure) return false; return true; };
  Object.defineProperty(globalThis, "__class", { value: (C, id, name, inner, sure) => { made.set(C.prototype, { id, name, inner, sure }); } });
  // A class that had to be called something else keeps its name.
  Object.defineProperty(globalThis, "__named", { value: (C, name) => { if (typeof C.name === "string") Object.defineProperty(C, "name", { value: name, configurable: true }); } });
  // `clsx` and the like: names of classes with one space between them.
  const clsx = (...all) => {
    const out = [];
    for (const v of all) {
      if (typeof v === "string" || typeof v === "number") { if (v) out.push(v); }
      else if (Array.isArray(v)) { const s = clsx(...v); if (s) out.push(s); }
      else if (typeof v === "object" && v !== null) for (const k in v) if (v[k]) out.push(k);
    }
    return out.join(" ");
  };
  const lite = (...all) => all.filter(v => v && typeof v === "string").join(" ");
  const join = (...all) => {
    const out = [];
    for (const v of all) {
      const s = Array.isArray(v) ? join(...v) : v;
      if (s && typeof s === "string") out.push(s);
    }
    return out.join(" ");
  };
  // Which classes win over others is only known to the package, see `classes`.
  const merge = (...all) => {
    const s = join(...all).trim().split(/\s+/).join(" ");
    if (s) {
      merged.add(s);
      const of = s.split(" ").map(__tailwind.of);
      // How often something was taken out is told apart: a text does not say who merged it.
      if (of.some((o, n) => of.some((later, k) => k > n && __tailwind.takes(o, later)))) merges.push(s.split(" ").sort().join(" "));
    }
    return s;
  };
  const cva = (base, config) => props => {
    const given = clsx(props?.class, props?.className);
    if (config?.variants == null) return clsx(base, given);
    const word = v => typeof v === "boolean" ? String(v) : v === 0 ? "0" : v;
    const { variants, defaultVariants, compoundVariants } = config;
    const own = Object.keys(variants).map(k => {
      const v = props?.[k];
      return v === null ? null : variants[k][word(v) || word(defaultVariants?.[k])];
    });
    const asked = { ...defaultVariants };
    for (const [k, v] of Object.entries(props ?? {})) if (v !== undefined) asked[k] = v;
    const more = (compoundVariants ?? []).flatMap(({ class: a, className: b, ...when }) => Object.entries(when).every(([k, v]) => Array.isArray(v) ? v.includes(asked[k]) : asked[k] === v) ? [a, b] : []);
    return clsx(base, own, more, given);
  };
  Object.defineProperty(globalThis, "__classes", { value: Object.freeze({ clsx, lite, join, merge, cva, react: Object.freeze({ forwardRef: f => f, memo: f => f, ...hooks }), router: Object.freeze(router), browser: Object.freeze({ ...kept_there, URLSearchParams: Query, createSearchParams }) }) });
  renew_browser();
  // The classes of one element: all of them, those that count for sure, which of them take
  // out another one, whether their order may matter besides that, and whether `twMerge` had a look at them.
  const classes = (text, page) => {
    const words = text.trim().split(/\s+/), lost = new Set(), pairs = new Set();
    let touched = false;
    // What was merged may have been put into something longer.
    for (const m of merged) {
      const part = m.split(" ");
      for (let at = words.indexOf(part[0]); at >= 0; at = words.indexOf(part[0], at + 1)) {
        if (!part.every((w, i) => words[at + i] === w)) continue;
        touched = true;
        const of = part.map(__tailwind.of);
        of.forEach((o, n) => of.forEach((later, k) => {
          if (k <= n || !__tailwind.takes(o, later)) return;
          lost.add(at + n);
          if (part[n] !== part[k]) pairs.add(`${part[n]} ${part[k]}`);
        }));
        // `p-2 p-4 p-2` is not `p-4 p-2 p-4`.
        part.forEach((w, n) => {
          const with_it = part.filter((x, k) => x === w || __tailwind.takes(of[k], of[n]) || __tailwind.takes(of[n], of[k]));
          if (part.indexOf(w) < n && with_it.some(x => x !== w)) pairs.add(with_it.join(" "));
        });
      }
    }
    const last = new Map(words.map((w, n) => [__tailwind.plain(w), n]));
    const all = [...last.keys()].sort((a, b) => last.get(a) - last.get(b)), sure = all.filter(c => !lost.has(last.get(c)));
    return { all, sure, pairs: [...pairs].sort(), order: !page, merged: touched };
  };
  // Beginnings of what can be set in a `style`.
  const CSS = /^(align|animation|aspect|background|border|bottom|box|clip|color|columns?|content$|cursor|direction|display$|fill|filter|flex|float|font|gap|grid|height|inset|justify|left|letter|line|list|margin|mask|max|min|object|opacity|order|outline|overflow|padding|perspective|place|pointer|position|resize|backdrop|mix|isolation|appearance|hyphens|orphans|widows|quotes|counter|contain|all|accent|caret|scroll|shape|writing|image|inline|block|break|page|table|empty|zoom|offset|paint|right|rotate|row|scale|stroke|tab|text|top|touch|transform|transition|translate|user|vertical|visibility|white|width|will|word|z|Webkit|Moz)([A-Z]|$)/;
  const NAMED = /^class$|^className$|ClassName$/;
  const listed = (k, v) => typeof v === "string" && (within || NAMED.test(k)) && v.trim() !== "";
  const prop = (k, v, inside) => {
    within = bare && k === "classNames";
    const text = show(v, inside);
    within = false;
    return text;
  };
  // These are called, so they need not be compared by what is written there.
  // One without parameters can be called whatever it is for.
  const NOTHING_ASKED = /^(?:async\s*)?(?:function\s*)?[\w$]*\s*\(\s*\)/, asks_nothing = f => { const t = Function.prototype.toString.call(f); return NOTHING_ASKED.test(t) && !/\[native code\]|\barguments\b/.test(t); };
  let answering = false;
  // What a function takes that a component is given, if the type of its props says that.
  const hand_of = (tag, path) => typeof tag === "string" || tag === null ? undefined : Object.hasOwn(job.hands ?? {}, called_as({ tag })) ? job.hands[called_as({ tag })].find(h => h.path === path) : undefined;
  const is_handler = (tag, k, f, path = k) => job.play === "page" && !answering && typeof f === "function" && !names.has(f) && !components.has(f) && (typeof tag === "string" ? /^on[A-Z]/.test(k) : tag !== null && k !== "children" && (hand_of(tag, path) !== undefined || asks_nothing(f) || /^(?:number|string|boolean)$/.test(typeof setters.get(f)?.value)));
  const element = (e, inside) => {
    const { tag, props, children } = e;
    let name = tag;
    kinds += e.number ? "n" : ".";
    // Of `margin` and `marginTop`, or `borderTop` and `borderColor`, the last one wins.
    const style = typeof tag === "string" && props.style !== null && typeof props.style === "object" && !elements.has(props.style) ? Object.keys(props.style) : [];
    kinds += style.filter(k => style.some(o => o !== k && meet(o, k))).join();
    if (tag === null) name = "Fragment";
    else if (Array.isArray(tag)) name = tag[0];
    else if (typeof tag !== "string") name = components.get(tag) ?? (functions++, "Component");
    const all = Object.keys(props).sort().filter(k => props[k] !== undefined).map(k => bare && listed(k, props[k]) ? (lists.push(classes(props[k], typeof tag === "string")), ` ${k}=.`) : props[k] === true ? ` ${k}` : k === "ref" && (is_ref(props[k]) || own_function(props[k])) ? "" : is_handler(tag, k, props[k]) ? ` ${k}={${mark("")}}` : typeof props[k] === "string" && !/["\\\n&]/.test(props[k]) ? ` ${k}="${props[k]}"` : ` ${k}={${prop(k, props[k], inside)}}`).join("");
    return children.length ? `<${name}${all}>${children.map(c => piece(c, inside)).join("")}</${name}>` : `<${name}${all} />`;
  };
  // A text is exact, but a number in it may have been rounded.
  const exact = c => `{${c.split(/\uFDD0([^]*?)\uFDD1/).map((p, i) => i % 2 ? p : p && JSON.stringify(p)).join("")}}`;
  const piece = (c, inside) => typeof c === "string" && bare ? exact(c) : typeof c === "string" ? written(c.replace(/[\uFDD0\uFDD1]/g, "")) : elements.has(c) ? show(c, inside) : `{${show(c, inside)}}`;
  const written = c => /^[^\s<>{}&"]([^<>{}&"\n]*[^\s<>{}&"])?$/.test(c) ? c : `{${JSON.stringify(c)}}`;
  const random = () => {
    seed = seed + 0x6D2B79F5 | 0;
    let t = Math.imul(seed ^ seed >>> 15, 1 | seed);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
  const below = n => Math.floor(random() * n);
  const pick = a => a[below(a.length)];
  const number = () => {
    const n = any_number();
    largest = Math.max(largest, Math.abs(n));
    return n;
  };
  const any_number = () => {
    const r = random();
    if (r < .45) return below(12) - 2;
    if (r < .55 && counted.length) return pick(counted);
    if (r < .7 && numbers.length) return pick(numbers) + pick([-1, 0, 0, 1]);
    if (r < .85) return below(2000) - 500;
    if (r < .95) return Math.round(random() * 1000) / 100;
    return pick([1e6, -1e6, .5, NOW]);
  };
  const WORDS = ["", "a", "b", "abc", "A b", " ", "x-y", "1", "42", "0", "-3", "3.5", "true", "2024-01-15", "2024-02-30T10:00:00Z", "#ff0000", "#0af", "a@b.co", "https://a.co/p?q=1", "Hello World", "äß", "a.b.c", "a,b", "<b>", "\n"];
  // A text of a test, often with a part that is missing, there twice, or something else.
  const example = () => {
    const t = pick(told);
    if (t.length < 2 || random() < .4) return t;
    const lines = t.split("\n"), by = lines.length > 2 && random() < .6 ? "\n" : "", parts = by ? lines : [...t];
    const from = below(parts.length), some = parts.slice(from, from + 1 + below(Math.min(parts.length - from, 8))), r = random();
    if (r < .4) parts.splice(from, some.length);
    else if (r < .6) parts.splice(from, 0, ...some);
    else parts.splice(from, r < .8 ? some.length : 0, texts.length && random() < .6 ? pick(texts) : pick(WORDS));
    return parts.join(by);
  };
  // A text that a regular expression may find, or nearly so.
  const fitting = pattern => {
    let at = 0, steps = 0;
    const some = "abcxyz019";
    const one_of = t => {
      const no = t[0] === "^", all = [];
      if (no) t = t.slice(1);
      for (let i = 0; i < t.length; i++) {
        const c = t[i] === "\\" ? t[++i] : t[i], own = t[i - 1] === "\\";
        if (own && "dws".includes(c)) all.push(...{ d: "0123456789", w: "abcz_019", s: " " }[c]);
        else if (!own && t[i + 1] === "-" && i + 2 < t.length) { for (let n = c.charCodeAt(0), end = Math.min(t.charCodeAt(i + 2), n + 60); n <= end; n++) all.push(String.fromCharCode(n)); i += 2; }
        else all.push(own ? { n: "\n", t: "\t", r: "\r" }[c] ?? c : c);
      }
      const from = no ? [..."abc019-_ .xyz"].filter(c => !all.includes(c)) : all;
      return () => from.length ? pick(from) : "a";
    };
    const whole = () => {
      const ways = [[]];
      while (at < pattern.length && pattern[at] !== ")") {
        const c = pattern[at++];
        if (c === "|") { ways.push([]); continue; }
        if (c === "^" || c === "$") continue;
        let make_one = () => c;
        if (c === "(") {
          const kind = /^\?(?:[:=!]|<[=!]|<\w+>)/.exec(pattern.slice(at))?.[0] ?? "";
          at += kind.length;
          const inside = whole();
          at++;
          make_one = /[=!]$/.test(kind) ? () => "" : inside;
        } else if (c === "[") {
          const from = at;
          while (at < pattern.length && (pattern[at] !== "]" || at === from)) at += pattern[at] === "\\" ? 2 : 1;
          make_one = one_of(pattern.slice(from, at++));
        } else if (c === ".") make_one = () => pick(some);
        else if (c === "\\") {
          const e = pattern[at++] ?? "";
          make_one = /[bB1-9]/.test(e) ? () => "" : /[DWS]/.test(e) ? () => pick(e === "D" ? "abc-" : e === "W" ? "-. " : some) : one_of(`\\${e}`);
        }
        const q = /^(?:([*+?])|\{(\d+)(,?)(\d*)\})\??/.exec(pattern.slice(at));
        if (q) {
          at += q[0].length;
          const least = q[1] ? q[1] === "+" ? 1 : 0 : Number(q[2]), most = q[1] === "?" ? 1 : q[2] && !q[3] ? least : q[4] ? Number(q[4]) : least + 3, inner = make_one;
          make_one = () => { let t = ""; for (let n = Math.min(least + below(Math.min(most, least + 3) - least + 1), 60); n > 0 && steps++ < 300; n--) t += inner(); return t; };
        }
        ways.at(-1).push(make_one);
      }
      return () => pick(ways).map(f => f()).join("");
    };
    let t = "";
    while (at < pattern.length) { t += whole()(); at++; }
    return t.slice(0, 200);
  };
  let parsing = false;
  const text = () => {
    if (job.decodes && random() < .2) return pick(["a%20b", "%C3%A9", "100%", "a%2Fb", "a+b"]);
    if (job.patterns.length && !told.length && random() < .12) return fitting(pick(job.patterns)) + (random() < .15 ? pick(WORDS) : "");
    if (job.counts && !told.length && random() < .12) return String(number());
    if (job.parses && !job.storages && !parsing && random() < .15) { parsing = true; try { return JSON.stringify(make({ k: "any" }, 0)) ?? "null"; } finally { parsing = false; } }
    if (job.queries && random() < .15) { let k = query_name(); const name = () => k = random() < .35 ? k : query_name(), part = () => random() < .5 ? address_part() : pick(["a", "b", "1", "x y", ...texts.slice(0, 20)]); return pick(["", "", "?"]) + new Query(Array.from({ length: 1 + below(4) }, () => [name(), part()])); }
    if (told.length && random() < .4) return example();
    const r = random();
    if (r < .5 && texts.length) return r < .3 ? pick(texts) : r < .4 ? pick(texts) + pick(WORDS) : pick(WORDS) + pick(texts);
    return r < .6 ? pick(WORDS) + pick(WORDS) : pick(WORDS);
  };
  // For what is called `className`, so that `twMerge` has something to do.
  const CLASSES = ["p-1", "p-4", "px-3", "mt-2", "h-6", "w-full", "hidden", "flex", "text-sm", "text-red-500", "bg-white", "rounded", "border", "absolute", "my-own"];
  const valued = (name, kind, deep) => kind.k === "string" && NAMED.test(name) && random() < .5 ? pick(CLASSES) + (random() < .3 ? " " + pick(CLASSES) : "") : make(kind, deep);
  const many = (deep, n, make) => Array.from({ length: deep > 20 ? 0 : below(deep > 5 ? 3 : n) }, make);
  // Too deep. Where nothing can stand instead, nothing does, so that there is less to read.
  const LARGE = "the type of a parameter is too large";
  const shapes = new WeakMap();
  const far = (t, deep) => t.k === "cut" && t.why === LARGE && (!t.type || deep > 9 || opened > 40);
  // A tree that is as deep as it may be ends there: nothing more is in its lists. Whoever goes
  // through all of it would come to something that cannot be made otherwise.
  const at_end = (t, deep) => closing || t.type && far(t, deep);
  // Set while the last ones are made, which have only what they need.
  let closing = false;
  // Whether something that is too deep has to be in it, as in a sum of sums.
  const needs = (t, deep) => far(t, deep) || t.k === "object" && t.fields.some(([, f, optional]) => !optional && needs(f, deep + 1)) || t.k === "tuple" && t.of.some(x => needs(x, deep + 1)) || t.k === "or" && t.of.every(x => needs(x, deep));
  const again = (kind, make) => {
    if (recalled === null) return make();
    const all = recalled[kind] ??= [];
    if (all.length && random() < .4) return pick(all);
    const v = make();
    all.push(v);
    return v;
  };
  let owns = 0;
  // `__proto__` is a field like the others then, as `JSON.parse` makes it.
  const put_in = (o, k, v) => { if (k === "__proto__") Object.defineProperty(o, k, { value: v, writable: true, enumerable: true, configurable: true }); else o[k] = v; };
  const make = (t, deep) => {
    switch (t.k) {
      case "number": return again("number", number);
      case "string": return again("string", text);
      // Another object of the class that is asked, which is made when it is needed.
      case "own": {
        if (owns > 0) { ended = "it needs too many objects of its class"; return undefined; }
        const o = Object.freeze({});
        owns++;
        // If nobody may use `new`, the class itself has to give one.
        const ways = job.session.object ? [undefined] : job.session.members.filter(m => m.own && m.how === "call" && !m.params.some(p => p.type.k === "own"));
        if (!ways.length) { owns--; ended = "nobody outside of the class can make an object of it"; return undefined; }
        const m = pick(ways);
        owned.set(o, { m, args: given_for(m ? m.params : job.parameters) });
        owns--;
        return o;
      }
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
        for (let i = below(4); i > 0; i--) put_in(o, pick(["a", "b", "c", "id", "name", ...texts.slice(0, 6)]), make(t, deep + 1));
        // Those that the code asks for.
        if (deep < 3) for (const name of fields) if (random() < .4) put_in(o, name, make(t, deep + 1));
        return o;
      }
      // The same kind of value wherever the type parameter is written.
      case "some": return some === 0 ? number() : some === 1 ? text() : { id: number(), name: text() };
      case "cut":
        // One that can do without others of its kind is made also at the end of a tree.
        if (t.type && !far(t, deep)) { opened++; return make(types[t.type], deep); }
        if (t.type && !needs(types[t.type], deep)) {
          const had = closing;
          closing = true;
          try { return make(types[t.type], deep); } finally { closing = had; }
        }
        if (t.flat) ended = t.why;
        return deeper(t.why, t.name, t.group);
      case "list": return at_end(t.of, deep + 1) ? [] : many(deep, far(t.of, deep + 1) ? 1 : opened && deep > 2 ? 3 : 6, () => make(t.of, deep + 1));
      case "tuple": return t.of.map(x => make(x, deep + 1));
      case "or": { let near = t.of.filter(x => !needs(x, deep) && !(owns > 0 && x.k === "own")); if (closing && near.some(x => !["object", "cut"].includes(x.k))) near = near.filter(x => !["object", "cut"].includes(x.k)); return make(pick(near.length ? near : t.of), deep); }
      case "object": {
        // Also objects are given twice now and then, as `item` that is in `items`.
        if (!shapes.has(t)) shapes.set(t, JSON.stringify(t));
        const same = pool[shapes.get(t)] ??= [], o = {};
        if (from_answer) { if (deep < 3 && random() < .2) return pick([...pool_then[shapes.get(t)] ?? [], on_shelf(t, deep)]); }
        else if (deep < 3 && same.length && random() < (recalled === null ? .12 : .4)) return pick(same);
        for (const [name, field, optional] of t.fields) if (field.k === "more") {
          // React keeps `key` for itself, and `ref` if there is a parameter for it.
          for (const name of fields) if (name === "key" || name === "ref") {
            if (name === "ref" && !field.css && !forwards && !field.not?.includes(name) && random() < .3) o.ref = make({ k: "ref" }, deep + 1);
          } else if ((field.css ? CSS : /^[a-z]/).test(name) && !t.fields.some(f => f[0] === name) && !field.not?.includes(name) && random() < .3) { label = name; o[name] = /^on[A-Z]/.test(name) ? make({ k: "function", of: { k: "undefined" } }, deep + 1) : random() < .6 ? text() : number(); }
        } else if (field.k === "cut" && field.flat && (!field.type || far(field, deep + 1))) {
          if (!optional || !closing && random() < .6) closed_field(o, name, field.why);
        } else if (!optional || !closing && !far(field, deep + 1) && deep <= 20 && random() < .6) { label = name; o[name] = valued(name, field, deep + 1); }
        same.push(o);
        return o;
      }
      case "record": {
        // As a key of a `WeakMap`, which is only there for whoever has the same one.
        if (t.object) return again("object", () => make({ k: "record", of: t.of }, deep));
        const o = {};
        for (let i = deep > 20 || at_end(t.of, deep + 1) ? 0 : below(4); i > 0; i--) put_in(o, pick(["a", "b", "c", ...texts.slice(0, 8)]), make(t.of, deep + 1));
        return o;
      }
      case "map": return new Map(at_end(t.of, deep + 1) ? [] : many(deep, 5, () => [make(t.key, deep + 1), make(t.of, deep + 1)]));
      case "set": return new Set(at_end(t.of, deep + 1) ? [] : many(deep, 5, () => make(t.of, deep + 1)));
      case "date": return again("date", () => new Date(NOW + Math.floor((random() - .5) * pick([1e5, 1e8, 1e10, 1e12]))));
      case "regexp": return pick([/a/, /\d+/g, /^x/i]);
      case "error": return new Error(text());
      case "bytes": return Uint8Array.from({ length: below(8) }, () => below(256));
      case "promise": {
        const v = make(t.of, deep + 1);
        promised++;
        // Some come later, so that a limit of time can win.
        const ms = lasts = overlapping ? pick(LATE) : job.timers === true && run % 5 === 2 ? pick([3, 5000, 1e7]) : 0;
        return ms ? new Promise(done => { in_time(() => done(v), ms); }) : Promise.resolve(v);
      }
      case "node": {
        const r = random();
        return r < .4 ? text() : r < .5 ? number() : r < .6 ? null : r < .9 ? jsx("i", {}, [text()]) : [jsx("i", {}, [text()]), text()];
      }
      case "element": return jsx("i", {}, [text()]);
      case "component": {
        return component(`Given${++given}`);
      }
      // It can be handed on, but nobody looks into it while drawing.
      case "ref": return random() < .3 ? null : component("ref");
      case "function": return again(`function ${JSON.stringify(t.of)}`, () => {
        const start = below(1e9), own = calls, fails = failing;
        const name = named();
        // Gives the same for the same arguments.
        const f = (...a) => {
          const had = marked;
          marked = true;
          const m = show(a), call = `${name}(${unmarked(m).slice(1, -1)})`;
          marked = had;
          // What rounding does must not lead to something else.
          const w = unmarked(m, "f").replace(/\d[\d.]{14,}(e[+-]?\d+)?/g, n => isNaN(n) ? n : String(+(+n).toPrecision(12)));
          let h = start;
          for (let i = 0; i < w.length; i++) h = Math.imul(h ^ w.charCodeAt(i), 16777619);
          // Now and then it fails, if there is something that may take care of that.
          // If calls overlap, nobody knows which of them asks first.
          const times = !fails ? 0 : overlapping ? 1 : (asks.get(call) ?? 0) + 1, luck = hash(w, start + times), bad = fails && luck % 2 === 0;
          if (fails) asks.set(call, times);
          const [e, how] = bad ? failure(luck) : [], shown = `${name}(${m.slice(1, -1)})${how ?? ""}`;
          note(own, shown);
          if (bad) {
            if (t.of.k !== "promise") throw e;
            promised++;
            if (!overlapping) return rejection(e, shown);
            const ms = LATE[luck >>> 5 & 3];
            took_so_long(call, ms);
            return new Promise((_, no) => { in_time(() => { failures.set(e, `${run} ${shown}`); no(e); }, ms); });
          }
          const keep = [seed, label, labels, origin, calls, pool, from_answer];
          if (pool_then) { pool = Object.create(null); from_answer = true; }
          // It may be called later, when another run has begun.
          calls = own;
          // What a function gives is called after the call.
          [seed, label, labels, origin] = [h, "", Object.create(null), call];
          lasts = 0;
          const v = make(t.of, deep + 1);
          if (lasts && t.of.k === "promise") took_so_long(call, lasts);
          [seed, label, labels, origin, calls, pool, from_answer] = keep;
          return v;
        };
        names.set(f, name);
        return f;
      });
    }
    throw new Error("kind " + t.k);
  };
  // What a class is made of in the end, as `Map` in `class Cache extends Map`.
  const base = C => {
    let p = C.prototype;
    while (p !== null && !BASIC.has(p)) p = Object.getPrototypeOf(p);
    return p === Object.prototype ? null : p;
  };
  const word = name => /^[A-Za-z_$][\w$]*$/.test(name) ? name : "Object";
  const keys = new Map();
  const key = k => {
    if (!keys.has(k)) keys.size > 5000 ? keys.clear() : 0, keys.set(k, /^[A-Za-z_$][\w$]*$/.test(k) ? k : JSON.stringify(k));
    return keys.get(k);
  };
  // As it could be written in the source. `functions` counts what cannot be compared.
  const show = (v, seen) => {
    quiet++;
    try { return written_out(v, seen); } finally { quiet--; }
  };
  const written_out = (v, seen = []) => {
    if (v === unread) return "...";
    if (twice !== null && twice.times.get(v) > 1) {
      if (twice.names.has(v)) return twice.names.get(v);
      twice.names.set(v, `x${twice.names.size + 1}`);
      const { times } = twice, name = twice.names.get(v), n = times.get(v);
      times.set(v, 1);
      const text = written_out(v, seen);
      times.set(v, n);
      return `${name} = ${text}`;
    }
    if (typeof v === "string") return JSON.stringify(v);
    if (typeof v === "number") return Object.is(v, -0) ? "0" : String(v);
    if (typeof v === "bigint") return v + "n";
    if (typeof v === "function" && components.has(v)) return mark(components.get(v));
    if (typeof v === "function" && names.has(v)) return plainly ? "a function" : mark(names.get(v));
    if (typeof v === "function" && called.has(v)) {
      // In what one of them gives it counts which one it is.
      const name = called.get(v);
      if (stepping && name !== "") { if (name === null) functions++; return mark(name ?? ""); }
      const more = seen.includes(v) ? [] : Object.keys(v).sort().filter(k => v[k] !== undefined);
      return mark("") + (more.length ? ` & { ${more.map(k => `${key(k)}: ${show(v[k], [...seen, v])}`).join(", ")} }` : "");
    }
    if (typeof v === "function" || typeof v === "symbol") { functions++; return typeof v === "symbol" ? "a symbol" : mark(""); }
    if (v === null || typeof v !== "object") return String(v);
    if (beyond.has(v)) return marked ? beyond.get(v) : unmarked(beyond.get(v));
    if (queries.has(v)) return `new URLSearchParams(${JSON.stringify(v.toString())})`;
    if (owned.has(v)) { const { m, args } = owned.get(v), name = job.session.id[1]; return `${m ? `${name}.${m.name}` : `new ${name}`}(${args.map(x => show(x, seen)).join(", ")})`; }
    if (seen.includes(v)) return "itself";
    if (around !== null) {
      const [C, s, o] = around;
      if (o !== undefined && v === o) return "itself";
      if (v instanceof C && !BASIC.has(base(C))) return sessions.seen_as(v, seen, C, s);
    }
    if (seen.length > 12) { functions++; return "..."; }
    if (elements.has(v)) return element(elements.get(v), seen);
    const inside = [...seen, v], all = x => Array.from(x, y => show(y, inside)).join(", ");
    if (ArrayBuffer.isView(v) && v.length !== undefined) return `new ${word(v.constructor?.name)}([${Array.from(v).join(", ")}])`;
    if (v instanceof Promise || v instanceof WeakMap || v instanceof WeakSet || v instanceof ArrayBuffer) { functions++; return "..."; }
    // Private fields, getters of a class and what an iterator gives cannot be seen.
    const type = Object.getPrototypeOf(v), own = asked !== null && v instanceof asked ? { id: job.session.id, name: job.session.id[1], inner: job.session.inner } : known_class(v);
    if (own) met.add(JSON.stringify(own.id));
    if (own && !(asked !== null && v instanceof asked) && !sure_of(v) || !own && type !== null && !BASIC.has(type) || Object.getOwnPropertySymbols(v).length) functions++;
    const name = !own ? "" : marked ? `\uFDD4${JSON.stringify(own.id)}\uFDD5 ` : `${own.name} `;
    // What a list, an error and so on have besides what makes them one.
    const more = usual => {
      // Nearly all lists have nothing else, and there are many.
      if (Array.isArray(v) && v.length && Object.keys(v).at(-1) === String(v.length - 1)) return "";
      const names = Object.keys(v).filter(k => !usual.test(k) && v[k] !== undefined && !((job.session || in_view || giving) && own?.inner.includes(k))).sort();
      if (giving && !in_view && own) for (const k of own.inner) if (Object.hasOwn(v, k) && v[k] !== undefined && !usual.test(k)) hidden_in(k, v[k], inside);
      if (v instanceof Error && Object.hasOwn(v, "cause") && v.cause !== undefined) names.push("cause");
      if (v instanceof AggregateError) names.push("errors");
      return names.length ? ` & { ${[...new Set(names)].map(k => `${key(k)}: ${show(v[k], inside)}`).join(", ")} }` : "";
    };
    if (Array.isArray(v)) return `${name}[${all(v)}]${more(/^(\d+|index|input|indices)$/)}`;
    if (v instanceof RealDate) return `${name}new Date(${isNaN(v) ? "NaN" : JSON.stringify(v)})${more(/^$/)}`;
    if (v instanceof RegExp) return name + String(v) + more(/^$/);
    if (v instanceof Error) return `${name}new ${word(v.name)}(${show(v.message, inside)})${more(/^(name|message|stack)$/)}`;
    if (v instanceof Map) return `${name}new Map([${all(v)}])${more(/^$/)}`;
    if (v instanceof Set) return `${name}new Set([${all(v)}])${more(/^$/)}`;
    const start = `${name}{`;
    const fields = [];
    for (const k of Object.keys(v).sort()) {
      let value;
      try { value = v[k]; } catch { fields.push(`${key(k)}: throws`); continue; }
      if (value === undefined || in_view && own?.inner.includes(k)) continue;
      // What a caller cannot read is compared, but no difference that anybody could name.
      if (own && (job.session || giving) && own.inner.includes(k)) { hidden_in(k, value, inside); continue; }
      if (!bare) { fields.push(`${key(k)}: ${written_out(value, inside)}`); continue; }
      fields.push(field(k, value, inside));
    }
    return fields.length ? `${start} ${fields.join(", ")} }` : `${start}}`;
  };
  // A number for all that was left out, in whichever order.
  const hidden_in = (k, value, inside) => {
    // If all that it can be asked for is asked, another name for a field is no difference. Two
    // that changed their places are one.
    const top = job.object?.whole && inside.length === 1 && inside[0] === given_object, all = top && known_class(given_object)?.inner;
    const text = `${top ? Object.keys(given_object).filter(x => all?.includes(x)).indexOf(k) : k} ${written_out(value, inside)}`;
    inner = inner + hash(text, 7) >>> 0;
  };
  const field = (k, value, inside) => {
    if (listed(k, value)) { lists.push(classes(value, false)); return `${key(k)}: .`; }
    const keep = within;
    // As in `classNames={{ root: "flex p-2" }}`.
    within ||= k === "classNames";
    const text = show(value, inside);
    within = keep;
    return `${key(k)}: ${text}`;
  };
  let job, forwards, planned, recalled = null, around = null, inner = 0, asked = null, twice = null;
  // Set while something is looked at once more. What is longer than that is not, as it would take too long.
  let in_view = false;
  // The function itself, which is called once more if something stays from one call to the next.
  let itself;
  // The object of a class that a function gave, whose methods are called.
  let given_object;
  // Set while something is shown that came from a function that a function gives.
  let giving = false;
  const LONG = 30000;
  const owned = new WeakMap(), sessions = __sessions({
    random, pick, passes: ms => new Promise(done => { passes(done, ms); }),
    durations: () => [1, 10, 1000, ...numbers, ...counted].filter(n => n >= 1 && n <= 1e10), show: (v, seen) => show(v, seen), given_for: list => given_for(list), owned,
    state: {
      // What looked at something, and what could not be made, since it was asked the last time.
      reset: () => { const was = [looked, ended, late]; looked = late = false; ended = undefined; return was; },
      // If something could not be read, that is all there is to it.
      keep: () => [ended, late, came],
      unread: kept => { if (came === kept[2]) return false; const why = ended; [ended, late] = kept; return why; },
      shown: (v, itself) => {
        const had = [marked, functions];
        marked = true; functions = 0;
        const text = itself ? "itself" : show(v), count = functions;
        [marked, functions] = had;
        return [text, count];
      },
      // How long it takes does not count if that was made up.
      clock: () => overlapping ? 0 : clock,
      now: () => clock,
      // Whose turn it is from now on.
      turn: n => { turn = n; at_once = false; },
      // Of which call something was answered just now. Nothing if answers take their time.
      whose: () => in_turn ? turn : undefined,
      waiting: () => to_come.length > 0,
      bring: (whose, is_done) => in_turn ? bring(whose, is_done) : Promise.resolve(),
      // How often a promise was asked for from outside.
      promised: () => promised,
      passes: ms => new Promise(done => { passes(done, ms); }),
      // Until it is done, but not for longer than that.
      within: (p, ms) => new Promise(done => { const t = known_timers.get(later(done, ms, [], false)); t.last = true; p.then(() => { clear(t.handle); done(); }); }),
      // Which class is asked, and which object. The same goes for what others are given.
      // One that is a `Map`, a list or an error, with all that is in it.
      all: v => {
        const had = [marked, functions, around];
        marked = true; around = null;
        functions = 0;
        const text = show(v), count = functions;
        [marked, functions, around] = had;
        return [text, count];
      },
      is_far: why => reasons.has(why),
      // The functions that can be called in something that was given. From now on they are known.
      hand_out: (v, gives) => gives.map(g => { const [on, f] = reach(v, g.path); return { path: g.path, on, f }; }).filter(({ f }) => typeof f === "function" && !names.has(f) && !components.has(f) && !beyond.has(f) && (called.set(f, ""), true)),
      tried: (m, path) => tries[[m.label || m.name, ...path].join(".")] ??= [0, 0],
      alone: p => { if (!rejected.has(p)) p.catch(() => { note(calls, "an error that nobody catches"); }); },
      about: (C, s, o) => { around = [C, s, o]; asked = C; },
      // Whatever is in there more than once gets a name, because it is the same one.
      name: all => {
        if (all === null) { twice = null; return; }
        const times = new Map(), count = (v, deep) => {
          if (typeof v !== "function" && (v === null || typeof v !== "object") || elements.has(v) || beyond.has(v) || components.has(v)) return;
          times.set(v, (times.get(v) ?? 0) + 1);
          if (times.get(v) > 1 || deep > 6 || typeof v === "function") return;
          if (owned.has(v)) owned.get(v).args.forEach(x => count(x, deep + 1));
          else if (Array.isArray(v) || v instanceof Set) v.forEach(x => count(x, deep + 1));
          else if (v instanceof Map) v.forEach((x, k) => { count(k, deep + 1); count(x, deep + 1); });
          else if (Object.getPrototypeOf(v) === Object.prototype) for (const d of Object.values(Object.getOwnPropertyDescriptors(v))) count(d.value, deep + 1);
        };
        all.forEach(v => count(v, 0));
        twice = { times, names: new Map() };
      },
      // In some of the runs what it gave is handed back to it.
      hands_back: (p, gave, where) => hands_back() && hash(where, run) % 8 < 5 ? handed_back(p, gave, where, overlapping) : undefined,
      kept_of: v => kept_of(v),
      still: v => still(v), LONG,
      can_go_back: v => can_go_back(v),
      is_own: (v, C) => !beyond.has(v) && !elements.has(v) && v instanceof C,
      is_promise: v => v !== null && typeof v === "object" && !elements.has(v) && !beyond.has(v) && v instanceof Promise,
    },
  });
  // Arguments for these parameters.
  // Texts and numbers in what a component was given, by the names of their fields. An `id`
  // that somebody gives back is one of those that are there.
  let foreign = false;
  const words_near = v => {
    // One that is there twice is looked at twice, as a copy of it would be.
    const all = [], around = [];
    const look = (v, name, deep) => {
      if (all.length > 200) return;
      if (typeof v === "string" || typeof v === "number") all.push([name, v, deep]);
      else if (deep < 5 && v !== null && typeof v === "object" && !around.includes(v) && (Array.isArray(v) || simple(v))) {
        around.push(v);
        if (Array.isArray(v)) v.slice(0, 50).forEach(x => look(x, name, deep + 1));
        else for (const k of Object.keys(v).sort()) if (!/^style$|class(?:Name|Names)?$/i.test(k)) look(v[k], k, deep + 1);
        around.pop();
      }
    };
    look(v, "", 0);
    return all;
  };
  const from_near = (p, near, sure) => {
    const kinds = p.type.k === "or" ? p.type.of.map(t => t.k) : [p.type.k], fits = near.filter(([, v]) => kinds.includes(typeof v));
    if (!fits.length) return;
    if (/^_?id$|^key$|Id$/.test(p.name)) {
      if (p.optional && random() < .3) return [undefined];
      const own = fits.filter(([k]) => k === p.name), named = own.length ? own : fits.filter(([k]) => /^_?id$/.test(k)), least = Math.min(...named.map(x => x[2]));
      // That of a post, and not that of its author.
      const ids = [...new Set((sure ? named.filter(x => x[2] === least) : named).map(([, v]) => v))];
      // A row gives back its own one. In some of the runs it is another, and then nobody knows
      // whether that ever happens. Whoever has something from a context may give any.
      if (sure && ids.length === 1 && !kinds.includes("null") && !kinds.includes("undefined")) {
        if (hash("ids", run) % 3 || random() < .4) return [ids[0]];
        foreign = true;
        const others = [...new Set(fits.filter(([k, v]) => /^_?id$|Id$/.test(k) && v !== ids[0]).map(([, v]) => v))];
        return others.length && random() < .7 ? [pick(others)] : undefined;
      }
      return ids.length && random() < .65 ? [pick(ids)] : undefined;
    }
    return random() < .25 ? [pick(fits)[1]] : undefined;
  };
  // What was given before is handed back, as `item.id` to `toggle`, or `conn` to `release`.
  // `gave` has all that was given and looked at so far, so it is the same in both versions.
  // No random number is taken for it, as the others would not be the same ones then. Gives
  // the place of it and the way to it, or nothing.
  const fits_in = (t, v, deep = 0) => {
    switch (t.k) {
      case "number": case "string": case "boolean": case "bigint": case "undefined": return typeof v === t.k;
      case "null": return v === null;
      case "is": return v === t.v;
      case "any": return true;
      case "or": return t.of.some(x => fits_in(x, v, deep));
      case "cut": return !!t.type && deep < 6 && fits_in(types[t.type], v, deep + 1);
      case "own": return v !== null && typeof v === "object" && !beyond.has(v) && !elements.has(v) && asked !== null && v instanceof asked;
      case "list": return Array.isArray(v) && (deep > 2 || v.slice(0, 20).every(x => fits_in(t.of, x, deep + 1)));
      case "object": {
        if (v === null || typeof v !== "object" || Array.isArray(v) || elements.has(v) || beyond.has(v) || refs.has(v)) return false;
        // Nothing of it is run to find that out.
        return t.fields.some(f => f[1].k !== "more" && f[0] in v) && t.fields.every(([name, f, optional]) => {
          if (f.k === "more") return true;
          const d = Object.getOwnPropertyDescriptor(v, name);
          return d === undefined ? optional || name in v : !("value" in d) || deep > 2 || optional && d.value === undefined || f.k === "function" ? true : fits_in(f, d.value, deep + 1);
        });
      }
      case "date": return v instanceof Date;
      case "map": return v instanceof Map;
      case "set": return v instanceof Set;
      case "regexp": return v instanceof RegExp;
      case "error": return v instanceof Error;
      case "bytes": return ArrayBuffer.isView(v);
      case "tuple": return Array.isArray(v) && v.length === t.of.length;
      case "record": return v !== null && typeof v === "object" && !beyond.has(v) && !elements.has(v) && (t.of.k === "any" || simple(v) && (deep > 2 || Object.values(v).slice(0, 20).every(x => fits_in(t.of, x, deep + 1))));
      // It is in something that came from the code itself.
      default: return deep > 0;
    }
  };
  const can_go_back = v => typeof v === "string" || typeof v === "number" || v !== null && typeof v === "object" && !elements.has(v) && !beyond.has(v) && !refs.has(v);
  const hands_back = () => hash("back", run) % 3 > 0;
  // All that is in something that was given, with the way to it, as it was when that was looked
  // at. A list may be another one later, and how far it is then may depend on who was faster.
  const kept_of = v => {
    const all = [], around = [], look = (v, path) => {
      if (all.length > 60 || v === undefined || v === null || typeof v === "boolean" || typeof v === "function") return;
      all.push([path, v]);
      if (typeof v !== "object" || path.length > 3 || around.includes(v) || !Array.isArray(v) && !simple(v)) return;
      around.push(v);
      for (const k of Array.isArray(v) ? Object.keys(v).slice(0, 10) : Object.keys(v).sort()) { const d = Object.getOwnPropertyDescriptor(v, k); if (d && "value" in d) look(d.value, [...path, k]); }
      around.pop();
    };
    look(v, []);
    return all;
  };
  // How something looks by now that was looked at before. Nothing is known if it cannot be read.
  // What is private may be filled at any time, as a sum that is kept, and nobody sees that.
  const still = v => {
    const had = [marked, functions, looked, ended, late, came];
    marked = in_view = true;
    const text = show(v), unreadable = came !== had[5] || looked !== had[2];
    [marked, functions, looked, ended, late, came] = had;
    in_view = false;
    return unreadable ? "" : text;
  };
  const still_at = (v, path) => path.reduce((o, k) => o === null || o === undefined ? undefined : o[k], v);
  // `loose` if calls overlap. Gives which one it is, the way to it, the value, and how that is
  // written if it is not there any more. Only what was seen counts for it: what is there now
  // may not be the same in both versions.
  const handed_back = (p, gave, where, loose) => {
    // One of those that `...items` takes.
    if (p.rest) { if (p.type.k !== "list") return; p = { ...p, rest: false, type: p.type.of }; }
    if (!gave.length) return;
    const h = hash(where, run + 77), kinds = p.type.k === "or" ? p.type.of : [p.type], is_id = /^_?id$|^key$|Id$/.test(p.name), names_of = w => w.filter(k => !/^\d+$/.test(k));
    const plain = kinds.some(t => ["number", "string"].includes(t.k)), all = [];
    gave.forEach((kept, n) => {
      const ways = kept.filter(([path, v]) => {
        const name = names_of(path).at(-1), object = typeof v === "object";
        // A text or a number in something has to have the name for it.
        if (!object && path.length && name !== undefined && name !== p.name && !(is_id && /^_?id$/.test(name))) return false;
        if (object && loose && (path.length || Array.isArray(v))) return false;
        return fits_in(p.type, v);
      });
      // The nearest one is the one that is meant, and not that of something in it.
      const least = Math.min(...ways.map(([w]) => names_of(w).length)), near = plain ? ways.filter(([w]) => names_of(w).length === least) : ways;
      if (near.length) all.push([n, near]);
    });
    if (!all.length) return;
    const [n, ways] = all[(h >>> 4) % all.length], [path, v] = ways[(h >>> 12) % ways.length];
    return [n, path, v, typeof v === "object" ? "" : show(v), still_at(gave[n][0][1], path) !== v];
  };
  const given_for = (list, near, sure = false) => {
    const a = [];
    for (const p of list) {
      label = p.name;
      const known = near && !p.rest && from_near(p, near, sure);
      if (known) { a.push(known[0]); continue; }
      if (p.rest) { const l = make(p.type, 1); a.push(...Array.isArray(l) ? l : []); break; }
      a.push(p.optional && random() < .3 ? undefined : make(p.type, 0));
    }
    return a;
  };
  // The same for all runs.
  globalThis.__job = j => { job = j; types = j.types; forwards = j.forwards; };
  // What there was before anything was called. An answer may be one of these objects again, or
  // one that is there once for each type, so two answers may be the same object. None of them
  // depends on what somebody asked before.
  let pool_then, from_answer = false, shelf = new Map();
  const on_shelf = (t, deep) => {
    const k = shapes.get(t);
    if (!shelf.has(k)) {
      const had = [seed, label, labels, origin, pool, from_answer];
      [seed, label, labels, origin, pool, from_answer] = [hash(k, run + 11), "", Object.create(null), "shared", Object.create(null), false];
      try { shelf.set(k, make(t, deep)); } finally { [seed, label, labels, origin, pool, from_answer] = had; }
    }
    return shelf.get(k);
  };
  const pool_of = from => Object.assign(Object.create(null), Object.fromEntries(Object.entries(from).map(([k, all]) => [k, [...all]])));
  const take = i => { from_answer = false; shelf = new Map(); const all = taken(i); pool_then = pool_of(pool); return all; };
  const taken = i => {
    // The run before may have been cut off anywhere.
    flush();
    overlapping = in_turn = at_once = false; takes = new Map(); to_come = []; turn = -1;
    root = undefined;
    foreign = false;
    frame = 0; frames.clear(); stepping = false; quiet = 0; recalled = null; around = asked = null;
    clock = gone = said_at = since = 0; took = ""; timers = []; over = false; ending = undefined;
    seed = i * 7919 + 13; largest = 0; marked = false; ended = undefined; some = i % 3; calls = []; functions = 0; looked = false; given = 0; kinds = ""; lists = []; merged = new Set(); merges = []; opened = 0; asks = new Map(); run = i; dice = dice0 = i * 7919 + 13; failing = job.fails && i % 5 === 4; pool = Object.create(null); bare = false; labels = Object.create(null); origin = undefined;
    numbers = job.literals.filter(x => typeof x === "number");
    texts = job.literals.filter(x => typeof x === "string");
    told = job.examples.filter(x => typeof x === "string");
    counted = job.examples.filter(x => typeof x === "number");
    fields = job.fields;
    own_json = []; own_words = [];
    renew_browser();
    const json_of = a => {
      if (!job.storages) return a;
      // Whoever looks into one that cannot be read is found out, but this is nobody.
      const had = [looked, ended, late, came];
      quiet++;
      try { for (const x of a) { let t; try { t = JSON.stringify(x); } catch {} if (typeof t === "string" && t.length < 300) own_json.push(t); for (const s of [x, ...x !== null && typeof x === "object" && Object.getPrototypeOf(x) === Object.prototype ? Object.values(x) : []]) if ((typeof s === "string" || typeof s === "number") && String(s).length < 40 && own_words.length < 6) own_words.push(String(s)); } } catch {} finally { quiet--; [looked, ended, late, came] = had; }
      return a;
    };
    if (!job.session) {
      const all = json_of(given_for(job.parameters));
      // What is around a component, or nothing.
      around_it = [];
      around_it = around_anew();
      moves = 0; watched = undefined;
      if (job.router) here = somewhere(true);
      return all;
    }
    // What was put in is asked for again.
    recalled = Object.create(null);
    overlapping = sessions.overlaps(job.session, i);
    in_turn = overlapping && !(job.timers === true && i % 8 === 5);
    const made = job.session.object ? given_for(job.parameters) : [];
    planned = [made, sessions.plan(job.session, i, job.parameters)];
    recalled = null;
    return json_of([...made, ...planned[1].steps.flatMap(step => step.args)]);
  };
  const LOOKED = "it looks inside of an element, or of a component that is not run";
  let out, waiting, recent, begun = [0, 0];
  // What looked at something it must not look at, of those that waited.
  const settle = () => {
    if (looked || ended) for (const i of waiting) out[i] = Object.assign([looked ? "looks" : "cut", ended ?? "", "", [], 0, ""], out[i]?.[17] && { 16: out[i][16], 17: out[i][17] });
    // Something that went on after the last calls, which nobody has waited for.
    if (reasons.has(ended) || (looked || ended) && begun[1] - begun[0] === 1) for (let i = begun[0]; i < begun[1]; i++) {
      if (!job.session) out[i] = Object.assign([looked ? "looks" : "cut", ended ?? "", "", [], 0, ""], out[i]?.[17] && { 16: out[i][16], 17: out[i][17] });
      else if (out[i] && !reasons.has(ended)) out[i] = recent.asked.some(m => m.target) || recent.hit >= 0 ? ["cut", ended ?? LOOKED, "", [], 0, ""] : ["void", "", "", [], 0, ""];
      else if (out[i]) out[i] = sessions.itself(recent) ? ["cut", ended, "", [], 0, ""] : blamed(ended, sessions.late_ones(recent), true);
    }
    waiting = [];
    looked = late = false;
    ended = undefined;
  };
  // One object and what it is asked. Those that wait at the end are in `asking`.
  let asking = new Map();
  const blamed = (why, all, late) => ["void", why, JSON.stringify(all.map(m => [m.label || m.name || "[Symbol.iterator]", m.near, late])), [], 0, ""];
  const session = (at, i, a, before, heard) => {
    const S = recent = { odd: 0 }, [made, steps] = planned, high = largest;
    inner = 0;
    called = new Map();
    const end = () => {
      S.done_with = true;
      asking.delete(at);
      if (S.how === "returns") for (const [m, path, n] of S.given) {
        // Of others it is enough that they came to the part that has changed.
        const t = tries[[m.label || m.name, ...path].join(".")];
        if (!t) continue;
        t[0]++;
        // Whether anything can be seen from then on.
        if (heard.length || S.steps.slice(n).some(x => !["", "undefined", "itself", "a promise", "a promise of undefined"].includes(x))) t[1]++;
      }
      around = asked = null;
      const text = S.steps.join("\uFDDB"), plain = unmarked(text), after = show(a);
      out[at] = [S.how, S.how === "cut" ? S.why : text, after === before ? "" : after, heard, S.odd, "", plain === text ? undefined : plain, [], high, S.hit, S.threw, S.done, steps.odd, inner, S.unread.map(m => [m.label || m.name || "[Symbol.iterator]", m.near])];
      if (overlapping) out[at][27] = true;
      // Which answer comes first is only known from that.
      if (takes.size) out[at][26] = [...takes].map(([call, [n, ms]]) => [n, call, ms]);
      if (S.how === "cut") out[at] = ["cut", S.why, "", [], 0, ""];
      // Which of the others could not be run, and whether it has to do with the one that has changed.
      if (S.how === "void") out[at] = S.far ? blamed(S.why, S.far, S.late) : ["void", "", "", [], 0, ""];
    };
    asking.set(at, () => {
      if (S.over) { S.how = "void"; S.why = MANY; S.far = []; } else S.waits?.();
      S.how ??= "void";
      end();
    });
    const r = sessions.drive(world.__load(), job.session, made, steps, S);
    if (r === undefined) end();
    else r.then(end);
  };
  const reason_now = () => ended;
  // What it gives may be a function, or an object with some. Those of `job.gives` are called as
  // well, with the same arguments in both versions.
  let called = new Map(), stepping = false;
  // For each of them how often it came to an end, and whether anything was to be seen then.
  const tries = Object.create(null);
  let uses = [];
  globalThis.__tries = () => JSON.stringify(tries);
  const reach = (v, path) => {
    let on, x = v;
    for (const k of path) {
      if (x === null || typeof x !== "object" && typeof x !== "function" || elements.has(x) || beyond.has(x) || components.has(x) || Array.isArray(x) && !/^\d+$/.test(k)) return [];
      let o = x, d;
      while (o !== null && !BASIC.has(o) && o !== Function.prototype && !(d = Object.getOwnPropertyDescriptor(o, k))) o = Object.getPrototypeOf(o);
      [on, x] = [x, d?.value];
    }
    return [on, x];
  };
  const getter = (v, k) => {
    let o = v, d;
    while (o !== null && typeof o === "object" && !BASIC.has(o) && !(d = Object.getOwnPropertyDescriptor(o, k))) o = Object.getPrototypeOf(o);
    return d?.get ? [v, () => v[k]] : [];
  };
  // `off = result.on(f)` gives one as well. Those have a `()` in their path, `from` is what
  // comes before that.
  // One with several signatures is there once for each of them, with `#2` at the end.
  const ways = () => job.ways ??= job.gives.map(g => /^#\d+$/.test(g.path.at(-1)) ? { ...g, path: g.path.slice(0, -1), way: g.path.at(-1) } : g);
  const at_path = path => path.map(k => k === "()" ? k : /^\d+$/.test(k) ? `[${k}]` : /^[A-Za-z_$][\w$]*$/.test(k) ? `.${k}` : `[${JSON.stringify(k)}]`).join("");
  const handed_out = (v, from = [], more) => ways().filter(({ path }) => from.length ? path.length >= from.length && from.every((k, n) => path[n] === k) : !path.includes("()")).map(({ path, params, back, get, set, own, way = set ? " =" : "" }) => ({ name: own ?? at_path(set ? [set] : path), way, path, params, back, get, set, own, to: own ? [undefined, itself] : set ? [v, x => { v[set] = x; }] : get ? getter(v, path[0]) : from.length === path.length ? [undefined, v] : reach(v, path.slice(from.length)), ...more })).filter(({ to: [, f] }) => typeof f === "function" && !names.has(f) && !components.has(f) && !beyond.has(f));
  const use = (at, all, v, a, heard) => {
    // What was there before any of them was called is compared first.
    flush();
    const base = [...out[at]];
    base[3] = [...heard];
    const kept = out[at], used = { names: new Set(), heard, before: heard.length }, store = Object.create(null), objects = Object.create(null), steps = [];
    uses.push(used);
    for (const g of all) tries[g.name + g.way] ??= [0, 0];
    kept[16] = all.map(g => g.name).join();
    kept[17] = base;
    const root = job.parameters.some(p => p.name === "result") ? "what_it_gave" : "result";
    // What is private in that is counted on its own, as for classes: nobody can see it.
    let hidden = 0;
    const seen = f => {
      const had = [marked, functions, inner];
      marked = giving = true; functions = inner = 0;
      const text = f(), count = functions;
      hidden = hidden + inner >>> 0;
      [marked, functions, inner] = had; giving = false;
      return [text, count];
    };
    const [first_v] = seen(() => show(v)), [first_a] = seen(() => show(a));
    let left = 1 + below(job.hinted ? 16 : 6), open = 0, bad, done_with = false, names_given = 1;
    // What the functions gave that were called, with functions of its own.
    const handed = [];
    // What they gave that can be handed back, and the names of it.
    const gave = [], gave_names = [];
    let longer = false, loose = false;
    // All objects that were made for a call so far.
    const had_it = new Set();
    // Whether one of them came to something that cannot be read. That is forgotten when it waits.
    const stop_here = () => { if (looked || ended !== undefined) { bad ??= looked ? ["looks", "", "", [], 0, ""] : ["cut", ended, "", [], 0, ""]; left = 0; } };
    const never_done = ["waits", "", "", [], 0, ""];
    never_done[16] = kept[16]; never_done[17] = base;
    // The end comes only after these calls.
    ending = undefined;
    const finish = () => {
      // Whoever got something still has it. What was done after that may have changed it, as
      // with a list that was handed out and not a copy of it.
      if (!loose) gave.forEach(([[, x]], n) => { if (typeof x === "object" && gave[n].long < LONG) steps.push(`\uFDDF${gave_names[n]}\uFDDF\uFDDF\uFDDF-\uFDDF\uFDDC${still(x)}`); });
      const [then_v] = seen(() => show(v)), [then_a] = seen(() => show(a));
      if (then_v !== first_v) steps.push(`\uFDDCwhat it gave is ${then_v} then`);
      if (then_a !== first_a) steps.push(`\uFDDCthe arguments are ${then_a} then`);
      if (job.timers) {
        since = clock;
        ending = () => { const [x] = seen(() => show(v)), [y] = seen(() => show(a)); if (x !== then_v) note(heard, `what it gave is ${x} then`); if (y !== then_a) note(heard, `the arguments are ${y} then`); };
      }
      const text = steps.map(s => "\uFDDB" + s).join(""), plain = unmarked(text);
      if (kept[6] !== undefined || plain !== text) kept[6] = (kept[6] ?? unmarked(kept[1])) + plain;
      kept[1] += text;
      kept[8] = Math.max(kept[8], largest);
      kept[13] = (kept[13] ?? 0) + hidden >>> 0;
      stop_here();
      if (bad) { bad[16] = kept[16]; bad[17] = base; }
      out[at] = bad ?? kept;
    };
    // Goes on until something waits.
    const go = () => {
      for (stop_here(); left-- > 0; stop_here()) {
        if (job.timers && steps.length && random() < .4) {
          const ms = pick([1, 10, 1000, ...numbers.filter(n => n >= 1 && n <= 1e6)]);
          steps.push(`wait(${ms})\uFDDC`);
          passes(next, ms);
          return true;
        }
        const which = handed.length && random() < .45 ? pick(handed) : pick(all), { name, way, path, params, back, get, set, own, of, to: [on, f] } = which, had = calls, t = tries[name + way] ??= [0, 0];
        // Somebody waits for what is called later.
        const gives = !path.includes("()") && job.gives.some(g => g.path[path.length] === "()" && path.every((k, n) => g.path[n] === k)), waits = random() < .7 || gives;
        used.names.add(name + way);
        // What was given is given again now and then, as for a cache. Of objects it is said.
        const pooled = pool;
        recalled = store; pool = Object.create(null);
        const args = given_for(params), again = new Set();
        recalled = null; pool = pooled;
        const backs = params.map((p, n) => hands_back() && hash(`${steps.length} ${n}`, run) % 8 < 5 ? handed_back(p, gave, `${steps.length} ${n}`, loose) : undefined);
        if (params.at(-1)?.rest && backs.at(-1)) args.splice(params.length - 1, Infinity, undefined);
        args.forEach((x, n) => {
          const k = `${name} ${n}`, same = random() < .3;
          if (backs[n]) { args[n] = backs[n][2]; if (backs[n][4]) (kept[28] ??= []).push(`${steps.length} ${n}`); return; }
          if (x === null || typeof x !== "object" || beyond.has(x) || elements.has(x)) return;
          if (same && objects[k]) { args[n] = objects[k]; again.add(n); } else { objects[k] = x; if (had_it.has(x)) again.add(n); }
          had_it.add(args[n]);
        });
        const written = () => seen(() => args.map(x => show(x)).join(", "))[0], before = written(), begun_at = clock, place = steps.length;
        const written_as = of ? of.name + at_path(path.slice(path.indexOf("()") + 1)) : own ?? root + name, before_it = of && seen(() => show(of.v))[0];
        const call = get ? written_as : `${written_as}${set ? " = " : "("}${args.map((x, n) => backs[n] ? `\uFDDF${[gave_names[backs[n][0]], at_path(backs[n][1]), backs[n][3], `${place} ${n}`].join("\uFDDF")}\uFDDF` : (again.has(n) ? "the same " : "") + seen(() => show(x))[0]).join(", ")}${set ? "" : ")"}`;
        steps.push("");
        const tell = (how, x, ok, promise) => {
          // Nobody has to call each of them, but each of them can be.
          let called_it = "";
          if (ok && own && x !== null && ["object", "function"].includes(typeof x) && !elements.has(x) && !beyond.has(x)) {
            // What another call of the same function gave is used in the same way. It may be the same object.
            const from = { v: x }, more = handed_out(x, [], { of: from }).filter(g => !g.own);
            if (more.length) { called_it = from.name = `${root}${++names_given}`; handed.push(...more); left += below(4); }
          } else if (ok && gives && !elements.has(x) && !beyond.has(x) && x !== v) {
            const from = { v: x }, more = handed_out(x, [...path, "()"], { of: from }).filter(g => !called.has(g.to[1]) || called.get(g.to[1]) === "");
            // One that is never called is noticed.
            for (const g of more) { called.set(g.to[1], ""); tries[g.name + g.way] ??= [0, 0]; }
            // One that is not used after that loses its name when it is shown.
            if (more.length) { called_it = from.name = `${root}${++names_given}`; handed.push(...more); left += below(3); }
          }
          // Of those that nobody waits for it is not known which one is there first.
          if (ok && (waits || !promise) && (x !== v || own) && !["nothing", "done"].includes(back) && can_go_back(x)) {
            called_it ||= `${root}${++names_given}`;
            gave.push(kept_of(x)); gave_names.push(called_it);
            // What was done with it may be seen only after some more calls.
            if (!longer && hands_back() && all.some(g => g.params.some(p => handed_back(p, [kept_of(x)], "")))) { longer = true; left += below(6); }
          }
          stepping = true;
          const [text, count] = ok ? seen(() => show(x)) : ["", 0];
          if (gave.length) gave.at(-1).long ??= text.length;
          stepping = false;
          kept[4] += count;
          const then = written(), changed = then === before ? "" : `, and the arguments are ${then || "none"} afterwards`;
          if (ok) { t[0]++; if (x !== undefined && x !== v || changed) t[1]++; }
          steps[place] = `${promise && waits ? "await " : ""}${call}\uFDDC${called_it ? `\uFDDE${called_it}\uFDDE` : ""}${how}${x === v && ok && !own ? "itself" : text}${promise && clock > begun_at ? ` after ${clock - begun_at} ms` : ""}${changed}${part_of()}`;
        };
        // What it is part of may be something else then.
        const part_of = () => { if (!of) return ""; const now = seen(() => show(of.v))[0]; return now === before_it ? "" : `, and what it is part of is ${now} then`; };
        let x;
        calls = heard;
        try { x = f.apply(on, args); } catch (e) {
          // Nothing is known from here on.
          if (e instanceof ReferenceError) { tell("\uFDDD"); left = 0; continue; }
          tell(e instanceof RangeError && /call stack/.test(e.message) ? "calls itself without an end" : "throws");
          continue;
        } finally { calls = had; }
        // Its type says that nobody looks at it.
        if (back === "nothing" && x !== undefined && !rejected.has(x)) { if (x !== null && typeof x === "object" && !elements.has(x) && !beyond.has(x) && x instanceof Promise) x.catch(() => { note(heard, "an error that nobody catches"); }); x = undefined; }
        if (rejected.has(x)) { rejected.get(x).catch(() => {}); tell("a promise that is rejected"); continue; }
        if (x !== null && typeof x === "object" && !elements.has(x) && !beyond.has(x) && x instanceof Promise) {
          open++;
          // All that is done at once is over before the next call. Its order says nothing.
          const go_on = () => { if (job.timers) passes(next, 0); else next(); };
          const done = () => { open--; if (waits) go_on(); else if (done_with && !open) finish(); };
          x.then(x => { tell("a promise of ", back === "done" ? undefined : x, true, true); done(); }, e => { if (e instanceof ReferenceError) left = 0; tell(e instanceof ReferenceError ? "\uFDDD" : "a promise that is rejected", undefined, false, true); done(); });
          if (!waits) { loose = true; go_on(); }
          return true;
        }
        tell("", x, true);
      }
      done_with = true;
      return false;
    };
    const next = () => { if (!go() && !open) finish(); };
    // Until then it waits.
    out[at] = never_done;
    next();
    stop_here();
    if (out[at] === never_done && !waiting.includes(at)) waiting.push(at);
  };
  // What an event brings. Whoever asks for something else has come to an end.
  // `undefined` if nobody can do that there.
  const DATES = { date: ["2026-01-15", "2025-12-31"], time: ["10:30", "00:00"], "datetime-local": ["2026-01-15T10:30"], month: ["2026-01"], week: ["2026-W03"], color: ["#aabbcc", "#000000"] };
  const written_in = v => Array.isArray(v) ? v.map(written_in).join("") : elements.has(v) ? written_in(elements.get(v).children) : typeof v === "string" || typeof v === "number" ? String(v) : "";
  const typed = ({ tag, props, children }) => {
    const was = props.value === undefined || props.value === null ? undefined : String(props.value), other = all => { const some = all.filter(v => v !== was); return some.length ? pick(some) : undefined; };
    if (props.disabled || props.readOnly) return;
    if (tag === "select") return other(on_page(children).filter(e => e.tag === "option" && !e.props.disabled).map(e => String(e.props.value ?? written_in(e.children))));
    if (props.type === "radio") return props.checked ? undefined : String(props.value ?? "on");
    if (props.type === "checkbox") return String(props.value ?? "on");
    if (props.type === "file") return;
    if (DATES[props.type]) return other(DATES[props.type]);
    let v = random() < .12 ? "" : text();
    // As long as the code asks for, or a bit too short.
    const long_enough = random() < .1 ? numbers.filter(n => n > 1 && n <= 300) : [];
    if (long_enough.length) v = "abcde fghij ".repeat(26).slice(0, pick(long_enough) - below(2));
    if (props.type === "range") { const [a, b] = [Number(props.min ?? 0), Number(props.max ?? 100)]; v = String(pick([a, b, Math.min(b, a + below(Math.max(1, b - a)))])); }
    else if (props.type === "number" && v) v = String(number());
    else if (tag === "input") v = v.replace(/[\r\n]/g, "");
    if (props.maxLength >= 0) v = v.slice(0, props.maxLength);
    return v === was ? props.type === "range" || props.maxLength >= 0 ? undefined : props.type === "number" ? v + "1" : v + "a" : v;
  };
  // Whom it is told, from the inside to the outside, and how it is done.
  const event_of = (own, k) => {
    const changes = /^on(Change|Input)$/.test(k), alone = /^on(Submit|MouseEnter|MouseLeave|PointerEnter|PointerLeave|Scroll|Load|Error)$/.test(k), inner = alone ? [] : on_page(own.children).filter(e => e.tag !== "option" && !fenced.has(e) && !e.props.disabled && (!changes || /^(input|select|textarea)$/.test(e.tag)));
    const takes = /^(input|select|textarea)$/.test(own.tag);
    if (changes && !takes && !inner.length) return;
    const from = inner.length && !takes && (changes || random() < .5) ? pick(inner) : own, { tag, props } = from;
    const writes = /^(input|textarea)$/.test(tag), ticks = props.type === "checkbox" || props.type === "radio";
    // Without a `value` it has what somebody wrote there.
    const free = writes && !ticks && props.value === undefined, value = changes ? typed(from) : /^onPaste/.test(k) || free && random() < .6 ? text() : String(props.value ?? props.defaultValue ?? "");
    if (value === undefined) return;
    const checked = ticks && (props.type === "radio" && changes || (props.checked === undefined ? random() < .5 : changes ? !props.checked : !!props.checked));
    const known = (what, own) => { const p = new Proxy({}, { ...closed, get: (_, k) => typeof k !== "string" || k === "then" ? undefined : Object.hasOwn(own, k) ? own[k] : never(`it looks at \`${k}\` of ${what}`) }); beyond.set(p, what); return p; };
    const about = ({ props, tag }) => known("what an event is about", { name: props.name ?? "", id: props.id ?? "", type: props.type ?? "", tagName: tag.toUpperCase(), value: String(props.value ?? ""), checked: !!props.checked });
    const target = known("what an event is about", { name: props.name ?? "", id: props.id ?? "", type: props.type ?? "", tagName: tag.toUpperCase(), value, checked });
    const says = what => () => { note(calls, `${what}()`); };
    const key = /^onKey/.test(k) ? pick(["Enter", "Escape", " ", "Tab", "a", "ArrowDown", "ArrowUp", ...texts.filter(t => /^(?:[A-Z][A-Za-z]+\d*|.)$/.test(t))]) : "";
    const with_keys = /^on(Key|Click|DoubleClick|Mouse|Pointer|AuxClick|ContextMenu|Wheel|Drag)/.test(k), pressed = Object.fromEntries(["shiftKey", "ctrlKey", "metaKey", "altKey"].map(n => [n, with_keys && random() < .15]));
    const button = /^onAuxClick/.test(k) ? pick([1, 2]) : /^on(Mouse|Pointer)(Down|Up)/.test(k) ? pick([0, 0, 1, 2]) : /^onContextMenu/.test(k) ? 2 : 0;
    let stopped = false, prevented = false;
    const it = { target, currentTarget: target, key, type: k.slice(2).toLowerCase(), ...pressed, button, defaultPrevented: false, preventDefault() { it.defaultPrevented = true; if (!prevented) says("preventDefault")(); prevented = true; }, stopPropagation() { stopped = true; }, isPropagationStopped: () => stopped, isDefaultPrevented: () => prevented, persist() {} };
    const event = known("an event", it), told = [];
    for (let e = from; e; e = alone ? undefined : parents.get(e)) if (typeof e.tag === "string" && typeof e.props[k] === "function") told.push([e.props[k], e === from ? target : about(e)]);
    const run_it = () => {
      let bad;
      for (const [f, where] of told) {
        if (stopped) break;
        it.currentTarget = where;
        // The others are told, too, if one of them fails.
        try { f(event); } catch (e) { bad ??= { e }; }
      }
      if (bad) throw bad.e;
    };
    const said = [changes && !ticks || !changes && free && value !== "" ? `${changes ? "" : "with "}${JSON.stringify(value)}` : changes && props.checked === undefined && ticks ? checked ? "checked" : "not checked" : "", key && JSON.stringify(key), ...Object.keys(pressed).filter(n => pressed[n]), button ? `button ${button}` : "", from === own ? "" : `on <${tag}> in it`].filter(t => t).map(t => ` ${t}`).join("");
    return [run_it, said];
  };
  const words_in = v => Array.isArray(v) ? v.map(words_in).join("") : elements.has(v) ? words_in(elements.get(v).children) : typeof v === "string" || typeof v === "number" ? String(v) : "";
  // Such as `value={{ open, toggle: () => ... }}`.
  const in_objects = e => typeof e.tag === "string" ? [] : Object.keys(e.props).sort().filter(k => k !== "style" && simple(e.props[k])).flatMap(k => Object.keys(e.props[k]).sort().filter(n => is_handler(e.tag, n, e.props[k][n], `${k}.${n}`)).map(n => [e, `${k}.${n}`, e.props[k][n]]));
  // Uses what was drawn as somebody in front of the page would, or whoever calls the hook.
  const play = (at, a, heard, again) => {
    flush();
    const r = root, begun_as = [...out[at]];
    begun_as[3] = [...heard];
    // Now the effects run, and what they change is what somebody sees.
    try { draw_all(r, true); } catch (e) { if (e instanceof ReferenceError) r.lost = true; r.broken = true; try { leave(r); } catch {} }
    flush();
    if (looked || ended !== undefined || r.lost) {
      out[at] = [looked ? "looks" : r.lost && ended === undefined ? "lost" : "cut", ended ?? "", "", [], 0, ""];
      out[at][17] = out[at][21] = begun_as;
      return;
    }
    if (r.broken) { again("throws", undefined); out[at][21] = begun_as; return; }
    again("returns", r.tree);
    const base = [...out[at]], kept = out[at], store = Object.create(null), steps = [], on_a_page = job.play === "page";
    base[3] = [...heard];
    kept[7] = [...kept[7] ?? []];
    // What can be called in each step. Where that is not the same, the steps are not either.
    let looked_at = {}, found_there = [];
    const all_there = () => {
      if (looked_at !== r.tree) [looked_at, found_there] = [r.tree, look_there()];
      return found_there;
    };
    const look_there = () => everywhere(r.tree).flatMap(e => Object.keys(e.props).sort().filter(k => is_handler(e.tag, k, e.props[k])).map(k => [e, k, e.props[k]]).concat(in_objects(e)));
    const all_of_page = () => all_there().filter(([e]) => !e.props.disabled && !fenced.has(e));
    // Which one it is, by what is written there. So one that nobody can use is noticed.
    const which = ([e, k, f]) => `${k} of <${called_as(e)}>\n${setters.has(f) ? "" : Function.prototype.toString.call(f)}`;
    // What `useImperativeHandle` gives to whoever has the `ref`.
    const handles = () => r.handle === null || typeof r.handle !== "object" ? [] : Object.keys(r.handle).sort().map(k => [`ref.${k}`, r.handle[k]]).filter(([, f]) => typeof f === "function" && !names.has(f) && !beyond.has(f) && asks_nothing(f));
    const callable = () => r.broken || r.lost ? "" : handles().map(([name]) => `${name} `).join("") + (on_a_page ? all_of_page().map(([e, k]) => `${typeof e.tag === "string" ? e.tag : "-"} ${k}`).join() : handed_out(r.tree).map(g => g.name).join());
    kept[16] = callable();
    kept[17] = base;
    kept[21] = begun_as;
    // Now and then somebody goes on with the same thing.
    const goes_on = random() < .08;
    let left = goes_on ? 8 + below(16) : 1 + below(6), bad, ending_now = false, last_one;
    const choose = (all, named) => { const x = goes_on && random() < .8 && all.find(x => named(x) === last_one) || pick(all); last_one = named(x); return x; };
    const stop_here = () => { if (looked || ended !== undefined) { bad ??= looked ? ["looks", "", "", [], 0, ""] : ["cut", ended, "", [], 0, ""]; left = 0; } };
    const never_done = ["waits", "", "", [], 0, ""];
    never_done[16] = kept[16]; never_done[17] = base; never_done[21] = begun_as;
    ending = undefined;
    // What is there now, once for people and once with the classes apart.
    const drawing = () => {
      if (r.lost) return ["\uFDDD", "\uFDDD"];
      if (r.broken) return ["it fails while it is drawn", "it fails while it is drawn"];
      const had = [marked, functions, bare, lists, kinds, called];
      called = new Map([...on_a_page ? everywhere(r.tree).flatMap(in_objects).map(([, , f]) => [f, ""]) : handed_out(r.tree).map(g => [g.to[1], g.name]), ...handles().map(([name, f]) => [f, name])]);
      functions = 0; lists = []; marked = bare = on_a_page;
      const held = () => r.handle === undefined ? "" : ` and its ref is ${show(r.handle)}`;
      const own = (on_a_page ? drawn([r.tree]).map(c => piece(c, [])).join("") || "nothing" : (marked = true, show(r.tree))) + held(), count = functions, found = lists;
      bare = marked = false;
      const plain = on_a_page ? (drawn([r.tree]).map(c => piece(c, [])).join("") || "nothing") + held() : unmarked(own);
      [marked, functions, bare, lists, kinds, called] = had;
      return [own, plain, count, found];
    };
    let last = drawing(), drawn_times = r.times;
    const all_given = [];
    const said = [];
    // What a `ref` gives is there from the start.
    if (r.handle !== undefined && !r.lost) { steps.push(`its ref\uFDDC${last[0]}`); said.push(`its ref\uFDDC${last[1]}`); kept[4] += last[2] ?? 0; }
    // How much there was after each step.
    const marks = [], mark_it = () => { marks.push([steps.length, heard.length, kept[7].length, kept[4]]); };
    mark_it();
    kept[22] = marks;
    let registered = {};
    const register = () => {
      if (!on_a_page || r.broken || r.lost || registered === r.tree) return;
      registered = r.tree;
      for (const x of all_there()) tries[which(x)] ??= [0, 0];
    };
    register();
    const tell = (call, how = "", plain = how) => {
      register();
      // Something may be changed in place, and nobody is told: then a page stays as it is.
      const still = drawn_times === r.times && !r.broken && !r.lost, now = still && on_a_page ? last : drawing(), same = now[1] === last[1];
      if (!same && still) [now[0], now[1]] = ["it is not drawn again, but what it gave is ", "it is not drawn again, but what it gave is "].map((t, i) => t + now[i]);
      drawn_times = r.times;
      if (now[0].includes("\uFDDD")) left = 0;
      if (!same) { kept[4] += now[2] ?? 0; kept[7].push(...now[3] ?? []); }
      const then = how => same ? how || "nothing changes" : how ? `${how}, and it gives ` : "";
      steps.push(`${call}\uFDDC${then(how)}${same ? "" : now[0]}`); said.push(`${unmarked(call)}\uFDDC${unmarked(then(plain))}${same ? "" : now[1]}`);
      last = now;
      kept[16] += `\n${callable()}`;
      mark_it();
      return !same;
    };
    const finish = () => {
      if (!ending_now) {
        ending_now = true;
        // What was changed in place and never drawn again may still be seen by somebody.
        if (on_a_page && drawn_times === r.times && !r.broken && !r.lost) { const now = drawing(); if (now[1] !== last[1]) kept[25] = now[0]; }
        const before = heard.length;
        try { leave(r); } catch { steps.push("\uFDDCremoving it throws"); said.push("\uFDDCremoving it throws"); }
        flush();
        // What it does when it is taken off the page.
        const all = heard.slice(before).map(c => c.replace(/\uFDD7[^]*/, "")).join("; ");
        if (all) { steps.push(`it is removed\uFDDCcalls ${all}`); said.push(`it is removed\uFDDCcalls ${unmarked(all)}`); }
      }
      if (job.timers) { since = clock; ending = () => {}; }
      const text = steps.map(s => "\uFDDB" + s).join(""), plain = said.map(s => "\uFDDB" + s).join("");
      if (kept[6] !== undefined || plain !== text) kept[6] = (kept[6] ?? unmarked(kept[1])) + plain;
      kept[1] += text;
      kept[8] = Math.max(kept[8], largest);
      stop_here();
      if (bad) { bad[16] = kept[16]; bad[17] = base; bad[21] = begun_as; bad[24] = kept[24]; }
      out[at] = bad ?? kept;
    };
    const next = () => { if (!go()) finish(); };
    // All that is done at once is over before anybody looks.
    const then = f => { if (job.timers) { passes(f, 0); return true; } f(); return false; };
    const go = () => {
      for (stop_here(); left-- > 0 && !r.broken; stop_here()) {
        const dice = random();
        if (job.timers && dice < .3) {
          const ms = pick([1, 10, 1000, ...numbers.filter(n => n >= 1 && n <= 1e6)]);
          passes(() => { tell(`wait(${ms})`); next(); }, ms);
          return true;
        }
        const elsewhere = job.router === "reads" && dice > (goes_on ? .95 : .75) && (random() < .5 || !a.length && !around_it.some(c => c[1]));
        if (elsewhere) {
          // Somebody follows a link.
          here = somewhere();
          const followed = `the address is now ${JSON.stringify(whole_address())}${here.state === null ? "" : ` with ${show(here.state)}`}`;
          redraw(r);
          if (then(() => { tell(followed); if (job.timers) next(); })) return true;
          continue;
        }
        if (dice > (goes_on ? .95 : .75) && (a.length || around_it.some(c => c[1]))) {
          // The same component with something else, as when a parent draws it again.
          const pooled = pool;
          recalled = store; pool = Object.create(null);
          const fresh = given_for(job.parameters);
          if (around_it.length && random() < .5) { around_it = around_anew(); r.contexts = contexts_now(); }
          recalled = null; pool = pooled;
          const mixed = (x, y) => { const o = {}; for (const k of new Set([...Object.keys(x), ...Object.keys(y)])) { const d = Object.getOwnPropertyDescriptor(random() < .5 ? x : y, k); if (d) Object.defineProperty(o, k, d); } return o; };
          const plain = simple;
          r.args = on_a_page && plain(r.args[0]) && plain(fresh[0]) ? [mixed(r.args[0], fresh[0]), ...r.args.slice(1)] : r.args.map((x, i) => random() < .5 ? x : fresh[i]);
          const call = `again with ${r.args.slice(0, on_a_page ? 1 : undefined).map(x => { const had = marked; marked = true; const t = show(x); marked = had; return t; }).concat(around_it.filter(c => c[1] && c[2] !== undefined).map(([name, , v]) => { const had = marked; marked = true; const t = `${name.split(" ")[1]} = ${show(v)}`; marked = had; return t; })).join(", ") || "nothing"}`;
          redraw(r);
          if (then(() => { tell(call); if (job.timers) next(); })) return true;
          continue;
        }
        let name, call, f, on, args, asked_back = !on_a_page, perhaps_asked = false, twice = false, back, args_given;
        const held = handles();
        for (const [name] of held) tries[name] ??= [0, 0];
        if (held.length && random() < .4) {
          [name, f] = pick(held);
          call = `${name}()`; on = r.handle; args = []; asked_back = true;
        } else if (on_a_page) {
          const all = all_of_page();
          if (!all.length) continue;
          const [e, k, g] = choose(all, ([e, k]) => `${k} ${words_in(e.children)}`), hand = hand_of(e.tag, k);
          back = hand?.back;
          const with_these = () => {
            recalled = store;
            args_given = given_for(hand.params, words_near(e.props), !k.startsWith("value."));
            if (foreign) kept[24] = true;
            recalled = null;
            const had = marked; marked = true;
            const text = args_given.map(x => show(x)).join(", ");
            marked = had;
            return [() => g(...args_given), text && ` ${text}`];
          };
          const [run_it, what] = typeof e.tag === "string" ? event_of(e, k) ?? [] : hand ? with_these() : setters.has(g) ? (v => [() => g(v), ` ${JSON.stringify(v)}`])(typeof setters.get(g).value === "boolean" ? !setters.get(g).value : typeof setters.get(g).value === "number" ? number() : text()) : [g, ""];
          if (!run_it) continue;
          const label = words_in(e.children).replace(/[\uFDD0\uFDD1]/g, "").trim().slice(0, 24) || e.props.name || e.props.placeholder || e.props.title || e.props["aria-label"] || "", alike = all.filter(([x, y]) => x.tag === e.tag && y === k);
          name = which([e, k, g]);
          call = `${name.split("\n")[0]}${typeof label === "string" && label ? ` ${JSON.stringify(label)}` : alike.length > 1 ? ` ${alike.findIndex(([x]) => x === e) + 1}` : ""}${what && `:${what}`}`;
          [f, args] = [run_it, []];
          asked_back = typeof e.tag !== "string" && (back === "unsure" ? false : back === undefined || back === "unknown" ? !/(?:^|\.)on[A-Z]/.test(k) : true);
          perhaps_asked = typeof e.tag !== "string" && !asked_back;
          // Whoever has something from a context may call it again before anything is drawn.
          if (hand && k.startsWith("value.") && (twice = random() < .12)) call += "; the same once more at once";
        } else {
          const all = handed_out(r.tree);
          for (const g of all) tries[g.name] ??= [0, 0];
          if (!all.length) continue;
          const g = choose(all, g => g.name);
          back = g.back ?? undefined;
          recalled = store;
          args = args_given = given_for(g.params, words_near(r.tree));
          recalled = null;
          const had = marked; marked = true;
          name = g.name; call = `result${/^(?!\d)./.test(name) ? "." : ""}${name.replace(/(?:^|\.)(\d+)/g, "[$1]")}(${args.map(x => show(x)).join(", ")})`;
          marked = had;
          // Whoever has it may call it again before anything is drawn.
          if (twice = random() < .12) call += "; the same once more at once";
          [on, f] = g.to;
        }
        const t = tries[name], before = heard.length, had = calls;
        let x, how = "", plain;
        const written_args = args => { const had = [marked, functions]; marked = true; const t = args.map(x => show(x)).join(", "); [marked, functions] = had; return t; };
        // What it was given may also be changed by a later call.
        if (args_given?.some(x => x !== null && typeof x === "object" && !beyond.has(x) && !elements.has(x))) { all_given.push({ of: name.split("\n")[0], args: args_given, text: written_args(args_given) }); if (all_given.length > 8) all_given.shift(); }
        calls = heard; r.busy++;
        try { x = f.apply(on, args); if (twice) x = f.apply(on, args); } catch (e) { if (e instanceof ReferenceError) r.lost = true; how = "throws"; } finally { r.busy--; calls = had; }
        if (!how) t[0]++;
        const promised = x !== null && typeof x === "object" && !elements.has(x) && !beyond.has(x) && x instanceof Promise;
        // What an event handler gives counts for nothing, but a component may ask for it.
        if (perhaps_asked) kept[23] = `${kept[23] ?? ""};${!x || promised ? "" : typeof x === "function" ? "a function" : show(x)}`;
        const later = v => { if (v !== undefined && back !== "nothing" && back !== "done") { const had = [marked, functions]; marked = true; functions = 0; note(heard, `${name.split("\n")[0]} gave ${show(v)} in the end`); kept[4] += functions; [marked, functions] = had; } };
        if (!asked_back || on_a_page && beyond.has(x)) {}
        else if (rejected.has(x)) rejected.get(x).catch(() => {});
        else if (promised) x.then(later, () => { note(heard, "an error that nobody catches"); });
        else if (!how && back === "drawn") {
          const had = [marked, bare, lists, kinds, functions], text = () => `gives ${drawn([x]).map(c => piece(c, [])).join("") || "nothing"}`;
          marked = answering = true; functions = 0;
          plain = text();
          kept[4] += functions;
          bare = true; lists = [];
          how = text();
          kept[7].push(...lists);
          [marked, bare, lists, kinds, functions] = had; answering = false;
        } else if (!how && x !== undefined && back !== "nothing" && back !== "done") {
          const had = [marked, functions]; marked = answering = true; functions = 0; how = `gives ${show(x)}`; kept[4] += functions; [marked, functions] = had;
          // What is drawn there is compared as the rest is.
          if (on_a_page && how.includes("<")) { const had = [marked, bare, lists, kinds, functions]; plain = how; marked = bare = true; lists = []; how = `gives ${show(x)}`; kept[7].push(...lists); [marked, bare, lists, kinds, functions] = had; }
          answering = false;
        }
        for (const g of all_given) {
          const now = written_args(g.args), whose = g.args === args_given ? "it was given" : `${g.of} was given before`, note_it = t => `${t}${t && ", and "}what ${whose} is ${now} then`;
          if (now !== g.text) { g.text = now; plain = note_it(plain ?? how); how = note_it(how); }
        }
        if (r.dirty && !r.gone) redraw(r);
        if (then(() => { if (tell(call, how, plain) || how || heard.length > before) t[1]++; if (job.timers) next(); })) return true;
      }
      return false;
    };
    out[at] = never_done;
    next();
    stop_here();
    if (out[at] === never_done && !waiting.includes(at)) waiting.push(at);
  };
  // The runs of one batch, which begins with `first`, may come in parts.
  globalThis.__run = (start, to, first = start) => {
    const from = first;
    if (start === first) { out = []; waiting = []; asking.clear(); } else settle();
    begun = [start - from, to - from];
    for (let i = start; i < to; i++) {
      const a = take(i), before = show(a), heard = calls;
      functions = 0;
      if (job.session) {
        // What could not even be made says nothing.
        if (ended) { out[i - from] = ["void", "", "", [], 0, ""]; ended = undefined; }
        else session(i - from, i, a, before, heard);
        // The first call may go on.
        if (!asking.has(i - from)) { looked = late = false; ended = undefined; }
        continue;
      }
      const end = (how, v, [looked, ended]) => {
        if (job.timers) {
          // How long it took, and what goes off after that and does something to what it gave.
          took = clock > 0 ? ` after ${clock} ms` : "";
          const seen = () => { const had = [marked, functions]; marked = true; giving = given_object !== undefined; const all = [how === "returns" || how === "resolves" ? show(v) : "", show(a)]; [marked, functions] = had; giving = false; return all; }, then = seen();
          ending = () => { const [x, y] = seen(); if (x !== then[0]) note(heard, `what it gave is ${x} then`); if (y !== then[1]) note(heard, `the arguments are ${y} then`); };
        }
        if (looked) how = "looks";
        if (ended) { out[i - from] = ["cut", ended, "", [], 0, ""]; return; }
        kinds = ""; lists = [];
        const before_it = came, time_taken = took;
        // First without the classes, which are compared on their own.
        bare = marked = true;
        // What is private in an object counts only if one of its methods shows it.
        giving = given_object !== undefined; inner = 0;
        // They are called later on.
        if (job.play === "page" && how === "returns") called = new Map(everywhere(v).flatMap(in_objects).map(([, , f]) => [f, ""]));
        // `null`, `false` and a fragment around it may count for whoever uses this, but not on a page.
        const some = how === "returns" || how === "resolves", object = v !== null && typeof v === "object" && !Array.isArray(v) && !elements.has(v);
        const loose = some && job.draws && !(job.draws === 1 && object), result = !some ? "" : loose ? (job.draws === 1 && v === true ? "true" : drawn([v]).map(c => piece(c, [])).join("") || "nothing") : typeof v === "string" && [...merged].some(m => v.includes(m)) ? (lists.push(classes(v, false)), ".") : show(v), parts = kinds + (v === true ? "t" : "") + [...merges].sort().join("|"), count = functions;
        bare = marked = false;
        const found = lists, plain = loose && job.draws === 2 ? drawn([v]).map(c => piece(c, [])).join("") || "nothing" : show(v);
        functions = count; giving = false;
        const odd = functions, after = show(a);
        // What it returns, what it made of its arguments, and how it called those that are functions.
        out[i - from] = [how, result, after === before ? "" : after, heard, odd, parts + time_taken, plain === result ? undefined : plain, found, largest];
        if (given_object !== undefined) {
          out[i - from][13] = inner;
          out[i - from][29] = known_class(v)?.inner.flatMap(k => { const x = Object.getOwnPropertyDescriptor(v, k)?.value; return typeof x === "number" && isFinite(x) || typeof x === "string" && x.length < 50 ? [x] : []; }) ?? [];
        }
        // Something in it cannot be read.
        if (came > before_it) out[i - from] = ["cut", reason_now(), "", [], 0, ""];
      };
      let r;
      given_object = undefined;
      // Every run starts as if the file had just been loaded.
      try {
        if (job.play) {
          root = { f: world.__load(), args: a, slots: [], busy: 0 };
          root.contexts = contexts_now(); root.attach = job.play === "hook" && random() < .8;
          draw(root);
          r = root.tree;
        } else r = (itself = world.__load())(...a);
      } catch (e) {
        end(e instanceof ReferenceError ? "lost" : e instanceof RangeError && /call stack/.test(e.message) ? "endless" : "throws", undefined, [looked, ended]);
        continue;
      }
      if (rejected.has(r)) {
        rejected.get(r).catch(() => {});
        end("rejects", undefined, [looked, ended]);
      } else if (!elements.has(r) && !beyond.has(r) && r instanceof Promise) {
        const until = [looked, ended];
        waiting.push(i - from);
        r.then(v => end("resolves", v, until), e => end(e instanceof ReferenceError ? "lost" : "rejects", undefined, until));
      } else {
        const all = job.gives.length && !looked && !ended && !elements.has(r) && !beyond.has(r) ? handed_out(r) : [];
        called = new Map();
        if (job.object && (job.quiet || all.length) && r !== null && typeof r === "object") given_object = r;
        // One with two names is not told apart by its name.
        for (const g of all) if (!g.way) called.set(g.to[1], called.has(g.to[1]) ? null : `result${g.name}`);
        end("returns", r, [looked, ended]);
        if (job.play && out[i - from][0] === "returns") play(i - from, a, heard, (how, v) => end(how, v, [looked, ended]));
        else if (all.length && out[i - from][0] === "returns") use(i - from, all, r, a, heard);
      }
    }
    // From here on it is not known which of them it was, unless there is only one.
    if (!asking.size) {
      looked = late = false;
      ended = undefined;
    }
  };
  globalThis.__out = () => {
    settle();
    flush();
    // What they call may be called much later.
    for (const { names, heard, before } of uses.splice(0)) if (heard.length > before) for (const name of names) tries[name][1]++;
    for (const end of [...asking.values()]) end();
    // So it says nothing in which order they ask.
    for (const x of out) if (x?.[27]) { x[3].sort(); x[27] = undefined; }
    out.length = Math.max(out.length, begun[1]);
    for (const x of out) if (x?.[3]?.full) { x[19] = x[3].full[0]; if (x[17]) x[17][19] = x[19]; }
    for (const x of out) if (x?.[3]?.reads) {
      x[18] = [...x[3].reads.values()].map(([name, k, v]) => [name, v === null ? "" : `${key(k)}: ${JSON.stringify(v)}`]);
      if (x[17]) x[17][18] = x[18];
    }
    return JSON.stringify(Array.from(out, x => x || ["waits", "", "", [], 0, ""]));
  };
  globalThis.__met = () => JSON.stringify([...met]);
  globalThis.__input = (i, upto, done) => {
    if (job.session) {
      take(i);
      plainly = true;
      const text = sessions.written(planned[1], job.session, planned[0], upto, done, job.session.id[1], job.parameters);
      plainly = false;
      return text;
    }
    const a = take(i), last = job.parameters.at(-1);
    plainly = true;
    const parts = a.slice(0, job.parameters.length - (last?.rest ? 1 : 0)).map((v, n) => `${job.parameters[n].name} = ${typeof v === "function" ? "a function" : show(v)}`);
    for (const [name, there, v] of around_it) if (there && v !== undefined) parts.push(`${name.split(" ")[1]} = ${show(v)}`);
    if (last?.rest) parts.push(`${last.name} = ${show(a.slice(job.parameters.length - 1))}`);
    if (job.router === "reads") parts.push(`the address = ${JSON.stringify(whole_address())}`, ...here.state === null ? [] : [`its state = ${show(here.state)}`]);
    plainly = false;
    return parts.join(", ");
  };
})();
