// Objects of a class, which are asked for this and that. Part of `inside.js`, which gives
// what it needs. Private fields are never compared: only what a caller can see counts.
const __sessions = ({ random, pick, show, given_for, owned, state }) => {
  const NEVER = "it waits for something that never comes", LOOKS = "it looks inside of an element, or of a component that is not run";
  let reached = 0, current;
  Object.defineProperty(globalThis, "__hit", { value: () => { reached++; } });
  globalThis.__reached = () => reached > 0;
  globalThis.__where = () => current.steps.length;
  // What can be read from an object at the end, and for one that is a `Map` all that is in it.
  const readable = (s, odd) => [...s.members.filter(m => (m.how === "read" || m.how === "get") && (odd || !m.odd)), ...s.basic ? [{ name: "", how: "all" }] : []];
  // What is asked for in one run. `odd` parts come to others that have changed as well. Many
  // runs do without them, so that it is known whose difference it is.
  const plan = (s, i, parameters) => {
    const all = s.members.filter(m => m.how !== "read"), clean = all.filter(m => !m.odd), odd = i % 2 === 1 || !s.asked && !s.always && !clean.some(m => m.leads);
    const some = odd ? all : clean, targets = all.filter(m => m.target), leads = some.filter(m => m.leads), own = some.filter(m => m.own), steps = [];
    // Of a class whose own part has changed, there may be objects or not.
    const object = s.object && (!s.own || i % 4 < 2);
    const add = (from, chain) => { if (from.length) { const m = pick(from); steps.push({ m, args: given_for(m.params ?? []), chain: random() < chain }); } };
    // Something of the class itself may give an object.
    if (!object && (!s.own || random() < .5)) add(own, 0);
    for (let n = pick(s.asked ? [0, 0, 1, 1, 2, 3, 5] : [1, 2, 3, 5, 8]); n > 0; n--) add(!s.asked && leads.length && random() < .5 ? leads : some, .3);
    if (s.asked) for (let n = random() < .3 ? 2 : 1; n > 0; n--) add(targets, .3);
    // What the class itself was asked may change the objects that are made after that.
    if (s.own && s.object && random() < .5) steps.push({ m: { name: "", how: "new", own: true }, args: given_for(parameters), chain: false });
    for (let n = pick(s.own ? [0, 1, 2, 4] : [0, 1, 1, 2]); n > 0; n--) add(some, .6);
    return { steps, object, odd: odd && s.members.some(m => m.odd) };
  };
  // An object of the class, as far as anybody can see it.
  const seen_as = (v, inside, C, s) => {
    if (inside.some(o => o instanceof C)) return `${C.name} {...}`;
    const keep = reached, all = [];
    for (const m of s.members) if ((m.how === "read" || m.how === "get") && !m.own && !m.odd && !m.target) {
      let text;
      try { const x = v[m.name]; if (x === undefined) continue; text = show(x, [...inside, v]); } catch { text = "throws"; }
      all.push(`${m.name}: ${text}`);
    }
    reached = keep;
    return all.length ? `${C.name} { ${all.join(", ")} }` : `${C.name} {}`;
  };
  // Does all of that. Gives a promise if something has to be waited for.
  const drive = (C, s, made, { steps, object, odd }, S) => {
    current = S;
    S.steps = []; S.hit = -1; S.threw = false; S.done = steps.map(() => 0);
    state.about(C, s, undefined);
    let o, last, before = reached = 0;
    const real = v => owned.has(v) ? new C(...owned.get(v).map(real)) : Array.isArray(v) && v.some(x => owned.has(x)) ? v.map(real) : v;
    const begin = () => { before = reached; };
    // Notes what came out. `false` if nothing more can be said about this run.
    const note = (step, how, v, never) => {
      const is_own = how !== "throws" && how !== "rejects" && v !== null && typeof v === "object" && state.is_own(v, C), first = is_own && o === undefined;
      // Whatever is there from the beginning is there now.
      if (first && s.always && !s.own) reached++;
      if (S.hit < 0 && (step.m?.target || reached > before)) S.hit = S.steps.length;
      const own = S.hit === S.steps.length || step.m?.target, [looked, ended] = state.reset();
      if (looked || ended || never) {
        S.how = own ? "cut" : "void";
        S.why = never ? NEVER : ended ?? LOOKS;
        // What came before has been seen, if that was enough.
        if (!own && S.hit >= 0 && never) S.how = "returns";
        return false;
      }
      if (how === "throws" || how === "rejects") {
        if (v instanceof ReferenceError) { S.how = own ? "lost" : "void"; return false; }
        if (own) S.threw = true;
        S.steps.push(how === "rejects" ? "a promise that is rejected" : v instanceof RangeError && /call stack/.test(v.message) ? "calls itself without an end" : "throws");
        last = undefined;
        return true;
      }
      const [text, functions] = step.m?.how === "all" ? state.all(v) : state.shown(step.made ? undefined : v, v === o && o !== undefined);
      if (own) S.odd += functions;
      S.steps.push((how === "resolves" ? "a promise of " : "") + (step.made ? "made" : text));
      last = is_own && !first && v !== o ? v : undefined;
      if (first) {
        o = v;
        state.about(C, s, o);
        if (step.n !== undefined) S.done[step.n] = 3;
      }
      return true;
    };
    const finish = () => {
      if (S.hit >= 0 || s.unmarked) for (const m of readable(s, odd)) {
        begin();
        if (!m.own && o === undefined) { S.steps.push(""); continue; }
        let how = "returns", v;
        try { v = m.how === "all" ? o : (m.own ? C : o)[m.name]; } catch (e) { how = "throws"; v = e; }
        if (!note({ m }, how, v)) return;
      }
      S.how = "returns";
    };
    const next = n => {
      for (; n < steps.length; n++) {
        const step = steps[n], { m } = step;
        step.n = n;
        // There is nothing that could be asked for it.
        if (!m.own && o === undefined) { S.steps.push(""); S.done[n] = 2; continue; }
        const on = m.own ? C : step.chain && last ? (S.done[n] = 1, last) : o;
        let how = "returns", v;
        begin();
        try {
          const args = step.args.map(real);
          v = m.how === "new" ? new C(...args) : m.how === "call" ? on[m.name](...args) : m.how === "get" ? on[m.name] : void (on[m.name] = args[0]);
        } catch (e) { how = "throws"; v = e; }
        if (how === "returns" && state.is_promise(v)) {
          const then = reached, on = n;
          S.waits = () => { reached = then; return note(step, how, v, true); };
          return v.then(v => { S.waits = undefined; return note(step, "resolves", v) ? next(on + 1) : undefined; }, e => { S.waits = undefined; return note(step, "rejects", e) ? next(on + 1) : undefined; });
        }
        if (!note(step, how, v)) return;
      }
      finish();
    };
    if (object) {
      begin();
      let how = "returns", v;
      try { v = new C(...made.map(real)); } catch (e) { how = "throws"; v = e; }
      if (s.always && !s.own && how === "throws") reached++;
      if (!note({ made: true }, how, v)) return;
      if (how === "throws") { S.how = "returns"; return; }
    }
    if (s.always && s.own) S.hit = 0;
    return next(0);
  };
  // As it would be written, up to the step where something is seen. `done` says how each of
  // them went: 1 for one that was asked of what came before, 2 if it was left out, and 3 if
  // it gave the object.
  const written = ({ steps, object, odd }, s, made, upto, done, name) => {
    const end = upto < 0 ? Infinity : upto, first = object ? 1 : 0, calls = steps.filter((_, n) => first + n <= end && done[n] !== 2);
    // What is given more than once has a name, because it is the same one.
    const seen = new Map(), names = new Map();
    for (const v of [...object ? made : [], ...calls.flatMap(step => step.args)]) if (typeof v === "function" || v !== null && typeof v === "object") seen.set(v, (seen.get(v) ?? 0) + 1);
    const arg = v => {
      if (names.has(v)) return names.get(v);
      const text = typeof v === "function" ? "a function" : show(v);
      if (!(seen.get(v) > 1)) return text;
      names.set(v, `x${names.size + 1}`);
      return `${names.get(v)} = ${text}`;
    };
    const args = all => { const a = [...all]; while (a.length && a.at(-1) === undefined) a.pop(); return a.map(arg).join(", "); };
    const out = [], part = m => m.name === "" ? "" : /^[A-Za-z_$#][\w$]*$/.test(m.name) ? `.${m.name}` : `[${JSON.stringify(m.name)}]`;
    if (object) out.push(end === 0 ? `new ${name}(${args(made)})` : `o = new ${name}(${args(made)})`);
    steps.forEach((step, n) => {
      if (first + n > end || done[n] === 2) return;
      const { m } = step, text = m.how === "new" ? `(${args(step.args)})` : `${part(m)}${m.how === "call" ? `(${args(step.args)})` : m.how === "set" ? ` = ${args(step.args) || "undefined"}` : ""}`;
      if (done[n] === 1) out[out.length - 1] += text;
      else out.push((done[n] === 3 && first + n < end ? "o = " : "") + (m.how === "new" ? `new ${name}` : m.own ? name : "o") + text);
    });
    const m = readable(s, odd)[end - first - steps.length];
    if (m) out.push((m.own ? name : "o") + part(m));
    return out.join("; ");
  };
  return { plan, drive, written, seen_as };
};
