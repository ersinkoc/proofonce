// Objects of a class, which are asked for this and that. Part of `inside.js`, which gives
// what it needs. Private fields are never compared: only what a caller can see counts.
const __sessions = ({ random, pick, show, given_for, owned, state }) => {
  const NEVER = "it waits for something that never comes", LOOKS = "it looks inside of an element, or of a component that is not run";
  let reached = 0;
  Object.defineProperty(globalThis, "__hit", { value: () => { reached++; } });
  globalThis.__reached = () => reached > 0;
  // What is asked for in one run. `odd` parts come to others that have changed as well. They
  // are left out of most runs, so that it is known whose difference it is.
  const plan = (s, i) => {
    const calls = s.members.filter(m => m.how !== "read" && (m.own || s.object)), clean = calls.filter(m => !m.odd), some = i % 3 === 2 || !s.asked && !s.always && !clean.some(m => m.leads) ? calls : clean, targets = calls.filter(m => m.target), leads = some.filter(m => m.leads);
    // Without an object, those can be asked that something gave.
    const after = (s.object ? some : s.members.filter(m => m.how !== "read")).filter(m => !m.odd), steps = [];
    const add = (from, chain) => { if (from.length) { const m = pick(from); steps.push({ m, args: given_for(m.params ?? []), chain: random() < chain }); } };
    for (let n = pick(s.asked ? [0, 0, 1, 1, 2, 3, 5] : [1, 2, 3, 5, 8]); n > 0; n--) add(!s.asked && leads.length && random() < .5 ? leads : some, .3);
    if (s.asked) for (let n = random() < .3 ? 2 : 1; n > 0; n--) add(targets, .3);
    for (let n = pick([0, 1, 1, 2]); n > 0; n--) add(after, .6);
    return steps;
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
  const drive = (C, s, made, steps, S) => {
    S.steps = []; S.hit = -1; S.threw = false; S.calls = steps;
    state.about(C, s, undefined);
    let o, last, before = reached = 0;
    const real = v => owned.has(v) ? new C(...owned.get(v).map(real)) : Array.isArray(v) && v.some(x => owned.has(x)) ? v.map(real) : v;
    const begin = () => { before = reached; };
    // Notes what came out. `false` if nothing more can be said about this run.
    const note = (step, how, v, never) => {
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
        return true;
      }
      const [text, functions] = state.shown(step.made ? undefined : v, v === o && o !== undefined);
      if (own) S.odd += functions;
      S.steps.push((how === "resolves" ? "a promise of " : "") + (step.made ? "made" : text));
      last = v !== o && v !== null && typeof v === "object" && state.is_own(v, C) ? v : undefined;
      return true;
    };
    const finish = () => {
      // Only what can be read from outside, and not what others that have changed say.
      if (S.hit >= 0 || s.unmarked) for (const m of s.members) if ((m.how === "read" || m.how === "get") && !m.odd && (m.own || o)) {
        begin();
        let how = "returns", v;
        try { v = (m.own ? C : o)[m.name]; } catch (e) { how = "throws"; v = e; }
        S.reads.push(m);
        if (!note({ m }, how, v)) return;
      }
      S.how = "returns";
    };
    const next = n => {
      for (; n < steps.length; n++) {
        const step = steps[n], { m } = step;
        // There is nothing that could be asked for it.
        if (!m.own && !s.object && !last) { S.steps.push(""); continue; }
        if (!m.own && !s.object) step.chain = true;
        const on = m.own ? C : step.chain && last ? (step.chained = true, last) : o;
        let how = "returns", v;
        begin();
        try {
          const args = step.args.map(real);
          v = m.how === "call" ? on[m.name](...args) : m.how === "get" ? on[m.name] : void (on[m.name] = args[0]);
        } catch (e) { how = "throws"; v = e; }
        if (how === "returns" && state.is_promise(v)) {
          const then = reached;
          S.waits = () => { reached = then; return note(step, how, v, true); };
          const on = n;
          return v.then(v => { S.waits = undefined; return note(step, "resolves", v) ? next(on + 1) : undefined; }, e => { S.waits = undefined; return note(step, "rejects", e) ? next(on + 1) : undefined; });
        }
        if (!note(step, how, v)) return;
      }
      finish();
    };
    if (s.object) {
      begin();
      let how = "returns", v;
      try { v = new C(...made.map(real)); } catch (e) { how = "throws"; v = e; }
      if (s.always) reached++;
      if (!note({ made: true }, how, v)) return;
      if (how === "throws") { S.how = "returns"; return; }
      o = v;
      state.about(C, s, o);
      last = undefined;
    } else if (s.always) S.hit = 0;
    return next(0);
  };
  // As it would be written, up to the step where something is seen.
  const written = (S, s, made, upto, name) => {
    const args = all => { const a = [...all]; while (a.length && a.at(-1) === undefined) a.pop(); return a.map(v => typeof v === "function" ? "a function" : show(v)).join(", "); };
    const out = [], end = upto < 0 ? Infinity : upto;
    if (s.object) out.push(end === 0 ? `new ${name}(${args(made)})` : `o = new ${name}(${args(made)})`);
    const first = s.object ? 1 : 0, part = m => /^[\w$]+$/.test(m.name) ? `.${m.name}` : `[${JSON.stringify(m.name)}]`;
    S.calls.forEach((step, n) => {
      if (first + n > end || !step.m.own && !s.object && !step.chained) return;
      const { m } = step, text = `${part(m)}${m.how === "call" ? `(${args(step.args)})` : m.how === "set" ? ` = ${args(step.args) || "undefined"}` : ""}`;
      if (step.chained && !m.own) out[out.length - 1] += text;
      else out.push((m.own ? name : "o") + text);
    });
    const m = S.reads[end - first - S.calls.length];
    if (m) out.push((m.own ? name : "o") + part(m));
    return out.join("; ");
  };
  return { plan, drive, written, seen_as };
};
