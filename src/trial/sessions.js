// Objects of a class, which are asked for this and that. Part of `inside.js`, which gives
// what it needs. Private fields are never compared: only what a caller can see counts.
const __sessions = ({ random, pick, passes, durations, show, given_for, owned, state }) => {
  const NEVER = "it waits for something that never comes", LOOKS = "it looks inside of an element, or of a component that is not run";
  // Thrown if there is no other object to give.
  const MISSING = { missing: true };
  // After so many milliseconds all that was asked for is there.
  const DONE = 5000;
  // `busy` is what is being asked right now, and not something that goes on later.
  let reached = 0, current, busy = false;
  // How often the changed part gave a promise that never came, and how often one that came
  // only because something else was asked for.
  let forever = 0, woken = 0;
  globalThis.__stuck = () => forever > 0 && woken < 10;
  Object.defineProperty(globalThis, "__hit", { value: () => { reached++; } });
  globalThis.__reached = () => reached > 0;
  globalThis.__where = () => current.steps.length;
  // What can be read from an object at the end, and for one that is a `Map` all that is in it.
  const readable = (s, odd) => [...s.members.filter(m => (m.how === "read" || m.how === "get") && (odd || !m.odd)), ...s.basic ? [{ name: "", how: "all" }] : s.iterates ? [{ name: "", how: "each", near: true }] : []];
  // What is asked for in one run. `odd` parts come to others that have changed as well. Many
  // runs do without them, so that it is known whose difference it is.
  const some_of = o => { const out = []; for (const x of o) if (out.push(x) >= 50) break; return out; };
  const plan = (s, i, parameters) => {
    const all = s.members.filter(m => m.how !== "read" || !s.object && m.own && !m.target || m.target && m.gives?.length), clean = all.filter(m => !m.odd), odd = i % 2 === 1 || !s.asked && !s.always && !clean.some(m => m.leads);
    const some = odd ? all : clean, targets = all.filter(m => m.target), leads = some.filter(m => m.leads), own = some.filter(m => m.own), steps = [];
    // Of a class whose own part has changed, there may be objects or not.
    const object = s.object && (!s.own || i % 4 < 2);
    // Some time may pass before that.
    const wait = () => { if ((s.time === true || s.time && i % 4 === 3) && random() < .35) { const ms = pick(durations()); steps.push({ m: { name: "", how: "time" }, ms: Math.max(1, Math.trunc(ms) + pick([0, 0, 1, -1])), args: [], chain: false }); } };
    const add = (from, chain) => { if (from.length) { wait(); const m = pick(from); steps.push({ m, args: given_for(m.params ?? []), chain: random() < chain }); } };
    // Something of the class itself may give an object.
    if (!object && (!s.own || random() < .5)) add(own, 0);
    // What others may wait for comes first in half of the runs.
    if (object && i % 8 > 3) add(some.filter(m => m.opens), 0);
    for (let n = pick(s.asked ? [0, 0, 1, 1, 2, 3, 5] : [1, 2, 3, 5, 8]); n > 0; n--) add(!s.asked && leads.length && random() < .5 ? leads : some, .3);
    if (s.asked) for (let n = random() < .3 ? 2 : 1; n > 0; n--) add(targets, .3);
    // What the class itself was asked may change the objects that are made after that.
    if (s.own && s.object && random() < .5) steps.push({ m: { name: "", how: "new", own: true }, args: given_for(parameters), chain: false });
    for (let n = pick(s.own ? [0, 1, 2, 4] : [0, 1, 1, 2]); n > 0; n--) add(some, .6);
    // The functions that one of them gives are called at some time after that, never, once or
    // more often, as somebody does who got `off` from `on`. What was asked for before is asked
    // for again then, as only that may show what they did.
    for (const step of steps.filter(x => x.m.gives?.length)) {
      let at = steps.indexOf(step) + 1;
      for (let n = pick([0, 1, 1, 2, 2, 3, 5]) + Math.floor(Math.min(step.m.gives.length, 30) / 6); n > 0; n--) {
        const g = pick(step.m.gives);
        at += Math.floor(random() * (steps.length - at + 1));
        steps.splice(at++, 0, { m: { ...step.m, how: "given", gives: undefined, path: undefined, opens: false }, of: step, g, args: given_for(g.params), chain: false });
        if (random() < .6) { const before = pick(steps.slice(0, at)); if (before.m.how === "call" && !before.of) { steps.push({ ...before, args: random() < .7 ? before.args : given_for(before.m.params ?? []) }); } else add(some, 0); }
      }
    }
    wait();
    return { steps: overlaps(s, i) ? overlapped(s, steps, some, odd, object) : steps, object, odd: odd && s.members.some(m => m.odd) };
  };
  // In some of the runs nobody waits for a call before the next one, as with two clicks, and
  // what the class asks for takes its time. Then a lock that is not there any more is seen,
  // and an older answer that wins.
  const overlaps = (s, i) => s.waits && (i % 8 === 2 || i % 8 === 5);
  const overlapped = (s, all, some, odd, object) => {
    const fields = s.members.filter(m => m.how === "read" && !m.own && !m.target && (odd || !m.odd)), steps = [], open = [];
    // What gives the object itself has to come first.
    const can = (step, next) => (object || !step.m.own) && (step.m.how === "call" || step.m.how === "given") && !next?.chain;
    // Somebody waits for it later, and not always for the first one first.
    const close = () => { const step = open.splice(Math.floor(random() * open.length), 1)[0]; steps.push({ m: { name: "", how: "join" }, join: step, args: [], chain: false }); };
    const look = () => { if (fields.length && random() < .3) steps.push({ m: pick(fields), args: [], chain: false, last: true }); };
    const start = step => { step.open = true; steps.push(step); open.push(step); look(); };
    all.forEach((step, n) => {
      // Whoever waits at all waits until everything is done, so that it does not count how long that takes.
      if (step.m.how === "time") { if (random() < .5) steps.push({ ...step, ms: DONE, hold: random() < .5 }); return; }
      if (!can(step, all[n + 1]) || random() < .2) steps.push(step);
      else {
        start(step);
        // The same again, for the same or for something else.
        if (!step.of && !step.m.gives?.length && random() < .5) start({ ...step, args: random() < .5 ? step.args : given_for(step.m.params ?? []) });
      }
      while (open.length > 2 || open.length && !all[n + 1]?.chain && random() < .35) { close(); look(); }
    });
    while (open.length) { close(); look(); }
    steps.push({ m: { name: "", how: "time" }, ms: DONE, args: [], chain: false });
    return steps;
  };
  // An object of the class, as far as anybody can see it.
  const seen_as = (v, inside, C, s) => {
    if (inside.some(o => o instanceof C)) return `${C.name} {...}`;
    const keep = reached, all = [];
    for (const m of s.members) if ((m.how === "read" || m.how === "get") && !m.own && !m.odd && !m.target) {
      const kept = state.keep();
      let text;
      try { const x = v[m.name]; if (x === undefined) continue; text = show(x, [...inside, v]); } catch { text = "throws"; }
      // Nobody knows what it would be.
      if (state.unread(kept)) { if (current && !current.unread.includes(m)) current.unread.push(m); continue; }
      all.push(`${m.name}: ${text}`);
    }
    reached = keep;
    return all.length ? `${C.name} { ${all.join(", ")} }` : `${C.name} {}`;
  };
  // Those that something that went on later may come from.
  const late_ones = S => { const all = S.asked.filter(m => m.far); return all.length ? all : S.asked; };
  // Whether something that went on later can only be said to come from the changed part.
  const itself = S => late_ones(S).some(m => m.target) && !late_ones(S).some(m => m.near);
  const offered = (o, path) => { try { return typeof path.reduce((o, k) => o[k], o) === "function"; } catch { state.reset(); return false; } };
  // Does all of that. Gives a promise if something has to be waited for.
  const drive = (C, s, made, { steps, object, odd }, S) => {
    current = S;
    S.steps = []; S.asked = []; S.unread = []; S.hit = -1; S.threw = false; S.open = 0; S.calling = -1; S.done = steps.map(() => 0); S.given = [];
    // What was given and looked at so far, by which step, and where it was handed back.
    const gave = [], gave_by = [], backs = [];
    S.done.push(backs);
    state.about(C, s, undefined);
    let o, last, broken, before = reached = 0;
    // Another object of the class is made as a caller could do it.
    const real = v => owned.has(v) ? another(owned.get(v)) : Array.isArray(v) && v.some(x => owned.has(x)) ? v.map(real) : v;
    const another = ({ m, args }) => {
      let v;
      const keep = reached;
      try { v = m ? C[m.name](...args.map(real)) : new C(...args.map(real)); } catch { broken = maker({ m }); throw MISSING; }
      reached = keep;
      if (v === null || typeof v !== "object" || !state.is_own(v, C)) { broken = maker({ m }); throw MISSING; }
      return v;
    };
    const took = step => step.took ? ` after ${step.took} ms` : "";
    const begin = () => { before = reached; busy = true; };
    const maker = step => !step.m || step.m.how === "new" ? s.maker : step.m;
    // Notes what came out. `false` if nothing more can be said about this run.
    const note = (step, how, v, never) => {
      busy = false;
      const is_own = how !== "throws" && how !== "rejects" && v !== null && typeof v === "object" && state.is_own(v, C), first = is_own && o === undefined;
      // Whatever is there from the beginning is there now.
      if (first && s.always && !s.own) reached++;
      if (S.hit < 0 && (step.m?.target || reached > before)) S.hit = S.steps.length;
      if (how === "throws" && v === MISSING) {
        S.how = "void";
        const [, ended] = state.reset();
        // It is one of the arguments that could not be made.
        if (state.is_far(ended)) { S.why = ended; S.far = [broken]; }
        return false;
      }
      const own = S.hit === S.steps.length || step.m?.target, [looked, ended, late] = state.reset();
      if (looked || ended || never) {
        S.how = own ? "cut" : "void";
        S.why = never ? NEVER : ended ?? LOOKS;
        if (!own && (!never || S.hit < 0)) {
          const m = maker(step);
          // What goes on later may come from any of those before.
          S.far = late ? late_ones(S) : [m];
          S.late = late;
          if (late && itself(S)) S.how = "cut";
          // What is only read at the end can be left out.
          if (step.last && !late) { S.unread.push(m); S.steps.push(""); return true; }
        }
        // What came before has been seen, if that was enough.
        if (!own && S.hit >= 0 && never) S.how = "returns";
        return false;
      }
      if ((how === "resolves" || how === "rejects") && step.n !== undefined) S.done[step.n] += 8;
      if (how === "throws" || how === "rejects") {
        if (v instanceof ReferenceError) { S.how = own ? "lost" : "void"; return false; }
        if (own) S.threw = true;
        S.steps.push(how === "rejects" ? `a promise that is rejected${took(step)}` : v instanceof RangeError && /call stack/.test(v.message) ? "calls itself without an end" : "throws");
        last = undefined;
        return true;
      }
      const kept = state.keep();
      // Of another object of the class, its methods are asked as such.
      if (step.m?.gives?.length && !is_own) {
        step.got = v;
        // Whoever gets these can call them, and has to do so often enough.
        for (const { path } of state.hand_out(v, step.m.gives)) if (own) state.tried(step.m, path);
      }
      let [text, functions] = step.m?.how === "all" ? state.all(v) : state.shown(step.made ? undefined : v, v === o && o !== undefined);
      if (how === "starts") text = "a promise";
      if (how === "forever") text = "a promise that is never done";
      if (how === "waits") text = `a promise that is still not done after ${DONE} ms`;
      if (step.of) {
        // What it was given before may have changed.
        const now = state.shown(step.of.got)[0];
        if (now !== step.was) text += `, and what it is part of is ${now} then`;
        S.given.push([step.of.m, step.g.path, S.steps.length]);
      }
      // So may have what was handed back to it.
      for (const [x, was] of step.back ?? []) { const now = state.shown(x)[0]; if (now !== was && how !== "starts") text += `, and what it was given is ${now} then`; }
      // It gave something that cannot be read.
      const why = state.unread(kept);
      if (why) {
        const m = maker(step);
        if (step.last && !own) { S.unread.push(m); S.steps.push(""); return true; }
        S.how = own ? "cut" : "void"; S.why = why; S.far = [m]; S.late = false;
        return false;
      }
      if (own || step.m?.how === "all" || step.m?.how === "each") S.odd += functions;
            S.steps.push((how === "resolves" ? "a promise of " : "") + (step.made ? "made" : text) + took(step));
      last = is_own && !first && v !== o ? v : undefined;
      const by = step.n ?? steps.indexOf(step);
      if (by >= 0 && !["starts", "forever", "waits"].includes(how) && v !== o && state.can_go_back(v)) { gave.push(Object.assign(state.kept_of(v), { long: text.length })); gave_by.push(by); }
      if (first) {
        o = v;
        state.about(C, s, o);
        if (step.n !== undefined) S.done[step.n] += 3;
      }
      return true;
    };
    const finish = () => {
      if (S.hit >= 0) for (const m of readable(s, odd)) {
        begin();
        if (!m.own && o === undefined) { S.steps.push(""); continue; }
        let how = "returns", v;
        try { v = m.how === "all" ? o : m.how === "each" ? some_of(o) : (m.own ? C : o)[m.name]; } catch (e) { how = "throws"; v = e; }
        if (!note({ m, last: true }, how, v)) return;
      }
      // Whoever got something from a call still has it, and may see what was done after that.
      // Who reads a field looks at the object itself, and not at something that was given.
      if (S.hit >= 0 && !steps.some(x => x.open)) gave.forEach(([[, v]], n) => {
        if (typeof v !== "object" || gave[n].long >= state.LONG || state.is_own(v, C) || !["call", "given"].includes(steps[gave_by[n]].m.how)) return;
        backs.push([S.steps.length - (object ? 1 : 0), "look", gave_by[n], [], "", false]);
        S.steps.push(state.still(v));
      });
      S.how = "returns";
    };
    // What came while nobody asked for anything. `false` if nothing more can be said.
    const went_on = () => {
      // It may have come to that part by itself.
      if (S.hit < 0 && reached > before) S.hit = S.steps.length;
      const [looked, ended] = state.reset();
      if (!looked && !ended) return true;
      S.how = (state.is_far(ended) ? itself(S) : S.hit >= 0 || S.asked.some(m => m.target)) ? "cut" : "void"; S.why = ended ?? LOOKS;
      if (state.is_far(ended)) { S.far = late_ones(S); S.late = true; }
      return false;
    };
    // Goes on when all is done that needs no time.
    const calm = n => { before = reached; return state.passes(0).then(() => went_on() ? next(n + 1) : undefined); };
    const next = n => {
      for (; n < steps.length; n++) {
        const step = steps[n], { m } = step;
        step.n = n;
        S.calling = -1;
        if (m.how === "time") {
          const on = n;
          before = reached;
          last = undefined;
          state.turn(n);
          // Timers may go off before anything is answered.
          if (step.hold && state.waiting()) S.done[n] = 4;
          return (s.waits && !step.hold ? state.bring(-1, () => false).then(() => passes(step.ms)) : passes(step.ms)).then(() => {
            if (!went_on()) return;
            S.steps.push("");
            return next(on + 1);
          });
        }
        if (m.how === "join") {
          const { later, m: asked } = step.join, on = n, about = { m: asked, n, back: step.join.back };
          // It gave no promise, or nobody has asked for it.
          if (!later) { S.steps.push(""); S.done[n] = 2; continue; }
          begin(); busy = false;
          return state.bring(steps.indexOf(step.join), () => !!later.how).then(() => state.within(later.promise, DONE)).then(() => {
            if (!later.how) return note({ m: asked }, "waits") ? calm(on) : undefined;
            if (!note(about, later.how, later.v)) return;
            step.join.got = about.got;
            return calm(on);
          });
        }
        S.asked.push(maker(step));
        // There is nothing that could be asked for it.
        if (!m.own && o === undefined) { S.steps.push(""); S.done[n] = 2; continue; }
        // Nothing is handed out before somebody has asked for that.
        if (m.path && !offered(o, m.path)) { S.steps.push(""); S.done[n] = 2; continue; }
        if (step.of && !(step.to = state.hand_out(step.of.got, [step.g])[0])) { S.steps.push(""); S.done[n] = 2; continue; }
        const on = step.of ? undefined : m.path ? o : m.own ? C : step.chain && last ? (S.done[n] = 1, last) : o;
        let how = "returns", v;
        const promised = state.promised(), begun = state.now();
        S.calling = n;
        state.turn(n);
        begin();
        try {
          const args = step.args.map(real);
          step.back = undefined;
          const params = step.of ? step.g.params : m.params ?? [];
          params.forEach((p, k) => {
            const found = (k < args.length || p.rest) && state.hands_back(p, gave, `${n} ${k}`);
            if (!found) return;
            if (p.rest) args.length = k;
            const x = args[k] = found[2];
            backs.push([n, k, gave_by[found[0]], found[1], found[3], found[4]]);
            if (typeof x === "object" && !state.is_own(x, C)) (step.back ??= []).push([x, state.shown(x)[0]]);
          });
          if (step.of) step.was = state.shown(step.of.got)[0];
          v = step.of ? step.to.f.apply(step.to.on, args) : m.how === "new" ? new C(...args) : m.path ? m.path.slice(0, -1).reduce((o, k) => o[k], on)[m.path.at(-1)](...args) : m.how === "call" ? on[m.name](...args) : m.how !== "set" ? on[m.name] : void (on[m.name] = args[0]);
        } catch (e) { how = "throws"; v = e; }
        busy = false;
        // Its type says that nobody looks at it, or only at when it is done.
        const back = step.of ? step.g.back : m.how === "call" && m.back, unseen = ["nothing", "done"].includes(back);
        if (unseen && how === "returns") { if (!state.is_promise(v)) v = undefined; else if (back === "nothing") { state.alone(v); v = undefined; } }
        if (how === "returns" && state.is_promise(v)) {
          const then = reached, on = n, at = state.clock();
          if (step.open) {
            const later = step.later = {}, came = how => {
              later.how = how;
              S.open--;
              // It waited for what was asked for after that, and not for some time.
              if (step.m.target && (state.whose() ?? (S.calling > on && state.now() === S.since ? -1 : on)) !== on) woken++;
            };
            S.open++;
            later.promise = v.then(v => { came("resolves"); later.v = unseen ? undefined : v; }, e => { came("rejects"); later.v = e; });
            // All that is done at once is over before the next call. Its order says nothing.
            S.since = begun;
            return state.passes(0).then(() => note(step, "starts") ? next(on + 1) : undefined);
          }
          S.waits = () => {
            reached = then;
            if (!s.waits || S.hit < 0 && !step.m?.target && reached <= before) return note(step, how, v, true);
            // It never comes, as for somebody who waits for a lock that they have themselves.
            // Nothing else can be asked then, but it can be seen how it stands.
            if (step.m.target) forever++;
            if (!note(step, "forever")) return;
            for (let k = on + 1; k < steps.length; k++) { S.steps.push(""); S.done[k] = 2; }
            finish();
          };
          let done = false;
          state.bring(n, () => done);
          const came = (how, v) => {
            done = true;
            S.waits = undefined;
            step.took = state.clock() - at;
            if (!note(step, how, v)) return;
            // What it does a moment after that is done before the next call as well.
            return s.waits ? calm(on) : next(on + 1);
          };
          return v.then(v => came("resolves", unseen ? undefined : v), e => came("rejects", e));
        }
        const open = S.open || v === undefined && state.promised() > promised;
        if (!note(step, how, v)) return;
        // The same goes for what nobody waits for.
        if (s.waits && open) {
          S.since = begun;
          return calm(n);
        }
      }
      S.calling = -1;
      finish();
    };
    if (object) {
      S.asked.push(s.maker);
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
  // it gave the object. 8 more if it was waited for.
  const written = ({ steps, object, odd }, s, made, upto, done, name, parameters) => {
    const end = upto < 0 ? Infinity : upto, first = object ? 1 : 0, calls = steps.filter((_, n) => first + n <= end && done[n] !== 2);
    // What was handed back is not what was made for it.
    const backs = (done[steps.length] ?? []).filter(([n]) => first + n <= end), back_at = (n, k) => backs.find(b => b[0] === n && b[1] === k), look = backs.find(b => b[1] === "look" && first + b[0] === end);
    state.name([...object ? made : [], ...calls.flatMap(step => step.args.filter((_, k) => !back_at(steps.indexOf(step), k)))]);
    const args = (all, n = -1, whole) => {
      // One that is handed back stands for all that `...items` would have taken.
      const at = (steps[n]?.of ? steps[n].g.params : steps[n]?.m.params)?.findIndex(p => p.rest) ?? -1;
      if (at >= 0 && back_at(n, at)) all = [...all.slice(0, at), undefined];
      const a = all.map((v, k) => back_at(n, k) ? { back: back_at(n, k) } : { v }); while (!whole && a.length && !a.at(-1).back && a.at(-1).v === undefined) a.pop(); return a.map(({ back, v }) => back ? back[5] && back[4] || (back[5] ? "the earlier " : "") + named(waited_for(steps[back[2]])) + into({ path: back[3] }) : show(v)).join(", ");
    };
    const out = [], part = m => m.path ? `.${m.path.join(".")}` : m.name === "" ? "" : /^[A-Za-z_$#][\w$]*$/.test(m.name) ? `.${m.name}` : `[${JSON.stringify(m.name)}]`;
    if (object) out.push(end === 0 ? `new ${name}(${args(made)})` : `o = new ${name}(${args(made)})`);
    let waited = false, before;
    const how_done = n => done[n] === 4;
    // What is called later needs a name, and no function that was given has the same one.
    const result = [parameters, ...s.members.map(m => m.params)].some(all => all?.some(p => /^result\d*$/.test(p.name))) ? "what_it_gave" : "result";
    const waited_for = x => steps.find((y, n) => y.join === x && done[n] !== 2) ?? x;
    const wanted = new Map(steps.flatMap((x, n) => first + n > end || done[n] === 2 ? [] : [...x.join ? [x.join] : x.of ? [waited_for(x.of)] : [], ...backs.filter(b => b[0] === n && !(b[5] && b[4])).map(b => waited_for(steps[b[2]]))]).concat(look ? [waited_for(steps[look[2]])] : []).sort((x, y) => steps.indexOf(x) - steps.indexOf(y)).map(x => [x, -1])), named = x => { const n = [...wanted.keys()].indexOf(x); return n > 0 ? `${result}${n + 1}` : result; };
    const into = g => g.path.map(k => /^[A-Za-z_$][\w$]*$/.test(k) ? `.${k}` : /^\d+$/.test(k) ? `[${k}]` : `[${JSON.stringify(k)}]`).join("");
    steps.forEach((step, n) => {
      if (first + n > end || done[n] === 2) return;
      if (step.m.how === "time") { out.push(`wait(${step.ms})${how_done(n) ? " /* without an answer */" : ""}`); waited = false; return; }
      if (step.join) { out.push(`await ${named(step.join)}`); if (wanted.has(step)) wanted.set(step, out.length - 1); waited = false; return; }
      const { m } = step, how = done[n] % 8, text = m.how === "new" ? `(${args(step.args, n)})` : `${part(m)}${m.how === "call" ? `(${args(step.args, n)})` : m.how === "set" ? ` = ${args(step.args, n) || "undefined"}` : ""}`;
      // What came before has a name already if it is used once more.
      if (how === 1 && wanted.has(before)) out.push(`${named(before)}${text}`);
      else if (how === 1) out[out.length - 1] = `${waited ? `(${out.at(-1)})` : out.at(-1)}${text}`;
      else if (step.of) out.push(`${named(waited_for(step.of))}${into(step.g)}(${args(step.args, n, !!step.g.params.at(-1)?.rest)})`);
      else out.push((m.how === "new" ? `new ${name}` : m.own ? name : "o") + text);
      if (wanted.has(step)) wanted.set(step, out.length - 1);
      before = step;
      waited = done[n] >= 8;
      if (waited) out[out.length - 1] = `await ${out.at(-1)}`;
      if (how === 3 && first + n < end) out[out.length - 1] = `o = ${out.at(-1)}`;
    });
    for (const [step, at] of wanted) if (at >= 0) out[at] = `${named(step)} = ${out[at]}`;
    const m = readable(s, odd)[end - first - steps.length];
    if (m) out.push(m.how === "each" ? "[...o]" : (m.own ? name : "o") + part(m));
    if (look) out.push(named(waited_for(steps[look[2]])));
    state.name(null);
    return out.join("; ");
  };
  return { plan, overlaps, drive, written, seen_as, itself, late_ones, is_busy: () => busy };
};
