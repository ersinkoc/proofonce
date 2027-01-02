/** What `proofonce diff` prints about real code, with long lines broken. A line that is gone starts with `-`, a new one with `+`. */
export const changes = [
  {
    id: "cache",
    name: "A session that lives too long",
    about: "Both versions of the class get the same calls, with a clock of their own, so what happens after an hour is tried without waiting for an hour. Here a session that should be over from the start is open.",
    code: `  isOpen(id: string) {
    const until = this.until.get(id);
-   return until !== undefined && Date.now() < until;
+   return until !== undefined && Date.now() <= until;
  }`,
    output: `✗ Sessions.isOpen: not the same
    o = new Sessions(0);
    o.open("b"); o.isOpen("b")
    ->  before: false, now: true
    seen in 16 of 1000 trial runs`,
  },
  {
    id: "cart",
    name: "A simplified method",
    about: "Somebody removed two lines that looked like a special case. It takes two calls with the same name, and then a third one, to see what they were for.",
    code: `  add(name: string, price: number) {
-   const old = this.items.find(i => i.name === name);
-   if (old) old.count++;
-   else this.items.push({ name, price, count: 1 });
+   this.items.push({ name, price, count: 1 });
  }`,
    output: `✗ Cart.add: not the same
    o = new Cart();
    o.add("b ", 1); o.add("b ", 8); o.total()
    ->  before: 2, now: 9
    seen in 53 of 1000 trial runs`,
  },
  {
    id: "calendar",
    name: "Which one was it?",
    about: "Two methods were moved into helpers in one commit. The class does something else now, and proofonce says which of the two is the reason.",
    code: `  static week(day: number) {
-   return Math.floor(day / 7);
+   return weekOf(day);
  }
  static quarter(month: number) {
-   return Math.floor(month / 3) + 1;
+   return quarterOf(month);
  }`,
    output: `✗ Calendar.week: not the same
    Calendar.week(2)  ->  before: 0, now: 1
    seen in 500 of 1000 trial runs
~ Calendar.quarter: no difference in 870 trial
    runs, which is no proof
    the class does something else now, but that
    is explained by \`week\``,
  },
  {
    id: "await",
    name: "A missing await",
    about: "Functions that are given, and calls to the outside, fail now and then. That shows who no longer takes care of an error. Nothing is really sent: the calls are only written down.",
    code: `  try {
-   await send(user);
+   send(user);
    log("saved");
  } catch {
    log("not saved");
  }`,
    output: `✗ save: not the same
    user = { name: "x-y" }, send = a function,
    log = a function
    ->  before: a promise that is rejected
          after send({ name: "x-y" }) failed
        now: a promise of undefined
          after send({ name: "x-y" }) failed
    seen in 96 of 1000 trial runs`,
  },
  {
    id: "limiter",
    name: "A function that gives functions",
    about: "What it gives is called as well. The shorter version looks the same, but a request that was refused is counted now, so the next one that would fit is refused, too.",
    code: `export function limiter(max: number) {
  let used = 0;
  return {
    take(n: number) {
-     if (used + n > max) return false;
      used += n;
-     return true;
+     return used <= max;
    },`,
    output: `✗ limiter: not the same
    max = 1; result.take(2); result.take(0)
    ->  before: true, now: false
    seen in 59 of 1000 trial runs`,
  },
  {
    id: "badge",
    name: "A React component",
    about: "Components are compared by the tags, props, classes and texts that they give back.",
    code: `export function Badge({ count, max = 99 }: Props) {
- if (count === 0) return null;
  return (
    <span className="badge">
      {count > max ? \`\${max}+\` : count}
    </span>
  );
}`,
    output: `✗ Badge: not the same
    argument 1 = { count: 0 }
    ->  before: nothing,
        now: <span className="badge">0</span>
    seen in 106 of 1000 trial runs`,
  },
  {
    id: "hook",
    name: "A hook that forgets to clean up",
    about: "Hooks and components are used after the first drawing: clicked, given something else, left alone for a while and taken away. Here an old timer still goes off and puts an old text back.",
    code: `export function useDebounced(text: string, ms: number) {
  const [last, setLast] = useState(text);
  useEffect(() => {
    const timer = setTimeout(() => setLast(text), ms);
-   return () => clearTimeout(timer);
  }, [text, ms]);
  return last;
}`,
    output: `✗ useDebounced: not the same
    text = "0#0af", ms = 991;
    again with "#ff0000-3", 841; wait(1000)
    ->  before: "#ff0000-3", now: nothing changes
    seen in 19 of 1000 trial runs`,
  },
  {
    id: "page",
    name: "A menu that stays open",
    about: "React Router and next/navigation are not loaded, but their hooks work: each run has an address, and now and then somebody follows a link. Here the menu no longer closes when the page changes.",
    code: `export function Menu() {
  const { pathname } = useLocation();
  const [open, setOpen] = useState(false);
- useEffect(() => { setOpen(false); }, [pathname]);
+ useEffect(() => { setOpen(false); }, []);
  return (
    <nav>
      <button onClick={() => setOpen(!open)}>Menu</button>
      {open && <Link to="/docs">Docs</Link>}
    </nav>
  );
}`,
    output: `✗ Menu: not the same
    the address = "/entry"; onClick of <button> "Menu";
    the address is now "/"
    ->  before: <nav><button onClick={a function}>{"Menu"}</button></nav>,
        now: nothing changes
    seen in 260 of 1000 trial runs`,
  },
  {
    id: "context",
    name: "A cart that forgets",
    about: "Functions that a context or a component inside gets are called with what their types say. Here the callback keeps the list from the first drawing, so the second thing that is put into the cart replaces the first one.",
    code: `export function CartProvider({ children }: Props) {
  const [lines, setLines] = useState<Line[]>([]);
  const add = useCallback((id: string) => {
-   setLines(now => [...now, { id, count: 1 }]);
+   setLines([...lines, { id, count: 1 }]);
  }, []);
  return <Cart.Provider value={{ lines, add }}>
    {children}
  </Cart.Provider>;
}`,
    output: `✗ CartProvider: not the same
    value.add of <Cart.Provider>: "1";
    value.add of <Cart.Provider>: "1"
    ->  before: <Cart.Provider value={{ add: a function,
          lines: [{ count: 1, id: "1" }, { count: 1, id: "1" }] }} />,
        now: nothing changes
    seen in 761 of 1000 trial runs`,
  },
  {
    id: "off",
    name: "An off that takes too much",
    about: "A function that a method gives is called as well, at some time between the other calls. Here the one that on gives now takes out everybody who listens to that name, and not only the one it belongs to.",
    code: `export class Bus {
  private all = new Map<string, Set<(n: number) => void>>();
  on(name: string, f: (n: number) => void): () => void {
    const some = this.all.get(name) ?? new Set();
    this.all.set(name, some.add(f));
-   return () => { some.delete(f); };
+   return () => { this.all.delete(name); };
  }
  emit(name: string, n: number) {
    this.all.get(name)?.forEach(f => f(n));
  }
}`,
    output: `✗ Bus.on: not the same
    o = new Bus(); o.emit("-3", 9);
    result = o.on("-3", a function);
    o.on("-3", x1 = a function); o.on("#ff00003.5", x1);
    result(); o.emit("-3", 9); result()
    ->  before: the same, and it calls f#2(9),
        now: the same, and it calls no function
    seen in 44 of 1000 trial runs`,
  },
  {
    id: "lock",
    name: "A lock that is gone",
    about: "Two clicks in a row. The second call comes while the first one is still saving, which hardly any test tries. Both versions get these calls, and save is not done before the second one has begun.",
    code: `  async deposit(amount: number) {
    if (this.busy) return false;
-   this.busy = true;
    try {
      await this.save(this.balance + amount);
      this.balance += amount;
      return true;
    } finally {
      this.busy = false;
    }
  }`,
    output: `✗ Account.deposit: not the same
    o = new Account(a function);
    o.deposit(2); await o.deposit(2)
    ->  before: a promise of false,
        now: a promise of true
    seen in 206 of 1000 trial runs`,
  },
  {
    id: "store",
    name: "Somebody else stops listening",
    about: "Two lines became one. As long as everybody unsubscribes once, nothing happens. Whoever does it twice takes somebody else out. What subscribe gives is called like everything else, at any time and more than once.",
    code: `  subscribe(tell: (value: number) => void) {
    all.push(tell);
    return () => {
-     const at = all.indexOf(tell);
-     if (at >= 0) all.splice(at, 1);
+     all.splice(all.indexOf(tell), 1);
    };
  }`,
    output: `✗ createStore: not the same
    first = 7;
    result.subscribe(tell);
    result2 = result.subscribe(tell#2);
    result.subscribe(tell);
    result2(); result2(); result.set(1)
    ->  before: the same, and it calls tell(1); tell(1),
        now: the same, and it calls tell(1)
    seen in 40 of 1000 trial runs`,
  },
  {
    id: "pool",
    name: "A connection that never comes back",
    about: "Somebody tidied up release and lost the line that matters. To see it, a connection has to be taken, given back and taken again, and it has to be the same one. What take gave is handed to release, as your code would do it.",
    code: `  release(c: Connection) {
-   if (!this.used.delete(c)) return;
-   this.free.push(c);
+   this.used.delete(c);
  }`,
    output: `✗ Pool.release: not the same
    o = new Pool(); result = o.take();
    o.release(result); o.take()
    ->  before: { id: 1 }, now: { id: 2 }
    seen in 224 of 1000 trial runs`,
  },
  {
    id: "stale",
    name: "A cache that mixes things up",
    about: "The key of the cache lost its second part. The first call is right, and so is every test that calls the function once. Only a second call with the same width shows it.",
    code: `  function area(w: number, h: number): number {
-   const key = \`\${w}x\${h}\`;
+   const key = \`\${w}\`;
    const known = cache.get(key);`,
    output: `✗ area: not the same
    w = 8, h = 7; area(8, 0.5)
    ->  before: 4, now: 56
    seen in 627 of 1000 trial runs`,
  },
  {
    id: "session",
    name: "What the returned object does",
    about: "The function returns an object of a class, and the only thing that is not the same in it is private. So its methods are called: for somebody who did not ask to be remembered, the session is over too early.",
    code: `  function openSession(user: string, start: number,
      remember: boolean): Session {
-   return new Session(user, start, remember ? 1440 : 30);
+   return new Session(user, start, remember ? 1440 : 15);
  }`,
    output: `✗ openSession: not the same
    user = "1", start = 9, remember = false;
    result.isOpen(1440)
    ->  before: true, now: false
    seen in 101 of 1000 trial runs`,
  },
  {
    id: "lines",
    name: "A list that changes in somebody's hands",
    about: "The copy looked like a waste, so it was taken out. Now whoever asked for the lines holds the cart's own list, which grows when something is added. The list is looked at once more after the other calls, and that shows it.",
    code: `  all(): Line[] {
-   return [...this.lines];
+   return this.lines;
  }`,
    output: `✗ Cart.all: not the same
    o = new Cart(); result = o.all();
    o.add("a"); result
    ->  before: [], now: [{ count: 1, sku: "a" }]
    seen in 565 of 1000 trial runs`,
  },
];
