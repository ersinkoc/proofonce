"use client";

import { Accordion } from "radix-ui";

const limits = [
  {
    title: "Which TypeScript works",
    text: "Pure functions over whole numbers, bit masks, booleans, texts, objects, unions and lists: conditions, loops, switch, tables of states and permissions, optional values, reading a Map or Set, map, filter, reduce, sorting, and calls to other functions with a contract, also in other files. Code outside of that is an error, never silently skipped.",
  },
  {
    title: "What does not work yet",
    text: "Fractions that are not rounded, changing a Map or Set, lists in lists, try, recursion, regular expressions, and anything that waits or talks to the outside. Keep that code in functions without a contract. Amounts of money work if you keep them in cents.",
  },
  {
    title: "What diff compares",
    text: "Functions, also those that use what has changed. Methods of classes, run on objects with a few other calls before and after; only what a caller can see counts, so another name for a private field is no difference. The same goes for private fields of objects that the functions of a factory give. If a function returns an object of a class, as openSession(...) does, its public methods are called, its getters are read and its setters get values. One that leaves something behind for its next call, such as a counter, a cache or a regular expression with g, is called several times in the same run. Trees, such as comments with replies, are made up to about ten levels deep. Calls that give promises also overlap, so a lock that was taken out or an older answer that wins is seen. A static method and a method of the objects with one name are told apart. Timers, Date.now() and performance.now(), with a clock of their own, and localStorage and sessionStorage, with something in them. React components, also with clsx, cva, tailwind-merge, forwardRef and memo: they are drawn, clicked, typed into, given other props and taken away, so state and effects are compared, too, and hooks of your own in the same way. Functions that a component inside or a context gets, such as onChange={v => save(v)}, are called with what the types of your props say. The hooks of React Router and of next/navigation work with addresses made from your code, and CSS modules by the names of their classes. Functions that a class hands out in a field, such as plugin.api.add, and those that a function or a method gives, as debounce, a plugin or bus.on(name, f) does, and those that come out of these in turn, such as off in off = createStore().subscribe(f). What a call gave is handed back to a later one, such as the id of a new item to toggle(id), and looked at once more at the end, so it is seen if a later call changes a list that was handed out. Texts and numbers in your tests are tried as inputs, so a parser gets real examples.",
  },
  {
    title: "What diff cannot tell",
    text: "Calls to fetch, a database or a package are never made: what they are asked is compared, as long as the function does not look at the answer. Hooks of other packages, window, document and generators are not compared, and neither are functions that come out of another call, as in add(1)(2)(3). Where a run comes to something that cannot be run, such as process or import(), it ends there; a difference in other runs is still told, but never that there is none. If several methods changed together, it says which of them explains the difference. If it does not know, it shows what the class does now and names them. How long code may take is measured in time with a processor, so a busy computer gives the same answers, only later. Every function without an answer is listed with the reason.",
  },
  {
    title: "What “proved” means",
    text: "No input that satisfies requires can break ensures, divide by zero, read a missing item or leave the range of exact whole numbers. If proofonce can neither prove nor refute something, it says so, and that never counts as proved. A proof is only as good as the contract, so it warns about contracts that say little.",
  },
  {
    title: "What a proof relies on",
    text: "On Z3, the solver from Microsoft Research, on this tool translating your code correctly, and on built-in functions that nobody replaced. The translation is compared with Node on thousands of random programs in every CI run.",
  },
  {
    title: "How finished it is",
    text: "It is an early prototype under the MIT license. It works on Windows, macOS and Linux, and new releases mostly teach it more TypeScript.",
  },
];

export function Limits() {
  return (
    <Accordion.Root type="single" collapsible defaultValue="0" className="divide-y-2 divide-air">
      {limits.map((l, i) => (
        <Accordion.Item key={l.title} value={String(i)}>
          <Accordion.Header>
            <Accordion.Trigger className="group flex w-full cursor-pointer items-center justify-between gap-6 py-4 text-left text-2xl">
              {l.title}
              <span aria-hidden className="h-4 w-3 shrink-0 bg-stone transition-colors group-data-[state=open]:bg-proof" />
            </Accordion.Trigger>
          </Accordion.Header>
          <Accordion.Content className="unfold">
            <p className="max-w-[40rem] pb-6">{l.text}</p>
          </Accordion.Content>
        </Accordion.Item>
      ))}
    </Accordion.Root>
  );
}
