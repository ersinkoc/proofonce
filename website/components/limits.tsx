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
    title: "What it does for code you already have",
    text: "proofonce same compares two versions of a file without any contract, so a rewrite can be proved to change nothing. proofonce diff looks at everything that changed since a commit. Functions that cannot be proved are run 1000 times in both versions, which finds most differences but proves nothing. The inputs come from the types, the code and the texts and numbers in your tests, so a parser is tried with real examples. That includes React components without hooks: it compares the tags, props, classes and texts that they give back, also with clsx, cva and tailwind-merge, forwardRef and memo. Methods of your classes are run on objects, with a few other calls before and after, and only what a caller can see is compared. Timers go off with a clock of their own, so what a cache forgets after a minute is tried without waiting for a minute. Objects that a function gives are compared by their fields. Calls to fetch, a database or a package are never made: what they are asked is compared, as long as the function does not look at the answer. Now and then such a call fails, so a missing await or another catch is seen. Where a run comes to something that cannot be run at all, such as process or import(), it ends there; a difference in other runs is still told, but never that there is none. A method that comes to it is left out, and the others are compared without it if it changes nothing that they use. Functions that a class hands out in a field, such as plugin.api.add, are called there. proofonce split shows rules inside of large functions, such as limits and conditions, as small functions that could be proved. None of them changes your files.",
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
