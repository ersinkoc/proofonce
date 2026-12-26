"use client";

import type MiniSearch from "minisearch";
import { useRouter } from "next/navigation";
import { Dialog, VisuallyHidden } from "radix-ui";
import { useEffect, useRef, useState } from "react";

interface Entry {
  id: string;
  title: string;
  text: string;
}

export function Search() {
  const router = useRouter();
  const index = useRef<MiniSearch<Entry> | null>(null);
  const [open, setOpen] = useState(false);
  const [ready, setReady] = useState(false);
  const [words, setWords] = useState("");
  const [at, setAt] = useState(0);

  useEffect(() => {
    const keys = (e: KeyboardEvent) => {
      const typing = e.target instanceof HTMLElement && /^(input|textarea)$/i.test(e.target.tagName);
      if ((e.key === "k" && (e.ctrlKey || e.metaKey)) || (e.key === "/" && !typing)) {
        e.preventDefault();
        setOpen(true);
      }
    };
    addEventListener("keydown", keys);
    return () => removeEventListener("keydown", keys);
  }, []);

  useEffect(() => {
    if (!open || index.current) return;
    Promise.all([import("minisearch"), fetch("/docs/search.json").then((r) => r.json())]).then(([{ default: MiniSearch }, all]) => {
      index.current = new MiniSearch<Entry>({
        fields: ["title", "text"],
        storeFields: ["title", "text"],
        searchOptions: { boost: { title: 4 }, prefix: true, fuzzy: 0.15, combineWith: "AND" },
      });
      index.current.addAll(all);
      setReady(true);
    });
  }, [open]);

  const found = (ready && words.trim() && index.current?.search(words).slice(0, 8)) || [];
  const go = (id: string) => {
    setOpen(false);
    setWords("");
    router.push(`/docs/${id}/`);
  };

  return (
    <Dialog.Root open={open} onOpenChange={setOpen}>
      <Dialog.Trigger className="flex w-full cursor-pointer items-center justify-between gap-6 rounded-md bg-air/70 px-4 py-2 text-lg text-quiet hover:bg-air">
        Search <kbd className="font-code text-xs">Ctrl K</kbd>
      </Dialog.Trigger>
      <Dialog.Portal>
        <Dialog.Overlay className="fixed inset-0 z-40 bg-ink/50" />
        <Dialog.Content aria-describedby={undefined} className="fixed top-[12vh] left-1/2 z-50 w-[min(40rem,calc(100vw-2rem))] -translate-x-1/2 overflow-hidden rounded-lg bg-paper shadow-2xl">
          <VisuallyHidden.Root><Dialog.Title>Search the documentation</Dialog.Title></VisuallyHidden.Root>
          <input
            autoFocus
            role="combobox"
            aria-expanded={found.length > 0}
            aria-controls="found"
            aria-activedescendant={found[at] ? `found-${found[at].id}` : undefined}
            aria-label="Search the documentation"
            placeholder="For example: loops, null, reduce"
            value={words}
            onChange={(e) => {
              setWords(e.target.value);
              setAt(0);
            }}
            onKeyDown={(e) => {
              const step = { ArrowDown: 1, ArrowUp: -1 }[e.key];
              if (step && found.length) {
                e.preventDefault();
                setAt((at + step + found.length) % found.length);
              }
              if (e.key === "Enter" && found[at]) go(found[at].id);
            }}
            className="w-full bg-transparent px-6 py-5 text-2xl outline-none placeholder:text-stone"
          />
          <ul id="found" role="listbox" aria-label="Pages" className="max-h-[56vh] overflow-y-auto">
            {found.map((f, i) => (
              <li
                key={f.id}
                id={`found-${f.id}`}
                role="option"
                aria-selected={i === at}
                onClick={() => go(f.id)}
                onPointerMove={() => setAt(i)}
                className="cursor-pointer px-6 py-3 aria-selected:bg-air"
              >
                <span className="text-xl">{f.title}</span>
                <span className="block truncate text-base text-quiet">{around(f.text, f.terms[0] ?? words)}</span>
              </li>
            ))}
          </ul>
          {ready && words.trim() && !found.length && <p className="px-6 pb-6 text-quiet">No page has all of these words. Try fewer.</p>}
        </Dialog.Content>
      </Dialog.Portal>
    </Dialog.Root>
  );
}

/** The text where the word is first used. */
function around(text: string, word: string) {
  const i = text.toLowerCase().indexOf(word.toLowerCase());
  const from = Math.max(0, text.lastIndexOf(" ", Math.max(0, i - 24)));
  return (from > 0 ? "..." : "") + text.slice(from, from + 130);
}
