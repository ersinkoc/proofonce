"use client";

import { useCallback, useEffect, useRef, useState } from "react";
import type { Field } from "@/lib/field";
import { holds, type Input, inputs, percent, repaired } from "@/lib/percent";
import { coloured } from "./code";

type Phase = "open" | "proving" | "refuted" | "repairing" | "proved";

const ALL = inputs.length.toLocaleString("en-US");
const call = ({ used, total }: Input) => `percent(${used}, ${total})`;

export function Hero() {
  const canvas = useRef<HTMLCanvasElement>(null);
  const field = useRef<Field | null>(null);
  const tried = useRef(new Set<Input>());
  const [count, setCount] = useState(0);
  const [phase, setPhase] = useState<Phase>("open");
  const [last, setLast] = useState<Input | null>(null);
  const [hovered, setHovered] = useState<Input | null>(null);
  const [found, setFound] = useState(false);
  const now = useRef(phase);
  now.current = phase;

  const attempt = useCallback((input: Input) => {
    if (now.current !== "open") return;
    const known = inputs[(input.total * (input.total + 1)) / 2 + input.used];
    tried.current.add(known);
    setCount(tried.current.size);
    setLast(known);
    if (holds(percent(known.used, known.total))) return field.current?.mark(known);
    // Whoever tries the right one has found it without a proof.
    setFound(true);
    prove();
  }, []);

  useEffect(() => {
    let gone = false;
    import("@/lib/field").then(({ Field }) => {
      if (gone || !canvas.current) return;
      const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
      try {
        field.current = new Field(canvas.current, { hover: setHovered, pick: attempt }, still);
      } catch {
        // Without WebGL the words and buttons still work.
      }
    });
    return () => {
      gone = true;
      field.current?.dispose();
      field.current = null;
    };
  }, [attempt]);

  /** On a small screen the buttons are below the columns. */
  function show() {
    const top = canvas.current?.getBoundingClientRect().top ?? 0;
    if (top < -80) scrollTo({ top: 0 });
  }

  function prove() {
    show();
    setPhase("proving");
    const done = () => setPhase("refuted");
    field.current ? field.current.prove(false, done) : done();
  }

  function repair() {
    show();
    setPhase("repairing");
    const done = () => setPhase("proved");
    field.current ? field.current.prove(true, done) : done();
  }

  function again() {
    tried.current.clear();
    setCount(0);
    setLast(null);
    setFound(false);
    setPhase("open");
    field.current?.reset();
  }

  function some() {
    for (let n = 0; n < 25; n++) attempt(inputs[1 + Math.floor(Math.random() * (inputs.length - 1))]);
  }

  const mended = phase === "repairing" || phase === "proved";
  const result = hovered && (mended ? repaired : percent)(hovered.used, hovered.total);

  return (
    <header className="relative isolate overflow-hidden bg-air lg:h-svh lg:min-h-[46rem]">
      <canvas ref={canvas} aria-hidden className="h-[56svh] w-full touch-pan-y lg:absolute lg:inset-0 lg:-z-10 lg:h-full" />

      <div className="pointer-events-none relative mx-auto flex max-w-[90rem] flex-col gap-8 px-5 pb-10 sm:px-8 lg:h-full lg:justify-between lg:px-12 lg:py-8">
        <nav className="pointer-events-auto absolute inset-x-5 -top-[56svh] flex items-center gap-6 py-4 text-lg sm:inset-x-8 lg:static lg:py-0">
          <a href="#top" className="mr-auto flex items-center gap-2.5 text-2xl font-semibold tracking-tight lg:mr-6">
            <span aria-hidden className="inline-block h-5 w-3.5 bg-proof" />
            proofonce
          </a>
          <a href="#examples" className="link hidden sm:inline">Proofs</a>
          <a href="#diff" className="link hidden sm:inline">Changes</a>
          <a href="/docs/" className="link">Docs</a>
          <a href="#start" className="link hidden sm:inline">Install</a>
          <a href="https://github.com/ersinkoc/proofonce" className="link">GitHub</a>
        </nav>

        <div className="max-w-[35rem] lg:-mt-6">
          <h1 id="top" className="text-hero">Tests try a few inputs. A proof covers them all.</h1>
          <p className="mt-5 max-w-[31rem] text-xl leading-normal">
            proofonce proves TypeScript functions against contracts written in the code. Each column here is one input
            of <code>percent</code>, for totals up to 140. One of the {ALL} breaks it. Click columns to look for it.
          </p>
        </div>

        <div className="pointer-events-auto max-w-[35rem]">
          <pre className="overflow-x-auto rounded-md bg-paper/85 px-4 py-3.5 leading-[1.7]" tabIndex={0}>
            <code>
              {coloured("function percent(used: int, total: int): int {\n  requires(used >= 0 && used <= total);\n  requires(total <= 1_000_000);\n  ensures(r => r >= 0 && r <= 100);\n")}
              {mended && <span className="-mx-1 block w-fit bg-proof px-1 text-paper">{"  if (used === 0) return 0;"}</span>}
              {coloured("  return Math.floor((used * 100) / total);\n}")}
            </code>
          </pre>

          <div role="status" className="mt-4 min-h-[5.2rem] text-xl leading-snug">
            {phase === "open" && (
              <p>
                {count === 0 ? "Nothing tried yet." : `Tried ${count} of ${ALL} inputs. ${count === 1 ? "It passes." : "All of them pass."}`}
                {last && count > 0 && <span className="block text-quiet">The last one: <code>{call(last)}</code> is <code>{percent(last.used, last.total)}</code>.</span>}
              </p>
            )}
            {phase === "proving" && <p>{found ? "That is the one. The proof finds it every time." : "Asking about every input at once."}</p>}
            {phase === "refuted" && (
              <p>
                <strong className="text-fail">Refuted: <code>percent(0, 0)</code> divides by zero.</strong> Somebody
                who used 0 of 0 sees <code>NaN</code> percent.{" "}
                {!found && (count === 0 ? "You did not have to try a single input." : `Your ${count} ${count === 1 ? "test" : "tests"} missed it.`)}
              </p>
            )}
            {phase === "repairing" && <p>Proving the function again with one more line.</p>}
            {phase === "proved" && (
              <p>
                <strong className="text-proof">Proved.</strong> No input breaks it, here or anywhere up to a total of a
                million. proofonce suggested that line itself.
              </p>
            )}
          </div>

          <div className="mt-3 flex flex-wrap gap-3">
            {(phase === "open" || phase === "proving") && (
              <>
                <button type="button" className="button button-main" onClick={prove} disabled={phase !== "open"}>Prove it</button>
                <button type="button" className="button button-side" onClick={some} disabled={phase !== "open"}>Try 25 random inputs</button>
              </>
            )}
            {(phase === "refuted" || phase === "repairing") && (
              <button type="button" className="button button-main" onClick={repair} disabled={phase !== "refuted"}>Apply the suggested fix</button>
            )}
            {phase === "proved" && (
              <>
                <a href="#start" className="button button-main">Install proofonce</a>
                <button type="button" className="button button-side" onClick={again}>Start again</button>
              </>
            )}
          </div>
        </div>
      </div>

      {hovered && (
        <p className="pointer-events-none absolute right-12 bottom-8 hidden rounded-md bg-ink px-4 py-2 text-paper lg:block">
          <code>{call(hovered)}</code>
          {" is "}
          <code>{phase === "open" && !tried.current.has(hovered) && !holds(result!) ? "…" : String(result)}</code>
        </p>
      )}
    </header>
  );
}
