import { Command } from "@/components/command";
import { Examples } from "@/components/examples";
import { Hero } from "@/components/hero";
import { Limits } from "@/components/limits";

const words = [
  ["requires", "What has to be true when the function is called. Verified callers prove it. For everyone else it is checked when the code runs."],
  ["ensures", "What is true about the result. It is proved for every input and costs nothing when the code runs."],
  ["throws", "Exactly when the function throws, and for no other input."],
  ["draft", "A promise that proofonce wrote and nobody has confirmed yet."],
];

const steps = [
  { title: "Install it", command: "npm install proofonce\nnpm install --save-dev @proofonce/cli", text: "The first package is tiny and makes contracts run. The second one proves them and stays out of production." },
  { title: "Let it write the first contracts", command: "npx proofonce add src/pricing.ts", text: "It adds only what it has proved. You decide which drafts to keep." },
  { title: "Prove them", command: "npx proofonce src/pricing.ts", text: "In CI, add --strict and it also refuses contracts that say too little." },
];

export default function Page() {
  return (
    <>
      <Hero />
      <main className="mx-auto max-w-[90rem] px-5 sm:px-8 lg:px-12">
        <section id="examples" className="scroll-mt-10 pt-24 lg:pt-32">
          <h2 className="max-w-[44rem] text-title">What it says about real functions</h2>
          <p className="mt-4 max-w-[38rem]">
            The files stay ordinary TypeScript. Your editor, <code>tsc</code> and Node need no plugin. This is what the
            command prints.
          </p>
          <Examples />
        </section>

        <section className="grid gap-12 pt-28 lg:grid-cols-[1fr_1.35fr] lg:gap-20 lg:pt-36">
          <div>
            <h2 className="text-title">Four words to learn</h2>
            <p className="mt-4 max-w-[26rem]">
              A contract is a few function calls at the top of the body, so it is type-checked and renamed along with
              the rest of your code.
            </p>
          </div>
          <dl className="grid gap-x-10 gap-y-9 sm:grid-cols-2">
            {words.map(([word, text]) => (
              <div key={word}>
                <dt><code className="text-xl font-bold text-proof">{word}</code></dt>
                <dd className="mt-1.5">{text}</dd>
              </div>
            ))}
          </dl>
        </section>

        <section className="grid gap-12 pt-28 lg:grid-cols-2 lg:gap-20 lg:pt-36">
          <div>
            <h2 className="text-title">Once, until the code changes</h2>
            <p className="mt-4">
              A finished proof is remembered. As long as a function, its contract and the contracts it relies on stay
              the same, nothing has to run again. Change one line, and only what depends on it is proved again.
            </p>
          </div>
          <div>
            <h2 className="text-title">For code that an AI wrote</h2>
            <p className="mt-4">
              Read the contract instead of every line, and let the proof check the rest. <code>npx proofonce agents</code>{" "}
              teaches coding tools how to use it, and tells them to ask before they weaken a contract just to get a
              proof.
            </p>
          </div>
        </section>

        <section id="start" className="scroll-mt-10 pt-28 lg:pt-36">
          <h2 className="text-title">Start in your project</h2>
          <ol className="mt-10 space-y-10">
            {steps.map((s, i) => (
              <li key={s.title} className="grid gap-x-12 gap-y-4 lg:grid-cols-[1fr_1.35fr]">
                <div>
                  <h3 className="text-2xl">{i + 1}. {s.title}</h3>
                  <p className="mt-1.5 max-w-[30rem]">{s.text}</p>
                </div>
                <div className="min-w-0"><Command text={s.command} /></div>
              </li>
            ))}
          </ol>
        </section>

        <section className="grid gap-10 pt-28 pb-28 lg:grid-cols-[1fr_1.35fr] lg:gap-12 lg:pt-36 lg:pb-36">
          <div>
            <h2 className="text-title">What it can and cannot do</h2>
            <p className="mt-4 max-w-[26rem]">
              The <a className="link" href="/docs/what-it-can-verify/">documentation</a> lists every kind of code that
              works, with examples.
            </p>
          </div>
          <Limits />
        </section>
      </main>

      <footer className="bg-proof text-paper">
        <div className="mx-auto flex max-w-[90rem] flex-wrap items-end justify-between gap-10 px-5 py-16 sm:px-8 lg:px-12 lg:py-20">
          <p className="max-w-[30rem] text-title">
            Quod erat demonstrandum. <span aria-hidden className="ml-1 inline-block h-[0.72em] w-[0.5em] bg-paper" />
          </p>
          <ul className="flex flex-wrap gap-x-8 gap-y-2 text-xl">
            <li><a className="link" href="https://github.com/ersinkoc/proofonce">GitHub</a></li>
            <li><a className="link" href="/docs/">Documentation</a></li>
            <li><a className="link" href="https://www.npmjs.com/package/@proofonce/cli">npm</a></li>
            <li><a className="link" href="https://github.com/ersinkoc/proofonce/issues">Report a problem</a></li>
          </ul>
        </div>
      </footer>
    </>
  );
}
