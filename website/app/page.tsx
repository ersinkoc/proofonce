import { Code, Output } from "@/components/code";
import { Command } from "@/components/command";
import { Examples } from "@/components/examples";
import { Hero } from "@/components/hero";
import { Limits } from "@/components/limits";
import { changes } from "@/lib/changes";
import { examples, inside } from "@/lib/examples";
import { version } from "@/lib/version";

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

const measured = [
  ["88%", "of the changed plain functions got an answer: 756 of 854, in 235 commits of 15 projects. Of React components it is 80%."],
  ["34%", "of the changed methods of classes got one. They hold more state, and many of them talk to the outside. Of everything together it is 63%."],
  ["0", "false alarms in 318 answers about methods of 6 projects, after an edit that changes nothing."],
];

const tests = [
  ["Tests that can go", "Those that try inputs of a pure function whose contract says all that you want from it: prices, discounts, limits, permissions, which state may follow which."],
  ["Tests that stay", "Everything that talks to a database, a network or a screen, and how the parts work together. Keep a test as well where the contract says less than the test does."],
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
          <Examples label="Examples of proofs" examples={examples} />
        </section>

        <section id="diff" className="scroll-mt-10 pt-28 lg:pt-36">
          <h2 className="max-w-[44rem] text-title">What did I just change?</h2>
          <p className="mt-4 max-w-[42rem]">
            This works on the code you have today, without any contract and without changing a file. It takes everything
            that is not the same as in the last commit and tries to prove that it still does the same. What cannot be proved is
            run 1000 times in both versions: functions, methods of classes, React components and hooks. Run it
            after an AI has refactored something, and before you commit.
          </p>
          <div className="mt-8 max-w-[42rem]"><Command text="npx --package @proofonce/cli proofonce diff" /></div>
          <Examples label="Examples of changes" examples={changes} changed />
          <h3 className="mt-16 text-2xl">How often does it help?</h3>
          <dl className="mt-5 grid gap-x-12 gap-y-8 sm:grid-cols-3">
            {measured.map(([number, text]) => (
              <div key={number}>
                <dt className="text-title text-proof">{number}</dt>
                <dd className="mt-1.5 max-w-[22rem]">{text}</dd>
              </div>
            ))}
          </dl>
          <p className="mt-8 max-w-[42rem]">
            For the others it says why it has no answer. Trial runs find most differences and prove nothing, and it
            never calls them a proof. Inputs come from the types, the code and your tests.{" "}
            <a className="link" href="/docs/what-did-i-change/">All that diff compares</a>
          </p>
        </section>

        <section id="split" className="grid scroll-mt-10 gap-12 pt-28 lg:grid-cols-[1fr_1.35fr] lg:gap-20 lg:pt-36">
          <div>
            <h2 className="text-title">Which rules hide in there?</h2>
            <p className="mt-4 max-w-[26rem]">
              <code>proofonce split</code> finds rules in large functions and components, and shows the small function
              that each of them could be. Those can be proved. It changes nothing.
            </p>
          </div>
          <div className="min-w-0">
            <Command text="npx proofonce split src/timer.tsx" />
            <Code text={inside.code} className="mt-3 rounded-t-lg bg-air/60 p-6" />
            <div className="rounded-b-lg bg-ink p-6 text-air"><Output text={inside.output} /></div>
          </div>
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
              teaches coding tools to write new functions that can be proved, and to ask before they weaken a contract just
              to get a proof.
            </p>
          </div>
        </section>

        <section id="tests" className="scroll-mt-10 pt-28 lg:pt-36">
          <h2 className="max-w-[44rem] text-title">Which tests can I delete?</h2>
          <dl className="mt-10 grid gap-12 lg:grid-cols-2 lg:gap-20">
            {tests.map(([name, text]) => (
              <div key={name}>
                <dt className="text-2xl">{name}</dt>
                <dd className="mt-1.5 max-w-[34rem]">{text}</dd>
              </div>
            ))}
          </dl>
          <p className="mt-10 max-w-[44rem]">
            How much that is depends on how the code is written. Of 128 small everyday functions that we wrote to
            measure it, 104 are proved. In 15 existing projects it could write a contract for only 31 of 1,111
            functions, because their rules are mixed with loading, saving and drawing. Move a rule into a small
            function of its own, and it can be proved.
          </p>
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
            <li><a className="link" href="https://github.com/ersinkoc/proofonce/commits/main">Version {version}</a></li>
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
