import type { Metadata } from "next";
import Link from "next/link";
import { groups, pages, summaryOf } from "@/lib/docs";

export const metadata: Metadata = {
  title: "Documentation | proofonce",
  description: "How to write contracts, prove them, use them in CI and with AI tools, and which TypeScript works.",
  alternates: { canonical: "/docs/" },
};

export default function Page() {
  return (
    <>
      <h1 className="text-title">Documentation</h1>
      <p className="mt-5">
        New here? <Link href="/docs/getting-started/" className="link">Getting started</Link> takes a few minutes. If a
        function is refused, look for its kind of code under “{groups[1].title}”.
      </p>
      {groups.map((g) => (
        <section key={g.title} className="mt-12">
          <h2 className="text-3xl tracking-tight">{g.title}</h2>
          <ul className="mt-5 grid gap-x-10 gap-y-6 sm:grid-cols-2">
            {g.pages.map((p) => (
              <li key={p.slug}>
                <Link href={`/docs/${p.slug}/`} className="link text-xl">{p.title}</Link>
                <p className="mt-1 line-clamp-2 text-lg leading-snug text-quiet">{summaryOf(pages.find((q) => q.slug === p.slug)!)}</p>
              </li>
            ))}
          </ul>
        </section>
      ))}
    </>
  );
}
