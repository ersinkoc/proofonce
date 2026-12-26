import Link from "next/link";
import { Contents } from "@/components/contents";
import { Search } from "@/components/search";
import { groups } from "@/lib/docs";

export default function Layout({ children }: { children: React.ReactNode }) {
  return (
    <>
      <a href="#content" className="sr-only focus:not-sr-only focus:fixed focus:top-2 focus:left-2 focus:z-50 focus:bg-ink focus:px-4 focus:py-2 focus:text-paper">Skip to the text</a>
      <header className="sticky top-0 z-30 bg-air">
        <div className="mx-auto flex max-w-[90rem] items-center gap-6 px-5 py-3.5 text-lg sm:px-8 lg:px-12">
          <Link href="/" className="flex items-center gap-2.5 text-2xl font-semibold tracking-tight">
            <span aria-hidden className="inline-block h-5 w-3.5 bg-proof" />
            proofonce
          </Link>
          <Link href="/docs/" className="link">Docs</Link>
          <a href="https://github.com/ersinkoc/proofonce" className="link">GitHub</a>
        </div>
      </header>
      <div className="mx-auto max-w-[90rem] gap-16 px-5 sm:px-8 lg:grid lg:grid-cols-[17rem_minmax(0,1fr)] lg:px-12">
        <aside className="space-y-4 pt-8 lg:sticky lg:top-[3.9rem] lg:h-[calc(100svh-3.9rem)] lg:space-y-8 lg:overflow-y-auto lg:pt-10 lg:pr-2 lg:pl-4 lg:[scrollbar-width:thin]">
          <div className="lg:-ml-4"><Search /></div>
          <Contents groups={groups} />
        </aside>
        <main id="content" className="max-w-[48rem] min-w-0 pt-10 pb-28 lg:pt-14">{children}</main>
      </div>
    </>
  );
}
