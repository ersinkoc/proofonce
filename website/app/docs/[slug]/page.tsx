import type { Metadata } from "next";
import Link from "next/link";
import { Markdown } from "@/components/markdown";
import { pages, summaryOf } from "@/lib/docs";

type Props = { params: Promise<{ slug: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => pages.map(({ slug }) => ({ slug }));

const find = async (params: Props["params"]) => {
  const { slug } = await params;
  return pages.findIndex((p) => p.slug === slug);
};

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const page = pages[await find(params)];
  return { title: `${page.title} | proofonce`, description: summaryOf(page), alternates: { canonical: `/docs/${page.slug}/` } };
}

export default async function Page({ params }: Props) {
  const at = await find(params);
  const page = pages[at];
  const [before, after] = [pages[at - 1], pages[at + 1]];
  return (
    <>
      <article>
        <h1 className="text-title">{page.title}</h1>
        {page.parts.length > 0 && (
          <ul aria-label="On this page" className="mt-5 flex flex-wrap gap-x-7 gap-y-1 text-lg">
            {page.parts.map((h) => <li key={h.slug}><a href={`#${h.slug}`} className="link">{h.title}</a></li>)}
          </ul>
        )}
        <Markdown tokens={page.tokens} />
      </article>
      <nav aria-label="Next pages" className="mt-20 flex justify-between gap-8 border-t-2 border-air pt-6 text-xl">
        <span>{before && <>Before: <Link href={`/docs/${before.slug}/`} className="link">{before.title}</Link></>}</span>
        <span className="text-right">{after && <>Next: <Link href={`/docs/${after.slug}/`} className="link">{after.title}</Link></>}</span>
      </nav>
      <p className="mt-8 text-lg text-quiet">
        These pages are made from the{" "}
        <a className="link" href="https://github.com/ersinkoc/proofonce/blob/main/README.md">README</a>. Something is
        wrong or missing? <a className="link" href="https://github.com/ersinkoc/proofonce/issues/new">Tell us</a>.
      </p>
    </>
  );
}
