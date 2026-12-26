import { readFileSync } from "node:fs";
import { join } from "node:path";
import { lexer, type Token, type Tokens } from "marked";

/** The documentation is the README of the repository, one page for each part. */
export interface Page {
  slug: string;
  title: string;
  tokens: Token[];
  /** Smaller headings on it. */
  parts: { slug: string; title: string }[];
}

const REPOSITORY = "https://github.com/ersinkoc/proofonce";

/** As GitHub makes them. */
export const slugOf = (title: string) =>
  title.toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, "").trim().replace(/\s/g, "-");

const plain = (title: string) => title.replace(/`/g, "");

function read(): Page[] {
  const pages: Page[] = [];
  let example: Token[] = [];
  let page: Page | null = null;
  for (const token of lexer(readFileSync(join(process.cwd(), "../README.md"), "utf8"))) {
    if (token.type === "heading" && token.depth <= 3) {
      const title = plain(token.text);
      page = { slug: slugOf(title), title, tokens: [], parts: [] };
      if (token.depth > 1) pages.push(page);
      continue;
    }
    if (token.type === "heading") page?.parts.push({ slug: slugOf(plain(token.text)), title: plain(token.text) });
    page?.tokens.push(token);
  }
  // The example belongs to the first steps, and the license is on GitHub.
  const first = pages.findIndex((p) => p.slug === "example");
  if (first >= 0) [{ tokens: example }] = pages.splice(first, 1);
  const start = pages.find((p) => p.slug === "getting-started");
  if (!start) throw new Error("the README has no part called Getting started");
  const heading = lexer("#### An example")[0];
  start.tokens.push(heading, ...example);
  start.parts.push({ slug: "an-example", title: "An example" });
  return pages.filter((p) => p.slug !== "license");
}

export const pages = read();

const GROUPS: [string, string][] = [
  ["Use it", "getting-started"],
  ["TypeScript that works", "what-it-can-verify"],
  ["Behind it", "what-proved-rests-on"],
];

/** The pages in the order of the README, under a few titles. */
export const groups = GROUPS.map(([title, first], n) => {
  const from = pages.findIndex((p) => p.slug === first);
  const next = GROUPS[n + 1];
  const to = next ? pages.findIndex((p) => p.slug === next[1]) : pages.length;
  if (from < 0 || to < 0) throw new Error(`the README has no part for ${first}`);
  return { title, pages: pages.slice(from, to).map(({ slug, title }) => ({ slug, title })) };
});

/** Where a link of the README leads on this site. */
export function linkOf(href: string): string {
  if (/^https?:/.test(href)) return href;
  if (!href.startsWith("#")) return `${REPOSITORY}/blob/main/${href}`;
  const slug = href.slice(1);
  if (slug === "example") return "/docs/getting-started/#an-example";
  if (pages.some((p) => p.slug === slug)) return `/docs/${slug}/`;
  const page = pages.find((p) => p.parts.some((h) => h.slug === slug));
  if (!page) throw new Error(`the README links to ${href}, which is not there`);
  return `/docs/${page.slug}/#${slug}`;
}

/** The words on a page, without marks. */
export function wordsOf(tokens: Token[]): string {
  return tokens
    .map((t) => {
      if (t.type === "table") {
        const { header, rows } = t as Tokens.Table;
        return [header, ...rows].flat().map((c) => wordsOf(c.tokens)).join(" ");
      }
      if (t.type === "list") return (t as Tokens.List).items.map((i) => wordsOf(i.tokens)).join(" ");
      if ("tokens" in t && t.tokens) return wordsOf(t.tokens);
      return "text" in t ? String(t.text) : " ";
    })
    .join("")
    .concat(" ");
}

/** The first sentence, for search engines. */
export function summaryOf(page: Page): string {
  const first = page.tokens.find((t) => t.type === "paragraph" && !t.text.endsWith(":"));
  const words = first ? wordsOf([first]).trim() : page.title;
  return words.length > 158 ? words.slice(0, 155).replace(/\s\S*$/, "") + "..." : words;
}
