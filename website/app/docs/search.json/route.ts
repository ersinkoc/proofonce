import { pages, wordsOf } from "@/lib/docs";

export const dynamic = "force-static";

export function GET() {
  return Response.json(pages.map((p) => ({ id: p.slug, title: p.title, text: wordsOf(p.tokens).replace(/\s+/g, " ") })));
}
