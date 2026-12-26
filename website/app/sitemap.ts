import type { MetadataRoute } from "next";
import { pages } from "@/lib/docs";

export const dynamic = "force-static";

export default function sitemap(): MetadataRoute.Sitemap {
  return ["/", "/docs/", ...pages.map((p) => `/docs/${p.slug}/`)].map((path) => ({ url: `https://proofonce.oxog.dev${path}` }));
}
