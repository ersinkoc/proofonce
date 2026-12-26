"use client";

import Link from "next/link";
import { usePathname } from "next/navigation";
import { Collapsible } from "radix-ui";
import { useEffect, useState } from "react";

interface Group {
  title: string;
  pages: { slug: string; title: string }[];
}

export function Contents({ groups }: { groups: Group[] }) {
  const path = usePathname();
  const list = groups.map((g) => (
    <section key={g.title} className="mb-7">
      <h2 className="mb-1.5 text-xl font-semibold">{g.title}</h2>
      <ul>
        {g.pages.map((p) => (
          <li key={p.slug}>
            <Link
              href={`/docs/${p.slug}/`}
              aria-current={path.includes(`/docs/${p.slug}`) ? "page" : undefined}
              className="block border-l-4 border-transparent py-1 pl-3 text-lg leading-snug text-quiet hover:text-ink aria-[current]:border-proof aria-[current]:text-ink"
            >
              {p.title}
            </Link>
          </li>
        ))}
      </ul>
    </section>
  ));
  const [open, setOpen] = useState(false);
  useEffect(() => setOpen(false), [path]);
  return (
    <>
      <nav aria-label="Documentation" className="-ml-4 hidden lg:block">{list}</nav>
      <Collapsible.Root open={open} onOpenChange={setOpen} className="lg:hidden">
        <Collapsible.Trigger className="w-full cursor-pointer rounded-md bg-air/70 px-4 py-2 text-left text-lg">
          {open ? "Hide all pages" : "Show all pages"}
        </Collapsible.Trigger>
        <Collapsible.Content className="pt-5"><nav aria-label="Documentation">{list}</nav></Collapsible.Content>
      </Collapsible.Root>
    </>
  );
}
