"use client";

import { Tabs } from "radix-ui";
import { Changed, Code, Output } from "./code";

interface Example { id: string; name: string; about: string; code: string; output: string }

/** `changed` if the code is what was changed, with a sign before each line. */
export function Examples({ label, examples, changed = false }: { label: string; examples: Example[]; changed?: boolean }) {
  const Text = changed ? Changed : Code;
  return (
    <Tabs.Root defaultValue={examples[0].id} className="mt-10">
      <Tabs.List aria-label={label} className="flex gap-x-7 gap-y-2 overflow-x-auto pb-1 sm:flex-wrap">
        {examples.map((e) => (
          <Tabs.Trigger
            key={e.id}
            value={e.id}
            className="cursor-pointer border-b-[3px] border-transparent pb-1.5 text-xl whitespace-nowrap text-quiet hover:text-ink data-[state=active]:border-proof data-[state=active]:text-ink"
          >
            {e.name}
          </Tabs.Trigger>
        ))}
      </Tabs.List>
      {examples.map((e) => (
        <Tabs.Content key={e.id} value={e.id} className="mt-6">
          <div className="grid lg:grid-cols-[1.12fr_1fr]">
            <Text text={e.code} className="rounded-t-lg bg-air/60 p-6 lg:rounded-l-lg lg:rounded-tr-none lg:p-8" />
            <div className="min-w-0 rounded-b-lg bg-ink p-6 text-air lg:rounded-r-lg lg:rounded-bl-none lg:p-8">
              <Output text={e.output} />
            </div>
          </div>
          <p className="mt-5 max-w-[38rem]">{e.about}</p>
        </Tabs.Content>
      ))}
    </Tabs.Root>
  );
}
