"use client";

import { useState } from "react";

export function Command({ text }: { text: string }) {
  const [copied, setCopied] = useState(false);
  async function copy() {
    await navigator.clipboard.writeText(text);
    setCopied(true);
    setTimeout(() => setCopied(false), 1600);
  }
  return (
    <div className="flex items-stretch overflow-hidden rounded-md bg-ink text-air">
      <pre className="flex-1 overflow-x-auto px-5 py-4 leading-[1.8]" tabIndex={0}><code>{text}</code></pre>
      <button type="button" onClick={copy} className="w-24 shrink-0 cursor-pointer bg-paper/10 text-lg hover:bg-paper/20">
        <span aria-live="polite">{copied ? "Copied" : "Copy"}</span>
      </button>
    </div>
  );
}
