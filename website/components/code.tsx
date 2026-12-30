const WORDS =
  /(\/\/.*$)|("[^"]*"|`[^`]*`)|\b(requires|ensures|throws|draft|assert|invariant|decreases|isInt|idiv)\b(?!\s*:)|\b(export|function|return|if|else|for|while|switch|case|default|break|continue|const|let|of|in|throw|new|interface|import|from|type|as|satisfies)\b|\b(\d[\d_]*)\b/gm;

/** TypeScript with the contracts set apart from the code. */
export function Code({ text, className = "" }: { text: string; className?: string }) {
  return (
    <pre className={`overflow-x-auto leading-[1.75] ${className}`} tabIndex={0}>
      <code>{coloured(text)}</code>
    </pre>
  );
}

/** Changed code. A line that is gone starts with `-`, and a new one with `+`. */
export function Changed({ text, className = "" }: { text: string; className?: string }) {
  const looks: Record<string, string> = { "-": "text-fail", "+": "font-bold text-proof" };
  return (
    <pre className={`overflow-x-auto leading-[1.75] ${className}`} tabIndex={0}>
      <code>
        {text.split("\n").map((line, i) => (
          <span key={i} className={looks[line[0]] ?? "text-quiet"}>{line + "\n"}</span>
        ))}
      </code>
    </pre>
  );
}

export function coloured(text: string) {
  const out: React.ReactNode[] = [];
  let end = 0;
  for (const m of text.matchAll(WORDS)) {
    const kind = m.slice(1).findIndex(Boolean);
    out.push(text.slice(end, m.index));
    const look = ["text-quiet", "text-[#8a4b00]", "font-bold text-proof", "text-[#5a3d9a]", "text-[#8a4b00]"][kind];
    out.push(<span key={m.index} className={look}>{m[0]}</span>);
    end = m.index + m[0].length;
  }
  return [...out, text.slice(end)];
}

/** What the command prints, with its three signs in colour. */
export function Output({ text }: { text: string }) {
  return (
    <pre className="overflow-x-auto leading-[1.75]" tabIndex={0}>
      <code>
        {text.split("\n").map((line, i) => {
          const look = /✗|counterexample/.test(line)
            ? "font-bold text-[#ff9db0]"
            : /✓|fix \(proved\)|^\s+\+ /.test(line)
              ? "font-bold text-[#7fe0bd]"
              : "";
          return <span key={i} className={look}>{line + "\n"}</span>;
        })}
      </code>
    </pre>
  );
}
