import type { Token, Tokens } from "marked";
import Link from "next/link";
import { linkOf, slugOf } from "@/lib/docs";
import { Code, Output } from "./code";
import { Command } from "./command";

export function Markdown({ tokens }: { tokens: Token[] }) {
  return tokens.map((t, i) => <Block key={i} token={t} />);
}

function Block({ token }: { token: Token }) {
  switch (token.type) {
    case "space":
      return null;
    case "heading": {
      const slug = slugOf(token.text.replace(/`/g, ""));
      return (
        <h2 id={slug} className="mt-12 scroll-mt-24 text-3xl tracking-tight">
          <a href={`#${slug}`} className="hover:text-proof"><Inline tokens={token.tokens!} /></a>
        </h2>
      );
    }
    case "paragraph":
      return <p className="mt-5"><Inline tokens={token.tokens!} /></p>;
    case "code":
      return <div className="mt-5"><Snippet {...(token as Tokens.Code)} /></div>;
    case "blockquote":
      return <blockquote className="mt-6 rounded-lg bg-mark/20 px-6 pt-1 pb-6"><Markdown tokens={token.tokens!} /></blockquote>;
    case "list": {
      const { ordered, items } = token as Tokens.List;
      const List = ordered ? "ol" : "ul";
      return (
        <List className={`mt-5 space-y-3 pl-6 ${ordered ? "list-decimal" : "list-[square] marker:text-stone"}`}>
          {items.map((item, i) => (
            <li key={i} className="pl-1 [&>p]:mt-3 [&>p:first-child]:mt-0"><Markdown tokens={item.tokens} /></li>
          ))}
        </List>
      );
    }
    case "table": {
      const { header, rows } = token as Tokens.Table;
      return (
        <div className="mt-6 overflow-x-auto" tabIndex={0}>
          <table className="w-full min-w-[36rem] text-left [&_td:first-child_code]:whitespace-nowrap text-[1.0625rem] leading-snug">
            <thead>
              <tr>{header.map((c, i) => <th key={i} className="border-b-2 border-stone py-2 pr-6 font-semibold"><Inline tokens={c.tokens} /></th>)}</tr>
            </thead>
            <tbody>
              {rows.map((row, i) => (
                <tr key={i}>{row.map((c, k) => <td key={k} className="border-b border-air py-2.5 pr-6 align-top"><Inline tokens={c.tokens} /></td>)}</tr>
              ))}
            </tbody>
          </table>
        </div>
      );
    }
    default:
      return <Inline tokens={[token]} />;
  }
}

function Snippet({ lang, text }: Tokens.Code) {
  if (lang === "sh") return <Command text={text} />;
  if (lang === "text") return <div className="rounded-lg bg-ink p-5 text-air sm:p-6"><Output text={text} /></div>;
  return <Code text={text} className="rounded-lg bg-air/60 p-5 sm:p-6" />;
}

function Inline({ tokens }: { tokens: Token[] }): React.ReactNode {
  return tokens.map((t, i) => {
    switch (t.type) {
      case "strong":
        return <strong key={i} className="font-semibold"><Inline tokens={t.tokens!} /></strong>;
      case "em":
        return <em key={i}><Inline tokens={t.tokens!} /></em>;
      case "codespan":
        return <code key={i} className="rounded-sm bg-air/70 px-1 py-0.5 [overflow-wrap:anywhere]">{t.text}</code>;
      case "link": {
        const href = linkOf(t.href);
        return href.startsWith("/")
          ? <Link key={i} href={href} className="link"><Inline tokens={t.tokens!} /></Link>
          : <a key={i} href={href} className="link"><Inline tokens={t.tokens!} /></a>;
      }
      case "br":
        return <br key={i} />;
      case "text":
      case "escape":
        return "tokens" in t && t.tokens ? <Inline key={i} tokens={t.tokens} /> : t.text;
      default:
        throw new Error(`the README has something that the website cannot show: ${t.type}`);
    }
  });
}
