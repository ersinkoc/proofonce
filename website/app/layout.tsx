import type { Metadata, Viewport } from "next";
import { Martian_Mono, STIX_Two_Text } from "next/font/google";
import "./globals.css";

// The typeface of mathematical journals.
const stix = STIX_Two_Text({ subsets: ["latin"], style: ["normal", "italic"], variable: "--font-stix" });
const martian = Martian_Mono({ subsets: ["latin"], variable: "--font-martian" });

const title = "proofonce: prove TypeScript functions";
const description = "Tests try a few inputs. proofonce proves TypeScript functions for all of them, against contracts written in the code.";

export const metadata: Metadata = {
  metadataBase: new URL("https://proofonce.oxog.dev"),
  title,
  description,
  alternates: { canonical: "/" },
  openGraph: { title, description, url: "/", siteName: "proofonce", type: "website", images: [{ url: "/og.png", width: 1200, height: 630 }] },
  twitter: { card: "summary_large_image" },
};

export const viewport: Viewport = { themeColor: "#d3ddeb" };

export default function Layout({ children }: { children: React.ReactNode }) {
  return (
    <html lang="en" className={`${stix.variable} ${martian.variable}`}>
      <body>{children}</body>
    </html>
  );
}
