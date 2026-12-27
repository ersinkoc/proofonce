# proofonce.oxog.dev

The website, with Next.js, Tailwind CSS, Radix UI and three.js. It is exported as static files, and every push to `main` that changes this folder deploys it to GitHub Pages.

```sh
npm install
npm run dev
```

- `lib/percent.ts` has the function that the scene is about, and all of its inputs. The columns show what it really returns.
- `lib/field.ts` draws them.
- `lib/docs.ts` makes the documentation from the README of the repository: every heading of the second and third level is a page. Change the README, not the website.
- `lib/examples.ts` has functions with the output of the command. Run the command again before you change one of them.
- The numbers in "Which tests can I delete?" in `app/page.tsx` are measured. Measure them again before you change them.
