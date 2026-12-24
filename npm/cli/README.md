# @proofonce/cli

The `proofonce` command: proves TypeScript functions against contracts written inside them, for every input, and proves the fixes it suggests.

```sh
npm install proofonce                # requires, ensures and the rest, used by your code
npm install --save-dev @proofonce/cli

npx proofonce add src/pricing.ts     # write contracts for functions that have none
npx proofonce src/pricing.ts         # verify
npx proofonce agents                 # instructions for AI coding tools
```

Early prototype. See the [documentation](https://github.com/ersinkoc/proofonce#readme) for what it can verify and what a proof rests on.

Ready-made binaries exist for Windows x64, macOS 13.3 or newer (Apple Silicon and Intel) and Linux x64 and arm64 with glibc 2.28 or newer. Nothing is downloaded or run during installation; npm picks the package for your system.

## License

MIT. The binaries contain [Z3](https://github.com/Z3Prover/z3) and other open source software; their licenses are in `THIRD-PARTY-LICENSES.txt` next to the binary.
