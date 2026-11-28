# Reproduce the results

Use Python 3, Git and a Lean installation managed by elan. Work in the repository root. The toolchain file selects Lean 4.33.1. The Lake manifest fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and pins its dependencies.

```sh
lake exe cache get
sh tools/verify.sh
```

The first command needs network access for pinned dependencies and their compiled cache. The verification script checks a finite table, builds every project module, asks Lean's bundled kernel checker to replay each project's declarations against its imports, and prints the axiom dependencies of both final statements and the counting bound. This is replay with Lean's kernel and the pinned Mathlib environment. The expected final axiom sets are recorded in [the verification report](verification/REPORT.md).

To regenerate the example table, run `python3 tools/examples.py`. It enumerates the original prefix condition through index 9 and compares every word with recursive generation. Through index 17 it checks the oddness involution, the applicable dyadic identities and the eight-stage bounds. These computations illustrate the all-index theorems.

Build the PDF with Tectonic 0.17.0 from the manuscript directory:

```sh
cd manuscript
SOURCE_DATE_EPOCH=1795824000 tectonic initial-permutable-words.tex
```

The environment variable fixes the PDF creation time. Exact PDF bytes can also depend on the TeX resource bundle. `SHA256SUMS` identifies the distributed files.
