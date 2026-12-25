# AGENTS.md

## Typesetting

Write papers in LaTeX and compile them with
[Tectonic](https://tectonic-typesetting.github.io), not Typst. The main document
is `paper.tex` in the paper's folder, and companion notes go in `notes/`.

Use the `amsart` class. For a new paper, copy the preamble of `paper.tex` from the
newest paper on `main`, and keep only the packages and macros it needs. Use
packages that Tectonic and TeX Live already have, and don't add `.sty` or `.cls`
files to the repo.

Unless told otherwise, assume the paper is going to arXiv. Write and format it
the way arXiv expects. arXiv wants the LaTeX source rather than the PDF, and
compiles it with pdfLaTeX from TeX Live 2025, so the source has to work there too:
no system fonts or other XeTeX-only features. Before a submission, run the "arXiv
check" workflow, and upload `paper.tex`, any `.bib` file and any data that the
figures read.

Don't put the arXiv number in the paper, since arXiv stamps it on the first page
by itself. Once a paper is on arXiv, add its number to the table in `README.md`.

## Formal verification

Prove theorems in Lean 4 with Mathlib whenever you can. When something can't be
formalized, say so in the project's README.

New Lean projects should use the latest stable Lean release, not a release
candidate. Pin it in `lean-toolchain` and require the Mathlib tag that matches it.

Import only the Mathlib modules a file needs, never all of `Mathlib` or
`Mathlib.Tactic`, since CI downloads everything the project imports. While writing
a proof, `import Mathlib` is fine. Before committing, put `#min_imports` at the end of
the file to see what it uses, then import the few modules that cover it.

## Code and simulations

Some papers need code, either as part of the paper or to check results by
simulation. Any language is fine, but prefer Julia or Python.

In Julia, feel free to use Unicode math names like `μ`, `σ²` or `Λₙ` so the code
reads like the paper.
