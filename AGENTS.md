# AGENTS.md

## Typesetting

Typeset math in [Typst](https://typst.app), not LaTeX.

Unless told otherwise, assume the paper is going to arXiv. Write and format it
the way arXiv expects, and make sure the compiled PDF is ready to upload.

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
