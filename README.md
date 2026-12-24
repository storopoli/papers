# Papers

Finished papers and work in progress. Each paper lives in its own folder, named
by date and topic. Inside is the Typst source and the PDF, plus the code and
data behind the numbers. Some papers also have Lean proofs of part of their
results.

| Started | Paper | Folder | Available |
|---|---|---|---|
| 2026-12-18 | Sharp tail bounds for adapted sums in terms of their compensators | [`2026-12-18-adaptive-rare-event-probability-bounds-9b7386d7`](2026-12-18-adaptive-rare-event-probability-bounds-9b7386d7) | [arXiv:2612.33035 \[math.PR\]](https://arxiv.org/abs/2612.33035) |
| 2026-12-20 | The arcsine laws play rock–paper–scissors | [`2026-12-20-arcsine-rock-paper-scissors-49783446`](2026-12-20-arcsine-rock-paper-scissors-49783446) | [arXiv:2612.36888 \[math.PR\]](https://arxiv.org/abs/2612.36888) |
| 2026-12-24 | SQUIRREL: posterior quantiles and credible intervals from the gradients that HMC already computes | [`2026-12-24-score-corrected-posterior-quantiles`](2026-12-24-score-corrected-posterior-quantiles) | |

## Building

Run `typst compile` on the `.typ` file in a paper's folder to rebuild its PDF.
If a paper has a Lean project, that project's README lists what's proved and
how to build it.

## CI and releases

On every pull request and push to `main`, CI checks only what changed. It
compiles the Typst files of each paper with a change anywhere in its folder,
using the latest Typst, and builds the Lean projects that changed with the
latest stable Lean. A Lean project fails on any error, `sorry` or hand-written
axiom; `native_decide` is allowed. Every Monday, and when run by hand, CI checks
all papers and Lean projects.

PDFs are not committed. Each CI run keeps the ones it compiled for two weeks,
each as its own artifact, so you can download a single PDF from the run's page.
Pushing a tag creates a release with every PDF
attached as its own file:

```sh
git tag 2026-12-24 && git push origin 2026-12-24
```
