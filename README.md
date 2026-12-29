# Papers

Finished papers and work in progress. Each paper lives in its own folder, named
by date and topic. Inside is the LaTeX source, plus the code and data behind the
numbers. Some papers also have Lean proofs of part of their results.

| Started | Paper | Folder | Available |
|---|---|---|---|
| 2026-12-18 | Sharp tail bounds for adapted sums in terms of their compensators | [`2026-12-18-adaptive-rare-event-probability-bounds-9b7386d7`](2026-12-18-adaptive-rare-event-probability-bounds-9b7386d7) | [arXiv:2612.33035 \[math.PR\]](https://arxiv.org/abs/2612.33035), [hexagon:2612.11023 \[math.PR\]](https://hexagonmath.org/abs/2612.11023) |
| 2026-12-20 | The arcsine laws play rock–paper–scissors | [`2026-12-20-arcsine-rock-paper-scissors-49783446`](2026-12-20-arcsine-rock-paper-scissors-49783446) | [arXiv:2612.36888 \[math.PR\]](https://arxiv.org/abs/2612.36888), [hexagon:2612.11024 \[math.PR\]](https://hexagonmath.org/abs/2612.11024) |
| 2026-12-22 | Selection explains no more than it rejects | [`2026-12-22-selection-bias-rejection-rate-a74241c9`](2026-12-22-selection-bias-rejection-rate-a74241c9) | [hexagon:2612.10305 \[math.ST\]](https://hexagonmath.org/abs/2612.10305) |
| 2026-12-22 | Two random balls meet at least two thirds of the time | [`2026-12-22-random-balls-56e68462`](2026-12-22-random-balls-56e68462) | [hexagon:2612.11019 \[math.PR\]](https://hexagonmath.org/abs/2612.11019) |
| 2026-12-24 | SQUIRREL: posterior quantiles and credible intervals from the gradients that Hamiltonian Monte Carlo already computes | [`2026-12-24-score-corrected-posterior-quantiles`](2026-12-24-score-corrected-posterior-quantiles) | |
| 2026-12-28 | How often should a replication come out smaller? | [`2026-12-28-why-replications-come-out-smaller`](2026-12-28-why-replications-come-out-smaller) | |

## Building

Install [Tectonic](https://tectonic-typesetting.github.io), for example with
`brew install tectonic`, and run it on a paper:

```sh
tectonic 2026-12-20-arcsine-rock-paper-scissors-49783446/paper.tex
```

The PDF appears next to the source. Tectonic downloads the packages that a paper
uses on the first run and keeps them in its cache, so there is no TeX
distribution to install. `tectonic -X show user-cache-dir` prints where the cache
is, and it's safe to delete. The papers also compile with pdfLaTeX, which is what
arXiv uses.

The papers use `amsart`, the article class of the American Mathematical Society,
which comes with every TeX distribution.

If a paper has a Lean project, that project's README lists what's proved and
how to build it.

## CI and releases

On every pull request and push to `main`, CI checks only what changed. It
compiles the LaTeX documents of each paper with a change anywhere in its folder,
using the latest Tectonic, and builds the Lean projects that changed with the
latest stable Lean. A document fails on any LaTeX error, undefined reference or
citation, duplicate label or missing character. A Lean project fails on any
error, `sorry` or hand-written axiom; `native_decide` is allowed. Every Monday,
and when run by hand, CI checks all papers and Lean projects.

Before a submission, run the
[arXiv check](https://github.com/storopoli/papers/actions/workflows/arxiv.yml)
by hand. It compiles the papers with pdfLaTeX from TeX Live 2025, arXiv's default,
instead of Tectonic.

PDFs are not committed. Each CI run keeps the ones it compiled for two weeks,
each as its own artifact, so you can download a single PDF from the run's page.
Pushing a tag creates a release with every PDF
attached as its own file:

```sh
git tag 2026-12-24 && git push origin 2026-12-24
```
