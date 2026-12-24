# Papers

Finished papers and work in progress. Each paper lives in its own folder, named
by date and topic. Inside is the Typst source and the PDF, plus the code and
data behind the numbers. Some papers also have Lean proofs of part of their
results.

| Started | Paper | Folder |
|---|---|---|
| 2026-12-18 | Sharp tail bounds for adapted sums in terms of their compensators | [`2026-12-20-adaptive-rare-event-probability-bounds-9b7386d7`](2026-12-20-adaptive-rare-event-probability-bounds-9b7386d7) |
| 2026-12-20 | The arcsine laws play rock–paper–scissors | [`2026-12-20-arcsine-rock-paper-scissors-49783446`](2026-12-20-arcsine-rock-paper-scissors-49783446) |
| 2026-12-22 | Selection explains no more than it rejects | [`2026-12-22-selection-bias-rejection-rate-a74241c9`](2026-12-22-selection-bias-rejection-rate-a74241c9) |

## Building

Run `typst compile` on the `.typ` file in a paper's folder to rebuild its PDF.
A `journal/` folder holds the version sent to a journal. If the journal wants
LaTeX, rebuild it there with `pdflatex` and `bibtex`.
If a paper has a Lean project, that project's README lists what's proved and
how to build it.
