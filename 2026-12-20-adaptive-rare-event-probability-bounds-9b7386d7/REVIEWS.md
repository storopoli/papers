# What the referees found and what changed

*Counting events when the odds depend on the past* · Jose Storopoli · 18 December 2026

**Both reviewers identified the same problem.** A table calibrated for an experiment that spends the same total risk on every run can give false reassurance if outcomes also determine how much risk gets spent. For example, the nominal 5% chance of missing can rise to 13.78% when monitoring counts through ten. The revised paper separates these settings on pages 4 and 5.

## Reports on the illustrated draft

- **Claude Fable 5.2, high effort** · [Critical referee report on the illustrated probability paper](t3-thread://v2/05a5a941-6092-41dd-ba2c-d467698c875d/thread:delegated-task:command%3Amcp%3A167ffa8c-d76d-4fc9-bbb6-06a34281c47b%3Adelegate-task%3A64353329-5cbf-4724-a51c-8285e9689bcc). Fable judged the inference claims too broad for posting. It checked the core arguments by hand, ran independent small-grid optimizations and checked the diffusion argument at sketch level. It did not verify several of the external sources. It proposed the factor-of-two comparison and emphasized the zero-event case.
- **Gemini 4 Carbon, high thinking** · [Independent probability and readability review of the revised paper](t3-thread://v2/05a5a941-6092-41dd-ba2c-d467698c875d/thread:delegated-task:command%3Amcp%3A167ffa8c-d76d-4fc9-bbb6-06a34281c47b%3Adelegate-task%3A462007c4-807d-4529-9669-66121b570e73). Gemini recommended minor to moderate revisions. It checked the 17 numbered statements and ran the scripts. Its strongest examples separated realized exposure from mean exposure across experiments, and average rarity from a cap on each trial.

The referees saw the **same 27-page illustrated draft**, after the first rewrite. Neither reported a false theorem. Both criticized the statistical interpretation and the figure that joined two different tail events. Their reports are AI-assisted checks. Neither establishes priority, endorses the subsequent revisions or substitutes for human peer review.

## How the paper changed

| Issue | Revision | Where |
|---|---|---|
| What the count tells us | State the fixed-exposure assumption in the abstract, in the example and in the table caption. A testing team may redistribute a fixed number of hours when failure probability is proportional to test duration. | pp. 1, 4 |
| What if the exposure is random? | Give a separate rule valid throughout monitoring. Pick a largest count $M$ before starting and use one offset at all counts through $M$. For 95% coverage and $M=10$, add 7.7113 to the current count. Show the risk of using the original table instead, and explain why it can approach one. | p. 5, Figure 4 and Appendix B |
| Which average? | Distinguish risk along the observed run, the average across experiments and risk on the next trial. In Gemini's example, 90% of runs have zero failures even though the mean failure rate across runs is 5.01%. | p. 5 |
| What survives without a fixed exposure? | Prove coverage for a threshold chosen at time zero. With zero events at fixed $n$, the exact bound $1-\alpha^{1/n}$ survives for the zero-count error alone. | pp. 4–5 and Appendix B |
| How bad is a miss? | At 200 flips, the switching rule misses 88.79% of the time but reports 49.75% against a true 50%. For the Poisson rule at fixed exposure, prove the sharp factor of two by conditioning on the first successful checkpoint. At 95% coverage the worst miss probability is 10%. | p. 6 and Appendix B |
| Can every trial really be rare? | Identify the certain head in the opening example, show what a 1% cap forces at 200 flips and solve the capped problem with any number of flips at cutoff one. Give the 50.13% limiting ceiling for the median rule when exposure diverges while average risk vanishes under this cap. | pp. 1, 7 and Appendices G–H |
| Visual and numerical precision | Show the before-and-after values in the opening diagram, link the queue history to a cutoff, restrict the fair-walk caption to even horizons and place lower and upper tails in separate panels. Add the Freedman comparison and round all 36 table limits upward. | Figures 1–3, 5–6 and Table 1 |
| Technical explanations | Explain the single intermediate check for cutoff one, the role of within-block dependence, the slope comparisons, the martingale normal approximation and the derivative bounds in the diffusion proof. | p. 3 and Appendices C, E, G |
| Prior work | Identify Freedman's 1973 inequality. Explain Taleb's entropy criterion, the complement relation to Chow's question and the earlier fair-walk comment. Add context from Lenglart, Dubins and Savage, and work on confidence sequences. Update the journal citations. | pp. 2, 4 and Appendices A–D |

## Which recommendations needed qualification?

- **The thresholds in the old table.** A fresh calculation found eight feedback entries below the exact roots. The original reviewer counts differed. All six columns of the revised table are checked independently at 88-digit precision.
- **How much feedback helps under a cap.** A probability of exactly one is unnecessary for a positive gain. With two units of exposure, the sharp probability rises from the Poisson value 40.601% to 40.635% at a 1% cap. The unrestricted 50.321% ceiling relies on being able to concentrate the remaining exposure. The original first-order expansion alone did not justify the quoted capped confidence limits.
- **What the simultaneous rule optimizes.** The common offset is the smallest among constant offsets valid through the chosen count. Other allocations of the error probability can favor particular counts. For an unlimited count range, Appendix B also explains how to calibrate a growing boundary.
- **Which literature directly covers the target.** The running target here is the average of changing conditional means. Appendix B points to work that explicitly addresses such targets. The audit distinguishes prior distribution identities and proposed strategies from the optimality statements being investigated.

## Work added after review

Proposition 18, Theorem 19, the new monitoring analysis, the factor-of-two argument and the expanded treatment of the capped miss rate were added after the draft went to reviewers. The reviewers proposed several of these directions. They did not check the final proofs.

For Proposition 18 the independent optimization checks include 16,492 combinations of budgets and caps, 24 Bernoulli grids and 5,000 seeded parameter pairs. Alternating-series bounds with rational arithmetic enclose both one-event exposure limits at a 1% cap. The 95% limit lies between 4.74439487740 and 4.74439487741. For 1,000 trials this gives an upper limit of 0.4745% after rounding upward.

Theorem 19 came from a further literature check on choosing projects under a budget. It solves the fixed-length two-head problem and gives an exact range for a binomial calculation at higher or fractional targets. The comparison with earlier work and the catalogue example appear in Appendix I. A new script checks 7,046 exact finite-horizon optimizations, including fractional outcomes.

See **AUDIT.md** for the proof checks, closest prior results, search limitations and reproduction steps. The reviewed PDF had SHA-256 `684e1e6d82f776f3b69773bcee988e2ffed5498a3132e638f6f4962f0dd17439`.
