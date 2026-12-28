# Analysis plan

Written on December 28, 2026, and committed before the pairs in the sources marked "unseen" were compared.
Anything changed afterwards is listed at the end, with the reason.

## Question

Does selection of significant originals explain how often replications come out smaller?

If originals and replications differ only by chance and by the selection of significant results, then

1. the share of smaller replications is `1 - R/2` at equal precision, where `R` is the share of
   successful replications, and otherwise lies in a range that can be computed from the precisions;
2. half of the successful replications are smaller, once both studies are equally precise.

`method.py` computes both. `check_method.py` tests it on simulated pairs.

## What we had seen

- Known before this plan: the shares in psychology (2015), economics, social sciences, philosophy and
  cancer biology, pair by pair, and which replications came out smaller. For SCORE, the published share of
  smaller replications among all pairs (175 of 249). These results are not a test of the idea. They led to it.
- Unseen: which effect is smaller in the genetics data, in the Replication Database, among the successful
  replications of SCORE, in the Metascience Observatory, in the clinical trials and in ecology. We had
  counted the pairs, the papers and the successful replications in them (`analysis.py --counts`), and
  looked at how the databases code the direction of an effect.
- Two pairs of one genetics paper (PubMed 18239089) were on the screen while we checked the format of the
  file. That paper is left out.

## Pairs

- A pair enters if both studies have an estimate and a standard error or a sample size.
- The original counts as significant if its estimate is at least 1.96 standard errors from zero **on the scale
  of the analysis**, whatever p value was reported. The result about equal shares needs the same bar for
  both studies on the same scale. In genetics the bar is the threshold that each paper states.
- A replication succeeds if it is at least 1.96 standard errors from zero in the direction of the original.
- Results from the same original paper form one group. Each paper has weight one, shared by its pairs, and
  standard errors treat papers as independent. We also report the results with one weight for each pair.
  In genetics each variant is a group of its own, because the authors kept one variant for each region of the
  genome, so the tests in one paper are nearly independent. We repeat it with the paper as the group.

## Scales and standard errors

The standard error of a standardized mean difference grows with the estimate. A larger original would
then look less precise than its replication for no other reason than its size, and "at least as precise" would
pick the pairs with a smaller replication. So the comparison of precisions must not depend on the
estimates:

- Correlations are turned into Fisher's z, with standard error `1/sqrt(n - 3)`.
- Standardized mean differences `d` are turned into `sqrt(8) asinh(d / sqrt(8))`.
- Where both sample sizes are known (clinical trials, cancer biology), the ratio of the two standard errors
  is set to the root of the inverse ratio of the sample sizes.
- SCORE uses the standard errors in BEAR, because 19 of its sample sizes are in another unit than the ones the
  paper prints. We repeat the analysis with the printed sample sizes.

## Sources

| Source | Kind | Rules |
|---|---|---|
| Genetics (Palmer and Pe'er 2017) | unseen | all variants whose discovery estimate clears the threshold of the paper |
| Replication Database (FReD 2026.11.2) | unseen | without the four seen projects, without SCORE and without any paper that is also in SCORE; effect sizes that can be turned into a correlation |
| SCORE | unseen for the successful replications | all claims with a correlation and a standard error for both studies |
| Metascience Observatory (November 5, 2026) | unseen | without pairs in the Replication Database, papers in SCORE or in the seen projects, and conceptual replications |
| Clinical trials (Cochrane reviews in BEAR) | unseen, follow-up studies | the first significant trial of a review and the next later trial |
| Ecology and evolution (two collections in BEAR) | unseen, follow-up studies | the same rule for each meta-analysis; identical pairs are used once |
| Psychology, economics, social sciences, philosophy | seen | R package ReplicationSuccess |
| Cancer biology | seen | all 97 effects with standardized mean differences |

Follow-up studies are not meant to repeat the first one. If the true effects on one question vary at random
between studies, the result about equal shares holds for them too. They are reported apart from the
deliberate replications.

Left out: animal experiments done in several laboratories (DECIDE, 11 usable pairs), because they are too few;
meta-analyses in economics, because the scale of the estimates is not recorded; psychological
meta-analyses in BEAR, because they give about 50 pairs.

**Direction.** Eta squared, F and chi-squared statistics have no sign. In the Replication Database and the
Observatory, the main analysis uses the pairs in which both effect sizes have one. This choice depends on
the kind of effect size only. If a replication is called successful by its authors although its sign is
opposite, the signs are coded differently, and we take the direction of the original.

A check adds the pairs without a sign. If the authors call the replication successful, it gets the direction of the
original. Otherwise the direction is unknown, and we choose what lowers the share of smaller replications: the
pair counts as smaller only if its absolute value is smaller, it never counts as a success, and the test uses
the direction that gives the lower share. This check can show an excess, but a share below one half in it means
nothing.

## Tests

The main analysis is the test on successful replications (`test_successes`), with pairs whose replication is at
least as precise as the original. Noise is added to the replication until both are equally precise, and the
result is averaged over the noise. It gives the share of smaller replications among the successful ones, a 95%
interval, and a one-sided p value for a share above one half.

- Four tests: genetics, Replication Database, SCORE, Observatory, with Holm's correction.
- One estimate for the last three together.
- The t test over papers counts if at least 15 papers have a replication above the bar of the original. With
  fewer, the sign test with one pair for each paper does (`exact`). In simulations without any excess, the t test
  rejected in 5 to 7% of the cases, and the 95% interval held in 92 to 94% with 10 to 18 such papers.
- The same test with stricter bars: p below 0.01, 0.005 and 0.001, in genetics 10, 100 and 1000 times stricter
  than the threshold of the paper. If large results are preferred only up to some size, the
  excess disappears above it.

The shares of all pairs (`shares`) are reported with the formula and the range. They need the failed
replications to be reported as reliably as the successful ones. The databases do not guarantee this.
The test on successful replications does not need it.

Checks: pairs with the same kind of effect size in both studies (Replication Database); effect sizes without
a sign added (Replication Database and Observatory); printed sample
sizes, new data and secondary data (SCORE); entries checked by a person and entries extracted by AI
(Observatory); mean differences and other outcomes (trials, ecology).

## How we will read the result

- The interval contains one half and is short (at most 10 points to each side): selection of significant results is enough for this
  source.
- The share is above one half after Holm's correction: selection of significant results is not enough. Other
  explanations are a preference for the largest of several results and true effects that are smaller in
  the replications. The stricter bars can separate the two only in part.
- Otherwise the source does not decide.

We report all sources and all bars, whatever they show.

## Changes after the plan

Everything above is the plan as committed in be867f1, before the two estimates of the pairs in the unseen sources
were compared. GitHub received that commit on December 28, 2026, at 08:25 UTC, and the first results (808e38e) four
minutes later. The analysis and the paper were then reviewed twice, and the following was changed. The paper says so in
the section on the data.

**Corrected.** Each of these changes a number in `results.csv`.

- *Overlap of the two databases.* The rule above was applied by comparing DOIs. The Observatory has imported parts of the
  Replication Database and lists other replications of it under another link, so about fifty pairs with a significant
  original were counted twice. The Observatory now contributes only replications whose report is not in the Replication
  Database at all. The first round of reviews had tried several rules. We took the strictest and knew what it changes: it
  lowers the pooled share. It leaves 215 pairs with a significant original instead of 388. `extra.csv` also has the first
  rule ("plan") and one that removes only the pairs that are in both ("pair"), with all other corrections.
- *Three more pairs* are in both databases under different links and were found one by one (`OTHER_LINKS` in
  `sources.py`).
- *Seen projects.* A few replications of the seen projects were in the databases under their own reports. They are
  removed.
- *Reanalyses.* Entries that analyse the data of the original study again are not replications and are removed.
- *Repeated rows* of the Observatory are used once.
- *Unknown kinds of effect size* no longer count as showing the direction (Observatory). The first version of the program
  had this rule, but with pandas 3 it had no effect.

| Share among successful replications | first results | now |
|---|---|---|
| Replication Database | 58% (51 to 66), p = 0.015, Holm 0.045 | 58% (50 to 65), p = 0.025, Holm 0.10 |
| SCORE | 57% (46 to 68), p = 0.12, Holm 0.21 | the same |
| Observatory | 62% (52 to 71), p = 0.008, Holm 0.031 | 61% (49 to 72), p = 0.043, Holm 0.13 |
| The three together | 59% (54 to 64) | 58% (53 to 64) |

**Withdrawn.** The section "How we will read the result" says that selection of significant results is enough for a
source if the interval is short and contains one half. That is too strong. The test on successful replications hardly
sees effects that vanish or that vary by chance, and in every unseen source the mean estimate falls by more than
selection by the bar with equal true effects allows. We no longer draw this conclusion.

**Added after the results were seen** (`extra.py`):

- the common factor between the true effects that would produce the share, also with the stricter bars;
- the mean: how far selection lowers it if the true effects are the same, and the ratio of the mean true effects, also
  with the stricter bars, with one weight for each pair, in units of the standard error of the original, and separately
  for the successful and the failed replications. In the clinical trials and in cancer biology it uses the standard error
  of the original itself (`own`), because the one of the main analysis is changed to match the sample sizes. The first
  version did not, which made the ratio in the trials too large;
- the share with a cap, which is valid if the size of the replication was planned from the original estimate. The
  plan overlooked that several projects did this. The main test and the range assume that they did not;
- follow-up studies with studies of the same year in random order, and with the years permuted within each
  meta-analysis; the clinical trials in quarters by the year of the first trial;
- the main test without each paper in turn, with papers and reports grouped if they are connected, and in genetics
  with studies as groups;
- the two databases and SCORE without odds, hazard and risk ratios. The conversion of an odds ratio to a correlation
  creates an excess by itself (`check_method.py`, section 5);
- genetics with strict and with lenient thresholds;
- simulated cancer studies with the sample sizes of the project;
- the signs as coded in the Replication Database.

**Dropped.** For cancer biology we had added a test of the worst case over all true effects (p = 0.016). It assumed
that the size of the replication does not depend on the original estimate, which is not true for this project.

`check_method.py` got more checks: raw studies with few observations and with binary outcomes, the factor and the ratio of
the mean true effects, also for the successful and the failed replications, failed replications that are never reported,
bars that differ between the authors and the analysis, and simulated fields in which one thing at a time is changed
(`data/simulations.csv`). One of them corrects a sentence above: the test on successful replications can do without the
failed ones only if both studies are equally precise. Otherwise missing failures lower the share, by about one point in
a field with weak and strong effects and by up to ten points if all effects are weak.
