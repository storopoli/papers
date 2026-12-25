# Two more experiments: protocol

Written on 2026-12-25, before any draw of the held-out posteriors was made and before any Stein estimate was
computed. The published results of the first two benchmarks were known.

## A. Posteriors that were not used in development

**Question.** Do the gains hold on posteriors that played no part in the development of the method?

**Posteriors.** All posteriors of posteriordb (commit 91027f9) that are not among the 75, except those that
1. have no Stan program (1: `M0_model_discrete`),
2. have more than 250 unconstrained parameters, the most for which the paper says the regression can be used (32),
3. do not compile with CmdStan 2.40.0, or whose pilot chain (seed 1, not used again) fails or takes more than 300 s.
   Only the run time and the dimension of the pilot are looked at.

That leaves 40 before rule 3. They are listed in `data/heldout_families.tsv` with a type of model, assigned from the Stan
program. 25 use data that no development posterior used; the other 15 are new models for data that were used.
The 75 include all posteriors with reference draws, so the ones left may well be harder on average.

**Everything else** as in `stan/PROTOCOL.md`: CmdStan defaults, 40 chains (seeds 20261224 + chain), up to 10
coordinates, levels 5%, 50% and 95%, estimator unchanged, groups by R-hat (1.05) and pooled ESS (100).

**Primary result.** The same rule: the gains *hold* if, in the group with ESS >= 100, the median gain by posterior is
at least 100 and at most 5% of the quantiles are made worse. Also reported: by type of model, for new data only,
end points of intervals, error bars, z-scores against the plain estimate, and the groups with poor mixing.

## B. Stein reweighting and thinning

**Question.** How does the correction compare with methods that use the same draws and gradients to reweight or
select draws?

**Draws.** Those of A, and those of the 75 development posteriors, sampled again with the published seeds. `diamonds` is left
out because it alone takes over a quarter of the computing time.

**Methods.** All see one chain of 1,000 draws and its gradients on the unconstrained scale, like SQUIRREL.
- `w_imq_cov`: weights that minimise the kernel Stein discrepancy (KSD) subject to w >= 0, sum w = 1 (Liu and Lee 2017), with the
  inverse multiquadric kernel (1 + |x-y|^2_G)^(-1/2), G the inverse of the sample covariance (`smpcov` in Riabiz et al. 2022).
- `w_imq_med`: the same with G = I / median distance^2 (`med` in Riabiz et al.).
- `w_rbf_med`: the same with the kernel of Liu and Lee's experiments, exp(-|x-y|^2/h), h the median squared distance.
- `thin_cov_1000`, `thin_med_1000`, `thin_cov_100`: greedy Stein thinning (Riabiz et al. 2022) with 1,000 or 100 selections, repeats allowed.
- `signed_imq_cov`: weights without the sign constraint, which is a normalised control functional (Oates et al. 2017), with a ridge
  of 1e-6 times the mean of the diagonal of the Stein kernel matrix.
None is tuned by looking at results. For each posterior we also report the best of these seven in hindsight, which favours them.
Not included: Stein Pi-importance sampling (Wang et al. 2023), because it needs a sampler with a different target and so cannot be
applied to an existing NUTS run; its weighting step is `w_imq_*`.

**Measures.**
1. Gain in variance of the estimates of P(x_j <= q), at the points q of the main benchmark. Reweighted and thinned samples are
   biased at finite n, which a variance does not show, so this favours them.
2. Gain in mean square error where the marginals are known (30 posteriors).
3. Gain for the end points of 90% intervals, first and last coordinate, from weighted quantiles.
4. For each posterior group and each quantile: how often each method beats the plain estimate and how often it beats SQUIRREL.
5. Time per chain.

Losses of SQUIRREL are listed by posterior. Nothing is dropped silently.

## Changes made while testing the code, before the main runs
- The solver of the quadratic program stops at a relative tolerance of 1e-4 instead of 1e-6. Seen on two development posteriors:
  in one dimension the minimum is flat, and a tighter tolerance gives weights on fewer draws, which hurts the Stein methods.
- For intervals, negative weights of `signed_imq_cov` are set to zero, since a quantile needs a distribution function.

## Outcome of rule 3 (pilot chains, times only)
All 38 programs compiled. Eight posteriors took more than 300 s for one chain and are left out: the four `covid19imperial`
posteriors, `election88_full`, `iohmm_reg`, `normal_mixture_k` and `prophet`. 32 posteriors remain (times in `data/heldout_pilot.tsv`).

## Change during sampling
`hmm_gaussian` was dropped after four of its chains, on time alone: its pilot chain took 192 s, but the next four took about 14 to 24
minutes each, three to five times the limit. No estimate had been computed for any held-out posterior. 31 posteriors remain.

## Changes after the first results
- **Mean square errors for all posteriors.** Plan B judged the Stein methods by their variance. That cannot be used alone: on badly scaled
  posteriors, thinning with the median distance picks draws from one region in every chain, so an estimate can be the same in all 40
  chains, with a variance of zero and a wrong value. We therefore added the mean square error around the average of the plain
  estimates, where the squared bias is reduced by its own sampling error. It cannot resolve gains above about 40, so it
  understates SQUIRREL and not the Stein methods. Both measures are in `data/stein_*.tsv`.
- **Solver.** On `kilpisjarvi` and `earn_height` the kernel matrices with a median distance are singular up to rounding, and the
  quadratic program failed in every chain. We added a small jitter in that case and ran these two again. After that the weights failed in
  3 chains of the two and in 4 or 5 frozen chains of `arma11` and 2 of `soil_incubation`. There the plain estimate was kept.
- **Known answers for two held-out posteriors** (`heldout_exact.jl`), after `dogs_log` showed differences of six standard errors
  between corrected and plain estimates.

## Outcome
**A. The result holds.** 22 of the 31 posteriors have an ESS of at least 100. Their median gain is 856, and 1 of 375 quantiles is made worse. That is
14 times less than on the development posteriors (12,265), mostly because there is only one linear regression among them. For the ten on new
data the median is 290. Four posteriors have an ESS below 100 (9 of 120 quantiles worse), and in five the chains disagree (38 of 93 worse).
The variance hides one failure. The program `dogs_log` gives its parameters uniform priors on half-lines without declaring the bounds, so
its density has a jump at zero. The correction is biased there: at the exact 5% quantile of the second parameter it reports 6.2%, with a
variance gain of 3,705. The mean square error is 1.2 times that of the plain estimate.

**B. SQUIRREL is far ahead when the chain mixes well, and neither helps much when it does not.** See the tables in `paper.tex`.
Over the 87 posteriors with an ESS of at least 100, one of the Stein methods has a smaller mean square error in one posterior, `Survey_model`. Below that,
the best Stein method in hindsight is ahead in 4 of 11, and where the chains disagree in 5 of 7, always with small gains.

The 74 development posteriors were sampled again on another computer, so the draws differ from the published ones. The median gain of the
65 with an ESS of at least 100 is 12,036, against 12,265 in `data/stan_numbers.toml`.
