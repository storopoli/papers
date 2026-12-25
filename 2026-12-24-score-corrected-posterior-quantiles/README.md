# SQUIRREL: posterior quantiles and credible intervals from the gradients that HMC already computes

**S**core-corrected **QU**antiles and **I**ntervals by **R**eusing **RE**corded
**L**og-density gradients.

NUTS computes ∇log π at every draw and discards it. This project uses those
gradients to correct quantiles and credible intervals after the run. It needs no
extra gradient evaluations and leaves the sampler alone.

## The identity

Let s = ∇log π, let u be a vector with u_j = 1, and let ρ be any positive
one-dimensional density with score r = (log ρ)′ and distribution function F. Put

    f_q(x) = [F(min(x,q)) − F(x) F(q)] / ρ(x),

which solves the Stein equation f′ + r f = 1(x ≤ q) − F(q). Then, if each term is
integrable,

    P(x_j ≤ q) = F(q) − E[ f_q(x_j) (u·s(x) − r(x_j)) ].

Proof: integrate div(f_q(x_j) u π) over R^d to get E[f_q′ + f_q u·s] = 0, and
substitute the Stein equation. ρ does not have to be right; a bad ρ costs
variance, not bias. The method also lets u depend on x, which adds div u.

**Variance bound.** Take ρ = N(m_j, Σ_jj) and u = Σe_j/Σ_jj. The variance of the
corrected estimate of P(x_j ≤ q), per independent draw, is at most (π/8)·D, where
D = E‖Σ^{1/2}(s + Σ⁻¹(x − m))‖² is the whitened Fisher divergence between the posterior
and N(m, Σ). The same bound holds for every q, every coordinate and every linear
combination of coordinates. It is for this simple version, not for the fitted method.

## Method

1. Split the draws in two. On one half, regress s_j on the other scores and on
   functions of x_j. This gives u and ρ.
2. Average the identity over the other half, then swap halves.
3. Test the correction inside the fitting half, and shrink it if it does not clearly help.
4. For a quantile, solve (corrected P(x_j ≤ q)) = level, starting from the plain quantile.

## Results

"Gain" is the variance of the plain estimate divided by the variance of the corrected one, over
40 independent chains of 1,000 draws, for P(x_j ≤ q) at the 5%, 50% and 95% quantiles. The gain of a
posterior is the geometric mean over its quantiles. ESS is the worst coordinate's, per 1,000 draws.

Posteriors with ESS of at least 100:

| Sampler | Posteriors | Median gain | Smallest | Quantiles made worse |
|---|---|---|---|---|
| Stan, default settings | 65 | 12,000 | 6.5 | 3 of 1,155 |
| Turing.jl, default settings | 61 | 35,000 | 7.4 | 1 of 1,071 |
| Our own NUTS, used to develop the method (blocks of 4 long chains) | 66 | 19,000 | 6.5 | 1 of 1,176 |

These medians are driven by linear regressions, which are more than half of the collection. By type
of model, with Stan, for the end points of 90% credible intervals:

| | Posteriors | Median gain, end points | Standard error, plain | corrected |
|---|---|---|---|---|
| linear regressions | 36 | 3,300 | 0.088 | 0.0015 |
| hierarchical | 9 | 31 | 0.080 | 0.014 |
| other | 20 | 450 | 0.089 | 0.0038 |
| all | 65 | 2,000 | 0.088 | 0.0021 |

Standard errors are in posterior standard deviations.

**Posteriors not used in development.** We ran the unchanged method on 31 more posteriors from posteriordb, chosen by a rule that we wrote
down before sampling from them ([`heldout-protocol.md`](heldout-protocol.md)). Of these, 22 have an ESS of at least 100:

| | Posteriors | Median gain | Median gain, end points | Standard error, plain | corrected |
|---|---|---|---|---|---|
| hierarchical | 5 | 45 | 44 | 0.073 | 0.012 |
| other | 16 | 2,500 | 4,300 | 0.082 | 0.0012 |
| all, with one linear regression | 22 | 860 | 470 | 0.081 | 0.0034 |

One of their 375 quantiles was made worse. In one of the 22, `dogs_log`, the density has a jump and the corrected estimates are biased: they give
6.2% where the exact probability is 5.0%, although their variance is 3,700 times smaller.

**Stein reweighting and thinning.** On 105 posteriors we compared with seven versions of reweighting and thinning by the kernel Stein
discrepancy. Where the ESS is at least 100 (87 posteriors), the best version has a median gain in mean square error of 1.9, and SQUIRREL is better in all
but one posterior. Where the ESS is below 100, the best version in hindsight beats SQUIRREL in 4 of 11 posteriors, but never by much.

Below an ESS of 100 the correction is unreliable: with Stan it made 36 of 162 quantiles worse, one of
them 47 times worse in variance.

Other findings: in 30 posteriors with known marginals the corrected estimates have a mean square error
about 570,000 times smaller (median), and a tiny bias from the numerical integration. For linear regressions most
of the gain comes from directions that vary with x; for the other models these add much less. Reading the quantiles off the fitted reference without step 2 has the same
median gain, but can be 240 times worse than the plain estimate.

The rules for judging the Stan and Turing runs were written before their results:
[`stan-protocol.md`](stan-protocol.md) and `turing/PROTOCOL.md` in the benchmark repository.

## Limits

- It does not help a chain explore. If the chain misses a mode, so does this.
- With ESS below 100 the correction can hurt, and its error bars are too small.
  The cut-off was chosen after seeing failures in the first benchmark.
- The density must be differentiable on the unconstrained scale. With a jump the answer is wrong
  and the error bar does not show it.
- Most results are for the 75 posteriors that the method was developed on. The test on others has only 22 that mix well, and leaves out nine
  that were too slow to sample.
- Warmup still has to be paid for, so the saving in total run time is far
  smaller than the variance gain.
- For posterior means, quadratic control variates have the larger median gain (30,000 against
  10,000 with Stan), though ours is better for 183 of 295 coordinates.
- Simplex and correlation-matrix entries are not covered; monotone transforms are.

## Prior work

Checked on 2026-12-24 by web search and by reading the relevant sections of the papers
below, not every page. A search can miss things, so "not found" is not proof.

Already known:

- Purohit, Schultz & Kofke, Mol. Phys. 117 (2019), doi 10.1080/00268976.2019.1572243:
  the density form of our identity, with any reference density. **The closest paper.** Differentiate our
  identity in q with u = e_j to get theirs; `code/equivalence.jl` checks this numerically.
- Zhang & Ma, arXiv 1005.0170 (2012): the mean force along any vector field v with
  v·∇X = 1, and the div v term. Improves on Adib & Jarzynski, arXiv cond-mat/0410346
  (2004), who use the divergence theorem with a chosen vector field.
- Fan, Brooks & Gelman, JCGS 15 (2006), doi 10.1198/106186006X96908: integrate the score at MCMC draws
  to estimate marginal densities and distribution functions of a posterior, as a convergence check.
- Chopin, Lelièvre & Stoltz, Stat. Comput. 22 (2012), doi 10.1007/s11222-011-9257-9: the formula for
  the score of the marginal of a function of the parameters, for Bayesian mixtures, used inside an adaptive sampler.
- Assaraf, Caffarel & Scemama, arXiv physics/0610132 (2006): a similar estimator for
  electron densities, with two free functions chosen to cut the variance.
- Rotenberg, arXiv 2009.04951 (2020): review of the force-based estimators.
  arXiv 2104.05038 (2021) combines two of them, integrated from opposite ends, with a control variate weight.
- Bouchard, Ekeland & Touzi, Finance Stoch. 8 (2004): Malliavin weights for densities
  and conditional expectations of simulated diffusions.
- L'Ecuyer & Puchhammer, arXiv 2103.15976 (2021): likelihood-ratio density estimators
  in simulation.
- Chen & Shao, Stein's method tutorial, Lemma 2.2: 0 < f_q ≤ √(2π)/4.
- Mira et al., arXiv 1012.2983, South et al., arXiv 1811.05073, and Papamarkou et al., Bayesian Anal. 9
  (2014): zero-variance control variates, the last one with the gradients of HMC.
- Seyboldt, Carlson & Carpenter, arXiv 2603.18845: Fisher-divergence adaptation.

Different method, same goal:

- Hesterberg & Nelson, Management Science 44 (1998): control variates for probabilities
  and quantiles. They need a second variable whose distribution is known, and use no
  gradients. Inverting a corrected CDF to get a quantile is standard there.
- Stein reweighting and thinning (Liu & Lee 2017, Riabiz et al. 2022, Wang et al. 2023): use the gradients to
  reweight or select draws. The paper compares with the first two. The third needs a sampler with another target.

Not found in any of these, so possibly new:

- Using the identity to reduce the variance of posterior quantiles and credible intervals. The Handbook
  chapter (South & Sutton, arXiv 2402.07349) says gradient-based control variates are
  "unlikely to be helpful" for indicator functions.
- Learning both u and ρ from the same run, with cross-fitting and a safeguard.
- The variance bound (π/8)·D, uniform in q. It is a short step from the known lemma.
- The 75-posterior benchmark.

## Formal verification

Every numbered statement in the paper is proved in Lean 4 with Mathlib, in [`Squirrel/`](Squirrel). Not
formalised: the formula for the marginal density, that D falls like 1/N, the first-order formula for the
standard error of a quantile, the dependence between the two halves of a chain, the integrability conditions for
a given model, the safeguard, and the code. The README in that folder has the full list.

## Files

- `paper.tex`, `refs.bib`: the paper. Build it with `tectonic paper.tex`.
- `numbers.tex`: the numbers in the text and in the tables. `julia code/latex_numbers.jl` writes it from the files in
  `data/`, so run that again after changing any of them. In the paper, `\val{stan.ends_median}` prints the entry
  `ends_median` of `data/stan_numbers.toml`. The script says how to add a file.
- `Squirrel/`: Lean 4 proofs.
- `code/est.jl` is the method and `code/invert.jl` solves for quantiles.
- `code/summary.jl`, `compare.jl`, `exact.jl`, `extra.jl`, `figdata.jl`, `interval_time.jl`, `scaling.jl` and
  `own_summary.jl` write the files in `data/`. `bias.jl`, `ablation.jl` and `grid.jl` do the computations that `extra.jl`
  summarises.
- `code/stein.jl` has the Stein weights and thinning, `stein_worker.jl` applies them to a finished run, and `stein_summary.jl` and
  `heldout_exact.jl` write their tables. `test_stein.jl` checks `stein.jl`.
- `data/`: results. `heldout_*` are the posteriors not used in development and `stein_*` the comparison with Stein methods. `stan_*` and `turing_*` are the two benchmarks, `own_*`, `main*.tsv`, `hard.tsv`,
  `holdout.tsv` and `by_posterior.tsv` the first one.
- The benchmarks live in a repository of their own, `storopoli/squirrel-benchmarks`,
  with scripts that sample and run everything from a clean checkout. `code/` is a copy of its `estimator/` folder, `data/`
  of its `data/` folder and `Squirrel/` of its `lean/` folder. Only `code/latex_numbers.jl` and the
  `data/intervals_*.tsv` that it writes are not from there, and neither are the `heldout*` and `stein*` files yet.
