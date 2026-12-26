# SQUIRREL: posterior quantiles and credible intervals from the gradients that Hamiltonian Monte Carlo already computes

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

The benchmark has 106 posteriors from posteriordb, sampled with Stan at its default settings: 40 independent chains of 1,000 draws each. We used 75
of the posteriors while we developed the method, and the other 31 played no part in it.

"Gain" is the variance of the plain estimate over the 40 chains divided by the variance of the corrected one: how many times as many draws the plain
estimate would need for the same precision. The table has the 87 posteriors where NUTS mixes well, with an effective sample size (ESS) of at least 100 per 1,000 draws in the
worst coordinate.

| | Posteriors | Gain, probabilities | Made worse | Gain, end points | Standard error, plain | corrected |
|---|---|---|---|---|---|---|
| **Used in development** | | | | | | |
| linear regressions | 36 | 180,000 | 0 of 645 | 3,900 | 0.087 | 0.0014 |
| hierarchical | 9 | 42 | 0 of 270 | 27 | 0.076 | 0.0134 |
| other | 19 | 1,200 | 6 of 216 | 640 | 0.093 | 0.0039 |
| **Not used in development** | | | | | | |
| linear regressions | 1 | 250 | 0 of 30 | 150 | 0.074 | 0.0101 |
| hierarchical | 6 | 40 | 2 of 180 | 19 | 0.080 | 0.0175 |
| other | 16 | 2,200 | 0 of 195 | 4,200 | 0.086 | 0.0011 |
| **All** | 87 | 5,500 | 8 of 1,536 | 1,500 | 0.086 | 0.0022 |

Probabilities are P(x_j ≤ q) at the 5%, 50% and 95% levels, with the median over posteriors of a posterior's geometric mean. End points are those of 90% credible
intervals, with medians over end points and standard errors in posterior standard deviations.

- **When to correct.** Below an ESS of 100, correcting every chain is unreliable: it made 43 of 252 probabilities worse, one of
  them 16 times worse in variance. The paper therefore corrects a chain only if the variance that it estimates for the corrected estimate is smaller than
  that for the plain one. On the 96 posteriors whose chains agree, this makes 9 of 1,788 probabilities worse instead of 51, by at most a factor of 1.3. We found this rule after
  seeing the results for all posteriors. Pareto k-hat did not work as a rule.
- **A density with a jump.** In `dogs_log` the corrected estimates are biased. They give 6.2% where the exact probability is 5.0%, although their
  variance is 3,700 times smaller.
- **Known answers.** In 30 posteriors with known marginals the corrected estimates have a mean square error
  about 600,000 times smaller (median), and a tiny bias from the numerical integration.
- **Stein reweighting and thinning.** Where NUTS mixes well, the best of seven versions has a median gain in mean square error of 1.8, and SQUIRREL is better in all
  but 1 posterior.
- **Cost.** O(nd²) operations per coordinate for n draws of d parameters, whatever the number of observations.

## Limits

- It does not help a chain explore. If the chain misses a mode, so does this.
- When NUTS mixes poorly the correction can hurt. The rule above avoids most of this in our experiments, but no theorem says so, and it can't help if the chains disagree.
- The density must be differentiable on the unconstrained scale. With a jump the answer is wrong
  and neither the error bar nor the rule shows it.
- The slowest models of posteriordb are not in the benchmark, and only 6 of the well-mixing posteriors not used in development are hierarchical.
- Warmup still has to be paid for, so the saving in total run time is far
  smaller than the variance gain.
- For posterior means, quadratic control variates have the larger median gain (34,000 against
  3,900), though ours is better for 197 of 362 coordinates.
- Simplex and correlation-matrix entries are not covered; monotone transforms are.

## Prior work

Checked on 2026-12-24 by web search and by reading the relevant sections of the papers
below, not every page. A search can miss things, so "not found" is not proof.

Already known:

- Purohit, Schultz & Kofke, Mol. Phys. 117 (2019), doi 10.1080/00268976.2019.1572243:
  the density form of our identity, with any reference density. **The closest paper.** Differentiate our
  identity in q with u = e_j to get theirs; `estimator/equivalence.jl` in the benchmark repository checks this numerically.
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
- The benchmark.

## Formal verification

Every numbered statement in the paper is proved in Lean 4 with Mathlib, in [`Squirrel/`](Squirrel). Not
formalised: the formula for the marginal density, that D falls like 1/N, the first-order formula for the
standard error of a quantile, the dependence between the two halves of a chain, the integrability conditions for
a given model, the safeguard, and the code. The README in that folder has the full list.

## Files

- `paper.tex`, `refs.bib`: the paper. Build it with `tectonic paper.tex`.
- `Squirrel/`: Lean 4 proofs.
- `numbers.tex` and `data/`: the numbers in the text and the tables, and the files that the figures read. They are generated, so don't edit
  them. In the paper, `\val{stan.ends_median}` prints the entry `ends_median` of `data/stan_numbers.toml` in the benchmark repository.

The code of the method, the benchmarks and all results are in
[`storopoli/squirrel-benchmarks`](https://github.com/storopoli/squirrel-benchmarks). After a change to its results, run
`julia estimator/latex_numbers.jl <this folder>` there to write `numbers.tex` and `data/` again.
