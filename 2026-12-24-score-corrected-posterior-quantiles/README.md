# SQUIRREL: posterior quantiles and credible intervals from the gradients that Hamiltonian Monte Carlo already computes

**S**core-corrected **QU**antiles and **I**ntervals by **R**eusing **RE**corded
**L**og-density gradients.

NUTS computes ∇log p at every draw and discards it. This project uses those
gradients to correct quantiles and credible intervals after the run. It needs no
extra gradient evaluations and leaves the sampler alone.

## The identity

Let p be the posterior density and s = ∇log p, let u be a vector with u_j = 1, and let ρ be any positive
one-dimensional density with score r = (log ρ)′ and distribution function F. Put

    f_q(x) = [F(min(x,q)) − F(x) F(q)] / ρ(x),

which solves the Stein equation f′ + r f = 1(x ≤ q) − F(q). Then, if each term is
integrable,

    P(x_j ≤ q) = F(q) − E[ f_q(x_j) (u·s(x) − r(x_j)) ].

Proof: integrate div(f_q(x_j) u p) over R^d to get E[f_q′ + f_q u·s] = 0, and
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
5. Use the result only if its estimated variance is smaller than that of the plain estimate and the two are less than five plain standard errors apart. Otherwise keep the plain estimate.

## Results

The benchmark has 106 posteriors from posteriordb, sampled with Stan at its default settings: 40 independent chains of 1,000 draws each. We used 75
of the posteriors while we developed the method, and the other 31 played no part in the development of the correction.

"Gain" is the variance of the plain estimate over the 40 chains divided by the variance of the corrected one: how many times as many draws the plain
estimate would need for the same precision. The table has the 87 posteriors where NUTS mixes well, with an effective sample size (ESS) of at least 100 per 1,000 draws in the
worst coordinate.

| | Posteriors | Gain, probabilities | Made worse | Gain, end points | Standard error, plain | corrected |
|---|---|---|---|---|---|---|
| **Used in development** | | | | | | |
| linear regressions | 36 | 180,000 | 0 of 645 | 3,900 | 0.087 | 0.0014 |
| hierarchical | 9 | 29 | 0 of 255 | 27 | 0.076 | 0.0134 |
| other | 19 | 1,200 | 6 of 216 | 640 | 0.093 | 0.0039 |
| **Not used in development** | | | | | | |
| linear regressions | 1 | 250 | 0 of 30 | 150 | 0.074 | 0.0101 |
| hierarchical | 6 | 40 | 2 of 180 | 19 | 0.080 | 0.0175 |
| other | 16 | 2,200 | 0 of 195 | 4,200 | 0.086 | 0.0011 |
| **All** | 87 | 3,100 | 8 of 1,521 | 1,500 | 0.086 | 0.0022 |

Probabilities are P(x_j ≤ q) at the 5%, 50% and 95% levels, with the median over posteriors of a posterior's geometric mean. End points are those of 90% credible
intervals, with medians over end points and standard errors in posterior standard deviations.

- **When to correct.** Below an ESS of 100, correcting every chain is unreliable: it made 43 of 252 probabilities worse, one of
  them 16 times worse in variance. With the rule of step 5, 10 of 1,773 probabilities get worse on the 96 posteriors with an R-hat of at most 1.05, instead of 51, by at most a factor of 1.2.
  We found this rule after seeing the results for all posteriors. Pareto k-hat did not work as a rule.
- **Hierarchical models.** The standard deviations between groups have a median gain of only 1.4. In non-centred models Stan samples standardised effects η, and the table is for these. The effects
  θ = μ + τη themselves, corrected after a change of coordinates, have a median gain of 2.8 with the rule, against 39 for η.
- **A density with a jump.** In `dogs_log` the corrected estimates are biased. They give 6.2% where the exact probability is 5.0%, although their
  variance is 3,700 times smaller.
- **Known answers.** In 32 posteriors with known marginals the corrected estimates have a mean square error
  about 400,000 times smaller (median), and a tiny bias from the numerical integration.
- **Stein reweighting and thinning.** Where NUTS mixes well, the best of eight versions has a median gain in mean square error of 3.4, and SQUIRREL is better in all
  but 1 posterior.
- **A normal approximation**, with mean and variance from quadratic control variates, is the strongest competitor. On the 72 posteriors with few enough parameters for it, its median gain in mean square error
  is 360, against 17,000 for SQUIRREL, and on the 37 of them that are not linear regressions 17 against 1,500.
- **Error bars.** Where NUTS mixes well, nominal 95% intervals for an end point miss the average of the other chains in 9.0% of the cases, and 8.5% for averages of four chains (5.3% and 6.3% would be perfect).
- **Cost.** O(nd²) operations per coordinate for n draws of d parameters, whatever the number of observations.

## Limits

- It does not help a chain explore. If the chain misses a mode, so does this.
- When NUTS mixes poorly the correction can hurt. The rule above avoids most of this in our experiments, but no theorem says so, and it can't help if the chains disagree.
- The density must be continuous on the unconstrained scale. With a jump the answer is wrong
  and neither the error bar nor the rule shows it.
- In a centred hierarchical model the gradients can have such heavy tails that the corrected estimate has no mean, even with independent draws. The rule limits the damage. The non-centred form of the same model works.
- The slowest models of posteriordb are not in the benchmark (two of them are reported separately), and only 6 of the well-mixing posteriors not used in development are hierarchical.
- Warmup still has to be paid for, so the saving in total run time is far
  smaller than the variance gain.
- For posterior means, quadratic control variates have the larger median gain (34,000 against
  3,900), though ours is better for 197 of 362 coordinates.
- Simplex and correlation-matrix entries are not covered; monotone transforms are.

## Prior work

Checked on 2026-12-24 and 2026-12-26 by web search and by reading the relevant sections of the papers
below, not every page. A search can miss things, so "not found" is not proof.

Already known:

- Basner & Jarzynski, J. Phys. Chem. B 112 (2008), doi 10.1021/jp803635e: a marginal density as a freely chosen reference density plus a correction. Only the abstract
  was read.
- Purohit, Schultz & Kofke, Mol. Phys. 117 (2019), doi 10.1080/00268976.2019.1572243:
  the density form of our identity, with any reference density. **The closest paper.** Differentiate our
  identity in q with u = e_j to get theirs; `estimator/equivalence.jl` in the benchmark repository checks this numerically.
- Zhang & Ma, arXiv 1005.0170 (2012): the mean force along any vector field v with
  v·∇X = 1, and the div v term. Their Appendix A takes the reference from the mean force of the same simulation. Improves on Adib & Jarzynski, arXiv cond-mat/0410346
  (2004), who use the divergence theorem with a chosen vector field.
- den Otter, J. Chem. Phys. 112 (2000), doi 10.1063/1.481329, and Ciccotti, Kapral & Vanden-Eijnden, ChemPhysChem 6 (2005), doi 10.1002/cphc.200400669: the
  mean force along a reaction coordinate for a general vector field, older than Zhang & Ma.
- Izvekov & Voth, J. Phys. Chem. B 109 (2005), and Noid et al., J. Chem. Phys. 128 (2008): force matching, which is our regression for ρ. Kalligiannaki et al.,
  arXiv 1504.02152 (2015), show that any projection of the forces will do, and Krämer et al., arXiv 2302.07071 (2023), also fit the projection.
- Ley & Swan, arXiv 1210.3921 (2013): the identity in one dimension, and a bound on the distance between two distribution functions with the constant that our variance bound squares.
- Betsch & Ebner, arXiv 1810.06226 (2021): the distribution function as an average of scores, for goodness-of-fit tests.
- Titsias, Alexopoulos, Liu & Dellaportas, arXiv 2506.21511 (JASA 2026): control variates for tail probabilities from a normal approximation, with samplers built for them.
  Liu, Dellaportas & Titsias, arXiv 2406.17699: a variance bound for all bounded functions at once, for an independent Metropolis sampler.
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
- Fitting ρ and u together on one half of a run and averaging the correction over the other half, with a safeguard and a rule for when to use the result.
- The variance bound (π/8)·D, uniform in q. It is a short step from the bound of Ley & Swan.
- The benchmark.

## Formal verification

Every numbered statement in the paper is proved in Lean 4 with Mathlib, in [`Squirrel/`](Squirrel). Not
formalised: that D falls like 1/N, the first-order formula for the
standard error of a quantile, the dependence between the two halves of a chain, the integrability conditions for
a given model, the numerical integration, the safeguard, the rule for when to correct, and the code. The README in that folder has the full list.

## Files

- `paper.tex`, `refs.bib`: the paper. Build it with `tectonic paper.tex`.
- `Squirrel/`: Lean 4 proofs.
- `numbers.tex` and `data/`: the numbers in the text and the tables, and the files that the figures read. They are generated, so don't edit
  them. In the paper, `\val{stan.ends_median}` prints the entry `ends_median` of `data/stan_numbers.toml` in the benchmark repository.

The code of the method, the benchmarks and all results are in
[`storopoli/squirrel-benchmarks`](https://github.com/storopoli/squirrel-benchmarks). After a change to its results, run
`julia estimator/latex_numbers.jl <this folder>` there to write `numbers.tex` and `data/` again.
