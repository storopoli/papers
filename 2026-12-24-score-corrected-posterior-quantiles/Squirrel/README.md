# Squirrel

Lean 4 / Mathlib proofs for the SQUIRREL paper (score-corrected posterior quantiles).

Build with `lake exe cache get && lake build`. `lake env lean Axioms.lean` lists the axioms
behind the main statements: only `propext`, `Classical.choice` and `Quot.sound`, the standard ones
of Lean.

## What is proved

The first group has every numbered statement of the paper, and the second the remarks that have no number.

| Paper | Lean | File |
|---|---|---|
| Theorem 1, for a coordinate and any differentiable direction field | `theorem1` | `Paper.lean` |
| Theorem 1, for a linear combination and a constant direction | `theorem1_linear` | `Paper.lean` |
| Equation (2): the Stein equation for `f_q` | `Reference.hasDerivAt_stein` | `Reference.lean` |
| Equation (4): the average of `T` against a function of `x_j` | `equation4` | `Paper.lean` |
| Proposition 2: the fit is score matching | `score_matching` | `Fit.lean` |
| Lemma 3: `0 < f_q ≤ √(2π)/4` for the standard normal | `Reference.stein_pos`, `stein_gauss_le` | `Reference.lean`, `Gaussian.lean` |
| Theorem 4: mean `P` and variance at most `(π/8) D`, for a linear combination | `theorem4_mean`, `theorem4` | `Mean.lean`, `Paper.lean` |
| Proposition 5: cross-fitting adds no bias | `proposition5` | `Paper.lean` |

| Remark | Lean | File |
|---|---|---|
| `f_q` is the only continuous solution of (2) for which `f_q ρ` vanishes at `-∞`, and it vanishes at both ends | `Reference.stein_unique`, `Reference.tendsto_stein_mul_atBot`, `Reference.tendsto_stein_mul_atTop` | `Literal.lean` |
| Theorem 1 fails if one only assumes that the whole expectation exists | `Examples.integrability_needed` | `Examples.lean` |
| The derivative of `f_q` in `q`, for `q ≠ x`, and the formula for the marginal density after Theorem 1 | `Reference.hasDerivAt_stein_level`, `marginal_density_formula` | `Reference.lean`, `Marginal.lean` |
| The average of `T` given `x_j` is the score of the marginal density | `marginal_score` | `MarginalScore.lean` |
| A normal posterior gives the exact answer from every draw | `gaussian_every_draw`, `gaussian_exact`, `gaussian_density_exact` | `Paper.lean`, `Normal.lean` |
| A weighted mean of the plain and the corrected value has the right mean | `weighted_exact` | `Fitted.lean` |
| The density with a jump in the section on limits: every corrected value is 1/2 and the truth is 1/3 | `jump_example` | `Marginal.lean` |

Behind them:

| What | Lean | File |
|---|---|---|
| The identity on any finite-dimensional space, for any linear functional | `cdf_identity_linear`, `extra_linear`, `score_identity_linear` | `General.lean` |
| The identity on `ℝ × E`, where it is first proved | `cdf_identity`, `extra_direction`, `cdf_identity_field` | `Identity.lean` |
| Location and scale: `F` and `f_q` for a rescaled reference | `Reference.F_affine`, `Reference.stein_affine` | `Reference.lean` |
| The score mismatch is linear in `g`, and the variance bound for any random variable | `mismatch`, `variance_bound` | `Bound.lean` |
| The variance in Theorem 4 is a real one, not Lean's default value 0 | `variance_not_junk` | `Paper.lean` |
| The variance in Theorem 4 for the corrected value itself, the case of a coordinate, and that a score is measurable | `theorem4_memLp`, `theorem4_coordinate`, `measurable_score` | `Literal.lean` |
| Theorem 1 with exactly the hypotheses of the paper | `theorem1_literal` | `Literal.lean` |
| The hypotheses of Theorem 1 hold in every dimension for a standard normal posterior, a wrong reference and all direction terms of the method | `Examples.instantiated_theorem1`, `Examples.instantiated` | `Dimension.lean`, `Examples.lean` |
| Every score that step 2 can fit with a negative coefficient of `z_j` belongs to a density | `methodReference` | `Fitted.lean` |

How the statements are set up:

- The space is `ι → ℝ`, that is ℝ^d, with Lebesgue measure. The posterior is a density `p` that has
  a derivative along each direction used, equal to score times `p`. This is weaker than the
  differentiability that the paper asks for.
- The integrability conditions are hypotheses, in Lean as in the paper.
- `theorem4` takes any probability measure and any measurable `s`. It also takes `0 < √(a·Σa)` as a hypothesis. `sqrt_pos_of_ne_zero` derives it from `a ≠ 0`. The
  coordinate `x_j` is the case `a = Pi.single j 1`, written out in `theorem4_coordinate`.
- `proposition5` allows the draws in the averaging half to depend on each other. Each of them has to be
  independent of what was learned.

## What is not proved

- **Cross-fitting for a Markov chain.** Two halves of one chain are only nearly independent.
- **The integrability conditions for a given model** on Stan's or Turing's unconstrained scale.
- **That `D` is of order `1/N`.**
- **The version for other functions of `x_j`** in the section on means and variances, and the operation count.
- **The numerical integration.** The proofs are about the exact `ρ` and `F` on the whole line. The program uses a grid.
- **From the distribution function to the quantile.** The paper uses the usual first-order argument
  (variance of the quantile ≈ variance of the estimated probability / density²).
- **The safeguard, the estimated variances, the rule for when to correct a chain, the size of the gains, and the code.** The paper tests them
  numerically.

## Toolchain

Lean 4.37.1 (the latest stable release on 2026-12-24) with Mathlib `v4.37.1`.
