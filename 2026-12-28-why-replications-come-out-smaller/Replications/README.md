# Replications

Lean 4 / Mathlib proofs for the paper "How often should a replication come out smaller?".

Everything is in one file, `Replications.lean`. Theorems, propositions and formulas are numbered as in
the paper.

Build with `lake exe cache get && lake build` (less than a minute after the cache download).
`lake env lean Axioms.lean` lists the axioms behind each theorem. They are `propext`,
`Classical.choice` and `Quot.sound`, and there is no `sorry`.

## Setting

A point `p : ℝ × ℝ` is a pair of studies, with the estimate of the original in `p.1` and that of the
replication in `p.2`. `P` is the law of a pair. `sig a` is the event that the original is significant,
`success a b` that both studies are significant in the same direction, `smaller a` and `larger a` that
the original is significant and the replication is smaller or larger in the direction of the original.
`sig_eq`, `success_eq` and `smaller_eq` say that these are the events of the paper, written with the sign
and the absolute value of the original. `pair m σ τ` is the law of two independent normal estimates of `m` with
standard errors `σ` and `τ` (`pair_eq`). `S` and `R` are the two shares of the paper for random variables.

## What is proved

| Paper | Lean |
|---|---|
| Theorem 1 | `theorem1_printed`; the general forms are `half` and `theorem1` |
| After Theorem 1, true effects that vary by chance | `varying` |
| Proposition 2 (i), (ii) and (iii) | `prop2_i`, `prop2_ii`, `prop2_iii` |
| Theorem 3 | `theorem3_printed`, from `theorem3_more` and `theorem3_less` |
| Proposition 4, for continuous curves | `range` |
| Proposition 5, the law with added noise | `pair_noise`, with `pair_swap` |
| Proposition 5, formula (4) | `formula4_printed`, from `noise_half` |
| After Proposition 5, `g - ℓ` has mean zero | `mean_zero`, with `cond_success` and `cond_l` |
| Proposition 6 (i) and (ii) | `mean_event`, `mean` |

Some statements are more general than the printed ones. `half` and `theorem1` assume `Fair a P`, which says that
swapping the two studies does not change the law of the pairs that are both significant in the same direction.
`P` need not be a probability measure. Publication multiplies it with a density; the probabilities `π` and `ρ` of the
paper are `w` and `v`. In `mean_event` the event `A` is given by its conditional probability `v x` for an original `x`, which
is constant on each side of the bar. In `mean` the law of the replication is a kernel `κ`, so it may depend on the original
in any way, as long as its mean is the true effect of the original.

`range` is about the largest `S`. The smallest follows by changing the sign of the curves.

## How the proofs are organized

- **Theorem 1 and Proposition 2.** The swap maps the successful pairs to themselves and exchanges `smaller`
  and `larger`.
- **Theorem 3.** `Q t` is the upper tail of the standard normal law and `L h k` the function `L` of the paper.
  `L_one` and `L_anti` are the first fact in the proof, and `shift` is (2). `real_sig`, `real_success` and
  `real_smaller` are (3). `core` and `core'` are the inequalities at the end of (i) and (ii).
- **Proposition 4.** The possible values of `(R, S)` form a compact convex set (`isCompact_values`,
  `convex_values`). A line that separates a point just above it from the set gives the formula.
- **Proposition 5.** `add_noise` is the sum of two independent normal variables.
- **Proposition 6.** `deriv_density` is the derivative of the normal density and `tail_mean` its integral.

## What is not proved

- That the curves of the paper are continuous on `[0, ∞]`, which Proposition 4 uses.
- After Theorem 1: the binomial distribution of the number of smaller replications.
- After Proposition 2: the remark on authors who report the largest of several estimates, the reversed inequality if large
  originals are less likely to enter the data, and the return to one half above a stricter bar.
- After Theorem 3: normal true effects and averages over pairs.
- The formula for `S` with Owen's function.
- After Proposition 5: that it also holds for true effects that vary by chance (`varying` has the main step) and with
  publication, and that missing failures can only lower the share, which combines Proposition 2 (iii) with the fact that
  `Y` tends to be larger if `Y'` is.
- After Proposition 6: mixtures of true effects and of standard errors, the density of the published originals, on which
  the estimate `M` rests, and the correction within the successful and the failed replications.
- The estimates `f` and `M`, the share with a cap, the statistical tests and the programs.
