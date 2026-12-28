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
`pair m σ τ` is the law of two independent normal estimates of `m` with standard errors `σ` and `τ`.

## What is proved

| Paper | Lean |
|---|---|
| Theorem 1, half of the successful replications are smaller | `half` |
| Theorem 1, formula (1) | `theorem1` |
| The hypothesis of Theorem 1 for interchangeable pairs | `fair_of_swap` |
| Proposition 2 (i) | `fair_of_flat`, with `half` |
| Proposition 2 (ii), for the publication of the original | `half_le` |
| Theorem 3 (i) and (ii) | `theorem3_more`, `theorem3_less` |
| Proposition 5, the law with added noise | `pair_noise`, with `pair_swap` |
| Proposition 5, formula (4) | `noise_half` |

The Lean statements differ in form from the printed ones. `half` and `theorem1` assume `Fair a P`, which
says that swapping the two studies does not change the law of the pairs that are both significant in the same
direction. This is weaker than the hypothesis of Theorem 1, and `fair_of_swap` and `fair_of_flat` derive it.
`P` need not be a probability measure. Selection by publication multiplies it with a density. Theorem 3
is written without division, as `P(sig) - P(success) / 2 ≤ P(smaller)` and the reverse. Formula (4) is
written as `P(success ∩ smaller) = P(success) / 2`.

## How the proofs are organized

- **Theorem 1 and Proposition 2.** The swap maps the successful pairs to themselves and exchanges `smaller`
  and `larger`.
- **Theorem 3.** `Q t` is the upper tail of the standard normal law and `L h k` the function `L` of the paper.
  `L_one` and `L_anti` are the first fact in the proof, and `shift` is (2). `real_sig`, `real_success` and
  `real_smaller` are (3). `core` and `core'` are the inequalities at the end of (i) and (ii).
- **Proposition 5.** `add_noise` is the sum of two independent normal variables.

## What is not proved

- The remarks after Theorem 1: true effects that vary between the two studies, and the binomial
  distribution of the number of smaller replications.
- Proposition 2 (ii) with a chance that the replication is reported.
- The remarks after Theorem 3: true effects that vary, and averages over pairs.
- The formula with Owen's function, and Proposition 4 on the range.
- The conditional probabilities `g` and `l`, the estimate of the share, the factor `f`, and everything about
  the statistical tests. `../code/check_method.py` checks them by simulation.
