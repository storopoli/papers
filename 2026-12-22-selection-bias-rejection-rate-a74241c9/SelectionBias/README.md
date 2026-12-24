# SelectionBias

Lean 4 / Mathlib proofs for the paper "Selection explains no more than it rejects".

Everything is in one file, `SelectionBias.lean`. The supplement of the paper prints this file, and
`supplement.typ` reads it when it is compiled, so the two cannot drift apart. The listing is split
at the `/-! ### ... -/` headings. Keep all seven of them, and keep lines to 100 columns.

Build with `lake exe cache get && lake build` (about a minute after the cache download).
`lake env lean Axioms.lean` lists the axioms behind each theorem. They are `propext`,
`Classical.choice` and `Quot.sound`, and there is no `sorry`.

## Setting

`μ` and `ν` are the laws of the two traits, on arbitrary measurable spaces. `Rule w` says that
`w x y` is a measurable admission probability. `row ν w` and `col μ w` are the admission rates
`a(x)` and `b(y)`, `rate μ ν w` is the share admitted, written `α`, and `law μ ν w` is the joint law
of the traits among the admitted, written `P`. For Theorem 5 the traits need not be independent:
`κ` is the law of a vector of traits, `v z` is the chance of admission, and `sel κ v` is the law of
the admitted.

## What is proved

| Paper | Lean |
|---|---|
| Theorem 1, all three lines, with `β` | `theorem1` |
| Chebyshev's inequality, for the hypothesis `ha` of `theorem1` | `Rule.assoc` |
| Theorem 2, both directions | `theorem2` |
| Lemma 4 | `cube` |
| Theorem 3 | `theorem3` |
| Theorem 3, equality for or-rules when `α ≤ 1/2` | `theorem3_sharp` |
| Lemma 6 (Fei and Ferreira Pinto), with the new proof | `cov_ge` |
| Theorem 5, for any number of associated traits | `theorem5` |
| Independent traits are associated (Harris's inequality) | `Assoc.one`, `Assoc.prod` |

Correlations are written without division, as `cov² ≤ c · Var · Var`. The best prediction in
`theorem1` is Mathlib's conditional expectation. `theorem3` is stated with the covariances
`p = Cov(f(X), a(X))` and `q = Cov(g(Y), b(Y))`; formula (6) of the paper turns it into the
statement about the partial correlation.

## What is not proved

- Formula (6), which writes the within-group covariance and variances in terms of `p` and `q`.
  `../code/check_bounds.py` checks it exactly on random rules.
- The bound on the mutual information in Section 4.
- The two examples in Section 5: that the bound of Theorem 5 is attained whatever the correlation in
  the population is, and that there is no bound upwards. `../code/check_bounds.py` computes them
  exactly for some values.
- Pitt's theorem that normal traits with a nonnegative correlation are associated. It is only quoted.
- That the bound `1 - α/β` is attained, by an or-rule followed by a coin toss (end of Section 3).
- That an or-rule exists for every `α`. This is clear, take uniform traits, but Lean only has the
  equality for each given or-rule. The case `α ≥ 1/2` of equality in Theorem 3, where the admitted
  and the rejected change places, is not stated separately either.
- The example with `X = Y` in Section 4. `../code/check_bounds.py` computes it exactly.
- The formula for normal traits and the numbers in Section 6. `../code/gaussian.py` compares the
  formula with a simulation.
- That part of Theorem 1 follows from the theorem of Fei and Ferreira Pinto (Section 7).
