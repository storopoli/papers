# SelectionBias

Lean 4 / Mathlib proofs for the paper "Selection explains no more than it rejects".

Build with `lake exe cache get && lake build` (about two minutes after the cache download).
`lake env lean Axioms.lean` lists the axioms behind each theorem. They are `propext`,
`Classical.choice` and `Quot.sound`, and there is no `sorry`.

## Setting

`μ` and `ν` are the laws of the two traits, on arbitrary measurable spaces. `Rule w` says that
`w x y` is a measurable admission probability. `rate μ ν w` is the share admitted, called `α` in
the paper, and `admitted μ ν w` is the joint law of the traits among the admitted.

## What is proved

| Paper | Lean | File |
|---|---|---|
| Theorem 1, correlation | `cov_sq_le`, `cov_sq_le_rejected` | `Main.lean` |
| Theorem 1, `f(X)` predicted from `Y` | `explained_fst_le` | `Main.lean` |
| Theorem 1, `g(Y)` predicted from `X` | `explained_snd_le` | `Main.lean` |
| Theorem 1 for a vector of independent traits | `posAssoc_pi`, `PosAssoc.associated` | `Harris.lean` |
| Correlation `-√(1 - α)` for the or-rule | `cov_orRule` | `Sharp.lean` |
| Theorem 2, the case of equality | `cov_sq_eq_iff` | `Equality.lean` |
| Theorem 3, any rule | `within_sq_le` | `Partial.lean` |
| Theorem 3, equality for or-rules | `within_orRule`, `within_opp` | `Partial.lean` |

Correlations are written without division, as `cov² ≤ c · Var · Var`, so constant functions need
no special treatment. The best prediction is Mathlib's conditional expectation.

Theorem 1 is proved under the hypothesis `Associated ν w`: any two functions `w x`, `w x'` are
nonnegatively correlated under `ν`. `Associated.of_monotone` derives it from monotonicity when
the second trait is real, or takes values in any linear order. For several independent real
traits it follows from `posAssoc_pi`, which is Harris's inequality.

`Core.lean` has the main inequality in terms of integrals. `Quantile.lean` has the quantile
function and the step that replaces a rule by a monotone one.

## What is not proved

- That the bound `1 - α/β` is attained, by an or-rule followed by a coin toss (end of Section 3).
- That an or-rule exists for every `α`. This is clear, take uniform traits, but Lean only has the
  equality for each given or-rule.
- The example with `X = Y` in Section 4. `../code/check_bounds.py` computes it exactly.
- The formula for normal traits and the numbers in Section 5. `../code/gaussian.py` compares the
  formula with a simulation.
- That part of Theorem 1 follows from the theorem of Fei and Ferreira Pinto (Section 6).
