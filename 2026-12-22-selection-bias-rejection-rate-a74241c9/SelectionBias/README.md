# SelectionBias

Lean 4 / Mathlib proofs for the paper "Selection explains no more than it rejects".

Everything is in one file, `SelectionBias.lean`. Theorems, lemmas and formulas are numbered as in the
paper.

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
| Formula (6) | `formula6` |
| Theorem 3 | `theorem3` |
| Theorem 3, equality for every `α` in `(0, 1)` | `theorem3_attained` |
| Lemma 6 (Fei and Ferreira Pinto), with essentially the proof in the paper | `cov_ge` |
| Theorem 5, for any number of associated traits | `theorem5` |
| Independent traits are associated (Harris's inequality) | `Assoc.one`, `Assoc.prod` |

The Lean statements differ in form from the printed ones. `theorem1` assumes `ha`, which is formula (3),
and `Rule.assoc` derives it for monotone rules when `Y` is real or takes values in any other linear
order. `theorem5` is about two nondecreasing functions of any number of associated traits.
Correlations are written without division, as `cov² ≤ c · Var · Var` in Theorems 1 to 3 and as
`-√(c · Var · Var) ≤ cov` in Lemma 6 and Theorem 5. The best prediction in `theorem1` is Mathlib's
conditional expectation. `W μ ν w F G` is the paper's `W(f, g)`, the average of the covariances among
the admitted and among the rejected. `Assoc` tests association with measurable functions that have
values in `[0, 1]`, which is the same as all bounded measurable ones after rescaling.

## How the proofs are organized

- **Theorem 1.** `pair` is the computation with two independent copies. `R` is what is lost in (2) and in
  the Cauchy-Schwarz step (4), `Q` is what is lost in (3), and `slack` adds up the losses exactly.
- **Theorem 2.** A squared correlation of `1 - α` means that nothing is lost, so `R` and `Q` vanish. The
  rest follows the paper.
- **Theorem 3.** `poly` is the inequality for three numbers at the end of the proof of Lemma 4.
  `pq_bound` is the theorem in terms of `p` and `q`, and `formula6` translates it.
- **Lemma 6.** `hoeffding` is Hoeffding's formula, and `quantile` gives a nonincreasing function on
  `(0, 1)` with a given law. `V` computes the paper's `V` from `u` and from a number in `(0, 1)` that plays
  the role of `c W`. `worst` and `draws` are (8) and (9), and `model` puts the worst pair together.
- **Theorem 5.** The proof checks the hypothesis of Lemma 6.

## What is not proved

- The remarks after the proof of Theorem 1: Doeblin's condition, the list of extensions, and the
  exchange of the two traits.
- The minus sign in formula (5). `theorem2` is about the square of the correlation.
- The closed formula at the end of the proof of Lemma 4. `poly` shows directly that the sum of the
  three terms is not negative.
- The bound on the mutual information in Section 4.
- The examples in Section 5: that the bound of Theorem 5 is attained whatever the correlation in the
  population is, that there is no bound upwards, and that both assumptions are needed.
  `../code/check_bounds.py` computes them exactly for some values.
- The upper bound for traits `X` and `-Y` that are associated (end of Section 5).
- Pitt's theorem that normal traits with a nonnegative correlation are associated. It is only quoted.
- The claims after the proof of Theorem 2: equality in the first two lines of Theorem 1, that the
  bound `1 - α/β` is attained by an or-rule followed by a coin toss, and the other example of equality.
- The example with `X = Y` in Section 4. `../code/check_bounds.py` computes it exactly.
- The formula for normal traits and the numbers in Section 6. `../code/gaussian.py` compares the
  formula with a simulation.
- The comparison with Fei and Ferreira Pinto in Section 7: that part of Theorem 1 follows from their
  Theorem 2.2, the example of a prediction that is not monotone, and that their Theorem 1.6 says the
  same as Theorem 1 for two fair coins.
