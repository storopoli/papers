# ArcsineCycle

Lean 4 / Mathlib checks for the paper "The arcsine laws play rock–paper–scissors".

Build with `lake exe cache get && lake build` (about twelve minutes, almost all of it the
exhaustive checks in `Finite.lean` and `Refined.lean`). `lake env lean Axioms.lean` lists the
axioms behind the main statements.

## What is proved

`ArcsineCycle/Basic.lean`, for every `n` and every sequence of tosses:

- `Tmax` and `Tmin` are the first times of the maximum and minimum (`heights_Tmax`,
  `lt_maxH_of_lt_Tmax`, `le_maxH` and the mirror statements);
- the Peak lemma, Lemma 3 (`peak_alice_bob`, `peak_bob_carol`);
- the symmetry lemma, Lemma 2, in counting form (`alice_bob_eq_carol_dave`, …,
  `alice_carol_fair`, `bob_dave_fair`), and the mirror half of Proposition 1;
- `allPaths n` lists every sequence of length `n` exactly once.

`ArcsineCycle/Finite.lean`, by exhaustive evaluation:

- Table 1, the sample path of Figure 2, and the exact rows of Table 2;
- the cycle with margin at least 1/16, with equality at `n = 4` (Proposition 4), for
  `3 ≤ n ≤ 12` in the Lean kernel (`cycle_kernel`) and for `13 ≤ n ≤ 18` by compiled
  evaluation (`cycle`);
- `P⁺` and `T⁺` have the same distribution (Proposition 1) for `n ≤ 10` in the kernel and for
  `11 ≤ n ≤ 14` by compiled evaluation (`same_law`).

`ArcsineCycle/Analysis.lean`, the computations behind Sections 3 and 4:

- Lemma 9: the stated function solves both differential equations and is `C¹` at `0`;
- Corollary 10 and Lemma 11: the algebra from the elementary integrals to the Laplace
  transforms, including the atom `tanh(x/2)` of `N₂`;
- Theorem 12: `∫₀¹ (1-u)/(1+u) du = 2 log 2 - 1`, `∫₀^{π/4} (2/cos² - 2) = 2 - π/2`, the inner
  integral, the half-angle identities, and the quoted decimals;
- Appendix A: the sign of the derivative of `R₁`;
- the arithmetic from the enclosures of `I₁`, `I₂` to the bounds on `p₁`, `p₂`.

`ArcsineCycle/Limit.lean`, all of Appendix C, that is, Proposition 20 and Lemmas 21 and 22:

- the functions `K₁ R₁` and `K₂ R₂` of Theorem 6 are integrable on the quadrant `x, v > 0`, and
  their integrals satisfy `I₁ ≤ 0.774` and `I₂ ≤ 0.7827` (`I₁_bound`, `I₂_bound`);
- hence `1 - (2/π) I₁ > 0.507` and `1 - (2/π) I₂ > 0.501` (`p₁_gt`, `p₂_gt`), and both numbers are
  larger than `1/2` (`half_lt_p₁`, `half_lt_p₂`). There is no numerical integration.

`ArcsineCycle/Exchangeable.lean`, the counterexample in the remark on universality
(Section 5), by evaluation of all `7!` orderings in the Lean kernel:

- for `x = (-16, -9, -31, -6, 61, -7, -40)` Carol beats Bob on every ordering of `x`, and on
  the orderings of `-x` Bob wins `5016` times and never loses (`counts_x`, `counts_neg_x`),
  so Carol wins more often than Bob for the mixture of the two walks (`carol_beats_bob`).

`ArcsineCycle/Refined.lean`, partial results towards a combinatorial proof of Theorem 5 (the
cycle for every `n ≥ 3`, with every margin at least `1/16`). Theorem 5 itself is **not** proved
in Lean; see below. The
combinatorial partial results and the failed approaches are in
`../notes/conjecture-5-attempt.tex`.

- Truncation, for every sequence: if the walk ends at a height `≤ 0`, dropping the last toss
  changes neither `P⁺` nor `T⁺` (`Ppos_concat_of_finalH_nonpos`,
  `Tmax_concat_of_finalH_nonpos`, `alice_bob_concat_of_finalH_nonpos`).
- The straddling identity, for any two statistics with the same distribution on a list:
  `#{Y = v < X} + #{Y < v < X} = #{X = v < Y} + #{X < v < Y}` (`straddle_identity`), and its
  instance for `P⁺`, `T⁺`, which takes the equality of their laws as a hypothesis
  (`straddle_AB`).
- The refined conjecture `RefinedAB n ∧ RefinedBC n` (for every level `v`, the losses with
  smaller score `v` are at most the wins with smaller score `v`) implies the weak inequalities
  `BA n ≤ AB n` and `CB n ≤ BC n`, for every `n` (`AB_ge_BA_of_refined`,
  `BC_ge_CB_of_refined`).
- By exhaustive evaluation: the refined conjecture for `n ≤ 8` in the kernel
  (`refined_kernel`) and for `9 ≤ n ≤ 16` by compiled evaluation (`refined`); its version
  within each class of sequences with a given final height for `n ≤ 13`
  (`refinedHeads_native`); and the symmetry of the joint law of `(P⁺, T⁺)` given a final height
  `s` with `3s > n` for `n ≤ 12` (`driftSymmetric_native`).

The theorems `cycle`, `same_law`, `refined`, `refinedHeads_native` and
`driftSymmetric_native` depend on one `native_decide` axiom each (compiled evaluation, allowed
by `trustEvalAsAxioms` in `lakefile.toml`). Everything else uses only `propext`, `Classical.choice` and
`Quot.sound`.

## What is not proved

- Theorem 5: neither `BA n < AB n` nor `CB n < BC n` is proved in Lean for all `n ≥ 3`, and
  neither is the bound `1/16` for the margins. The
  proof in the paper is computer-assisted. For `n ≥ 2500` (Proposition 13 and the lemmas of
  Appendix B) it bounds a contour integral with compiled floating-point disc arithmetic, about
  15 minutes on 11 threads (`../code/effective_rate/`), and it uses contour shifts and a
  Phragmén–Lindelöf argument. This is out of reach of kernel evaluation in its present form.
- The refined conjecture for `n ≥ 17`. The exact integer computation for `n ≤ 120`
  (`code/refined_dp.jl`) and the enumeration for `n ≤ 24` (`code/refined_enumerate.jl`) are
  not formalised.
- The symmetry under a strong drift for every `n`. The notes prove it on paper with Sparre
  Andersen's rearrangement, which is not formalised; Lean only checks `n ≤ 12`.
- The consequences of truncation used in the notes: the Pascal rule for `D_n(s)` with
  `s ≤ 0` and the reduction of inequality (A) to walks that end above the axis.
- The partial results of the second attempt, all proved on paper only in
  `notes/conjecture-5-attempt.tex` and checked by enumeration (`code/upcrossing_check.jl`,
  `code/exchangeable_check.jl`, `code/reformulation_check.jl`): the upcrossing identities,
  the inequality `D_n(s) ≥ 0` for `n < 5s` (Alice does not lose among the walks that end at
  height `s`), the removal lemma for exchangeable increments, and the first-passage and
  tallest-excursion reformulations. They rest on Sparre Andersen's rearrangement, which is
  not formalised.
- The exchangeable strengthening of inequality (A) stated in the notes, and reported in
  Section 5 of the paper for `3000` random vectors, is a conjecture supported only by random
  tests (`code/exchangeable_check.jl`). Its analogue for (B) is false; that counterexample is
  formalised in `Exchangeable.lean`.
- The example in Section 5 of the paper showing that Sparre Andersen's rearrangement maps a
  loss to a loss at `n = 5`, and the equivalence between the level-by-level inequalities and
  a bijection that maps losses to wins. Both are short arguments on paper; the rearrangement
  itself is not formalised.
- The results of the third attempt, proved on paper only in the same notes and checked by
  enumeration for `n ≤ 16` (`code/structure_check.jl`, `code/dyck_bridge_check.jl`): the
  description of the walks that end at height 1 by a Dyck path with a marked point, and the
  two statements about the game on bridges (the sign of the net count over the orderings of
  a set of excursions, and the non-negative net count when one tall positive excursion
  dominates). The sign pattern in the number of upcrossings reported there is a computation,
  not a theorem.

- Theorem 6, Corollary 7 and Theorem 12 as statements about Brownian motion. In `Limit.lean` the
  numbers `p₁` and `p₂` are defined by the integrals; that they are the probabilities in the
  Brownian limit, and the limits for random walks, is proved on paper only. The path
  decomposition at the maximum (Lemma 8), the martingale step of Lemma 9, the Laplace
  inversion in Lemma 11 and Donsker's theorem are not formalised.
- The sharper enclosures of `I₁` and `I₂` in Appendix A; `bounds_p` takes them as hypotheses.
- The standard integral `∫₀^∞ dv/(v² + c²) = π/(2c)` and the changes of variable are used on
  paper only.
- Proposition 4 for `19 ≤ n ≤ 2500`: an exact integer computation for `n ≤ 500`
  (`../code/effective_rate/exact_counts.jl`) and a double-precision one with a bound for the
  rounding errors for `n ≤ 2500` (`../code/effective_rate/finite_dp.jl`). Also Proposition 1
  for `n ≥ 15`.

## Toolchain

`lean-toolchain` pins `leanprover/lean4:v4.37.1` with the matching Mathlib tag.
