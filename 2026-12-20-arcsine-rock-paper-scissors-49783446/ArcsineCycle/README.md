# ArcsineCycle

Lean 4 / Mathlib checks for the paper "The arcsine laws play rock–paper–scissors".

Build with `lake exe cache get && lake build` (about five minutes, almost all of it the
exhaustive checks in `Finite.lean`). `lake env lean Axioms.lean` lists the axioms behind the
main statements.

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

## What is not proved

- Theorem 6, Corollary 7 and Theorem 12 as statements about Brownian motion. The path
  decomposition at the maximum (Lemma 8), the martingale step of Lemma 9, the Laplace
  inversion in Lemma 11 and Donsker's theorem are not formalised.
- The enclosures of `I₁` and `I₂` themselves; `bounds_p` takes them as hypotheses.
- The standard integral `∫₀^∞ dv/(v² + c²) = π/(2c)` and the changes of variable are used on
  paper only.
- Proposition 4 for `19 ≤ n ≤ 300` and Proposition 1 for `n ≥ 15`.
