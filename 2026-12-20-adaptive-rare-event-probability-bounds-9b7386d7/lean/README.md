# AdaptedSums

Lean 4 / Mathlib check of two results from *Sharp tail bounds for adapted sums in terms of
their compensators*, for adaptive binary strategies written as finite decision trees.
Everything is in `AdaptedSums/Basic.lean`.

| Theorem | Statement |
|---|---|
| `lowerTail_one_le` | For every strategy and `a > 1`, `P(S_n ≤ 1, A_n ≥ a) ≤ H_1(a - 1)` |
| `sharp_one_event` | The supremum of `P(S_n ≤ 1, A_n ≥ 2)` is exactly `e⁻¹ + e⁻²` |
| `lt_freedman` | `e⁻¹ + e⁻²` is strictly below Freedman's bound `2 e⁻¹` |
| `dlr_not_optimal` | The Derman–Lieberman–Ross policy is beaten for three heads in four flips with budget `5/2` (`2695/4096` against `3299/5000`) |

Not formalized: general filtrations and auxiliary randomness, observations in `[0, 1]`,
cutoffs `m ≥ 2`, and the rest of the paper.

## Build

```
lake exe cache get
lake build
```
