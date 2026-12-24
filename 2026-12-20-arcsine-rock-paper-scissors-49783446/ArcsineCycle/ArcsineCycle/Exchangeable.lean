import Mathlib.Data.List.Permutation
import Mathlib.Tactic.NormNum

/-!
# Bob against Carol for exchangeable steps: a counterexample

The section "Remarks and open problems" of the paper states that the game between Bob
(`T⁺`, the first time of the maximum) and Carol (`P⁻`, the number of negative times) can go
the wrong way for a symmetric walk whose steps are exchangeable but not independent.  The walk
takes the entries of `x = (-16, -9, -31, -6, 61, -7, -40)` in uniformly random order with
probability `1/2`, and the entries of `-x` in uniformly random order otherwise.

This file checks the counts by evaluating all `7!` orderings: Bob loses on every ordering of
`x`, and on the orderings of `-x` he wins `5016` times and ties `24` times.  Hence
`P(T⁺ > P⁻) = 5016/10080 < 5040/10080 = P(T⁺ < P⁻)`.

The statistics are defined here for walks with integer steps, in the same way as in
`Basic.lean` for coin tosses.
-/

namespace ArcsineCycle.Exchangeable

/-- The heights `S_0, S_1, …, S_n` of the walk with steps `w`. -/
def heights (w : List Int) : List Int := w.scanl (· + ·) 0

/-- Carol: the number of `1 ≤ k ≤ n` with `S_k < 0`. -/
def Pneg (w : List Int) : Nat := (heights w).tail.countP (fun s => decide (s < 0))

/-- Bob: the first `0 ≤ k ≤ n` at which `S_k` equals the maximum of `S_0, …, S_n`. -/
def Tmax (w : List Int) : Nat := (heights w).idxOf ((heights w).foldl max 0)

/-- The steps of the counterexample. -/
def x : List Int := [-16, -9, -31, -6, 61, -7, -40]

/-- Number of orderings of `w` on which Bob beats Carol.  `List.permutations'` lists every
ordering once, like `List.permutations` (see `bobWins_eq` below), and the kernel can evaluate it. -/
def bobWins (w : List Int) : Nat := (w.permutations'.filter (fun p => Pneg p < Tmax p)).length

/-- Number of orderings of `w` on which Carol beats Bob. -/
def carolWins (w : List Int) : Nat := (w.permutations'.filter (fun p => Tmax p < Pneg p)).length

theorem bobWins_eq (w : List Int) :
    bobWins w = (w.permutations.filter (fun p => Pneg p < Tmax p)).length :=
  (((List.permutations_perm_permutations' w).filter _).length_eq).symm

theorem carolWins_eq (w : List Int) :
    carolWins w = (w.permutations.filter (fun p => Tmax p < Pneg p)).length :=
  (((List.permutations_perm_permutations' w).filter _).length_eq).symm

/-- On every one of the `7! = 5040` orderings of `x`, Carol beats Bob. -/
theorem counts_x : x.permutations'.length = 5040 ∧ bobWins x = 0 ∧ carolWins x = 5040 := by
  decide +kernel

/-- On the orderings of `-x`, Bob wins `5016` times, and the other `24` are ties. -/
theorem counts_neg_x :
    (x.map (-·)).permutations'.length = 5040 ∧ bobWins (x.map (-·)) = 5016 ∧
      carolWins (x.map (-·)) = 0 := by
  decide +kernel

/-- For the mixture of the two walks, Carol wins strictly more often than Bob. -/
theorem carol_beats_bob :
    bobWins x + bobWins (x.map (-·)) < carolWins x + carolWins (x.map (-·)) := by
  rw [counts_x.2.1, counts_x.2.2, counts_neg_x.2.1, counts_neg_x.2.2]; norm_num

end ArcsineCycle.Exchangeable
