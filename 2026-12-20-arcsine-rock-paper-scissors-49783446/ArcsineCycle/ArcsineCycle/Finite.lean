import ArcsineCycle.Basic

/-!
# The coin-tossing game: exhaustive checks

Table 1, the exact rows of Table 2, the equality in law of `P⁺` and `T⁺` for small `n`
(Proposition 1), and the cycle with its margin `1/16` (Proposition 4) for `3 ≤ n ≤ 18`.

Statements proved with `decide +kernel` are checked by the Lean kernel alone.  Statements
proved with `native_decide` are evaluated by compiled code and additionally trust the Lean
compiler (they need `set_option trustEvalAsAxioms true` and show up in `#print axioms`);
the two kinds are kept apart below.
-/

namespace ArcsineCycle

/-- Number of sequences of `n` tosses on which Alice beats Bob. -/
abbrev AB (n : Nat) : Nat := count n (fun w => decide (Tmax w < Ppos w))
/-- Number of sequences on which Bob beats Alice. -/
abbrev BA (n : Nat) : Nat := count n (fun w => decide (Ppos w < Tmax w))
/-- Number of sequences on which Bob beats Carol. -/
abbrev BC (n : Nat) : Nat := count n (fun w => decide (Pneg w < Tmax w))
/-- Number of sequences on which Carol beats Bob. -/
abbrev CB (n : Nat) : Nat := count n (fun w => decide (Tmax w < Pneg w))
/-- Number of sequences on which Carol beats Dave. -/
abbrev CD (n : Nat) : Nat := count n (fun w => decide (Tmin w < Pneg w))
/-- Number of sequences on which Dave beats Carol. -/
abbrev DC (n : Nat) : Nat := count n (fun w => decide (Pneg w < Tmin w))
/-- Number of sequences on which Dave beats Alice. -/
abbrev DA (n : Nat) : Nat := count n (fun w => decide (Ppos w < Tmin w))
/-- Number of sequences on which Alice beats Dave. -/
abbrev AD (n : Nat) : Nat := count n (fun w => decide (Tmin w < Ppos w))

/-! ## Table 1: three tosses -/

/-- The scores of Alice, Bob, Carol and Dave. -/
def scores (w : List Bool) : Nat × Nat × Nat × Nat := (Ppos w, Tmax w, Pneg w, Tmin w)

theorem table1_HHH : scores [true, true, true] = (3, 3, 0, 0) := by decide
theorem table1_HHT : scores [true, true, false] = (3, 2, 0, 0) := by decide
theorem table1_HTH : scores [true, false, true] = (2, 1, 0, 0) := by decide
theorem table1_HTT : scores [true, false, false] = (1, 1, 1, 3) := by decide
theorem table1_THH : scores [false, true, true] = (1, 3, 1, 1) := by decide
theorem table1_THT : scores [false, true, false] = (0, 0, 2, 1) := by decide
theorem table1_TTH : scores [false, false, true] = (0, 0, 3, 2) := by decide
theorem table1_TTT : scores [false, false, false] = (0, 0, 3, 3) := by decide

/-- The example of Figure 2: the sequence HHTHHTHHTTTTTTHTTHHH. -/
theorem figure2 :
    scores [true, true, false, true, true, false, true, true, false, false, false, false,
      false, false, true, false, false, true, true, true] = (11, 8, 7, 17) := by
  decide +kernel

/-! ## Table 2: exact win and loss counts (kernel-checked) -/

theorem table2_n3 : (AB 3, BA 3, BC 3, CB 3) = (2, 1, 4, 3) := by decide +kernel
theorem table2_n4 : (AB 4, BA 4, BC 4, CB 4) = (4, 3, 8, 7) := by decide +kernel
theorem table2_n5 : (AB 5, BA 5, BC 5, CB 5) = (9, 7, 17, 13) := by decide +kernel
theorem table2_n6 : (AB 6, BA 6, BC 6, CB 6) = (18, 14, 33, 27) := by decide +kernel
theorem table2_n8 : (AB 8, BA 8, BC 8, CB 8) = (82, 64, 136, 111) := by decide +kernel
theorem table2_n10 : (AB 10, BA 10, BC 10, CB 10) = (352, 278, 547, 447) := by decide +kernel

/-- For one and two tosses nobody has an advantage. -/
theorem no_advantage_n1_n2 : AB 1 = BA 1 ∧ BC 1 = CB 1 ∧ AB 2 = BA 2 ∧ BC 2 = CB 2 := by
  decide +kernel

/-! ## Proposition 4: the cycle and its margin -/

/-- Alice beats Bob, and Bob beats Carol, by a margin of at least `1/16`:
`P(win) - P(loss) ≥ 1/16`, multiplied through by `16 · 2^n`. -/
abbrev Margin (n : Nat) : Prop :=
  2 ^ n + 16 * BA n ≤ 16 * AB n ∧ 2 ^ n + 16 * CB n ≤ 16 * BC n

/-- The margin is attained for four tosses. -/
theorem margin_n4_eq : 2 ^ 4 + 16 * BA 4 = 16 * AB 4 ∧ 2 ^ 4 + 16 * CB 4 = 16 * BC 4 := by
  decide +kernel

/-- Kernel-checked: the margin for `3 ≤ n ≤ 12`. -/
theorem margin_kernel : ∀ n ∈ List.range' 3 10, Margin n := by decide +kernel

set_option trustEvalAsAxioms true in
/-- Compiled evaluation: the margin for `13 ≤ n ≤ 18`. -/
theorem margin_native : ∀ n ∈ List.range' 13 6, Margin n := by native_decide

theorem margin (n : Nat) (h3 : 3 ≤ n) (h18 : n ≤ 18) : Margin n := by
  by_cases h : n ≤ 12
  · exact margin_kernel n (by rw [List.mem_range'_1]; omega)
  · exact margin_native n (by rw [List.mem_range'_1]; omega)

/-- **Proposition 4 for `3 ≤ n ≤ 18`**: each of the four players beats the next one. -/
theorem cycle (n : Nat) (h3 : 3 ≤ n) (h18 : n ≤ 18) :
    BA n < AB n ∧ CB n < BC n ∧ DC n < CD n ∧ AD n < DA n := by
  obtain ⟨h1, h2⟩ := margin n h3 h18
  have hpos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  have e1 : AB n = CD n := alice_bob_eq_carol_dave n
  have e2 : BA n = DC n := bob_alice_eq_dave_carol n
  have e3 : BC n = DA n := bob_carol_eq_dave_alice n
  have e4 : CB n = AD n := carol_bob_eq_alice_dave n
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The cycle for `3 ≤ n ≤ 12`, using the Lean kernel only. -/
theorem cycle_kernel (n : Nat) (h3 : 3 ≤ n) (h12 : n ≤ 12) :
    BA n < AB n ∧ CB n < BC n ∧ DC n < CD n ∧ AD n < DA n := by
  obtain ⟨h1, h2⟩ := margin_kernel n (by rw [List.mem_range'_1]; omega)
  have hpos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  have e1 : AB n = CD n := alice_bob_eq_carol_dave n
  have e2 : BA n = DC n := bob_alice_eq_dave_carol n
  have e3 : BC n = DA n := bob_carol_eq_dave_alice n
  have e4 : CB n = AD n := carol_bob_eq_alice_dave n
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## Proposition 1 for small `n`: `P⁺` and `T⁺` have the same distribution -/

/-- `P⁺` and `T⁺` take each value `k ≤ n` on the same number of sequences. -/
abbrev SameLaw (n : Nat) : Prop :=
  ∀ k ∈ List.range (n + 1),
    count n (fun w => decide (Ppos w = k)) = count n (fun w => decide (Tmax w = k))

/-- Kernel-checked for `n ≤ 10`. -/
theorem sameLaw_kernel : ∀ n ∈ List.range 11, SameLaw n := by decide +kernel

set_option trustEvalAsAxioms true in
/-- Compiled evaluation for `11 ≤ n ≤ 14`. -/
theorem sameLaw_native : ∀ n ∈ List.range' 11 4, SameLaw n := by native_decide

/-- **Proposition 1 for `n ≤ 14`**: the four statistics are identically distributed. -/
theorem same_law (n k : Nat) (hn : n ≤ 14) :
    count n (fun w => decide (Ppos w = k)) = count n (fun w => decide (Tmax w = k))
    ∧ count n (fun w => decide (Ppos w = k)) = count n (fun w => decide (Pneg w = k))
    ∧ count n (fun w => decide (Tmax w = k)) = count n (fun w => decide (Tmin w = k)) := by
  refine ⟨?_, Ppos_dist_eq_Pneg n k, Tmax_dist_eq_Tmin n k⟩
  by_cases hk : k ≤ n
  · by_cases h : n ≤ 10
    · exact sameLaw_kernel n (by simp; omega) k (by simp; omega)
    · exact sameLaw_native n (by rw [List.mem_range'_1]; omega) k (by simp; omega)
  · have hP : count n (fun w => decide (Ppos w = k)) = 0 := by
      unfold count
      rw [List.countP_eq_zero]
      intro w hw
      have := Ppos_le w
      rw [(mem_allPaths n w).mp hw] at this
      simp; omega
    have hT : count n (fun w => decide (Tmax w = k)) = 0 := by
      unfold count
      rw [List.countP_eq_zero]
      intro w hw
      have := Tmax_le w
      rw [(mem_allPaths n w).mp hw] at this
      simp; omega
    rw [hP, hT]

end ArcsineCycle
