import ArcsineCycle.Basic

/-!
# The cycle for every `n`: a truncation lemma and a refined form of the statement

Theorem 5 of the paper (the cycle for every `n ≥ 3`) is **not** proved here.  The paper proves it
with a computation that is not formalised.  This file contains parts of the search for a
combinatorial proof in `notes/conjecture-5-attempt.typ` that are theorems.

* **Truncation.**  If the walk ends at a height `≤ 0`, removing the last toss changes neither
  `P⁺` nor `T⁺` (`Ppos_concat_of_finalH_nonpos`, `Tmax_concat_of_finalH_nonpos`).  So the
  game between Alice and Bob is decided at the last time the walk is positive.
* **Straddling identity.**  For two statistics `X`, `Y` with the same distribution on a finite
  list of outcomes, and every level `v`,
  `#{Y = v < X} + #{Y < v < X} = #{X = v < Y} + #{X < v < Y}` (`straddle_identity`).
  Hence "among the games in which the smaller score is `v`, `X` wins at least as often as it
  loses" is the same statement as "at least as many losses as wins of `X` jump over `v`".
* **Refined conjecture.**  `RefinedAB n` and `RefinedBC n` say that this holds for every level
  `v`, for Alice against Bob and for Bob against Carol.  Summing over `v` gives the two
  inequalities of Theorem 5 in weak form (`AB_ge_BA_of_refined`, `BC_ge_CB_of_refined`).
  The refined statements are checked exhaustively for small `n` at the end of the file.
-/

namespace ArcsineCycle

/-! ## Truncation -/

/-- The final height `S_n` of the walk. -/
def finalH (w : List Bool) : Int := w.foldl (fun s b => s + if b then 1 else -1) 0

theorem heights_concat (w : List Bool) (b : Bool) :
    heights (w ++ [b]) = heights w ++ [finalH (w ++ [b])] := by
  simp [heights, finalH, List.scanl_append, List.foldl_append]

theorem after_concat (w : List Bool) (b : Bool) :
    after (w ++ [b]) = after w ++ [finalH (w ++ [b])] := by
  have h := heights_concat w b
  rw [heights_eq_cons, heights_eq_cons] at h
  simpa using h

private theorem zero_le_foldl_max (l : List Int) : (0 : Int) ≤ l.foldl max 0 := by
  have h : ∀ (l : List Int) (a : Int), a ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => intro a; exact le_trans (le_max_left a x) (ih (max a x))
  exact h l 0

theorem maxH_nonneg (w : List Bool) : 0 ≤ maxH w := zero_le_foldl_max _

theorem maxH_concat_of_finalH_nonpos (w : List Bool) (b : Bool) (h : finalH (w ++ [b]) ≤ 0) :
    maxH (w ++ [b]) = maxH w := by
  unfold maxH
  rw [heights_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  exact max_eq_left (le_trans h (zero_le_foldl_max _))

/-- **Truncation, Alice.**  A last toss that leaves the walk at a height `≤ 0` does not change
the number of positive times. -/
theorem Ppos_concat_of_finalH_nonpos (w : List Bool) (b : Bool) (h : finalH (w ++ [b]) ≤ 0) :
    Ppos (w ++ [b]) = Ppos w := by
  unfold Ppos
  rw [after_concat, List.countP_append]
  have : ¬ (0 < finalH (w ++ [b])) := not_lt.mpr h
  simp [this]

/-- **Truncation, Bob.**  A last toss that leaves the walk at a height `≤ 0` does not change
the time of the first maximum. -/
theorem Tmax_concat_of_finalH_nonpos (w : List Bool) (b : Bool) (h : finalH (w ++ [b]) ≤ 0) :
    Tmax (w ++ [b]) = Tmax w := by
  unfold Tmax
  rw [maxH_concat_of_finalH_nonpos w b h, heights_concat]
  exact List.idxOf_append_of_mem (maxH_mem w)

/-- Truncation for the game between Alice and Bob: the outcome is unchanged. -/
theorem alice_bob_concat_of_finalH_nonpos (w : List Bool) (b : Bool)
    (h : finalH (w ++ [b]) ≤ 0) :
    (Tmax (w ++ [b]) < Ppos (w ++ [b]) ↔ Tmax w < Ppos w)
      ∧ (Ppos (w ++ [b]) < Tmax (w ++ [b]) ↔ Ppos w < Tmax w) := by
  rw [Ppos_concat_of_finalH_nonpos w b h, Tmax_concat_of_finalH_nonpos w b h]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ## The straddling identity -/

section Straddle

variable {α : Type*}

private theorem countP_tri (l : List α) (p : α → Bool) (Y : α → Nat) (v : Nat) :
    l.countP p = l.countP (fun a => p a && decide (Y a < v))
      + l.countP (fun a => p a && decide (Y a = v))
      + l.countP (fun a => p a && decide (v < Y a)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, ih]
    rcases lt_trichotomy (Y a) v with h | h | h
    · have h1 : ¬ Y a = v := by omega
      have h2 : ¬ v < Y a := by omega
      cases hp : p a with
      | false => simp
      | true => simp [h, h1, h2]; omega
    · have h2 : ¬ v < Y a := by omega
      cases hp : p a with
      | false => simp
      | true => simp [h]; omega
    · have h1 : ¬ Y a < v := by omega
      have h2 : ¬ Y a = v := by omega
      cases hp : p a with
      | false => simp
      | true => simp [h, h1, h2]; omega

private theorem countP_lt_succ (l : List α) (X : α → Nat) (v : Nat) :
    l.countP (fun a => decide (X a < v + 1))
      = l.countP (fun a => decide (X a < v)) + l.countP (fun a => decide (X a = v)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, ih]
    rcases lt_trichotomy (X a) v with h | h | h
    · have h1 : X a < v + 1 := by omega
      have h2 : ¬ X a = v := by omega
      simp [h, h1, h2]; omega
    · simp [h]; omega
    · have h1 : ¬ X a < v + 1 := by omega
      have h2 : ¬ X a < v := by omega
      have h3 : ¬ X a = v := by omega
      simp [h1, h2, h3]

/-- Statistics with the same distribution have the same distribution function. -/
theorem countP_lt_eq_of_same_law (l : List α) (X Y : α → Nat)
    (h : ∀ c, l.countP (fun a => decide (X a = c)) = l.countP (fun a => decide (Y a = c)))
    (v : Nat) :
    l.countP (fun a => decide (X a < v)) = l.countP (fun a => decide (Y a < v)) := by
  induction v with
  | zero => simp
  | succ v ih => rw [countP_lt_succ, countP_lt_succ, ih, h v]

/-- **Straddling identity.**  If `X` and `Y` have the same distribution, then for every level
`v` the surplus of `{Y = v < X}` over `{X = v < Y}` equals the surplus of `{X < v < Y}` over
`{Y < v < X}`. -/
theorem straddle_identity (l : List α) (X Y : α → Nat)
    (h : ∀ c, l.countP (fun a => decide (X a = c)) = l.countP (fun a => decide (Y a = c)))
    (v : Nat) :
    l.countP (fun a => decide (Y a = v) && decide (v < X a))
        + l.countP (fun a => decide (Y a < v) && decide (v < X a))
      = l.countP (fun a => decide (X a = v) && decide (v < Y a))
        + l.countP (fun a => decide (X a < v) && decide (v < Y a)) := by
  have hlt := countP_lt_eq_of_same_law l X Y h v
  have heq := h v
  -- split the four marginal events according to the position of the other statistic
  have a1 := countP_tri l (fun a => decide (X a = v)) Y v
  have a2 := countP_tri l (fun a => decide (Y a = v)) X v
  have a3 := countP_tri l (fun a => decide (X a < v)) Y v
  have a4 := countP_tri l (fun a => decide (Y a < v)) X v
  -- the cells that occur twice, written in a common form
  have c1 : l.countP (fun a => decide (X a = v) && decide (Y a = v))
      = l.countP (fun a => decide (Y a = v) && decide (X a = v)) :=
    List.countP_congr (fun a _ => by simp [and_comm])
  have c2 : l.countP (fun a => decide (X a < v) && decide (Y a < v))
      = l.countP (fun a => decide (Y a < v) && decide (X a < v)) :=
    List.countP_congr (fun a _ => by simp [and_comm])
  have c3 : l.countP (fun a => decide (X a = v) && decide (Y a < v))
      = l.countP (fun a => decide (Y a < v) && decide (X a = v)) :=
    List.countP_congr (fun a _ => by simp [and_comm])
  have c4 : l.countP (fun a => decide (Y a = v) && decide (X a < v))
      = l.countP (fun a => decide (X a < v) && decide (Y a = v)) :=
    List.countP_congr (fun a _ => by simp [and_comm])
  omega

end Straddle

/-! ## The refined conjecture -/

/-- Number of sequences of `n` tosses with `T⁺ = v < P⁺`: Alice wins and the smaller score
is `v`. -/
abbrev winAB (n v : Nat) : Nat := count n (fun w => decide (Tmax w = v) && decide (v < Ppos w))
/-- Number of sequences with `P⁺ = v < T⁺`: Bob wins and the smaller score is `v`. -/
abbrev lossAB (n v : Nat) : Nat := count n (fun w => decide (Ppos w = v) && decide (v < Tmax w))
/-- Number of sequences with `P⁻ = v < T⁺`: Bob beats Carol and the smaller score is `v`. -/
abbrev winBC (n v : Nat) : Nat := count n (fun w => decide (Pneg w = v) && decide (v < Tmax w))
/-- Number of sequences with `T⁺ = v < P⁻`: Carol beats Bob and the smaller score is `v`. -/
abbrev lossBC (n v : Nat) : Nat := count n (fun w => decide (Tmax w = v) && decide (v < Pneg w))

/-- The refined conjecture for Alice against Bob: among the sequences whose smaller score is
`v`, Alice wins at least as often as Bob, for every `v`. -/
abbrev RefinedAB (n : Nat) : Prop := ∀ v ∈ List.range (n + 1), lossAB n v ≤ winAB n v

/-- The refined conjecture for Bob against Carol. -/
abbrev RefinedBC (n : Nat) : Prop := ∀ v ∈ List.range (n + 1), lossBC n v ≤ winBC n v

private theorem sum_ite_range (N c : Nat) (h : c < N) :
    ((List.range N).map (fun v => if c = v then 1 else 0)).sum = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hc : c = N
    · subst hc
      have : ((List.range c).map (fun v => if c = v then 1 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        have : ¬ c = v := by omega
        simp [this]
      simp [this]
    · have := ih (by omega)
      simp [this, hc]

/-- A count over all sequences splits according to the value of a statistic that is less
than `N`. -/
private theorem countP_eq_sum_range (l : List (List Bool)) (p : List Bool → Bool)
    (Y : List Bool → Nat) (N : Nat) (hY : ∀ w ∈ l, p w = true → Y w < N) :
    l.countP p = ((List.range N).map
      (fun v => l.countP (fun w => decide (Y w = v) && p w))).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun w hw => hY w (List.mem_cons_of_mem _ hw))
    simp only [List.countP_cons]
    have hsplit : ((List.range N).map (fun v =>
          List.countP (fun w => decide (Y w = v) && p w) as
            + if (decide (Y a = v) && p a) = true then 1 else 0)).sum
        = ((List.range N).map (fun v => List.countP (fun w => decide (Y w = v) && p w) as)).sum
          + ((List.range N).map (fun v => if (decide (Y a = v) && p a) = true then 1 else 0)).sum :=
      List.sum_map_add
    rw [hsplit, ← ih']
    congr 1
    cases hp : p a with
    | false => simp
    | true =>
      have hlt := hY a List.mem_cons_self hp
      have h1 := sum_ite_range N (Y a) hlt
      simpa using h1.symm

/-- Summing the refined counts over the level `v` gives the number of wins of Alice. -/
theorem sum_winAB (n : Nat) :
    count n (fun w => decide (Tmax w < Ppos w))
      = ((List.range (n + 1)).map (winAB n)).sum := by
  unfold winAB count
  rw [countP_eq_sum_range (allPaths n) (fun w => decide (Tmax w < Ppos w)) Tmax (n + 1)]
  · congr 1
    apply List.map_congr_left
    intro v _
    apply List.countP_congr
    intro w _
    by_cases h : Tmax w = v
    · subst h; simp
    · simp [h]
  · intro w hw _
    have := Tmax_le w
    rw [(mem_allPaths n w).mp hw] at this
    omega

/-- Summing the refined counts over the level `v` gives the number of wins of Bob over Alice. -/
theorem sum_lossAB (n : Nat) :
    count n (fun w => decide (Ppos w < Tmax w))
      = ((List.range (n + 1)).map (lossAB n)).sum := by
  unfold lossAB count
  rw [countP_eq_sum_range (allPaths n) (fun w => decide (Ppos w < Tmax w)) Ppos (n + 1)]
  · congr 1
    apply List.map_congr_left
    intro v _
    apply List.countP_congr
    intro w _
    by_cases h : Ppos w = v
    · subst h; simp
    · simp [h]
  · intro w hw _
    have := Ppos_le w
    rw [(mem_allPaths n w).mp hw] at this
    omega

/-- Summing the refined counts over the level `v` gives the number of wins of Bob over Carol. -/
theorem sum_winBC (n : Nat) :
    count n (fun w => decide (Pneg w < Tmax w))
      = ((List.range (n + 1)).map (winBC n)).sum := by
  unfold winBC count
  rw [countP_eq_sum_range (allPaths n) (fun w => decide (Pneg w < Tmax w)) Pneg (n + 1)]
  · congr 1
    apply List.map_congr_left
    intro v _
    apply List.countP_congr
    intro w _
    by_cases h : Pneg w = v
    · subst h; simp
    · simp [h]
  · intro w hw _
    have := Pneg_le w
    rw [(mem_allPaths n w).mp hw] at this
    omega

/-- Summing the refined counts over the level `v` gives the number of wins of Carol over Bob. -/
theorem sum_lossBC (n : Nat) :
    count n (fun w => decide (Tmax w < Pneg w))
      = ((List.range (n + 1)).map (lossBC n)).sum := by
  unfold lossBC count
  rw [countP_eq_sum_range (allPaths n) (fun w => decide (Tmax w < Pneg w)) Tmax (n + 1)]
  · congr 1
    apply List.map_congr_left
    intro v _
    apply List.countP_congr
    intro w _
    by_cases h : Tmax w = v
    · subst h; simp
    · simp [h]
  · intro w hw _
    have := Tmax_le w
    rw [(mem_allPaths n w).mp hw] at this
    omega

private theorem sum_map_le_sum_map (l : List Nat) (f g : Nat → Nat) (h : ∀ v ∈ l, f v ≤ g v) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    omega

/-- The refined conjecture implies that Alice does not lose to Bob, for every `n`. -/
theorem AB_ge_BA_of_refined (n : Nat) (h : RefinedAB n) :
    count n (fun w => decide (Ppos w < Tmax w)) ≤ count n (fun w => decide (Tmax w < Ppos w)) := by
  rw [sum_winAB, sum_lossAB]
  exact sum_map_le_sum_map _ _ _ h

/-- The refined conjecture implies that Bob does not lose to Carol, for every `n`. -/
theorem BC_ge_CB_of_refined (n : Nat) (h : RefinedBC n) :
    count n (fun w => decide (Tmax w < Pneg w)) ≤ count n (fun w => decide (Pneg w < Tmax w)) := by
  rw [sum_winBC, sum_lossBC]
  exact sum_map_le_sum_map _ _ _ h

/-- The refined conjecture in its "straddling" form, Alice against Bob.  If `P⁺` and `T⁺` have
the same distribution for sequences of length `n` (Proposition 1), then for every level `v`
the surplus of Alice's wins over her losses among the sequences with smaller score `v` equals
the surplus of losses over wins among the sequences whose two scores lie strictly on
opposite sides of `v`. -/
theorem straddle_AB (n : Nat)
    (h : ∀ c, count n (fun w => decide (Ppos w = c)) = count n (fun w => decide (Tmax w = c)))
    (v : Nat) :
    winAB n v + count n (fun w => decide (Tmax w < v) && decide (v < Ppos w))
      = lossAB n v + count n (fun w => decide (Ppos w < v) && decide (v < Tmax w)) :=
  straddle_identity (allPaths n) Ppos Tmax h v

/-! ## Refinement by the final height, and symmetry under a strong drift -/

/-- The number of heads; the final height is `2 * heads w - n`. -/
def heads (w : List Bool) : Nat := w.count true

/-- Number of sequences with `k` heads, `P⁺ = p` and `T⁺ = t`. -/
abbrev jointAB (n k p t : Nat) : Nat :=
  count n (fun w => decide (heads w = k) && decide (Ppos w = p) && decide (Tmax w = t))

/-- The refined conjecture for Alice against Bob within every class of sequences with a given
number of heads, that is, with a given final height. -/
abbrev RefinedABHeads (n : Nat) : Prop :=
  ∀ k ∈ List.range (n + 1), ∀ v ∈ List.range (n + 1),
    count n (fun w => decide (heads w = k) && decide (Ppos w = v) && decide (v < Tmax w))
      ≤ count n (fun w => decide (heads w = k) && decide (Tmax w = v) && decide (v < Ppos w))

/-- If the final height `s = 2k - n` satisfies `3s > n`, that is `3k > 2n`, the joint law of
`(P⁺, T⁺)` among the sequences with `k` heads is symmetric.  The notes prove this for every
`n` by an involution; here it is only checked for small `n`. -/
abbrev DriftSymmetric (n : Nat) : Prop :=
  ∀ k ∈ List.range (n + 1), 2 * n < 3 * k →
    ∀ p ∈ List.range (n + 1), ∀ t ∈ List.range (n + 1), jointAB n k p t = jointAB n k t p

/-! ## Exhaustive checks -/

/-- Kernel-checked: the refined conjecture for `n ≤ 8`. -/
theorem refined_kernel : ∀ n ∈ List.range 9, RefinedAB n ∧ RefinedBC n := by decide +kernel

set_option trustEvalAsAxioms true in
/-- Compiled evaluation: the refined conjecture for `9 ≤ n ≤ 16`. -/
theorem refined_native : ∀ n ∈ List.range' 9 8, RefinedAB n ∧ RefinedBC n := by native_decide

/-- The refined conjecture for every `n ≤ 16`. -/
theorem refined (n : Nat) (h16 : n ≤ 16) : RefinedAB n ∧ RefinedBC n := by
  by_cases h : n ≤ 8
  · exact refined_kernel n (by simp; omega)
  · exact refined_native n (by rw [List.mem_range'_1]; omega)

set_option trustEvalAsAxioms true in
/-- Compiled evaluation: the refined conjecture for Alice against Bob holds within every class
of sequences with a given final height, for `n ≤ 13`. -/
theorem refinedHeads_native : ∀ n ∈ List.range 14, RefinedABHeads n := by native_decide

set_option trustEvalAsAxioms true in
/-- Compiled evaluation: the symmetry of the joint law under a strong drift, for `n ≤ 12`. -/
theorem driftSymmetric_native : ∀ n ∈ List.range 13, DriftSymmetric n := by native_decide

end ArcsineCycle
