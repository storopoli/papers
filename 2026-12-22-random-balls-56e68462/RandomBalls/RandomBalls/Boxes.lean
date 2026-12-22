import RandomBalls.Main

/-!
# The same question for boxes

If the coordinates of four random points are independent and have no point masses, the
axis-parallel boxes with opposite corners `X 0, X 1` and `X 2, X 3` meet with probability
`(2/3)^d`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RandomBalls

/-- On the line the ball with diameter `ab` is the interval between `a` and `b`. -/
lemma dball_real (a b : ℝ) : dball a b = uIcc a b := by
  rw [dball, Real.closedBall_eq_Icc, midpoint_eq_smul_add, Real.norm_eq_abs, uIcc,
    smul_eq_mul, invOf_eq_inv]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith), inf_eq_left.2 h, sup_eq_right.2 h]
    congr 1 <;> ring
  · rw [abs_of_nonneg (by linarith), inf_eq_right.2 h, sup_eq_left.2 h]
    congr 1 <;> ring

/-- Two boxes meet iff their projections to every coordinate meet. -/
lemma boxes_meet_iff {κ : Type*} (a b c d : κ → ℝ) :
    (uIcc a b ∩ uIcc c d).Nonempty ↔ ∀ k, ¬ Apart (a k) (b k) (c k) (d k) := by
  rw [← pi_univ_uIcc, ← pi_univ_uIcc, ← pi_inter_distrib, univ_pi_nonempty_iff]
  simp only [Apart, dball_real, not_disjoint_iff_nonempty_inter]

/-- **Boxes.** `X i ω k` is the `k`-th coordinate of the `i`-th point. -/
theorem prob_boxes_meet {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 4 → Ω → κ → ℝ} (hX : ∀ i k, Measurable fun ω => X i ω k)
    (hcoord : iIndepFun (fun k ω i => X i ω k) P)
    (hpts : ∀ k, iIndepFun (fun i ω => X i ω k) P)
    (hid : ∀ k i j, P.map (fun ω => X i ω k) = P.map (fun ω => X j ω k))
    (hat : ∀ k i, NullSingletonClass (P.map fun ω => X i ω k)) :
    P {ω | (uIcc (X 0 ω) (X 1 ω) ∩ uIcc (X 2 ω) (X 3 ω)).Nonempty} =
      (2 / 3) ^ Fintype.card κ := by
  have hone : ∀ k, P ((fun ω i => X i ω k) ⁻¹' (apartSet ℝ)ᶜ) = 2 / 3 := by
    intro k
    have hm : Measurable fun ω i => X i ω k := Measurable.of_eval fun i => hX i k
    have h := (iid_line (fun i => hX i k) (hpts k) (hid k) (hat k)).1
    rw [preimage_compl, prob_compl_eq_one_sub (hm measurableSet_apartSet)]
    change 1 - P {ω | Apart (X 0 ω k) (X 1 ω k) (X 2 ω k) (X 3 ω k)} = _
    rw [h]
    exact ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by simp) (by simp))
      (third_add_two_thirds.symm.trans (add_comm _ _))
  have hset : {ω | (uIcc (X 0 ω) (X 1 ω) ∩ uIcc (X 2 ω) (X 3 ω)).Nonempty} =
      ⋂ k ∈ (Finset.univ : Finset κ), (fun ω i => X i ω k) ⁻¹' (apartSet ℝ)ᶜ := by
    ext ω
    simp [boxes_meet_iff, apartSet]
  rw [hset, hcoord.measure_inter_preimage_eq_mul Finset.univ
    (fun k _ => measurableSet_apartSet.compl)]
  rw [Finset.prod_congr rfl fun k _ => hone k, Finset.prod_const, Finset.card_univ]

end RandomBalls
