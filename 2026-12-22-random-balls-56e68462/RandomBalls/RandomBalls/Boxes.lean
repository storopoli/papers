import RandomBalls.Probability

/-!
# The same question for boxes

Let four independent points have a common law whose `d` coordinates are independent and have no
point masses. Then the axis-parallel boxes with opposite corners `X 0, X 1` and `X 2, X 3` meet
with probability `(2/3)^d`. The coordinates may have different laws.
-/

open MeasureTheory ProbabilityTheory Set

namespace RandomBalls

/-- On the line the ball with diameter `ab` is the interval between `a` and `b`. -/
lemma dball_real (a b : ℝ) : dball a b = uIcc a b := by
  rw [dball, uIcc, Real.Icc_eq_closedBall, inf_add_sup, sup_sub_inf_eq_abs_sub, abs_sub_comm,
    midpoint_eq_smul_add, Real.norm_eq_abs, smul_eq_mul, invOf_eq_inv, inv_mul_eq_div]

/-- Two boxes meet iff their projections to every coordinate meet. -/
lemma boxes_meet_iff {κ : Type*} (x : Fin 4 → κ → ℝ) :
    (uIcc (x 0) (x 1) ∩ uIcc (x 2) (x 3)).Nonempty ↔ ∀ k, ¬ Apart (x · k) := by
  simp only [← pi_univ_uIcc, ← pi_inter_distrib, univ_pi_nonempty_iff, Apart, dball_real,
    not_disjoint_iff_nonempty_inter]

/-- **Boxes.** `X i ω k` is the `k`-th coordinate of the `i`-th point. For each `k`, the `k`-th
coordinates of the four points have the same law. -/
theorem prob_boxes_meet {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 4 → Ω → κ → ℝ} (hX : ∀ i k, Measurable (X i · k))
    (hcoord : iIndepFun (fun k ω i => X i ω k) P) (hpts : ∀ k, iIndepFun (fun i ω => X i ω k) P)
    (hid : ∀ k i j, IdentDistrib (X i · k) (X j · k) P P)
    (hat : ∀ k i, NullSingletonClass (P.map (X i · k))) :
    P.real {ω | (uIcc (X 0 ω) (X 1 ω) ∩ uIcc (X 2 ω) (X 3 ω)).Nonempty} =
      (2 / 3) ^ Fintype.card κ := by
  have hA : MeasurableSet {x : Fin 4 → ℝ | Apart x}ᶜ := measurableSet_apart.compl
  have hone (k) : P.real ((fun ω i => X i ω k) ⁻¹' {x | Apart x}ᶜ) = 2 / 3 := by
    have h : P.real ((fun ω i => X i ω k) ⁻¹' {x | Apart x}) = 1 / 3 :=
      (iid_line (hX · k) (hpts k) (hid k) (hat k)).1
    have hm : Measurable fun ω i => X i ω k := by fun_prop
    rw [preimage_compl, probReal_compl_eq_one_sub (hm measurableSet_apart), h]
    norm_num
  have hset : {ω | (uIcc (X 0 ω) (X 1 ω) ∩ uIcc (X 2 ω) (X 3 ω)).Nonempty} =
      ⋂ k ∈ Finset.univ, (fun ω i => X i ω k) ⁻¹' {x | Apart x}ᶜ := by
    ext ω
    simp [boxes_meet_iff (X · ω)]
  rw [hset, Measure.real, hcoord.measure_inter_preimage_eq_mul _ fun _ _ => hA, ENNReal.toReal_prod]
  exact (Finset.prod_congr rfl fun k _ => hone k).trans (Finset.prod_const _)

end RandomBalls
