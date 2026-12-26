import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Support
import RandomBalls.Probability

/-!
# When is `1/3` attained?

For independent points with a common law in a Euclidean space, each of the bounds for disjoint and
for nested balls is attained exactly when the law has no atoms and is carried by a line.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace RandomBalls

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `a` lies strictly inside the ball on `cd` but not on the segment, then none of the pairings
of `a, a, c, d` is disjoint, with strict inequality. -/
lemma lt_of_inner_neg {a c d : E} (h : ⟪a - c, a - d⟫ < 0) (hw : ¬ Wbtw ℝ c a d) (i : Fin 3) :
    let x := ![a, a, c, d] ∘ pairing i
    gap x < ‖x 0 - x 1‖ + ‖x 2 - x 3‖ := by
  have h1 : ‖a + a - (c + d)‖ < ‖d - c‖ := by
    rw [show a + a - (c + d) = (a - c) + (a - d) by abel, show d - c = (a - c) - (a - d) by abel,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_sub_sq_real (a - c)]
    linarith
  have h2 : ‖c - d‖ < ‖c - a‖ + ‖a - d‖ := by
    simpa only [dist_eq_norm] using (dist_triangle c a d).lt_of_ne
      fun h => hw (dist_add_dist_eq_iff.1 h.symm)
  have h3 : a + d - (c + a) = d - c := by abel
  rw [norm_sub_rev] at h2
  fin_cases i <;> simp [gap, pairing, Equiv.swap_apply_def, h3] <;>
    linarith [norm_sub_rev a c, norm_sub_rev c d]

/-- If `a` lies strictly outside the ball on `cd` and the points are not on a line, then none of
the pairings of `a, a, c, d` is nested, with strict inequality. -/
lemma lt_of_inner_pos {a c d : E} (h : 0 < ⟪a - c, a - d⟫) (h1 : ¬ Wbtw ℝ a c d)
    (h2 : ¬ Wbtw ℝ a d c) (i : Fin 3) :
    let x := ![a, a, c, d] ∘ pairing i
    |‖x 0 - x 1‖ - ‖x 2 - x 3‖| < gap x := by
  have h0 : ‖d - c‖ < ‖a + a - (c + d)‖ := by
    rw [show a + a - (c + d) = (a - c) + (a - d) by abel, show d - c = (a - c) - (a - d) by abel,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_sub_sq_real (a - c)]
    linarith
  have h1 : ‖a - d‖ < ‖a - c‖ + ‖c - d‖ := by
    simpa only [dist_eq_norm] using (dist_triangle a c d).lt_of_ne
      fun h => h1 (dist_add_dist_eq_iff.1 h.symm)
  have h2 : ‖a - c‖ < ‖a - d‖ + ‖d - c‖ := by
    simpa only [dist_eq_norm] using (dist_triangle a d c).lt_of_ne
      fun h => h2 (dist_add_dist_eq_iff.1 h.symm)
  have h3 : a + d - (c + a) = d - c := by abel
  have := norm_sub_rev a c
  have := norm_sub_rev c d
  fin_cases i <;> simp [gap, pairing, Equiv.swap_apply_def, h3]
  · linarith
  all_goals rw [abs_lt]; constructor <;> linarith

/-- A set that is not on a line has a point off any given line. -/
lemma exists_notMem_line {S : Set E} (hS : ¬ Collinear ℝ S) (a b : E) :
    ∃ q ∈ S, q ∉ line[ℝ, a, b] := by
  by_contra! h
  refine hS (Collinear.subset h ((collinear_iff_exists_forall_eq_smul_vadd _).2
    ⟨a, b - a, fun q hq => ?_⟩))
  obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.1 (show (q - a) +ᵥ a ∈ line[ℝ, a, b] by simpa)
  exact ⟨r, by rw [← vsub_eq_sub b a, hr]; simp⟩

/-- A set that is not on a line has a triangle with an acute angle at the first point. -/
lemma exists_acute {S : Set E} (hS : ¬ Collinear ℝ S) : ∃ a ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    0 < ⟪a - c, a - d⟫ ∧ ¬ Wbtw ℝ a c d ∧ ¬ Wbtw ℝ a d c := by
  obtain ⟨a, ha, -⟩ := exists_notMem_line hS 0 0
  obtain ⟨b, hb, hab⟩ := exists_notMem_line hS a a
  obtain ⟨q, hq, hql⟩ := exists_notMem_line hS a b
  have hne : a ≠ b := by rintro rfl; exact hab (left_mem_affineSpan_pair ℝ _ _)
  by_cases h : 0 < ⟪a - b, a - q⟫
  · exact ⟨a, ha, b, hb, q, hq, h, fun h => hql (h.right_mem_affineSpan_of_left_ne hne),
      fun h => hql h.mem_affineSpan⟩
  · refine ⟨b, hb, a, ha, q, hq, ?_, fun h => hql ?_, fun h => hql h.symm.mem_affineSpan⟩
    · have : ⟪b - a, b - q⟫ = ‖b - a‖ ^ 2 - ⟪a - b, a - q⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← neg_sub b a, inner_neg_left, sub_neg_eq_add,
          ← inner_add_right]
        congr 1; abel
      have := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
      nlinarith
    · rw [Set.pair_comm]; exact h.right_mem_affineSpan_of_left_ne hne.symm

/-- **Obtuse angles.** In finite dimension, a set that is not on a line and has an accumulation
point in it has a triangle with an obtuse angle at the first point. -/
lemma exists_obtuse [FiniteDimensional ℝ E] {S : Set E} (hS : ¬ Collinear ℝ S) {p : E} (hp : p ∈ S)
    (hacc : AccPt p (𝓟 S)) : ∃ a ∈ S, ∃ c ∈ S, ∃ d ∈ S, ⟪a - c, a - d⟫ < 0 ∧ ¬ Wbtw ℝ c a d := by
  by_contra! H
  -- close to `p` there are points of `S` in nearly the same direction from `p`
  have : (𝓝[≠] p ⊓ 𝓟 S).NeBot := hacc
  obtain ⟨u, -, hu⟩ := (isCompact_closedBall (0 : E) 1).exists_mapClusterPt_of_frequently
    (l := 𝓝[≠] p ⊓ 𝓟 S) (f := fun y => ‖y - p‖⁻¹ • (y - p)) (.of_forall fun y => by
      simpa [norm_smul] using inv_mul_le_one)
  have near (δ : ℝ) (hδ : 0 < δ) : ∃ y ∈ S, y ≠ p ∧ ‖y - p‖ < δ ∧
      ‖‖y - p‖⁻¹ • (y - p) - u‖ < 1 / 4 := by
    have h1 := hu.frequently (ball_mem_nhds u (by norm_num : (0 : ℝ) < 1 / 4))
    have h2 : ∀ᶠ y in 𝓝[≠] p ⊓ 𝓟 S, y ∈ S ∧ y ≠ p ∧ y ∈ ball p δ :=
      inter_mem (mem_inf_of_right (mem_principal_self S)) (mem_inf_of_left
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds p hδ))))
    obtain ⟨y, hy, hyS, hyp, hyd⟩ := (h1.and_eventually h2).exists
    exact ⟨y, hyS, hyp, by simpa [dist_eq_norm] using hyd, by simpa [dist_eq_norm] using hy⟩
  -- if `z` is much closer to `p` than `y`, then it lies between `p` and `y`
  have step {y z : E} (hy : y ∈ S) (hz : z ∈ S) (hyp : y ≠ p) (hzp : z ≠ p)
      (hyu : ‖‖y - p‖⁻¹ • (y - p) - u‖ < 1 / 4) (hzu : ‖‖z - p‖⁻¹ • (z - p) - u‖ < 1 / 4)
      (hl : ‖z - p‖ < ‖y - p‖ / 2) : ∃ t ∈ Ioo (0 : ℝ) 1, z - p = t • (y - p) := by
    have hy0 := norm_pos_iff.2 (sub_ne_zero.2 hyp)
    have hz0 := norm_pos_iff.2 (sub_ne_zero.2 hzp)
    have h1 : ‖‖z - p‖⁻¹ • (z - p) - ‖y - p‖⁻¹ • (y - p)‖ < 1 / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub (‖z - p‖⁻¹ • (z - p)) u (‖y - p‖⁻¹ • (y - p))
      rw [norm_sub_rev u] at this
      linarith
    have h2 : ‖z - p‖ * ‖y - p‖ / 2 < ⟪z - p, y - p⟫ := by
      have h3 := norm_sub_sq_real (‖z - p‖⁻¹ • (z - p)) (‖y - p‖⁻¹ • (y - p))
      have h4 (w : E) (hw : 0 < ‖w‖) : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw.ne']
      rw [h4 _ hz0, h4 _ hy0, real_inner_smul_left, real_inner_smul_right] at h3
      have h5 : 1 / 2 < ‖z - p‖⁻¹ * (‖y - p‖⁻¹ * ⟪z - p, y - p⟫) := by
        nlinarith [norm_nonneg (‖z - p‖⁻¹ • (z - p) - ‖y - p‖⁻¹ • (y - p))]
      rw [← mul_assoc, ← mul_inv, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h5
      linarith
    have h3 : ⟪z - p, z - y⟫ < 0 := by
      rw [← sub_sub_sub_cancel_right z y p, inner_sub_right, real_inner_self_eq_norm_sq]
      nlinarith
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := H z hz p hp y hy h3
    have e : AffineMap.lineMap p y t - p = t • (y - p) := by simp [AffineMap.lineMap_apply]
    refine ⟨t, ⟨ht0.lt_of_ne ?_, ht1.lt_of_ne ?_⟩, e⟩
    · rintro rfl; simp at hzp
    · rintro rfl; simp at hl; linarith
  obtain ⟨x, hx, hxp, -, hxu⟩ := near 1 one_pos
  obtain ⟨y, hy, hyp, hyl, hyu⟩ := near (‖x - p‖ / 2) (by simpa [sub_eq_zero] using hxp)
  obtain ⟨z, hz, hzp, hzl, hzu⟩ := near (‖y - p‖ / 2) (by simpa [sub_eq_zero] using hyp)
  obtain ⟨t, ⟨ht0, ht1⟩, hyt⟩ := step hx hy hxp hyp hxu hyu hyl
  obtain ⟨s, ⟨hs0, hs1⟩, hzs⟩ := step hy hz hyp hzp hyu hzu hzl
  -- a point `q` off the line would have its foot between `p` and `z`, and between `y` and `x`
  obtain ⟨q, hq, hql⟩ := exists_notMem_line hS p x
  have hyL : y ∈ line[ℝ, p, x] := by
    simpa [← hyt] using smul_vsub_vadd_mem_affineSpan_pair t p x
  have hzL : z ∈ line[ℝ, p, x] := by
    simpa [mul_smul, ← hyt, ← hzs] using smul_vsub_vadd_mem_affineSpan_pair (s * t) p x
  have h1 : 0 ≤ ⟪z - p, z - q⟫ := not_lt.1 fun h => hql <|
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ _ _) hzL
      ((H z hz p hp q hq h).right_mem_affineSpan_of_left_ne hzp.symm)
  have hyx : x ≠ y := by rintro rfl; linarith [norm_nonneg (x - p)]
  have h2 : 0 ≤ ⟪y - x, y - q⟫ := not_lt.1 fun h => hql <|
    affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ _ _) hyL
      ((H y hy x hx q hq h).right_mem_affineSpan_of_left_ne hyx)
  have hw := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  rw [← sub_sub_sub_cancel_right z q p, hzs, hyt, smul_smul, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  rw [← sub_sub_sub_cancel_right y x p, ← sub_sub_sub_cancel_right y q p, hyt,
    show t • (x - p) - (x - p) = (t - 1) • (x - p) by module, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h3 : ⟪x - p, q - p⟫ ≤ s * t * ‖x - p‖ ^ 2 := by
    have : 0 < s * t := by positivity
    nlinarith
  have h4 : t * ‖x - p‖ ^ 2 ≤ ⟪x - p, q - p⟫ := by nlinarith
  have : 0 < t * ‖x - p‖ ^ 2 := by positivity
  nlinarith
end Geometry
section Laws

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace E]
  {X : Fin 4 → Ω → E}

/-- What holds almost surely for independent points holds somewhere in every box of positive
probability. -/
lemma exists_mem_box (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) {Q : (Fin 4 → E) → Prop} (hQ : ∀ᵐ ω ∂P, Q (X · ω))
    {s : Fin 4 → Set E} (hs : ∀ i, MeasurableSet (s i)) (h : ∀ i, 0 < P.map (X 0) (s i)) :
    ∃ x, (∀ i, x i ∈ s i) ∧ Q x := by
  have hpos : 0 < P (⋂ i ∈ Finset.univ, X i ⁻¹' s i) := by
    rw [hind.measure_inter_preimage_eq_mul Finset.univ fun i _ => hs i,
      CanonicallyOrderedAdd.prod_pos]
    intro i _
    rw [← Measure.map_apply (hX i) (hs i), (hid i 0).map_eq]
    exact h i
  obtain ⟨ω, hω, hQω⟩ := (frequently_ae_iff.2 hpos.ne').and_eventually hQ |>.exists
  exact ⟨_, by simpa using hω, hQω⟩

variable [NormedAddCommGroup E] [BorelSpace E]

/-- The same for open conditions and points of the support. -/
lemma exists_near_support (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) {Q : (Fin 4 → E) → Prop} (hQ : ∀ᵐ ω ∂P, Q (X · ω))
    {U : Set (Fin 4 → E)} (hU : IsOpen U) {y : Fin 4 → E} (hy : y ∈ U)
    (h : ∀ i, y i ∈ (P.map (X 0)).support) : ∃ x ∈ U, Q x := by
  obtain ⟨s, hs, hsU⟩ := isOpen_pi_iff'.1 hU y hy
  obtain ⟨x, hx, hQx⟩ := exists_mem_box hX hind hid hQ (fun i => (hs i).1.measurableSet)
    fun i => (Measure.mem_support_iff_forall _).1 (h i) _ ((hs i).1.mem_nhds (hs i).2)
  exact ⟨x, hsU fun i _ => hx i, hQx⟩

/-- If almost surely some pairing has a property that fails for four equal points, then the law has
no atoms. -/
lemma noAtoms_of_ae (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) {A : (Fin 4 → E) → Prop}
    (hA : ∀ p, ¬ A fun _ => p) (h : ∀ᵐ ω ∂P, ∃ i, A ((X · ω) ∘ pairing i)) :
    NullSingletonClass (P.map (X 0)) := by
  refine ⟨fun p => by_contra fun hp => ?_⟩
  obtain ⟨x, hx, i, hi⟩ := exists_mem_box hX hind hid
    (Q := fun x => ∃ i, A (x ∘ pairing i)) h (s := fun _ => {p})
    (fun _ => measurableSet_singleton p) fun _ => pos_iff_ne_zero.2 hp
  exact hA p (by convert hi with j; exact (hx _).symm)

variable [SecondCountableTopology E]

omit [BorelSpace E] in
/-- The support of a law without atoms has no isolated points. -/
lemma accPt_support {μ : Measure E} [NullSingletonClass μ] {p : E} (hp : p ∈ μ.support) :
    AccPt p (𝓟 μ.support) := by
  refine accPt_iff_nhds.2 fun U hU => ?_
  have h : 0 < μ (U \ {p}) := by
    rw [measure_sdiff_null (measure_singleton p)]
    exact (Measure.mem_support_iff_forall p).1 hp U hU
  obtain ⟨y, hy, hys⟩ := Measure.nonempty_inter_support_of_pos h
  exact ⟨y, ⟨hy.1, hys⟩, hy.2⟩

variable [NormedSpace ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Putting real numbers on a line in `E` does not change the type of a pairing. -/
lemma apart_line [Nontrivial E] (p : E) {v : E} (hv : v ≠ 0) (y : Fin 4 → ℝ) :
    (Apart (fun i => p + y i • v) ↔ Apart y) ∧ (Nested (fun i => p + y i • v) ↔ Nested y) := by
  have h1 (i j) : ‖p + y i • v - (p + y j • v)‖ = ‖y i - y j‖ * ‖v‖ := by
    rw [← norm_smul]; congr 1; module
  have h2 : gap (fun i => p + y i • v) = gap y * ‖v‖ := by
    rw [gap, gap, ← norm_smul]; congr 1; module
  have hv := norm_pos_iff.2 hv
  simp only [apart_iff, nested_iff, h1, h2, ← add_mul, ← sub_mul, abs_mul, abs_norm]
  exact ⟨mul_lt_mul_iff_left₀ hv, mul_lt_mul_iff_left₀ hv⟩

/-- On a line without atoms both probabilities are `1/3`. -/
lemma line_eq [IsProbabilityMeasure P] [Nontrivial E] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i j, IdentDistrib (X i) (X j) P P)
    (hat : NullSingletonClass (P.map (X 0))) (hl : Collinear ℝ (P.map (X 0)).support) :
    P.real {ω | Apart (X · ω)} = 1 / 3 ∧ P.real {ω | Nested (X · ω)} = 1 / 3 := by
  have : IsProbabilityMeasure (P.map (X 0)) := ⟨by simp [Measure.map_apply (hX 0) .univ]⟩
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hl
  have hs : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ (P.map (X 0)).support := ae_all_iff.2 fun i =>
    ae_of_ae_map (hX i).aemeasurable ((hid i 0).map_eq ▸ Measure.support_mem_ae)
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hxp⟩ := ((show ∀ᵐ x ∂P.map (X 0), x ∈ (P.map (X 0)).support from
      Measure.support_mem_ae).and (Measure.ae_ne _ p)).exists
    obtain ⟨r, hr⟩ := hv x hx
    simp [hr] at hxp
  -- a coordinate on the line
  obtain ⟨φ, hφ⟩ : ∃ φ : E →L[ℝ] ℝ, φ v = 1 := by
    obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ v (by simpa using hv0)
    exact ⟨‖v‖⁻¹ • φ, by simp [hφ, hv0]⟩
  have hφm : Measurable fun x => φ (x - p) := by fun_prop
  have hline : ∀ x ∈ (P.map (X 0)).support, x = p + φ (x - p) • v := fun x hx => by
    obtain ⟨r, rfl⟩ := hv x hx
    simp [hφ, add_comm]
  have hY := iid_line (X := fun i ω => φ (X i ω - p)) (P := P) (fun i => hφm.comp (hX i))
    (hind.comp _ fun _ => hφm) (fun i j => (hid i j).comp hφm) fun i => ⟨fun t => ?_⟩
  · have hc : ∀ᵐ ω ∂P, (Apart (X · ω) ↔ Apart fun i => φ (X i ω - p)) ∧
        (Nested (X · ω) ↔ Nested fun i => φ (X i ω - p)) := hs.mono fun ω hω => by
      have := apart_line p hv0 fun i => φ (X i ω - p)
      rwa [← funext fun i => hline _ (hω i)] at this
    rw [measureReal_congr (t := {ω | Apart fun i => φ (X i ω - p)}) (hc.mono fun ω hω => hω.1),
      measureReal_congr (s := {ω | Nested (X · ω)}) (t := {ω | Nested fun i => φ (X i ω - p)})
        (hc.mono fun ω hω => hω.2)]
    exact ⟨hY.1, hY.2.1⟩
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
    have h0 : P (X i ⁻¹' {p + t • v}) = 0 := by
      rw [← Measure.map_apply (hX i) (measurableSet_singleton _), (hid i 0).map_eq]
      exact measure_singleton _
    refine measure_mono_null_ae (hs.mono fun ω hω (h : φ (X i ω - p) = t) => ?_) h0
    exact h ▸ hline _ (hω i)

end Laws

section Main

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Fin 4 → Ω → E}

/-- **Theorem.** The balls are disjoint with probability exactly `1/3` iff the common law of the
points has no atoms and its support is contained in a line. -/
theorem prob_apart_eq_iff_line (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) : P.real {ω | Apart (X · ω)} = 1 / 3 ↔
      NullSingletonClass (P.map (X 0)) ∧ Collinear ℝ (P.map (X 0)).support := by
  have := FiniteDimensional.proper_real E
  refine ⟨fun h => ?_, fun h => (line_eq hX hind hid h.1 h.2).1⟩
  have hae := (prob_apart_eq_iff hX (exchangeable_of_iid hind hid)).1 h
  have hat := noAtoms_of_ae hX hind hid (A := Apart) (by simp [apart_iff, gap]) hae
  refine ⟨hat, by_contra fun hc => ?_⟩
  obtain ⟨p, hp⟩ : (P.map (X 0)).support.Nonempty := by
    by_contra h; exact hc (by simp [not_nonempty_iff_eq_empty.1 h, collinear_empty])
  obtain ⟨a, ha, c, hc, d, hd, h1, h2⟩ := exists_obtuse hc hp (accPt_support hp)
  obtain ⟨x, hx, i, hi⟩ := exists_near_support hX hind hid
    (Q := fun x => ∃ i, Apart (x ∘ pairing i)) hae (y := ![a, a, c, d])
    (U := ⋂ i, {x | gap (x ∘ pairing i) < ‖x (pairing i 0) - x (pairing i 1)‖ +
      ‖x (pairing i 2) - x (pairing i 3)‖})
    (isOpen_iInter_of_finite fun i => isOpen_lt (by unfold gap; fun_prop) (by fun_prop))
    (mem_iInter.2 (lt_of_inner_neg h1 h2)) (by intro i; fin_cases i <;> assumption)
  exact lt_asymm (mem_iInter.1 hx i) ((apart_iff _).1 hi)

/-- **Theorem.** The same for nested balls. -/
theorem prob_nested_eq_iff_line (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) : P.real {ω | Nested (X · ω)} = 1 / 3 ↔
      NullSingletonClass (P.map (X 0)) ∧ Collinear ℝ (P.map (X 0)).support := by
  have := FiniteDimensional.proper_real E
  refine ⟨fun h => ?_, fun h => (line_eq hX hind hid h.1 h.2).2⟩
  have hae := (prob_nested_eq_iff hX (exchangeable_of_iid hind hid)).1 h
  refine ⟨noAtoms_of_ae hX hind hid (A := Nested) (by simp [nested_iff, gap]) hae,
    by_contra fun hc => ?_⟩
  obtain ⟨a, ha, c, hc, d, hd, h1, h2, h3⟩ := exists_acute hc
  obtain ⟨x, hx, i, hi⟩ := exists_near_support hX hind hid
    (Q := fun x => ∃ i, Nested (x ∘ pairing i)) hae (y := ![a, a, c, d])
    (U := ⋂ i, {x | |‖x (pairing i 0) - x (pairing i 1)‖ - ‖x (pairing i 2) - x (pairing i 3)‖| <
      gap (x ∘ pairing i)})
    (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by unfold gap; fun_prop))
    (mem_iInter.2 (lt_of_inner_pos h1 h2 h3)) (by intro i; fin_cases i <;> assumption)
  exact lt_asymm (mem_iInter.1 hx i) ((nested_iff _).1 hi)

end Main

end RandomBalls
