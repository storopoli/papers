import SelectionBias.Main

/-!
# The bound is attained

Admit everybody who has the first quality (`x ∈ G`) or the second (`y ∈ H`). Whatever the
frequencies of the two qualities, their correlation among the admitted is exactly
`-√(1 - α)`, where `1 - α` is the share of the population that is rejected.
-/

open MeasureTheory ProbabilityTheory Function Set

namespace SelectionBias

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure 𝒳} {ν : Measure 𝒴} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {G : Set 𝒳} {H : Set 𝒴}

open Classical in
/-- Admit `(x, y)` when `x ∈ G` or `y ∈ H`. -/
noncomputable def orRule (G : Set 𝒳) (H : Set 𝒴) : 𝒳 → 𝒴 → ℝ :=
  fun x y ↦ if x ∈ G ∨ y ∈ H then 1 else 0

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
lemma orRule_eq (x : 𝒳) (y : 𝒴) :
    orRule G H x y = 1 - Gᶜ.indicator 1 x * Hᶜ.indicator 1 y := by
  by_cases hx : x ∈ G <;> by_cases hy : y ∈ H <;> simp [orRule, hx, hy]

lemma rule_orRule (hG : MeasurableSet G) (hH : MeasurableSet H) : Rule (orRule G H) where
  meas := by
    have : uncurry (orRule G H)
        = fun p : 𝒳 × 𝒴 ↦ 1 - Gᶜ.indicator 1 p.1 * Hᶜ.indicator (1 : 𝒴 → ℝ) p.2 := by
      ext p; exact orRule_eq p.1 p.2
    rw [this]
    exact measurable_const.sub (((measurable_one.indicator hG.compl).comp measurable_fst).mul
      ((measurable_one.indicator hH.compl).comp measurable_snd))
  nonneg x y := by unfold orRule; split_ifs <;> simp
  le_one x y := by unfold orRule; split_ifs <;> simp

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
/-- If `H` is an upper set, the rule is monotone in `y`. -/
lemma monotone_orRule [Preorder 𝒴] (hup : IsUpperSet H) (x : 𝒳) : Monotone (orRule G H x) := by
  intro y y' hyy'
  by_cases hx : x ∈ G
  · simp [orRule, hx]
  · by_cases hy : y ∈ H
    · simp [orRule, hy, hup hyy' hy]
    · simp only [orRule, hx, hy, or_self, ite_false]; split_ifs <;> simp

lemma integrable_ind {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) : Integrable (A.indicator (1 : Ω → ℝ)) P :=
  (integrable_const (1 : ℝ)).indicator hA

/-- Integrals of products against the rule. -/
lemma integral_mul_orRule (hG : MeasurableSet G) (hH : MeasurableSet H) {A : Set 𝒳} {B : Set 𝒴}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ p : 𝒳 × 𝒴, (A.indicator 1 p.1 * B.indicator 1 p.2) * orRule G H p.1 p.2 ∂(μ.prod ν)
      = μ.real A * ν.real B - μ.real (A ∩ Gᶜ) * ν.real (B ∩ Hᶜ) := by
  have e : (fun p : 𝒳 × 𝒴 ↦ (A.indicator (1 : 𝒳 → ℝ) p.1 * B.indicator (1 : 𝒴 → ℝ) p.2)
      * orRule G H p.1 p.2)
      = fun p ↦ A.indicator 1 p.1 * B.indicator 1 p.2
        - (A ∩ Gᶜ).indicator 1 p.1 * (B ∩ Hᶜ).indicator 1 p.2 := by
    ext p
    rw [orRule_eq]
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.1 ∈ G <;> by_cases h3 : p.2 ∈ B <;>
      by_cases h4 : p.2 ∈ H <;> simp [h1, h2, h3, h4]
  rw [e, integral_sub ((integrable_ind hA).mul_prod (integrable_ind hB))
    ((integrable_ind (hA.inter hG.compl)).mul_prod (integrable_ind (hB.inter hH.compl))),
    integral_prod_mul, integral_prod_mul, integral_indicator_one hA, integral_indicator_one hB,
    integral_indicator_one (hA.inter hG.compl), integral_indicator_one (hB.inter hH.compl)]

/-- The rejected are those without either quality. -/
lemma rate_orRule (hG : MeasurableSet G) (hH : MeasurableSet H) :
    rate μ ν (orRule G H) = 1 - μ.real Gᶜ * ν.real Hᶜ := by
  have := integral_mul_orRule (μ := μ) (ν := ν) hG hH (A := univ) (B := univ) .univ .univ
  simpa [rate] using this

section

variable (hG : MeasurableSet G) (hH : MeasurableSet H)

include hG hH

private lemma means :
    (∫ p : 𝒳 × 𝒴, G.indicator 1 p.1 ∂(admitted μ ν (orRule G H))
      = (rate μ ν (orRule G H))⁻¹ * μ.real G) ∧
    (∫ p : 𝒳 × 𝒴, H.indicator 1 p.2 ∂(admitted μ ν (orRule G H))
      = (rate μ ν (orRule G H))⁻¹ * ν.real H) ∧
    (∫ p : 𝒳 × 𝒴, G.indicator 1 p.1 * H.indicator 1 p.2 ∂(admitted μ ν (orRule G H))
      = (rate μ ν (orRule G H))⁻¹ * (μ.real G * ν.real H)) := by
  have h1 := integral_mul_orRule (μ := μ) (ν := ν) hG hH (A := G) (B := univ) hG .univ
  have h2 := integral_mul_orRule (μ := μ) (ν := ν) hG hH (A := univ) (B := H) .univ hH
  have h3 := integral_mul_orRule (μ := μ) (ν := ν) hG hH hG hH
  simp only [indicator_univ, Pi.one_apply, mul_one, one_mul, inter_compl_self, measureReal_empty,
    zero_mul, mul_zero, sub_zero, probReal_univ] at h1 h2 h3
  have hr := rule_orRule (𝒳 := 𝒳) (𝒴 := 𝒴) hG hH
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_admitted hr fun p ↦ G.indicator 1 p.1, h1]
  · rw [integral_admitted hr fun p ↦ H.indicator 1 p.2, h2]
  · rw [integral_admitted hr fun p ↦ G.indicator 1 p.1 * H.indicator 1 p.2, h3]

/-- **Sharpness.** Among the people admitted by "`x ∈ G` or `y ∈ H`", the covariance of the two
qualities is `-√(1 - α)` times the product of their standard deviations. -/
theorem cov_orRule (hα : 0 < rate μ ν (orRule G H)) :
    cov[fun p ↦ G.indicator 1 p.1, fun p ↦ H.indicator 1 p.2; admitted μ ν (orRule G H)]
      = -√(1 - rate μ ν (orRule G H))
        * √(Var[fun p ↦ G.indicator 1 p.1; admitted μ ν (orRule G H)]
          * Var[fun p ↦ H.indicator 1 p.2; admitted μ ν (orRule G H)]) := by
  have hr := rule_orRule (𝒳 := 𝒳) (𝒴 := 𝒴) hG hH
  have := isProbabilityMeasure_admitted (μ := μ) (ν := ν) hr hα
  obtain ⟨m1, m2, m3⟩ := means (μ := μ) (ν := ν) hG hH
  have mG : Measurable fun p : 𝒳 × 𝒴 ↦ G.indicator (1 : 𝒳 → ℝ) p.1 :=
    (measurable_one.indicator hG).comp measurable_fst
  have mH : Measurable fun p : 𝒳 × 𝒴 ↦ H.indicator (1 : 𝒴 → ℝ) p.2 :=
    (measurable_one.indicator hH).comp measurable_snd
  have lG : MemLp (fun p : 𝒳 × 𝒴 ↦ G.indicator (1 : 𝒳 → ℝ) p.1) 2
      (admitted μ ν (orRule G H)) :=
    .of_bound mG.aestronglyMeasurable 1 (.of_forall fun p ↦ by
      by_cases h : p.1 ∈ G <;> simp [h])
  have lH : MemLp (fun p : 𝒳 × 𝒴 ↦ H.indicator (1 : 𝒴 → ℝ) p.2) 2
      (admitted μ ν (orRule G H)) :=
    .of_bound mH.aestronglyMeasurable 1 (.of_forall fun p ↦ by
      by_cases h : p.2 ∈ H <;> simp [h])
  have sG : ∀ p : 𝒳 × 𝒴, G.indicator (1 : 𝒳 → ℝ) p.1 * G.indicator 1 p.1 = G.indicator 1 p.1 :=
    fun p ↦ by by_cases h : p.1 ∈ G <;> simp [h]
  have sH : ∀ p : 𝒳 × 𝒴, H.indicator (1 : 𝒴 → ℝ) p.2 * H.indicator 1 p.2 = H.indicator 1 p.2 :=
    fun p ↦ by by_cases h : p.2 ∈ H <;> simp [h]
  rw [← covariance_self lG.aemeasurable, ← covariance_self lH.aemeasurable,
    covariance_eq_sub lG lH, covariance_eq_sub lG lG, covariance_eq_sub lH lH]
  simp only [Pi.mul_apply, sG, sH, m1, m2, m3]
  have hα' := rate_orRule (μ := μ) (ν := ν) hG hH
  set α := rate μ ν (orRule G H)
  have e1 : μ.real G = 1 - μ.real Gᶜ := by rw [probReal_compl_eq_one_sub hG]; ring
  have e2 : ν.real H = 1 - ν.real Hᶜ := by rw [probReal_compl_eq_one_sub hH]; ring
  rw [e1, e2]
  set s := μ.real Gᶜ
  set t := ν.real Hᶜ
  have hs0 : 0 ≤ s := measureReal_nonneg
  have ht0 : 0 ≤ t := measureReal_nonneg
  have hs1 : s ≤ 1 := measureReal_le_one
  have ht1 : t ≤ 1 := measureReal_le_one
  have hst : α = 1 - s * t := hα'
  have q1 : α⁻¹ * (1 - s) - α⁻¹ * (1 - s) * (α⁻¹ * (1 - s))
      = α⁻¹ ^ 2 * ((1 - s) * (s * (1 - t))) := by
    field_simp; rw [hst]; ring
  have q2 : α⁻¹ * (1 - t) - α⁻¹ * (1 - t) * (α⁻¹ * (1 - t))
      = α⁻¹ ^ 2 * ((1 - t) * (t * (1 - s))) := by
    field_simp; rw [hst]; ring
  have q3 : α⁻¹ * ((1 - s) * (1 - t)) - α⁻¹ * (1 - s) * (α⁻¹ * (1 - t))
      = -(α⁻¹ ^ 2 * ((1 - s) * (1 - t) * (s * t))) := by
    field_simp; rw [hst]; ring
  rw [q1, q2, q3, neg_mul, ← Real.sqrt_mul (by rw [hst]; nlinarith [mul_nonneg hs0 ht0])]
  congr 1
  rw [show (1 - α) * (α⁻¹ ^ 2 * ((1 - s) * (s * (1 - t))) * (α⁻¹ ^ 2 * ((1 - t) * (t * (1 - s)))))
      = (α⁻¹ ^ 2 * ((1 - s) * (1 - t) * (s * t))) ^ 2 by rw [hst]; ring, Real.sqrt_sq]
  have := sub_nonneg.2 hs1
  have := sub_nonneg.2 ht1
  positivity

end

end SelectionBias
