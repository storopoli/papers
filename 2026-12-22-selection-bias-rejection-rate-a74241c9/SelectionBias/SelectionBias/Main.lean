import SelectionBias.Core

/-!
# Selection explains no more than it rejects

The law of the admitted, and the bound on the correlation and on the `R²` that selection can
create between two independent traits.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace SelectionBias

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure 𝒳} {ν : Measure 𝒴} {w : 𝒳 → 𝒴 → ℝ}

/-- The joint law of the two traits among the admitted. -/
noncomputable def admitted (μ : Measure 𝒳) (ν : Measure 𝒴) (w : 𝒳 → 𝒴 → ℝ) :
    Measure (𝒳 × 𝒴) :=
  ENNReal.ofReal (rate μ ν w)⁻¹ •
    (μ.prod ν).withDensity fun p ↦ ENNReal.ofReal (w p.1 p.2)

section Law

lemma Rule.meas_ofReal (hw : Rule w) :
    Measurable fun p : 𝒳 × 𝒴 ↦ ENNReal.ofReal (w p.1 p.2) :=
  (show Measurable fun p : 𝒳 × 𝒴 ↦ w p.1 p.2 from hw.meas).ennreal_ofReal

lemma integral_admitted (hw : Rule w) (h : 𝒳 × 𝒴 → ℝ) :
    ∫ p, h p ∂(admitted μ ν w) = (rate μ ν w)⁻¹ * ∫ p, h p * w p.1 p.2 ∂(μ.prod ν) := by
  have hr : 0 ≤ (rate μ ν w)⁻¹ := inv_nonneg.2 hw.rate_nonneg
  rw [admitted, integral_smul_measure, ENNReal.toReal_ofReal hr,
    integral_withDensity_eq_integral_toReal_smul₀ hw.meas_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), smul_eq_mul]
  congr 2; ext p
  rw [ENNReal.toReal_ofReal (hw.nonneg _ _), smul_eq_mul, mul_comm]

lemma integrable_admitted_iff (hw : Rule w) (hα : 0 < rate μ ν w) {h : 𝒳 × 𝒴 → ℝ} :
    Integrable h (admitted μ ν w) ↔ Integrable (fun p ↦ h p * w p.1 p.2) (μ.prod ν) := by
  rw [admitted, integrable_smul_measure (by simpa using hα) ENNReal.ofReal_ne_top,
    integrable_withDensity_iff_integrable_smul₀' hw.meas_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun p ↦ ?_)
  simp only
  rw [ENNReal.toReal_ofReal (hw.nonneg _ _), smul_eq_mul, mul_comm]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma isProbabilityMeasure_admitted (hw : Rule w) (hα : 0 < rate μ ν w) :
    IsProbabilityMeasure (admitted μ ν w) := by
  constructor
  rw [admitted, smul_apply, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw.integrable (.of_forall fun p ↦ hw.nonneg _ _),
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le)]
  rw [show ∫ p : 𝒳 × 𝒴, w p.1 p.2 ∂(μ.prod ν) = rate μ ν w from rfl, inv_mul_cancel₀ hα.ne']
  simp

end Law

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- If nobody is admitted at a rate above `β`, then `α ≤ β`. -/
lemma rate_le (hw : Rule w) {β : ℝ} (hb : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ β) : rate μ ν w ≤ β := by
  rw [rate, integral_prod_symm _ hw.integrable]
  simpa using integral_mono_ae hw.integrable.integral_prod_right (integrable_const β) hb

/-- **Theorem 1, correlation form.** If the sections of the rule are nonnegatively correlated and
nobody is admitted at a rate above `β`, then among the admitted the squared correlation of any
function of the first trait and any function of the second is at most `1 - α / β`. -/
theorem cov_sq_le (hw : Rule w) (ha : Associated ν w) (hα : 0 < rate μ ν w)
    {β : ℝ} (hb : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ β)
    {f : 𝒳 → ℝ} {g : 𝒴 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (admitted μ ν w))
    (hg2 : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (admitted μ ν w)) :
    cov[fun p ↦ f p.1, fun p ↦ g p.2; admitted μ ν w] ^ 2
      ≤ (1 - rate μ ν w / β) * Var[fun p ↦ f p.1; admitted μ ν w]
        * Var[fun p ↦ g p.2; admitted μ ν w] := by
  have := isProbabilityMeasure_admitted (μ := μ) (ν := ν) hw hα
  set P := admitted μ ν w with hP
  set α := rate μ ν w with hαdef
  have hβ : 0 < β := hα.trans_le (rate_le hw hb)
  set cf := ∫ p, f p.1 ∂P
  set cg := ∫ p, g p.2 ∂P
  have hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ (f p.1 - cf) ^ 2 * w p.1 p.2) (μ.prod ν) :=
    (integrable_admitted_iff hw hα).1 (hf2.sub (memLp_const cf)).integrable_sq
  have hG2 : Integrable (fun p : 𝒳 × 𝒴 ↦ (g p.2 - cg) ^ 2 * w p.1 p.2) (μ.prod ν) :=
    (integrable_admitted_iff hw hα).1 (hg2.sub (memLp_const cg)).integrable_sq
  have hF0 : ∫ p : 𝒳 × 𝒴, (f p.1 - cf) * w p.1 p.2 ∂(μ.prod ν) = 0 := by
    have h0 : ∫ p : 𝒳 × 𝒴, (f p.1 - cf) ∂P = 0 := by
      rw [integral_sub (hf2.integrable (by norm_num)) (integrable_const _)]; simp [cf]
    rw [hP, integral_admitted hw] at h0
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hα.ne')
  have key := core hw ha (hf.sub_const cf) (hg.sub_const cg) hβ hb hF2 hG2 hF0
  have eC : cov[fun p ↦ f p.1, fun p ↦ g p.2; P]
      = α⁻¹ * ∫ p : 𝒳 × 𝒴, (f p.1 - cf) * (g p.2 - cg) * w p.1 p.2 ∂(μ.prod ν) :=
    integral_admitted hw fun p ↦ (f p.1 - cf) * (g p.2 - cg)
  have eF : Var[fun p ↦ f p.1; P]
      = α⁻¹ * ∫ p : 𝒳 × 𝒴, (f p.1 - cf) ^ 2 * w p.1 p.2 ∂(μ.prod ν) :=
    (variance_eq_integral hf2.aemeasurable).trans
      (integral_admitted hw fun p ↦ (f p.1 - cf) ^ 2)
  have eG : Var[fun p ↦ g p.2; P]
      = α⁻¹ * ∫ p : 𝒳 × 𝒴, (g p.2 - cg) ^ 2 * w p.1 p.2 ∂(μ.prod ν) :=
    (variance_eq_integral hg2.aemeasurable).trans
      (integral_admitted hw fun p ↦ (g p.2 - cg) ^ 2)
  rw [eC, eF, eG, mul_pow]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left key (sq_nonneg α⁻¹)
    _ = _ := by ring

/-- **Theorem 1 for monotone rules.** The squared spurious correlation is at most the share of
the population that is rejected. -/
theorem cov_sq_le_rejected [LinearOrder 𝒴] (hw : Rule w) (hmono : ∀ x, Monotone (w x))
    (hα : 0 < rate μ ν w) {f : 𝒳 → ℝ} {g : 𝒴 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (admitted μ ν w))
    (hg2 : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (admitted μ ν w)) :
    cov[fun p ↦ f p.1, fun p ↦ g p.2; admitted μ ν w] ^ 2
      ≤ (1 - rate μ ν w) * Var[fun p ↦ f p.1; admitted μ ν w]
        * Var[fun p ↦ g p.2; admitted μ ν w] := by
  have hb : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ 1 := .of_forall fun y ↦ by
    simpa using integral_mono (hw.integrable_right (μ := μ) y) (integrable_const 1)
      fun x ↦ hw.le_one x y
  simpa using cov_sq_le hw (.of_monotone hw hmono) hα hb hf hg hf2 hg2

/-- For a square-integrable `X`, the covariance with its own conditional expectation is the
variance of that conditional expectation. -/
lemma cov_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 P) :
    cov[X, P[X | m]; P] = Var[P[X | m]; P] := by
  have hc : MemLp (P[X | m]) 2 P := hX.condExp (by norm_num)
  rw [← covariance_self hc.aemeasurable, covariance_eq_sub hX hc, covariance_eq_sub hc hc,
    integral_condExp hm]
  congr 1
  have h1 : P[X * P[X | m] | m] =ᵐ[P] P[X | m] * P[X | m] :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp (hX.integrable_mul hc)
      (hX.integrable (by norm_num))
  rw [← integral_condExp hm (f := X * P[X | m]), integral_congr_ae h1]

lemma le_of_sq_le {v V c : ℝ} (hv : 0 ≤ v) (hV : 0 ≤ V) (hc : 0 ≤ c)
    (h : v ^ 2 ≤ c * V * v) : v ≤ c * V := by
  rcases hv.eq_or_lt with rfl | hv
  · positivity
  · exact le_of_mul_le_mul_right (by linarith [sq v]) hv

/-- **Theorem 1, `R²` form.** The best prediction of `f X` from `Y` explains at most a share
`1 - α / β` of its variance among the admitted. -/
theorem explained_fst_le (hw : Rule w) (ha : Associated ν w) (hα : 0 < rate μ ν w)
    {β : ℝ} (hb : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ β) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf2 : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (admitted μ ν w)) :
    Var[(admitted μ ν w)[fun p ↦ f p.1 | MeasurableSpace.comap Prod.snd inferInstance];
        admitted μ ν w]
      ≤ (1 - rate μ ν w / β) * Var[fun p ↦ f p.1; admitted μ ν w] := by
  have := isProbabilityMeasure_admitted (μ := μ) (ν := ν) hw hα
  have hβ : rate μ ν w ≤ β := rate_le hw hb
  have hm : MeasurableSpace.comap (Prod.snd : 𝒳 × 𝒴 → 𝒴) inferInstance
      ≤ (inferInstance : MeasurableSpace (𝒳 × 𝒴)) :=
    measurable_snd.comap_le
  obtain ⟨g, hg, hfg⟩ := (stronglyMeasurable_condExp (μ := admitted μ ν w)
    (m := MeasurableSpace.comap (Prod.snd : 𝒳 × 𝒴 → 𝒴) inferInstance)
    (f := fun p ↦ f p.1)).measurable.exists_eq_measurable_comp
  have hc : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (admitted μ ν w) := by
    have := hf2.condExp (m := MeasurableSpace.comap (Prod.snd : 𝒳 × 𝒴 → 𝒴) inferInstance)
      (by norm_num)
    rwa [hfg] at this
  have h := cov_sq_le hw ha hα hb hf hg hf2 hc
  have e := cov_condExp hm hf2
  rw [hfg] at e ⊢
  change cov[fun p : 𝒳 × 𝒴 ↦ f p.1, fun p ↦ g p.2; admitted μ ν w]
    = Var[fun p ↦ g p.2; admitted μ ν w] at e
  rw [e] at h
  exact le_of_sq_le (variance_nonneg _ _) (variance_nonneg _ _)
    (sub_nonneg.2 (div_le_one_of_le₀ hβ (hα.le.trans hβ))) h

/-- The same with the roles of the traits exchanged: the best prediction of `g Y` from the whole
of `X`, which may be a vector of covariates or anything else. -/
theorem explained_snd_le (hw : Rule w) (ha : Associated ν w) (hα : 0 < rate μ ν w)
    {β : ℝ} (hb : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ β) {g : 𝒴 → ℝ} (hg : Measurable g)
    (hg2 : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (admitted μ ν w)) :
    Var[(admitted μ ν w)[fun p ↦ g p.2 | MeasurableSpace.comap Prod.fst inferInstance];
        admitted μ ν w]
      ≤ (1 - rate μ ν w / β) * Var[fun p ↦ g p.2; admitted μ ν w] := by
  have := isProbabilityMeasure_admitted (μ := μ) (ν := ν) hw hα
  have hβ : rate μ ν w ≤ β := rate_le hw hb
  have hm : MeasurableSpace.comap (Prod.fst : 𝒳 × 𝒴 → 𝒳) inferInstance
      ≤ (inferInstance : MeasurableSpace (𝒳 × 𝒴)) :=
    measurable_fst.comap_le
  obtain ⟨f, hf, hfg⟩ := (stronglyMeasurable_condExp (μ := admitted μ ν w)
    (m := MeasurableSpace.comap (Prod.fst : 𝒳 × 𝒴 → 𝒳) inferInstance)
    (f := fun p ↦ g p.2)).measurable.exists_eq_measurable_comp
  have hc : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (admitted μ ν w) := by
    have := hg2.condExp (m := MeasurableSpace.comap (Prod.fst : 𝒳 × 𝒴 → 𝒳) inferInstance)
      (by norm_num)
    rwa [hfg] at this
  have h := cov_sq_le hw ha hα hb hf hg hc hg2
  have e := cov_condExp hm hg2
  rw [hfg] at e ⊢
  change cov[fun p : 𝒳 × 𝒴 ↦ g p.2, fun p ↦ f p.1; admitted μ ν w]
    = Var[fun p ↦ f p.1; admitted μ ν w] at e
  rw [covariance_comm, e] at h
  exact le_of_sq_le (variance_nonneg _ _) (variance_nonneg _ _)
    (sub_nonneg.2 (div_le_one_of_le₀ hβ (hα.le.trans hβ)))
    (by rw [mul_right_comm]; exact h)

end SelectionBias
