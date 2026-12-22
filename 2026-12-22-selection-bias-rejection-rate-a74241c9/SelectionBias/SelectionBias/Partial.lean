import SelectionBias.AnyRule
import SelectionBias.Sharp

/-!
# The partial correlation given admission: the theorem and its sharpness
-/

open MeasureTheory ProbabilityTheory Function Set

namespace SelectionBias

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure 𝒳} {ν : Measure 𝒴} {w : 𝒳 → 𝒴 → ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Theorem 3.** For independent traits and *any* rule, monotone or not, the partial
correlation given admission is at most `√(max α (1 - α))`. -/
theorem within_sq_le (hw : Rule w) (hα : 0 < rate μ ν w) (hα1 : rate μ ν w < 1)
    {f : 𝒳 → ℝ} {g : 𝒴 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 ν) :
    within μ ν w (fun p ↦ f p.1) (fun p ↦ g p.2) ^ 2
      ≤ max (rate μ ν w) (1 - rate μ ν w)
        * within μ ν w (fun p ↦ f p.1) (fun p ↦ f p.1)
        * within μ ν w (fun p ↦ g p.2) (fun p ↦ g p.2) := by
  have lf : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (μ.prod ν) := hf2.comp_fst ν
  have lg : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (μ.prod ν) := hg2.comp_snd μ
  obtain ⟨c, hc⟩ : ∃ c, ∫ x, f x ∂μ = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, ∫ y, g y ∂ν = d := ⟨_, rfl⟩
  have hF0 : ∫ x, (f x - c) ∂μ = 0 := by
    rw [integral_sub (hf2.integrable (by norm_num)) (integrable_const _), hc]; simp
  have hG0 : ∫ y, (g y - d) ∂ν = 0 := by
    rw [integral_sub (hg2.integrable (by norm_num)) (integrable_const _), hd]; simp
  have h : within μ ν w (fun p ↦ f p.1 - c) (fun p ↦ g p.2 - d) ^ 2
      ≤ max (rate μ ν w) (1 - rate μ ν w)
        * within μ ν w (fun p ↦ f p.1 - c) (fun p ↦ f p.1 - c)
        * within μ ν w (fun p ↦ g p.2 - d) (fun p ↦ g p.2 - d) :=
    within_sq_le_of_centred (f := fun x ↦ f x - c) (g := fun y ↦ g y - d) hw hα hα1
      (hf.sub_const c) (hg.sub_const d) (hf2.sub (memLp_const c)) (hg2.sub (memLp_const d))
      hF0 hG0
  rwa [within_sub_const hw hα hα1 lf lg c d, within_sub_const hw hα hα1 lf lf c c,
    within_sub_const hw hα hα1 lg lg d d] at h

/-- `within` does not see which group is called "admitted". -/
lemma within_opp (hw : Rule w) (φ ψ : 𝒳 × 𝒴 → ℝ) :
    within μ ν (opp w) φ ψ = within μ ν w φ ψ := by
  have : opp (opp w) = w := by ext x y; simp [opp]
  rw [within, within, this, rate_opp hw]; ring

/-- **Sharpness of Theorem 3.** For the rule "`x ∈ G` or `y ∈ H`" the squared partial correlation
of the two qualities is `1 - α`. If at most half are admitted this is `max α (1 - α)`; if at
least half are, exchange the admitted and the rejected (`within_opp`). -/
theorem within_orRule {G : Set 𝒳} {H : Set 𝒴} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hα : 0 < rate μ ν (orRule G H)) (hα1 : rate μ ν (orRule G H) < 1) :
    within μ ν (orRule G H) (fun p ↦ G.indicator 1 p.1) (fun p ↦ H.indicator 1 p.2) ^ 2
      = (1 - rate μ ν (orRule G H))
        * within μ ν (orRule G H) (fun p ↦ G.indicator 1 p.1) (fun p ↦ G.indicator 1 p.1)
        * within μ ν (orRule G H) (fun p ↦ H.indicator 1 p.2) (fun p ↦ H.indicator 1 p.2) := by
  have hr := rule_orRule (𝒳 := 𝒳) (𝒴 := 𝒴) hG hH
  have hα' : 0 < rate μ ν (opp (orRule G H)) := by rw [rate_opp hr]; linarith
  have := isProbabilityMeasure_admitted hr hα
  have := isProbabilityMeasure_admitted hr.opp hα'
  have lG : MemLp (fun p : 𝒳 × 𝒴 ↦ G.indicator (1 : 𝒳 → ℝ) p.1) 2 (μ.prod ν) :=
    ((memLp_const (1 : ℝ)).indicator hG.nullMeasurableSet).comp_fst ν
  have lH : MemLp (fun p : 𝒳 × 𝒴 ↦ H.indicator (1 : 𝒴 → ℝ) p.2) 2 (μ.prod ν) :=
    ((memLp_const (1 : ℝ)).indicator hH.nullMeasurableSet).comp_snd μ
  -- among the rejected both qualities are absent
  have zG : ∀ p : 𝒳 × 𝒴, G.indicator (1 : 𝒳 → ℝ) p.1 * opp (orRule G H) p.1 p.2 = 0 := fun p ↦ by
    by_cases h : p.1 ∈ G <;> simp [opp, orRule, h]
  have zH : ∀ p : 𝒳 × 𝒴, H.indicator (1 : 𝒴 → ℝ) p.2 * opp (orRule G H) p.1 p.2 = 0 := fun p ↦ by
    by_cases h : p.2 ∈ H <;> simp [opp, orRule, h]
  have r1 := rate_mul_cov hr.opp hα' lG lH
  have r2 := rate_mul_cov hr.opp hα' lG lG
  have r3 := rate_mul_cov hr.opp hα' lH lH
  have iG : ∫ p : 𝒳 × 𝒴, G.indicator (1 : 𝒳 → ℝ) p.1 * opp (orRule G H) p.1 p.2 ∂(μ.prod ν) = 0 :=
    integral_eq_zero_of_ae (.of_forall zG)
  have iH : ∫ p : 𝒳 × 𝒴, H.indicator (1 : 𝒴 → ℝ) p.2 * opp (orRule G H) p.1 p.2 ∂(μ.prod ν) = 0 :=
    integral_eq_zero_of_ae (.of_forall zH)
  have iM : ∀ φ ψ : 𝒳 × 𝒴 → ℝ, (∀ p : 𝒳 × 𝒴, ψ p * opp (orRule G H) p.1 p.2 = 0) →
      ∫ p : 𝒳 × 𝒴, φ p * ψ p * opp (orRule G H) p.1 p.2 ∂(μ.prod ν) = 0 := fun φ ψ h ↦
    integral_eq_zero_of_ae (.of_forall fun p ↦ by
      change φ p * ψ p * _ = 0; rw [mul_assoc, h p, mul_zero])
  rw [iM _ _ zH, iH, mul_zero, zero_div, sub_zero, rate_opp hr] at r1
  rw [iM _ _ zG, iG, mul_zero, zero_div, sub_zero, rate_opp hr] at r2
  rw [iM _ _ zH, iH, mul_zero, zero_div, sub_zero, rate_opp hr] at r3
  have k := cov_orRule (μ := μ) (ν := ν) hG hH hα
  have k2 := congrArg (· ^ 2) k
  rw [neg_mul, neg_sq, mul_pow, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)),
    ← covariance_self (memLp_admitted hr hα lG).aemeasurable,
    ← covariance_self (memLp_admitted hr hα lH).aemeasurable] at k2
  simp only [within]
  rw [r1, r2, r3, add_zero, add_zero, add_zero, mul_pow, k2]
  ring

end SelectionBias
