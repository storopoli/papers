import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Squirrel.Reference

/-!
# The Gaussian reference and the bound `0 < f ≤ √(2π)/4` (Lemma 3)
-/

open MeasureTheory Set Filter Topology Real

namespace Squirrel

/-- The standard normal reference. -/
noncomputable def gauss : Reference where
  ρ x := exp (-x ^ 2 / 2) / √(2 * π)
  r x := -x
  pos x := by positivity
  hasDeriv x := by
    have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg.div_const 2)
      refine this.congr_deriv ?_; simp; ring
    refine (h.exp.div_const _).congr_deriv ?_; ring
  integrable := by
    have := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).div_const (√(2 * π))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only; congr 2; ring
  total := by
    have h := integral_gaussian (1 / 2)
    have e : (fun x : ℝ => exp (-x ^ 2 / 2) / √(2 * π))
        = fun x => exp (-(1 / 2) * x ^ 2) / √(2 * π) := by funext x; congr 2; ring
    rw [e, integral_div, h, show π / (1 / 2) = 2 * π by ring]
    exact div_self (by positivity)

/-- A disc of radius `x` fits in the square of half-side `x`. -/
lemma disc_le_square {x : ℝ} (hx : 0 ≤ x) :
    2 * π * (1 - exp (-x ^ 2 / 2)) ≤ (∫ t in Icc (-x) x, exp (-t ^ 2 / 2)) ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => exp (-t ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set (ℝ × ℝ), D = {z | z.1 ^ 2 + z.2 ^ 2 ≤ x ^ 2} := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgp : ∀ t, 0 < g t := fun t => by rw [hg]; positivity
  have hDm : MeasurableSet D := by
    rw [hD]; exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [show (fun t : ℝ => exp (-t ^ 2 / 2)) = g from hg.symm]
  have hsub : D ⊆ Icc (-x) x ×ˢ Icc (-x) x := by
    rintro ⟨a, b⟩ h
    have h : a ^ 2 + b ^ 2 ≤ x ^ 2 := by rw [hD] at h; exact h
    exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hx),
      abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) hx)⟩
  have hint : IntegrableOn (fun z : ℝ × ℝ => g z.1 * g z.2) (Icc (-x) x ×ˢ Icc (-x) x) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    fun_prop
  have square : (∫ t in Icc (-x) x, g t) ^ 2
      = ∫ z in Icc (-x) x ×ˢ Icc (-x) x, g z.1 * g z.2 := by
    rw [sq, Measure.volume_eq_prod, setIntegral_prod_mul]
  have disc : ∫ z in D, g z.1 * g z.2 = 2 * π * (1 - exp (-x ^ 2 / 2)) := by
    rw [← integral_indicator hDm, ← integral_comp_polarCoord_symm]
    have e : ∀ z ∈ polarCoord.target,
        z.1 • D.indicator (fun z : ℝ × ℝ => g z.1 * g z.2) (polarCoord.symm z)
          = (Ioc 0 x).indicator (fun r => r * g r) z.1 * 1 := by
      rintro ⟨r, θ⟩ h
      have hr : 0 < r := h.1
      have hs : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
        nlinarith [sin_sq_add_cos_sq θ]
      have hm : (polarCoord.symm (r, θ) ∈ D) ↔ r ∈ Ioc 0 x := by
        simp only [hD, polarCoord_symm_apply, mem_ofPred_eq, hs, mem_Ioc, hr, true_and]
        exact ⟨fun h => le_of_sq_le_sq h hx, fun h => by gcongr⟩
      by_cases hc : r ∈ Ioc 0 x
      · rw [indicator_of_mem (hm.2 hc), indicator_of_mem hc]
        simp only [polarCoord_symm_apply, hg, smul_eq_mul, mul_one, ← exp_add]
        congr 2
        linear_combination (-1 / 2) * hs
      · rw [indicator_of_notMem (fun h => hc (hm.1 h)), indicator_of_notMem hc]; simp
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet e, polarCoord_target,
      Measure.volume_eq_prod,
      setIntegral_prod_mul ((Ioc 0 x).indicator fun r => r * g r) (fun _ : ℝ => (1 : ℝ))]
    have e2 : ∫ r in Ioi (0 : ℝ), (Ioc 0 x).indicator (fun r => r * g r) r
        = 1 - exp (-x ^ 2 / 2) := by
      rw [setIntegral_indicator measurableSet_Ioc,
        show Ioi (0 : ℝ) ∩ Ioc 0 x = Ioc 0 x from inter_eq_right.2 fun r h => h.1,
        ← intervalIntegral.integral_of_le hx]
      have hd : ∀ r ∈ uIcc 0 x, HasDerivAt (fun r : ℝ => -exp (-r ^ 2 / 2)) (r * g r) r := by
        intro r _
        have h : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-r) r := by
          refine ((hasDerivAt_pow 2 r).neg.div_const 2).congr_deriv ?_; simp; ring
        refine h.exp.neg.congr_deriv ?_; simp only [hg]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp; ring
    rw [e2]
    simp [Real.pi_pos.le, two_mul]
    ring
  rw [square, ← disc]
  exact setIntegral_mono_set hint (ae_of_all _ fun z => (mul_pos (hgp _) (hgp _)).le)
    (ae_of_all _ hsub)

lemma gauss_F_neg (x : ℝ) : gauss.F (-x) = 1 - gauss.F x := by
  have h := integral_comp_neg_Iic (-x) gauss.ρ
  rw [neg_neg] at h
  have e : (fun t => gauss.ρ (-t)) = gauss.ρ := by funext t; simp [gauss]
  have h2 : gauss.F (-x) = ∫ t in Ioi x, gauss.ρ t := by rw [← h]; simp only [Reference.F, gauss, neg_sq]
  linarith [gauss.F_add x]

/-- The normal distribution function: `Φ(x)(1 - Φ(x)) ≤ exp(-x²/2)/4`. -/
lemma gauss_F_mul (x : ℝ) : gauss.F x * (1 - gauss.F x) ≤ exp (-x ^ 2 / 2) / 4 := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    rw [gauss_F_neg, neg_sq] at this
    linarith
  have hπ : 0 < 2 * π := by positivity
  have h1 : gauss.F x - gauss.F (-x) = (∫ t in Icc (-x) x, exp (-t ^ 2 / 2)) / √(2 * π) := by
    rw [Reference.F, Reference.F, intervalIntegral.integral_Iic_sub_Iic
      gauss.integrable.integrableOn gauss.integrable.integrableOn,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_div]
    rfl
  have h2 : (2 * gauss.F x - 1) ^ 2
      = (∫ t in Icc (-x) x, exp (-t ^ 2 / 2)) ^ 2 / (2 * π) := by
    rw [show 2 * gauss.F x - 1 = gauss.F x - gauss.F (-x) by rw [gauss_F_neg]; ring, h1, div_pow,
      sq_sqrt hπ.le]
  have h3 : 1 - exp (-x ^ 2 / 2) ≤ (2 * gauss.F x - 1) ^ 2 := by
    rw [h2, le_div_iff₀ hπ]; linarith [disc_le_square hx]
  nlinarith

/-- **Lemma 3.** For the standard normal reference, `0 < f_q ≤ √(2π)/4` everywhere. -/
theorem stein_gauss_le (q x : ℝ) : gauss.stein q x ≤ √(2 * π) / 4 := by
  have h1 : gauss.F (min x q) - gauss.F x * gauss.F q ≤ gauss.F x * (1 - gauss.F x) := by
    have mono : Monotone gauss.F := monotone_of_deriv_nonneg
      (fun x => (gauss.hasDerivAt_F x).differentiableAt)
      (fun x => by rw [(gauss.hasDerivAt_F x).deriv]; exact (gauss.pos x).le)
    rcases le_total x q with h | h
    · rw [min_eq_left h]; nlinarith [gauss.F_pos x, mono h]
    · rw [min_eq_right h]; nlinarith [gauss.F_lt_one x, mono h]
  have hs : 0 < √(2 * π) := by positivity
  rw [Reference.stein, div_le_iff₀ (gauss.pos x)]
  refine h1.trans ((gauss_F_mul x).trans (le_of_eq ?_))
  simp only [gauss]
  field_simp

end Squirrel
