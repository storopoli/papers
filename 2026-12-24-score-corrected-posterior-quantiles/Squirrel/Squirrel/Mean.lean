import Squirrel.Paper
/-!
The mean in Theorem 4: if `D` is finite, the corrected value has mean `P(a·x ≤ q)`, without any other integrability condition.
-/
open MeasureTheory Set Filter Topology Real Matrix ProbabilityTheory
namespace Squirrel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `D` is finite, the basic form has mean `P(a·x ≤ q)`: finiteness of `D` replaces the
integrability conditions of Theorem 1. -/
theorem theorem4_mean {S : Matrix ι ι ℝ} (hS : S.PosDef) (a m : ι → ℝ)
    (hσ : 0 < √(a ⬝ᵥ S *ᵥ a)) (q : ℝ) {p : (ι → ℝ) → ℝ} {s : (ι → ℝ) → ι → ℝ}
    (hs : ∀ x, HasLineDerivAt ℝ p ((((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ s x) * p x) x
      ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a))
    (h0 : ∀ x, 0 ≤ p x) (hp : Integrable p) (h1 : ∫ x, p x = 1) (hsm : Measurable s)
    (hD : Integrable fun x =>
      ((s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))) * p x) :
    ∫ x in {x : ι → ℝ | a ⬝ᵥ x ≤ q}, p x
      = (gauss.affine (a ⬝ᵥ m) _ hσ).F q
        - ∫ x, (gauss.affine (a ⬝ᵥ m) _ hσ).stein q (a ⬝ᵥ x)
          * (((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ s x - (gauss.affine (a ⬝ᵥ m) _ hσ).r (a ⬝ᵥ x)) * p x := by
  have hv : 0 < a ⬝ᵥ S *ᵥ a := Real.sqrt_pos.1 hσ
  have hu : a ⬝ᵥ ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) = 1 := by
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hv.ne']
  set G := gauss.affine (a ⬝ᵥ m) _ hσ with hG
  have hb : ∀ x, ‖G.stein q (a ⬝ᵥ x)‖ ≤ √(a ⬝ᵥ S *ᵥ a) * (√(2 * π) / 4) := fun x => by
    rw [Real.norm_of_nonneg (G.stein_pos q _).le, hG, Reference.stein_affine]
    exact mul_le_mul_of_nonneg_left (stein_gauss_le _ _) hσ.le
  have hc : Continuous fun x : ι → ℝ => G.stein q (a ⬝ᵥ x) :=
    (G.continuous_stein q).comp
      (show Continuous fun x : ι → ℝ => a ⬝ᵥ x by simp only [dotProduct]; fun_prop)
  refine theorem1_linear a _ hu G q hs hp h1 (hp.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)) ?_
  have hgm : Measurable fun x => s x + S⁻¹ *ᵥ (x - m) := by
    refine hsm.add (Measurable.of_eval fun i => ?_)
    simp only [mulVec, dotProduct, Pi.sub_apply]; fun_prop
  have hlin : Measurable fun x => a ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m)) := by
    simp only [dotProduct, mulVec] at hgm ⊢
    fun_prop
  have hi : Integrable fun x => (a ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))) / (a ⬝ᵥ S *ᵥ a) * p x := by
    refine ((hp.add (hD.const_mul (a ⬝ᵥ S *ᵥ a)⁻¹))).mono'
      ((hlin.div_const _).aestronglyMeasurable.mul hp.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 x)]
    have cs := cauchy_schwarz hS.posSemidef a (s x + S⁻¹ *ᵥ (x - m))
    set L := a ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))
    set Q := (s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))
    set v := a ⬝ᵥ S *ᵥ a
    have e : (L / v) ^ 2 ≤ v⁻¹ * Q := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc L ^ 2 ≤ v * Q := cs
        _ = v⁻¹ * Q * v ^ 2 := by field_simp
    have : |L / v| ≤ 1 + v⁻¹ * Q := by nlinarith [sq_abs (L / v), sq_nonneg (|L / v| - 1), abs_nonneg (L / v)]
    calc |L / v| * p x ≤ (1 + v⁻¹ * Q) * p x := mul_le_mul_of_nonneg_right this (h0 x)
      _ = _ := by simp only [Pi.add_apply]; ring
  have := hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [hG, mismatch hS a (s x) x m hσ]; ring

end Squirrel
