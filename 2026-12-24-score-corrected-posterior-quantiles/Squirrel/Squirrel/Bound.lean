import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Moments.Variance
import Squirrel.Gaussian

/-!
# The variance bound (Theorem 4) and cross-fitting (Proposition 5)

`S` is the covariance matrix of the Gaussian reference, `a` picks the linear combination
`a·x` whose quantiles are wanted (a coordinate vector for a single parameter), and
`g = s + S⁻¹(x - m)` is the difference between the posterior score and the reference score.
-/

open MeasureTheory Set Filter Topology Real Matrix ProbabilityTheory

namespace Squirrel

variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz for a positive semidefinite matrix. -/
lemma cauchy_schwarz {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a g : ι → ℝ) :
    (a ⬝ᵥ S *ᵥ g) ^ 2 ≤ (a ⬝ᵥ S *ᵥ a) * (g ⬝ᵥ S *ᵥ g) := by
  have sym : g ⬝ᵥ S *ᵥ a = a ⬝ᵥ S *ᵥ g := by
    have hT : Sᵀ = S := by simpa using hS.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have h : ∀ t : ℝ, 0 ≤ (a ⬝ᵥ S *ᵥ a) * (t * t) + (2 * (a ⬝ᵥ S *ᵥ g)) * t + g ⬝ᵥ S *ᵥ g := by
    intro t
    have := hS.dotProduct_mulVec_nonneg (t • a + g)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, sym] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- With the direction `u = S a / (a·S a)`, the score mismatch along `u` is a linear function
of `g`. -/
lemma mismatch [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) (a s x m : ι → ℝ)
    (hσ : 0 < √(a ⬝ᵥ S *ᵥ a)) :
    ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ s - (gauss.affine (a ⬝ᵥ m) _ hσ).r (a ⬝ᵥ x)
      = (a ⬝ᵥ S *ᵥ (s + S⁻¹ *ᵥ (x - m))) / (a ⬝ᵥ S *ᵥ a) := by
  have hT : Sᵀ = S := by simpa using hS.isHermitian.eq
  have hu : IsUnit S.det := hS.det_pos.ne'.isUnit
  have h0 : 0 < a ⬝ᵥ S *ᵥ a := Real.sqrt_pos.1 hσ
  have hsq : √(a ⬝ᵥ S *ᵥ a) * √(a ⬝ᵥ S *ᵥ a) = a ⬝ᵥ S *ᵥ a := Real.mul_self_sqrt h0.le
  have e1 : (S *ᵥ a) ⬝ᵥ s = a ⬝ᵥ S *ᵥ s := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT]
  rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv S hu, one_mulVec, dotProduct_add, smul_dotProduct,
    e1, dotProduct_sub]
  simp only [Reference.affine, gauss, smul_eq_mul]
  rw [neg_div, div_div, hsq]
  field_simp
  ring

/-- **Theorem 4.** The variance of the corrected estimate, per independent draw, is at most
`π/8` times the whitened Fisher divergence `E[g·S g]`, whatever the level `q` and the
combination `a`. -/
theorem variance_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a : ι → ℝ) (hσ : 0 < √(a ⬝ᵥ S *ᵥ a))
    {T : Ω → ℝ} {g : Ω → ι → ℝ} (hT : Measurable T) (hg : Measurable g)
    (hD : Integrable (fun ω => g ω ⬝ᵥ S *ᵥ g ω) P) (c m q : ℝ) :
    Var[fun ω => c - (gauss.affine m _ hσ).stein q (T ω)
        * ((a ⬝ᵥ S *ᵥ g ω) / (a ⬝ᵥ S *ᵥ a)); P]
      ≤ π / 8 * ∫ ω, g ω ⬝ᵥ S *ᵥ g ω ∂P := by
  set v := a ⬝ᵥ S *ᵥ a with hv
  have h0 : 0 < v := Real.sqrt_pos.1 hσ
  set Z : Ω → ℝ := fun ω => (gauss.affine m _ hσ).stein q (T ω) * ((a ⬝ᵥ S *ᵥ g ω) / v) with hZ
  have hlin : Measurable fun ω => a ⬝ᵥ S *ᵥ g ω := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hZm : Measurable Z :=
    (((gauss.affine m _ hσ).continuous_stein q).measurable.comp hT).mul (hlin.div_const v)
  have hb : ∀ ω, Z ω ^ 2 ≤ π / 8 * (g ω ⬝ᵥ S *ᵥ g ω) := by
    intro ω
    have b1 : (gauss.affine m _ hσ).stein q (T ω) ^ 2 ≤ v * (π / 8) := by
      have p1 := gauss.stein_pos ((q - m) / √v) ((T ω - m) / √v)
      have p2 := stein_gauss_le ((q - m) / √v) ((T ω - m) / √v)
      rw [Reference.stein_affine, mul_pow, Real.sq_sqrt h0.le]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      calc _ ≤ (√(2 * π) / 4) ^ 2 := by gcongr
        _ = π / 8 := by rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    have b2 := cauchy_schwarz hS a (g ω)
    have b3 : 0 ≤ g ω ⬝ᵥ S *ᵥ g ω := by simpa using hS.dotProduct_mulVec_nonneg (g ω)
    calc Z ω ^ 2 = (gauss.affine m _ hσ).stein q (T ω) ^ 2 * ((a ⬝ᵥ S *ᵥ g ω) ^ 2 / v ^ 2) := by
          simp only [hZ]; ring
      _ ≤ (v * (π / 8)) * ((v * (g ω ⬝ᵥ S *ᵥ g ω)) / v ^ 2) := by gcongr
      _ = π / 8 * (g ω ⬝ᵥ S *ᵥ g ω) := by field_simp
  calc Var[fun ω => c - Z ω; P] = Var[Z; P] := variance_const_sub hZm.aestronglyMeasurable c
    _ ≤ ∫ ω, Z ω ^ 2 ∂P := variance_le_expectation_sq hZm.aestronglyMeasurable
    _ ≤ ∫ ω, π / 8 * (g ω ⬝ᵥ S *ᵥ g ω) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hD.const_mul _)
          (ae_of_all _ hb)
    _ = _ := integral_const_mul _ _

/-- Cross-fitting for a single draw. Whatever is learned from one half of the draws (`θ`: the
direction, the reference, the weight), the corrected value at an independent draw has the right
mean, because the identity holds for every fixed `θ`. `proposition5` has the average. -/
theorem crossfit {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] (Q : Measure Θ)
    [IsProbabilityMeasure Q] (P : Measure X) [IsProbabilityMeasure P] (ψ : Θ → X → ℝ) (p : ℝ)
    (h : ∀ θ, ∫ x, ψ θ x ∂P = p) (hi : Integrable (fun z : Θ × X => ψ z.1 z.2) (Q.prod P)) :
    ∫ z, ψ z.1 z.2 ∂(Q.prod P) = p := by
  rw [integral_prod _ hi]
  simp [h]

end Squirrel
