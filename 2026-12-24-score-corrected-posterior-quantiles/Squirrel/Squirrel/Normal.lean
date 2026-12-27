import Mathlib.MeasureTheory.Integral.Pi
import Squirrel.Examples
/-!
`gaussian_exact` speaks of a density `p` that has the score of a normal distribution. Here the hypotheses are proved for the normal density itself, with
any mean `m` and any positive definite covariance `S`.
-/
open MeasureTheory Set Filter Topology Real Matrix
namespace Squirrel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A positive definite form dominates a multiple of the sum of squares. -/
lemma posDef_lower [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c, 0 < c ∧ ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  have hcont : Continuous fun x : ι → ℝ => x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hy1 : ‖y‖ = 1 := by simpa using hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  have hc : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨(y ⬝ᵥ A *ᵥ y) / Fintype.card ι, div_pos hc hn, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : y ⬝ᵥ A *ᵥ y ≤ (‖x‖⁻¹ • x) ⬝ᵥ A *ᵥ (‖x‖⁻¹ • x) :=
    hmin (by simp [norm_smul, hx0.ne'])
  have h2 : (‖x‖⁻¹ • x) ⬝ᵥ A *ᵥ (‖x‖⁻¹ • x) = (x ⬝ᵥ A *ᵥ x) / ‖x‖ ^ 2 := by
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp
  rw [h2, le_div_iff₀ (by positivity)] at h1
  have h3 : ∑ i, x i ^ 2 ≤ Fintype.card ι * ‖x‖ ^ 2 := by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm x i
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by simp
  calc _ ≤ (y ⬝ᵥ A *ᵥ y) / Fintype.card ι * (Fintype.card ι * ‖x‖ ^ 2) := by gcongr
    _ = (y ⬝ᵥ A *ᵥ y) * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h1

/-- The unnormalised normal density with mean `m` and precision matrix `A`. -/
noncomputable def expQuad (A : Matrix ι ι ℝ) (m x : ι → ℝ) : ℝ :=
  exp (-((x - m) ⬝ᵥ A *ᵥ (x - m)) / 2)

omit [DecidableEq ι] in
lemma continuous_expQuad (A : Matrix ι ι ℝ) (m : ι → ℝ) : Continuous (expQuad A m) := by
  unfold expQuad; simp only [dotProduct, mulVec, Pi.sub_apply]; fun_prop

omit [DecidableEq ι] in
lemma integrable_expQuad [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (m : ι → ℝ) :
    Integrable (expQuad A m) := by
  obtain ⟨c, hc, h⟩ := posDef_lower hA
  have h0 : Integrable fun x : ι → ℝ => ∏ i, exp (-(c / 2) * x i ^ 2) :=
    Integrable.fintype_prod (f := fun (_ : ι) (y : ℝ) => exp (-(c / 2) * y ^ 2))
      fun _ => integrable_exp_neg_mul_sq (by positivity)
  refine (h0.comp_sub_right m).mono' (continuous_expQuad A m).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [expQuad, Real.norm_of_nonneg (exp_pos _).le, ← exp_sum, exp_le_exp, ← Finset.mul_sum]
  have := h (x - m)
  linarith

omit [DecidableEq ι] in
/-- The score of the normal density along `u` is `u · (-A (x - m))`. -/
lemma expQuad_line {A : Matrix ι ι ℝ} (hA : A.PosDef) (m u x : ι → ℝ) :
    HasLineDerivAt ℝ (expQuad A m) ((u ⬝ᵥ (-(A *ᵥ (x - m)))) * expQuad A m x) x u := by
  unfold HasLineDerivAt
  have hT : Aᵀ = A := by simpa using hA.isHermitian.eq
  have sym : (x - m) ⬝ᵥ A *ᵥ u = u ⬝ᵥ A *ᵥ (x - m) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have e : (fun t : ℝ => expQuad A m (x + t • u)) = fun t => exp (-((x - m) ⬝ᵥ A *ᵥ (x - m)
      + t * (2 * (u ⬝ᵥ A *ᵥ (x - m))) + t ^ 2 * (u ⬝ᵥ A *ᵥ u)) / 2) := by
    funext t
    rw [expQuad, show x + t • u - m = (x - m) + t • u by abel]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, sym]
    congr 2; ring
  rw [e]
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * (u ⬝ᵥ A *ᵥ (x - m)))).const_add
    ((x - m) ⬝ᵥ A *ᵥ (x - m))).add (((hasDerivAt_pow 2 (0 : ℝ))).mul_const (u ⬝ᵥ A *ᵥ u))).neg.div_const 2
  refine h.exp.congr_deriv ?_
  simp [expQuad, dotProduct_neg]; ring

/-- **A normal posterior**, with its density written out: `P(a·x ≤ q)` is the value `F q` that
`gaussian_every_draw` finds at every draw. -/
theorem gaussian_density_exact {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ι → ℝ} (ha : a ≠ 0)
    (m : ι → ℝ) (q : ℝ) :
    let p : (ι → ℝ) → ℝ := fun x => expQuad S⁻¹ m x / ∫ y, expQuad S⁻¹ m y
    (∀ x, 0 < p x) ∧ Integrable p ∧ ∫ x, p x = 1 ∧
      ∫ x in {x : ι → ℝ | a ⬝ᵥ x ≤ q}, p x
        = (gauss.affine (a ⬝ᵥ m) _ (sqrt_pos_of_ne_zero hS ha)).F q := by
  intro p
  obtain ⟨i, -⟩ := Function.ne_iff.1 ha
  have : Nonempty ι := ⟨i⟩
  have hint := integrable_expQuad hS.inv m
  have hZ : 0 < ∫ y, expQuad S⁻¹ m y := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (show 0 < expQuad S⁻¹ m x from exp_pos _).le) hint,
      show Function.support (expQuad S⁻¹ m) = univ from
        eq_univ_of_forall fun x => (show 0 < expQuad S⁻¹ m x from exp_pos _).ne']
    simp
  have h1 : ∫ x, p x = 1 := by
    simp only [p]; rw [integral_div, div_self hZ.ne']
  refine ⟨fun x => div_pos (exp_pos _) hZ, hint.div_const _, h1, ?_⟩
  refine gaussian_exact hS a m _ q (fun x => ?_) (hint.div_const _) h1
  have h := expQuad_line hS.inv m ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) x
  unfold HasLineDerivAt at h ⊢
  exact (h.div_const _).congr_deriv (by simp only [p]; ring)

end Squirrel
