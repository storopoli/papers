import Squirrel.Examples
/-!
* `theorem1_literal`: Theorem 1 with the hypotheses exactly as the paper lists them.
* `theorem4_coordinate`, `theorem4_memLp`, `measurable_score`: Theorem 4 for `x_j`, in the paper's
  form; its variance is not the default value; measurability of the score is automatic.
* `stein_unique`, `tendsto_stein_mul_atBot`, `tendsto_stein_mul_atTop`: `f_q` is the only
  continuous solution for which `f_q ρ` vanishes at `±∞`.
-/
open MeasureTheory Set Filter Topology Real Matrix ProbabilityTheory
namespace Squirrel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th component of `∇ log p`. -/
noncomputable def score (p : (ι → ℝ) → ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  fderiv ℝ (fun y => Real.log (p y)) x (Pi.single k 1)

lemma score_hasLineDerivAt {p : (ι → ℝ) → ℝ} (hpos : ∀ x, 0 < p x) (hd : Differentiable ℝ p)
    (k : ι) (x : ι → ℝ) : HasLineDerivAt ℝ p (score p x k * p x) x (Pi.single k 1) := by
  have h := ((hd x).hasFDerivAt.log (hpos x).ne').fderiv
  have h2 := (hd x).hasFDerivAt.hasLineDerivAt (Pi.single k 1)
  convert h2 using 1
  rw [score, h]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  field_simp [(hpos x).ne']

/-- **Theorem 1, word for word**: `p` positive and differentiable, `u` differentiable, `u_j = 1`,
and the integrability conditions listed in the paper and no others. -/
theorem theorem1_literal (j : ι) (R : Reference) (q : ℝ) {p : (ι → ℝ) → ℝ} {u : (ι → ℝ) → ι → ℝ}
    (hpos : ∀ x, 0 < p x) (hd : Differentiable ℝ p) (h1 : ∫ x, p x = 1)
    (hud : Differentiable ℝ u) (hu : ∀ x, u x j = 1)
    (ir : Integrable fun x => R.stein q (x j) * R.r (x j) * p x)
    (i0 : ∀ k, Integrable fun x => R.stein q (x j) * u x k * p x)
    (i2 : ∀ k, Integrable fun x => R.stein q (x j) * u x k * score p x k * p x)
    (i1 : ∀ k, Integrable fun x =>
      R.stein q (x j) * fderiv ℝ (fun y => u y k) x (Pi.single k 1) * p x) :
    ∫ x in {x | x j ≤ q}, p x
      = R.F q - ∫ x, R.stein q (x j) * ((∑ k, u x k * score p x k)
          + (∑ k, fderiv ℝ (fun y => u y k) x (Pi.single k 1)) - R.r (x j)) * p x := by
  have hp : Integrable p := by
    by_contra h; rw [integral_undef h] at h1; exact zero_ne_one h1
  refine theorem1 j R q hu (fun k x => score_hasLineDerivAt hpos hd k x)
    (fun k x => ((differentiable_pi.1 hud k) x).hasFDerivAt.hasLineDerivAt _) hp h1
    (by simpa [hu] using i0 j) ?_ i0 i1 (fun k => by simpa only [mul_assoc] using i2 k)
  refine ((i2 j).sub ir).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, hu]; ring

/-- The score of a differentiable positive density is measurable, as `theorem4` asks. -/
lemma measurable_score (p : (ι → ℝ) → ℝ) : Measurable (score p) :=
  Measurable.of_eval fun _ => measurable_fderiv_apply_const ℝ _ _

/-- The variance in `theorem4`, exactly as stated there, is that of a square-integrable variable. -/
theorem theorem4_memLp (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a m : ι → ℝ) (hσ : 0 < √(a ⬝ᵥ S *ᵥ a))
    {s : (ι → ℝ) → ι → ℝ} (hs : Measurable s)
    (hD : Integrable (fun x => (s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))) P) (q : ℝ) :
    MemLp (fun x => (gauss.affine (a ⬝ᵥ m) _ hσ).F q - (gauss.affine (a ⬝ᵥ m) _ hσ).stein q (a ⬝ᵥ x)
        * (((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ s x - (gauss.affine (a ⬝ᵥ m) _ hσ).r (a ⬝ᵥ x))) 2 P := by
  simp_rw [fun x => mismatch hS a (s x) x m hσ]
  refine variance_not_junk P hS.posSemidef a hσ (T := fun x => a ⬝ᵥ x)
    (g := fun x => s x + S⁻¹ *ᵥ (x - m)) ?_ ?_ hD _ _ q
  · simp only [dotProduct]; fun_prop
  · refine hs.add (Measurable.of_eval fun i => ?_)
    simp only [mulVec, dotProduct, Pi.sub_apply]; fun_prop

/-- **Theorem 4 for a coordinate**, with `u = Σ e_j / Σ_jj` and the normal reference with mean `m_j`
and variance `Σ_jj`. -/
theorem theorem4_coordinate (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (j : ι) (m : ι → ℝ) (hσ : 0 < √(S j j))
    {s : (ι → ℝ) → ι → ℝ} (hs : Measurable s)
    (hD : Integrable (fun x => (s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))) P) (q : ℝ) :
    Var[fun x => (gauss.affine (m j) _ hσ).F q - (gauss.affine (m j) _ hσ).stein q (x j)
        * ((∑ k, S k j / S j j * s x k) - (gauss.affine (m j) _ hσ).r (x j)); P]
      ≤ π / 8 * ∫ x, (s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m)) ∂P := by
  have gen : ∀ (a : ι → ℝ) (w : ℝ) (_ : w = a ⬝ᵥ S *ᵥ a) (h : 0 < √w),
      Var[fun x => (gauss.affine (a ⬝ᵥ m) _ h).F q - (gauss.affine (a ⬝ᵥ m) _ h).stein q (a ⬝ᵥ x)
        * ((w⁻¹ • S *ᵥ a) ⬝ᵥ s x - (gauss.affine (a ⬝ᵥ m) _ h).r (a ⬝ᵥ x)); P]
      ≤ π / 8 * ∫ x, (s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m)) ∂P := by
    rintro a _ rfl h
    exact theorem4 P hS a m h hs hD q
  have h := gen (Pi.single j 1) (S j j) (by simp) hσ
  have c : ∀ x : ι → ℝ, ((S j j)⁻¹ • S *ᵥ Pi.single j 1) ⬝ᵥ s x = ∑ k, S k j / S j j * s x k :=
    fun x => by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mulVec_single_one, Matrix.col_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
  simpa only [c, single_one_dotProduct] using h

/-! ### `f_q` is the only solution of its kind -/
namespace Reference
variable (R : Reference)

lemma tendsto_F_atTop : Tendsto R.F atTop (𝓝 1) := by
  have h : Tendsto (fun x => ∫ t in Iic x, R.ρ t) atTop (𝓝 (∫ t, R.ρ t)) :=
    (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated R.integrable
  rw [R.total] at h; exact h

lemma stein_mul (q x : ℝ) : R.stein q x * R.ρ x = R.F (min x q) - R.F x * R.F q :=
  div_mul_cancel₀ _ (R.pos x).ne'

lemma tendsto_stein_mul_atBot (q : ℝ) :
    Tendsto (fun x => R.stein q x * R.ρ x) atBot (𝓝 0) := by
  have h : Tendsto (fun x => R.F x - R.F x * R.F q) atBot (𝓝 (0 - 0 * R.F q)) :=
    R.tendsto_F_atBot.sub (R.tendsto_F_atBot.mul_const _)
  rw [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Iic_mem_atBot q] with x hx
  rw [stein_mul, min_eq_left (mem_Iic.1 hx)]

lemma tendsto_stein_mul_atTop (q : ℝ) :
    Tendsto (fun x => R.stein q x * R.ρ x) atTop (𝓝 0) := by
  have h : Tendsto (fun x => R.F q - R.F x * R.F q) atTop (𝓝 (R.F q - 1 * R.F q)) :=
    tendsto_const_nhds.sub (R.tendsto_F_atTop.mul_const _)
  rw [one_mul, sub_self] at h
  refine h.congr' ?_
  filter_upwards [Ici_mem_atTop q] with x hx
  rw [stein_mul, min_eq_right (mem_Ici.1 hx)]

/-- `f_q` is the only continuous solution of the Stein equation for which `f ρ` vanishes at `-∞`
(and so the only one for which it vanishes at both ends). -/
theorem stein_unique {q : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ x, x ≠ q → HasDerivAt f ((Iic q).indicator 1 x - R.F q - R.r x * f x) x)
    (h0 : Tendsto (fun x => f x * R.ρ x) atBot (𝓝 0)) : f = R.stein q := by
  set h : ℝ → ℝ := fun x => f x * R.ρ x - R.stein q x * R.ρ x with hh
  have hcont : Continuous h := (hc.mul R.continuous_ρ).sub ((R.continuous_stein q).mul R.continuous_ρ)
  have hder : ∀ x, x ≠ q → HasDerivAt h 0 x := fun x hx =>
    (((hf x hx).mul (R.hasDeriv x)).sub ((R.hasDerivAt_stein hx).mul (R.hasDeriv x))).congr_deriv
      (by ring)
  have hall : ∀ x, HasDerivAt h 0 x := fun x => by
    rcases eq_or_ne x q with rfl | hx
    · exact hasDerivAt_of_hasDerivAt_of_ne (g := fun _ => (0 : ℝ)) (fun y hy => hder y hy)
        hcont.continuousAt continuousAt_const
    · exact hder x hx
  have hconst : ∀ x y, h x = h y := fun x y =>
    is_const_of_deriv_eq_zero (fun z => (hall z).differentiableAt) (fun z => (hall z).deriv) x y
  have hlim : Tendsto h atBot (𝓝 0) := by simpa using h0.sub (R.tendsto_stein_mul_atBot q)
  funext x
  have hx : h x = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun y => hconst x y) hlim
  have := (R.pos x).ne'
  exact mul_right_cancel₀ this (sub_eq_zero.1 hx)

end Reference
end Squirrel
