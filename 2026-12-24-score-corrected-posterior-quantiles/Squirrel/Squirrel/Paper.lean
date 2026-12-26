import Mathlib.Probability.Independence.Integration
import Squirrel.General
import Squirrel.Bound

/-!
# The numbered statements in the form in which the paper gives them

The parameter space is `ι → ℝ`, that is `ℝ^d`, with Lebesgue measure. `s x k` is the `k`-th
component of the score, so `∂ₖ p = sₖ p`; `du x k` is `∂ₖ uₖ`, so `∑ k, du x k` is `div u`.
Proposition 2 is `score_matching` (`Fit.lean`) and Lemma 3 is `stein_gauss_le` with
`Reference.stein_pos`; the paper states them in that form.
-/

open MeasureTheory Set Filter Topology Real Matrix ProbabilityTheory

namespace Squirrel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 1**, for any coordinate `j` and any differentiable vector field `u` with `u_j = 1`. -/
theorem theorem1 (j : ι) (R : Reference) (q : ℝ)
    {p : (ι → ℝ) → ℝ} {u s du : (ι → ℝ) → ι → ℝ} (hu : ∀ x, u x j = 1)
    (hs : ∀ k x, HasLineDerivAt ℝ p (s x k * p x) x (Pi.single k 1))
    (hdu : ∀ k x, HasLineDerivAt ℝ (fun x => u x k) (du x k) x (Pi.single k 1))
    (hp : Integrable p) (h1 : ∫ x, p x = 1)
    (hf : Integrable fun x => R.stein q (x j) * p x)
    (hfs : Integrable fun x => R.stein q (x j) * (s x j - R.r (x j)) * p x)
    (i0 : ∀ k, Integrable fun x => R.stein q (x j) * u x k * p x)
    (i1 : ∀ k, Integrable fun x => R.stein q (x j) * du x k * p x)
    (i2 : ∀ k, Integrable fun x => R.stein q (x j) * u x k * (s x k * p x)) :
    ∫ x in {x | x j ≤ q}, p x
      = R.F q - ∫ x, R.stein q (x j) * ((∑ k, u x k * s x k) + (∑ k, du x k) - R.r (x j)) * p x := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have dj : ∀ x, du x j = 0 := fun x => by
    have h := hdu j x
    simp only [hu] at h
    unfold HasLineDerivAt at h
    exact h.unique (hasDerivAt_const _ _)
  have base := cdf_identity_linear (volume : Measure (ι → ℝ)) ℓ (Pi.single j 1) (by simp [ℓ]) R q
    (s := fun x => s x j) (hs j) hp h1 hf hfs
  have J : ∀ k ∈ Finset.univ.erase j,
      Integrable fun x : ι → ℝ => R.stein q (x j) * (du x k + u x k * s x k) * p x := fun k _ => by
    refine ((i1 k).add (i2 k)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring
  have z : ∫ x : ι → ℝ, ∑ k ∈ Finset.univ.erase j,
      R.stein q (x j) * (du x k + u x k * s x k) * p x = 0 := by
    rw [integral_finsetSum _ J]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact extra_linear (volume : Measure (ι → ℝ)) ℓ (R.stein q) (Pi.single k 1)
      (by simp [ℓ, (Finset.ne_of_mem_erase hk).symm]) (hs k) (hdu k) (i0 k) (i1 k) (i2 k)
  have e : (fun x : ι → ℝ => R.stein q (x j)
        * ((∑ k, u x k * s x k) + (∑ k, du x k) - R.r (x j)) * p x)
      = fun x => R.stein q (x j) * (s x j - R.r (x j)) * p x
        + ∑ k ∈ Finset.univ.erase j, R.stein q (x j) * (du x k + u x k * s x k) * p x := by
    funext x
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ (fun k => u x k * s x k) (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => du x k) (Finset.mem_univ j), hu, dj]
    ring
  rw [e, integral_add hfs (integrable_finsetSum _ J), z, add_zero]
  exact base

/-- **Theorem 1 for a linear combination** `a·x`, with a constant direction `u`, `a·u = 1`. -/
theorem theorem1_linear (a u : ι → ℝ) (hu : a ⬝ᵥ u = 1) (R : Reference) (q : ℝ)
    {p : (ι → ℝ) → ℝ} {s : (ι → ℝ) → ι → ℝ}
    (hs : ∀ x, HasLineDerivAt ℝ p ((u ⬝ᵥ s x) * p x) x u)
    (hp : Integrable p) (h1 : ∫ x, p x = 1)
    (hf : Integrable fun x => R.stein q (a ⬝ᵥ x) * p x)
    (hfs : Integrable fun x => R.stein q (a ⬝ᵥ x) * (u ⬝ᵥ s x - R.r (a ⬝ᵥ x)) * p x) :
    ∫ x in {x : ι → ℝ | a ⬝ᵥ x ≤ q}, p x
      = R.F q - ∫ x, R.stein q (a ⬝ᵥ x) * (u ⬝ᵥ s x - R.r (a ⬝ᵥ x)) * p x := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i
  have hℓ : ∀ x, ℓ x = a ⬝ᵥ x := fun x => by simp [ℓ, dotProduct]
  have := cdf_identity_linear (volume : Measure (ι → ℝ)) ℓ u (by rw [hℓ, hu]) R q
    (s := fun x => u ⬝ᵥ s x) hs hp h1 (by simpa only [hℓ] using hf) (by simpa only [hℓ] using hfs)
  simpa only [hℓ] using this

/-- **Equation (4)**, for any coordinate `j` and any differentiable vector field `u` with
`u_j = 1`: `E[φ(x_j) (u·s + div u)] = -E[φ'(x_j)]`. -/
theorem equation4 (j : ι) {φ φ' : ℝ → ℝ} {p : (ι → ℝ) → ℝ} {u s du : (ι → ℝ) → ι → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hu : ∀ x, u x j = 1)
    (hs : ∀ k x, HasLineDerivAt ℝ p (s x k * p x) x (Pi.single k 1))
    (hdu : ∀ k x, HasLineDerivAt ℝ (fun x => u x k) (du x k) x (Pi.single k 1))
    (hf : Integrable fun x => φ' (x j) * p x)
    (i0 : ∀ k, Integrable fun x => φ (x j) * u x k * p x)
    (i1 : ∀ k, Integrable fun x => φ (x j) * du x k * p x)
    (i2 : ∀ k, Integrable fun x => φ (x j) * u x k * (s x k * p x)) :
    ∫ x, φ (x j) * ((∑ k, u x k * s x k) + ∑ k, du x k) * p x = -∫ x, φ' (x j) * p x := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have dj : ∀ x, du x j = 0 := fun x => by
    have h := hdu j x
    simp only [hu] at h
    unfold HasLineDerivAt at h
    exact h.unique (hasDerivAt_const _ _)
  have a0 : Integrable fun x : ι → ℝ => φ (x j) * p x := by simpa [hu] using i0 j
  have a2 : Integrable fun x : ι → ℝ => φ (x j) * (s x j * p x) := by simpa [hu] using i2 j
  have base := score_identity_linear (volume : Measure (ι → ℝ)) ℓ (Pi.single j 1) (by simp [ℓ])
    (s := fun x => s x j) hφ (hs j) a0 hf a2
  have J : ∀ k ∈ Finset.univ.erase j,
      Integrable fun x : ι → ℝ => φ (x j) * (du x k + u x k * s x k) * p x := fun k _ => by
    refine ((i1 k).add (i2 k)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring
  have z : ∫ x : ι → ℝ, ∑ k ∈ Finset.univ.erase j,
      φ (x j) * (du x k + u x k * s x k) * p x = 0 := by
    rw [integral_finsetSum _ J]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact extra_linear (volume : Measure (ι → ℝ)) ℓ φ (Pi.single k 1)
      (by simp [ℓ, (Finset.ne_of_mem_erase hk).symm]) (hs k) (hdu k) (i0 k) (i1 k) (i2 k)
  have e : (fun x : ι → ℝ => φ (x j) * ((∑ k, u x k * s x k) + ∑ k, du x k) * p x)
      = fun x => φ (x j) * (s x j * p x)
        + ∑ k ∈ Finset.univ.erase j, φ (x j) * (du x k + u x k * s x k) * p x := by
    funext x
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ (fun k => u x k * s x k) (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => du x k) (Finset.mem_univ j), hu, dj]
    ring
  rw [e, integral_add a2 (integrable_finsetSum _ J), z, add_zero]
  exact base

/-- **Theorem 4**, for a linear combination `a·x`; the coordinate `j` is `a = Pi.single j 1`.
`D` is assumed finite; otherwise the paper's bound says nothing. -/
theorem theorem4 (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a m : ι → ℝ) (hσ : 0 < √(a ⬝ᵥ S *ᵥ a))
    {s : (ι → ℝ) → ι → ℝ} (hs : Measurable s)
    (hD : Integrable (fun x => (s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))) P) (q : ℝ) :
    Var[fun x => (gauss.affine (a ⬝ᵥ m) _ hσ).F q - (gauss.affine (a ⬝ᵥ m) _ hσ).stein q (a ⬝ᵥ x)
        * (((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ s x - (gauss.affine (a ⬝ᵥ m) _ hσ).r (a ⬝ᵥ x)); P]
      ≤ π / 8 * ∫ x, (s x + S⁻¹ *ᵥ (x - m)) ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m)) ∂P := by
  have hm : ∀ x, ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ s x - (gauss.affine (a ⬝ᵥ m) _ hσ).r (a ⬝ᵥ x)
      = (a ⬝ᵥ S *ᵥ (s x + S⁻¹ *ᵥ (x - m))) / (a ⬝ᵥ S *ᵥ a) := fun x => mismatch hS a (s x) x m hσ
  simp_rw [hm]
  refine variance_bound P hS.posSemidef a hσ (T := fun x => a ⬝ᵥ x)
    (g := fun x => s x + S⁻¹ *ᵥ (x - m)) ?_ ?_ hD _ _ q
  · simp only [dotProduct]; fun_prop
  · refine hs.add ?_
    refine Measurable.of_eval fun i => ?_
    simp only [mulVec, dotProduct, Pi.sub_apply]; fun_prop

/-- The hypothesis `0 < √(a·Σa)` of Theorem 4 holds for every `a ≠ 0`. -/
lemma sqrt_pos_of_ne_zero {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ι → ℝ} (ha : a ≠ 0) :
    0 < √(a ⬝ᵥ S *ᵥ a) :=
  Real.sqrt_pos.2 (by simpa using hS.dotProduct_mulVec_pos ha)

omit [DecidableEq ι] in
/-- The variance in Theorem 4 is that of a square-integrable variable, and not a default value. -/
theorem variance_not_junk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a : ι → ℝ)
    (hσ : 0 < √(a ⬝ᵥ S *ᵥ a)) {T : Ω → ℝ} {g : Ω → ι → ℝ} (hT : Measurable T) (hg : Measurable g)
    (hD : Integrable (fun ω => g ω ⬝ᵥ S *ᵥ g ω) P) (c m q : ℝ) :
    MemLp (fun ω => c - (gauss.affine m _ hσ).stein q (T ω)
        * ((a ⬝ᵥ S *ᵥ g ω) / (a ⬝ᵥ S *ᵥ a))) 2 P := by
  have h0 : 0 < a ⬝ᵥ S *ᵥ a := Real.sqrt_pos.1 hσ
  have hlin : Measurable fun ω => a ⬝ᵥ S *ᵥ g ω := by simp only [dotProduct, mulVec]; fun_prop
  have hZm : Measurable fun ω => (gauss.affine m _ hσ).stein q (T ω)
      * ((a ⬝ᵥ S *ᵥ g ω) / (a ⬝ᵥ S *ᵥ a)) :=
    (((gauss.affine m _ hσ).continuous_stein q).measurable.comp hT).mul (hlin.div_const _)
  refine (memLp_const c).sub ((memLp_two_iff_integrable_sq hZm.aestronglyMeasurable).2 ?_)
  refine (hD.const_mul ((√(a ⬝ᵥ S *ᵥ a) * (√(2 * π) / 4)) ^ 2 / (a ⬝ᵥ S *ᵥ a))).mono'
    (hZm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, div_pow]
  have b1 : (gauss.affine m _ hσ).stein q (T ω) ^ 2 ≤ (√(a ⬝ᵥ S *ᵥ a) * (√(2 * π) / 4)) ^ 2 := by
    refine pow_le_pow_left₀ ((gauss.affine m _ hσ).stein_pos _ _).le ?_ 2
    rw [Reference.stein_affine]
    exact mul_le_mul_of_nonneg_left (stein_gauss_le _ _) hσ.le
  have b2 := cauchy_schwarz hS a (g ω)
  calc _ ≤ (√(a ⬝ᵥ S *ᵥ a) * (√(2 * π) / 4)) ^ 2
        * (((a ⬝ᵥ S *ᵥ a) * (g ω ⬝ᵥ S *ᵥ g ω)) / (a ⬝ᵥ S *ᵥ a) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- For a normal posterior, whose score along `u` is that of the reference, `P(a·x ≤ q) = F q`. -/
theorem gaussian_exact {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a m : ι → ℝ) (hσ : 0 < √(a ⬝ᵥ S *ᵥ a)) (q : ℝ) {p : (ι → ℝ) → ℝ}
    (hs : ∀ x, HasLineDerivAt ℝ p
      ((((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ (-(S⁻¹ *ᵥ (x - m)))) * p x) x ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a))
    (hp : Integrable p) (h1 : ∫ x, p x = 1) :
    ∫ x in {x : ι → ℝ | a ⬝ᵥ x ≤ q}, p x = (gauss.affine (a ⬝ᵥ m) _ hσ).F q := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i
  have hℓ : ∀ x, ℓ x = a ⬝ᵥ x := fun x => by simp [ℓ, dotProduct]
  have h0 : 0 < a ⬝ᵥ S *ᵥ a := Real.sqrt_pos.1 hσ
  set G := gauss.affine (a ⬝ᵥ m) _ hσ with hG
  have z : ∀ x, ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ (-(S⁻¹ *ᵥ (x - m))) - G.r (a ⬝ᵥ x) = 0 := fun x => by
    rw [hG, mismatch hS a _ x m hσ]; simp
  have hf : Integrable fun x => G.stein q (ℓ x) * p x :=
    hp.bdd_mul (c := √(a ⬝ᵥ S *ᵥ a) * (√(2 * π) / 4))
      ((G.continuous_stein q).comp ℓ.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (G.stein_pos q _).le, hG, Reference.stein_affine]
        exact mul_le_mul_of_nonneg_left (stein_gauss_le _ _) hσ.le)
  have := cdf_identity_linear (volume : Measure (ι → ℝ)) ℓ ((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a)
    (by rw [hℓ, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ h0.ne']) G q hs hp h1 hf
    (by simp only [hℓ, z, mul_zero, zero_mul]; exact integrable_zero _ _ _)
  simpa only [hℓ, z, mul_zero, zero_mul, integral_zero, sub_zero] using this

/-- For a normal posterior the corrected value at every single draw `x` is `F q`. By `gaussian_exact`
this is `P(a·x ≤ q)`. -/
theorem gaussian_every_draw {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a m : ι → ℝ) (hσ : 0 < √(a ⬝ᵥ S *ᵥ a)) (q : ℝ) (x : ι → ℝ) :
    (gauss.affine (a ⬝ᵥ m) _ hσ).F q - (gauss.affine (a ⬝ᵥ m) _ hσ).stein q (a ⬝ᵥ x)
        * (((a ⬝ᵥ S *ᵥ a)⁻¹ • S *ᵥ a) ⬝ᵥ (-(S⁻¹ *ᵥ (x - m))) - (gauss.affine (a ⬝ᵥ m) _ hσ).r (a ⬝ᵥ x))
      = (gauss.affine (a ⬝ᵥ m) _ hσ).F q := by
  rw [mismatch hS a _ x m hσ]; simp

/-- **Proposition 5 (cross-fitting)**: the average over `n` draws, each with law `P` and each
independent of what was learned, `θ`. The draws may depend on each other. -/
theorem proposition5 {Ω Θ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace X] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (P : Measure X)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (θ : Ω → Θ) (x : Fin n → Ω → X)
    (hθ : Measurable θ) (hx : ∀ i, Measurable (x i)) (hlaw : ∀ i, Pr.map (x i) = P)
    (hind : ∀ i, IndepFun θ (x i) Pr) (ψ : Θ → X → ℝ) (p : ℝ)
    (h : ∀ t, ∫ y, ψ t y ∂P = p)
    (hi : Integrable (fun z : Θ × X => ψ z.1 z.2) ((Pr.map θ).prod P)) :
    ∫ ω, (∑ i, ψ (θ ω) (x i ω)) / n ∂Pr = p := by
  have : IsProbabilityMeasure (Pr.map θ) := (Measure.isProbabilityMeasure_map_iff hθ.aemeasurable).2 inferInstance
  have hj : ∀ i, Pr.map (fun ω => (θ ω, x i ω)) = (Pr.map θ).prod P := fun i => by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hθ.aemeasurable (hx i).aemeasurable).1 (hind i),
      hlaw i]
  have hint : ∀ i, Integrable (fun ω => ψ (θ ω) (x i ω)) Pr := fun i => by
    have := hi; rw [← hj i] at this
    exact this.comp_measurable (hθ.prodMk (hx i))
  have hone : ∀ i, ∫ ω, ψ (θ ω) (x i ω) ∂Pr = p := fun i => by
    have e := integral_map (μ := Pr) (φ := fun ω => (θ ω, x i ω)) (hθ.prodMk (hx i)).aemeasurable
      (f := fun z : Θ × X => ψ z.1 z.2) (by rw [hj i]; exact hi.1)
    rw [← e, hj i]; exact crossfit _ P ψ p h hi
  rw [integral_div, integral_finsetSum _ fun i _ => hint i]
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Squirrel
