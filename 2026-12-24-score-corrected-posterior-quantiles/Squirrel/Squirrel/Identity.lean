import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Squirrel.Reference

/-!
# The identity (Theorem 1)

The parameter space is `ℝ × E`: the first factor is the coordinate whose quantiles are wanted,
the second holds all the others.
-/

open MeasureTheory Set Filter Topology Real

namespace Squirrel

/-- One line: a function with a kink times a density integrates its derivative to zero. -/
lemma line_zero {φ φ' p p' : ℝ → ℝ} {q : ℝ} (hc : Continuous φ)
    (hφ : ∀ t, t ≠ q → HasDerivAt φ (φ' t) t) (hp : ∀ t, HasDerivAt p (p' t) t)
    (h1 : Integrable fun t => φ' t * p t + φ t * p' t) (h2 : Integrable fun t => φ t * p t) :
    ∫ t, (φ' t * p t + φ t * p' t) = 0 := by
  have hd : ∀ t, t ≠ q → HasDerivAt (fun t => φ t * p t) (φ' t * p t + φ t * p' t) t :=
    fun t ht => (hφ t ht).mul (hp t)
  have hcp : Continuous fun t => φ t * p t :=
    hc.mul (continuous_iff_continuousAt.2 fun t => (hp t).continuousAt)
  have top : Tendsto (fun t => φ t * p t) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := q)
      (fun t ht => hd t (ne_of_gt ht)) h1.integrableOn h2.integrableOn
  have bot : Tendsto (fun t => φ t * p t) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := q - 1)
      (fun t ht => hd t (by have := mem_Iic.1 ht; intro h; linarith))
      h1.integrableOn h2.integrableOn
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := q),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1.integrableOn h1.integrableOn,
    integral_Iic_of_hasDerivAt_of_tendsto hcp.continuousWithinAt
      (fun t ht => hd t (ne_of_lt ht)) h1.integrableOn bot,
    integral_Ioi_of_hasDerivAt_of_tendsto hcp.continuousWithinAt
      (fun t ht => hd t (ne_of_gt ht)) h1.integrableOn top]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Integrating over `ℝ × E` along the lines in direction `(1, w)`. -/
lemma shear (w : E) :
    MeasurePreserving (fun x : ℝ × E => (x.1, x.2 + x.1 • w))
      ((volume : Measure ℝ).prod μ) ((volume : Measure ℝ).prod μ) :=
  (MeasurePreserving.id volume).skew_product (g := fun t y => y + t • w)
    (by fun_prop) (ae_of_all _ fun t => map_add_right_eq_self μ (t • w))

/-- The identity for a constant direction. `p` is a probability density on `ℝ × E`,
and `s` is its score in the direction `u = (1, w)`. The reference `R` is arbitrary. -/
theorem cdf_identity (R : Reference) (q : ℝ) (w : E) {p s : ℝ × E → ℝ}
    (hs : ∀ x, HasLineDerivAt ℝ p (s x * p x) x ((1 : ℝ), w))
    (hp : Integrable p (volume.prod μ)) (h1 : ∫ x, p x ∂(volume.prod μ) = 1)
    (hf : Integrable (fun x => R.stein q x.1 * p x) (volume.prod μ))
    (hfs : Integrable (fun x => R.stein q x.1 * (s x - R.r x.1) * p x) (volume.prod μ)) :
    ∫ x in {x | x.1 ≤ q}, p x ∂(volume.prod μ)
      = R.F q - ∫ x, R.stein q x.1 * (s x - R.r x.1) * p x ∂(volume.prod μ) := by
  set φ' : ℝ → ℝ := fun t => (Iic q).indicator 1 t - R.F q - R.r t * R.stein q t with hφ'
  set G : ℝ × E → ℝ := fun x => φ' x.1 * p x + R.stein q x.1 * (s x * p x) with hG
  have hS : MeasurableSet {x : ℝ × E | x.1 ≤ q} := measurableSet_le measurable_fst measurable_const
  have hGe : G = fun x => ({x : ℝ × E | x.1 ≤ q}.indicator p x - R.F q * p x)
      + R.stein q x.1 * (s x - R.r x.1) * p x := by
    funext x
    by_cases hx : x.1 ≤ q
    · simp only [hG, hφ', indicator_of_mem (mem_Iic.2 hx), Pi.one_apply,
        indicator_of_mem (show x ∈ {x : ℝ × E | x.1 ≤ q} from hx)]; ring
    · simp only [hG, hφ', indicator_of_notMem (show x.1 ∉ Iic q from hx),
        indicator_of_notMem (show x ∉ {x : ℝ × E | x.1 ≤ q} from hx)]; ring
  have hGi : Integrable G (volume.prod μ) := by
    rw [hGe]; exact ((hp.indicator hS).sub (hp.const_mul _)).add hfs
  have hT := shear μ w
  have key : ∫ x, G x ∂(volume.prod μ) = 0 := by
    have e1 : ∫ x, G x ∂(volume.prod μ)
        = ∫ x : ℝ × E, G (x.1, x.2 + x.1 • w) ∂(volume.prod μ) := by
      conv_lhs => rw [← hT.map_eq]
      exact integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hGi.1)
    have i1 : Integrable (fun x : ℝ × E => G (x.1, x.2 + x.1 • w)) (volume.prod μ) :=
      hT.integrable_comp_of_integrable hGi
    have i2 : Integrable (fun x : ℝ × E => R.stein q x.1 * p (x.1, x.2 + x.1 • w))
        (volume.prod μ) := hT.integrable_comp_of_integrable hf
    rw [e1, integral_prod_symm _ i1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [i1.prod_left_ae, i2.prod_left_ae] with y hy1 hy2
    refine line_zero (φ := R.stein q) (φ' := φ') (p := fun t => p (t, y + t • w))
      (p' := fun t => s (t, y + t • w) * p (t, y + t • w)) (q := q) (R.continuous_stein q)
      (fun t ht => R.hasDerivAt_stein ht) (fun t => ?_) hy1 hy2
    have h := hs (t, y + t • w)
    unfold HasLineDerivAt at h
    have h' := HasDerivAt.comp_sub_const t t (by simpa using h)
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    refine congrArg p (Prod.ext ?_ ?_)
    · simp
    · simp only [sub_smul]; abel
  have i3 : Integrable ({x : ℝ × E | x.1 ≤ q}.indicator p) (volume.prod μ) := hp.indicator hS
  have i4 : Integrable (fun x => R.F q * p x) (volume.prod μ) := hp.const_mul _
  have i5 : Integrable (fun x => {x : ℝ × E | x.1 ≤ q}.indicator p x - R.F q * p x)
      (volume.prod μ) := i3.sub i4
  have e2 : ∫ x, G x ∂(volume.prod μ) = (∫ x in {x : ℝ × E | x.1 ≤ q}, p x ∂(volume.prod μ)
      - R.F q) + ∫ x, R.stein q x.1 * (s x - R.r x.1) * p x ∂(volume.prod μ) := by
    rw [hGe, integral_add i5 hfs, integral_sub i3 i4, integral_indicator hS, integral_const_mul,
      h1, mul_one]
  linarith

/-- Extra directions. Moving the other coordinates by any smooth field `g` in a
direction `(0, v)` adds a term with mean zero, so it can be added freely to the direction. -/
theorem extra_direction (φ : ℝ → ℝ) (v : E) {p sv g dg : ℝ × E → ℝ}
    (hs : ∀ x, HasLineDerivAt ℝ p (sv x * p x) x ((0 : ℝ), v))
    (hg : ∀ x, HasLineDerivAt ℝ g (dg x) x ((0 : ℝ), v))
    (i0 : Integrable (fun x => φ x.1 * g x * p x) (volume.prod μ))
    (i1 : Integrable (fun x => φ x.1 * dg x * p x) (volume.prod μ))
    (i2 : Integrable (fun x => φ x.1 * g x * (sv x * p x)) (volume.prod μ)) :
    ∫ x, φ x.1 * (dg x + g x * sv x) * p x ∂(volume.prod μ) = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure ℝ).prod μ) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun x : ℝ × E => φ x.1 * g x) (f' := fun x => φ x.1 * dg x) (g := p)
    (g' := fun x => sv x * p x) (v := ((0 : ℝ), v)) (by simpa using i1) (by simpa using i2)
    (by simpa using i0) (fun x _ => ?_) (fun x _ => hs x)
  · simp only [ContinuousLinearMap.mul_apply'] at h
    have e : (fun x : ℝ × E => φ x.1 * (dg x + g x * sv x) * p x)
        = fun x => φ x.1 * dg x * p x + φ x.1 * g x * (sv x * p x) := by funext x; ring
    rw [e, integral_add i1 i2, h]; ring
  · have := (hg x)
    unfold HasLineDerivAt at this ⊢
    have h2 := this.const_mul (φ x.1)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp


/-- Theorem 1 on `ℝ × E`; `theorem1` in `Paper.lean` has the form of the paper. The identity for a direction field `u = (1, w) + ∑ₖ gₖ (0, vₖ)`, where the
`gₖ` are functions of all the coordinates. The integrand contains `u · ∇log p + div u`:
`s` is the score along `(1, w)`, `sv k` the score along `(0, vₖ)`, and `dg k` the derivative of
`gₖ` along `(0, vₖ)`. -/
theorem cdf_identity_field {κ : Type*} (K : Finset κ) (R : Reference) (q : ℝ) (w : E)
    (v : κ → E) {p s : ℝ × E → ℝ} {g dg sv : κ → ℝ × E → ℝ}
    (hs : ∀ x, HasLineDerivAt ℝ p (s x * p x) x ((1 : ℝ), w))
    (hsv : ∀ k x, HasLineDerivAt ℝ p (sv k x * p x) x ((0 : ℝ), v k))
    (hg : ∀ k x, HasLineDerivAt ℝ (g k) (dg k x) x ((0 : ℝ), v k))
    (hp : Integrable p (volume.prod μ)) (h1 : ∫ x, p x ∂(volume.prod μ) = 1)
    (hf : Integrable (fun x => R.stein q x.1 * p x) (volume.prod μ))
    (hfs : Integrable (fun x => R.stein q x.1 * (s x - R.r x.1) * p x) (volume.prod μ))
    (i0 : ∀ k, Integrable (fun x => R.stein q x.1 * g k x * p x) (volume.prod μ))
    (i1 : ∀ k, Integrable (fun x => R.stein q x.1 * dg k x * p x) (volume.prod μ))
    (i2 : ∀ k, Integrable (fun x => R.stein q x.1 * g k x * (sv k x * p x)) (volume.prod μ)) :
    ∫ x in {x | x.1 ≤ q}, p x ∂(volume.prod μ)
      = R.F q - ∫ x, R.stein q x.1
          * ((s x + ∑ k ∈ K, (g k x * sv k x + dg k x)) - R.r x.1) * p x ∂(volume.prod μ) := by
  have j : ∀ k ∈ K, Integrable (fun x => R.stein q x.1 * (dg k x + g k x * sv k x) * p x)
      (volume.prod μ) := fun k _ => by
    refine ((i1 k).add (i2 k)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring
  have z : ∫ x, ∑ k ∈ K, R.stein q x.1 * (dg k x + g k x * sv k x) * p x ∂(volume.prod μ) = 0 := by
    rw [integral_finsetSum _ j]
    exact Finset.sum_eq_zero fun k _ =>
      extra_direction μ (R.stein q) (v k) (hsv k) (hg k) (i0 k) (i1 k) (i2 k)
  have e : (fun x => R.stein q x.1
        * ((s x + ∑ k ∈ K, (g k x * sv k x + dg k x)) - R.r x.1) * p x)
      = fun x => R.stein q x.1 * (s x - R.r x.1) * p x
        + ∑ k ∈ K, R.stein q x.1 * (dg k x + g k x * sv k x) * p x := by
    funext x
    have : ∑ k ∈ K, R.stein q x.1 * (dg k x + g k x * sv k x) * p x
        = R.stein q x.1 * (∑ k ∈ K, (g k x * sv k x + dg k x)) * p x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  rw [e, integral_add hfs (integrable_finsetSum _ j), z, add_zero]
  exact cdf_identity μ R q w hs hp h1 hf hfs

end Squirrel
