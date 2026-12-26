import Squirrel.Identity

/-!
# Why the fit is a least-squares problem (Proposition 2)

Write `T = u · ∇log p + div u`. Regressing the score on functions of the chosen coordinate is
Hyvärinen's score matching for the reference, so it needs neither the marginal density nor its
normalising constant.
-/

open MeasureTheory Set Filter Topology Real

namespace Squirrel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Integration by parts against a function of the first coordinate, constant direction. -/
lemma score_identity_const (w : E) {φ φ' : ℝ → ℝ} {p s : ℝ × E → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hs : ∀ x, HasLineDerivAt ℝ p (s x * p x) x ((1 : ℝ), w))
    (i0 : Integrable (fun x => φ x.1 * p x) (volume.prod μ))
    (i1 : Integrable (fun x => φ' x.1 * p x) (volume.prod μ))
    (i2 : Integrable (fun x => φ x.1 * (s x * p x)) (volume.prod μ)) :
    ∫ x, φ x.1 * (s x * p x) ∂(volume.prod μ) = -∫ x, φ' x.1 * p x ∂(volume.prod μ) := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure ℝ).prod μ) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun x : ℝ × E => φ x.1) (f' := fun x => φ' x.1) (g := p)
    (g' := fun x => s x * p x) (v := ((1 : ℝ), w)) (by simpa using i1) (by simpa using i2)
    (by simpa using i0) (fun x _ => ?_) (fun x _ => hs x)
  · simpa only [ContinuousLinearMap.mul_apply'] using h
  · unfold HasLineDerivAt
    have h1 : HasDerivAt (fun t : ℝ => x.1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add x.1
    have h2 : HasDerivAt φ (φ' x.1) (x.1 + 0) := by simpa using hφ x.1
    have h3 := h2.comp (0 : ℝ) h1
    refine (h3.congr_deriv (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp

/-- `T` acts on functions of the first coordinate as the marginal score does:
`E[φ(x₁) T] = -E[φ'(x₁)]`, for a direction field as in Theorem 1. -/
theorem score_identity {κ : Type*} (K : Finset κ) (w : E) (v : κ → E) {φ φ' : ℝ → ℝ}
    {p s : ℝ × E → ℝ} {g dg sv : κ → ℝ × E → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hs : ∀ x, HasLineDerivAt ℝ p (s x * p x) x ((1 : ℝ), w))
    (hsv : ∀ k x, HasLineDerivAt ℝ p (sv k x * p x) x ((0 : ℝ), v k))
    (hg : ∀ k x, HasLineDerivAt ℝ (g k) (dg k x) x ((0 : ℝ), v k))
    (i0 : Integrable (fun x => φ x.1 * p x) (volume.prod μ))
    (i1 : Integrable (fun x => φ' x.1 * p x) (volume.prod μ))
    (i2 : Integrable (fun x => φ x.1 * (s x * p x)) (volume.prod μ))
    (j0 : ∀ k, Integrable (fun x => φ x.1 * g k x * p x) (volume.prod μ))
    (j1 : ∀ k, Integrable (fun x => φ x.1 * dg k x * p x) (volume.prod μ))
    (j2 : ∀ k, Integrable (fun x => φ x.1 * g k x * (sv k x * p x)) (volume.prod μ)) :
    ∫ x, φ x.1 * (s x + ∑ k ∈ K, (g k x * sv k x + dg k x)) * p x ∂(volume.prod μ)
      = -∫ x, φ' x.1 * p x ∂(volume.prod μ) := by
  have j : ∀ k ∈ K, Integrable (fun x => φ x.1 * (dg k x + g k x * sv k x) * p x)
      (volume.prod μ) := fun k _ => by
    refine ((j1 k).add (j2 k)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring
  have z : ∫ x, ∑ k ∈ K, φ x.1 * (dg k x + g k x * sv k x) * p x ∂(volume.prod μ) = 0 := by
    rw [integral_finsetSum _ j]
    exact Finset.sum_eq_zero fun k _ =>
      extra_direction μ φ (v k) (hsv k) (hg k) (j0 k) (j1 k) (j2 k)
  have e : (fun x => φ x.1 * (s x + ∑ k ∈ K, (g k x * sv k x + dg k x)) * p x)
      = fun x => φ x.1 * (s x * p x) + ∑ k ∈ K, φ x.1 * (dg k x + g k x * sv k x) * p x := by
    funext x
    have : ∑ k ∈ K, φ x.1 * (dg k x + g k x * sv k x) * p x
        = φ x.1 * (∑ k ∈ K, (g k x * sv k x + dg k x)) * p x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  rw [e, integral_add i2 (integrable_finsetSum _ j), z, add_zero]
  exact score_identity_const μ w hφ hs i0 i1 i2

/-- **Proposition 2.** The least-squares objective splits into a part without the reference and
Hyvärinen's score-matching objective `E[r² + 2 r']`. The hypothesis `h` is `score_identity`
with `φ = r`. -/
theorem score_matching {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {T r r' : Ω → ℝ}
    (h : ∫ ω, r ω * T ω ∂P = -∫ ω, r' ω ∂P) (hT : Integrable (fun ω => T ω ^ 2) P)
    (hr : Integrable (fun ω => r ω ^ 2) P) (hr' : Integrable r' P)
    (hrT : Integrable (fun ω => r ω * T ω) P) :
    ∫ ω, (T ω - r ω) ^ 2 ∂P = ∫ ω, T ω ^ 2 ∂P + ∫ ω, (r ω ^ 2 + 2 * r' ω) ∂P := by
  have e : (fun ω => (T ω - r ω) ^ 2) = fun ω => (T ω ^ 2 + r ω ^ 2) - 2 * (r ω * T ω) := by
    funext ω; ring
  have hs : Integrable (fun ω => T ω ^ 2 + r ω ^ 2) P := hT.add hr
  rw [e, integral_sub hs (hrT.const_mul 2), integral_add hT hr, integral_const_mul, h,
    integral_add hr (hr'.const_mul 2), integral_const_mul]
  ring

end Squirrel
