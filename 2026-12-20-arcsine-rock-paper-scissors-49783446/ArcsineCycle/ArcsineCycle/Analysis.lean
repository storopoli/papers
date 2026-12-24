import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Brownian limit: the computations

This file does **not** formalise Theorems 6 and 12 of the paper: Brownian motion, the path
decomposition at the maximum and the Feynman–Kac argument are not stated here.  It checks the
explicit calculus and algebra on which the proofs of those theorems rest, so that a slip in a
formula would be caught:

* Lemma 9: the stated function solves the two differential equations and is `C¹` at `0`;
* Corollary 10 and Lemma 11: the algebra turning the elementary integrals into the stated
  Laplace transforms;
* Theorem 12: the two definite integrals and the half-angle identity;
* Appendix A: the sign of the derivative used for monotonicity;
* the arithmetic from the bounds on `I₁`, `I₂` to the bounds on `p₁`, `p₂`.
-/

open Real

namespace ArcsineCycle

/-! ## Lemma 9: the Feynman–Kac equation -/

/-- The solution on `[0, x]`, up to the constant factor `e^x / D`. -/
noncomputable def uPos (ω σ z : ℝ) : ℝ :=
  exp (-z) * (cosh (ω * z) + σ / ω * sinh (ω * z))

/-- Its first derivative. -/
noncomputable def uPos' (ω σ z : ℝ) : ℝ :=
  exp (-z) * ((σ - 1) * cosh (ω * z) + (ω - σ / ω) * sinh (ω * z))

/-- Its second derivative. -/
noncomputable def uPos'' (ω σ z : ℝ) : ℝ :=
  exp (-z) * ((ω ^ 2 - 2 * σ + 1) * cosh (ω * z) + (σ * ω - 2 * ω + σ / ω) * sinh (ω * z))

/-- The solution on `(-∞, 0]`, up to the same constant factor. -/
noncomputable def uNeg (σ z : ℝ) : ℝ := exp ((σ - 1) * z)

private theorem hasDerivAt_exp_neg (z : ℝ) : HasDerivAt (fun z : ℝ => exp (-z)) (-exp (-z)) z := by
  simpa using (hasDerivAt_neg z).exp

private theorem hasDerivAt_mul_left (ω z : ℝ) : HasDerivAt (fun z : ℝ => ω * z) ω z := by
  simpa using (hasDerivAt_id z).const_mul ω

theorem hasDerivAt_uPos (ω σ z : ℝ) (hω : ω ≠ 0) : HasDerivAt (uPos ω σ) (uPos' ω σ z) z := by
  have h0 := hasDerivAt_mul_left ω z
  have h := (hasDerivAt_exp_neg z).mul (h0.cosh.add (h0.sinh.const_mul (σ / ω)))
  refine h.congr_deriv ?_
  unfold uPos'
  simp only [Pi.add_apply]
  field_simp
  ring

theorem hasDerivAt_uPos' (ω σ z : ℝ) (hω : ω ≠ 0) : HasDerivAt (uPos' ω σ) (uPos'' ω σ z) z := by
  have h0 := hasDerivAt_mul_left ω z
  have h := (hasDerivAt_exp_neg z).mul
    ((h0.cosh.const_mul (σ - 1)).add (h0.sinh.const_mul (ω - σ / ω)))
  refine h.congr_deriv ?_
  unfold uPos''
  simp only [Pi.add_apply]
  field_simp
  ring

/-- On `(0, x)`: `½ u'' + u' = a u` with `ω = √(1 + 2a)`. -/
theorem uPos_ode (ω σ a z : ℝ) (hω : ω ≠ 0) (h : ω ^ 2 = 1 + 2 * a) :
    1 / 2 * uPos'' ω σ z + uPos' ω σ z = a * uPos ω σ z := by
  have ha : a = (ω ^ 2 - 1) / 2 := by linarith
  subst ha
  unfold uPos uPos' uPos''
  field_simp
  ring

theorem hasDerivAt_uNeg (σ z : ℝ) : HasDerivAt (uNeg σ) ((σ - 1) * uNeg σ z) z := by
  have h := (hasDerivAt_mul_left (σ - 1) z).exp
  refine h.congr_deriv ?_
  unfold uNeg
  ring

theorem hasDerivAt_uNeg' (σ z : ℝ) :
    HasDerivAt (fun z => (σ - 1) * uNeg σ z) ((σ - 1) ^ 2 * uNeg σ z) z := by
  have h := (hasDerivAt_uNeg σ z).const_mul (σ - 1)
  refine h.congr_deriv ?_
  ring

/-- On `(-∞, 0)`: `½ u'' + u' = b u` with `σ = √(1 + 2b)`. -/
theorem uNeg_ode (σ b z : ℝ) (h : σ ^ 2 = 1 + 2 * b) :
    1 / 2 * ((σ - 1) ^ 2 * uNeg σ z) + (σ - 1) * uNeg σ z = b * uNeg σ z := by
  have hb : b = (σ ^ 2 - 1) / 2 := by linarith
  subst hb
  ring

/-- The two pieces agree at `0`, with value `1`. -/
theorem u_match (ω σ : ℝ) : uPos ω σ 0 = 1 ∧ uNeg σ 0 = 1 := by
  simp [uPos, uNeg]

/-- The derivatives of the two pieces agree at `0`. -/
theorem u'_match (ω σ : ℝ) : uPos' ω σ 0 = (σ - 1) * uNeg σ 0 := by
  simp [uPos', uNeg]

/-- The boundary value at `z = x` is `1` once the factor `e^x / D` is restored. -/
theorem u_boundary (ω σ x : ℝ) (hD : cosh (ω * x) + σ / ω * sinh (ω * x) ≠ 0) :
    exp x / (cosh (ω * x) + σ / ω * sinh (ω * x)) * uPos ω σ x = 1 := by
  have e : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  unfold uPos
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hD]
  linear_combination (cosh (ω * x) + σ / ω * sinh (ω * x)) * e

/-! ## Corollary 10: the transforms of `P₁` and `P₂` -/

/-- Lemma 9 at `z = 0`, `b = 0` gives `e^x R₂(x, ω)`. -/
theorem transform_P1 (ω C S E : ℝ) (hω : 0 < ω) (hC : 0 < C) (hS : 0 ≤ S) :
    E / (C + 1 / ω * S) = E * (ω / (ω * C + S)) := by
  have h1 : ω * C + S ≠ 0 := by positivity
  have h2 : C + 1 / ω * S ≠ 0 := by positivity
  field_simp

/-- Integrating Lemma 9 against `e^{-y}` gives `R₁(x, ω)`; here `C = cosh ωx`, `S = sinh ωx`,
and `S/ω + (C-1)/ω² + 1` is the value of the integral over `y`. -/
theorem transform_P2 (ω C S : ℝ) (hω : 0 < ω) (hC : 0 < C) (hS : 0 ≤ S) :
    (S / ω + (C - 1) / ω ^ 2 + 1) / (C + 1 / ω * S)
      = (ω * S + C - 1 + ω ^ 2) / (ω * (ω * C + S)) := by
  have h1 : ω * C + S ≠ 0 := by positivity
  have h2 : C + 1 / ω * S ≠ 0 := by positivity
  field_simp
  ring

/-- The antiderivative used for `P₂` and `N₂`:
`∫₀ˣ (cosh ω(x-y) + (σ/ω) sinh ω(x-y)) dy = sinh(ωx)/ω + σ (cosh(ωx) - 1)/ω²`. -/
theorem integral_cosh_sinh (ω σ x : ℝ) (hω : ω ≠ 0) :
    ∫ y in (0 : ℝ)..x, (cosh (ω * (x - y)) + σ / ω * sinh (ω * (x - y)))
      = sinh (ω * x) / ω + σ * (cosh (ω * x) - 1) / ω ^ 2 := by
  have hder : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun y => -(sinh (ω * (x - y)) / ω) - σ / ω ^ 2 * cosh (ω * (x - y)))
        (cosh (ω * (x - y)) + σ / ω * sinh (ω * (x - y))) y := by
    intro y _
    have h0 : HasDerivAt (fun y : ℝ => ω * (x - y)) (-ω) y := by
      have := ((hasDerivAt_id y).const_sub x).const_mul ω
      simpa using this
    have h := ((h0.sinh.div_const ω).neg).sub (h0.cosh.const_mul (σ / ω ^ 2))
    refine h.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · simp
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

/-! ## Lemma 11: the Laplace transforms of `N₁` and `N₂` -/

/-- Partial fractions for the first elementary integral. -/
theorem partial_fractions_sq (v α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α ^ 2 ≠ β ^ 2) :
    v ^ 2 / ((v ^ 2 + α ^ 2) * (v ^ 2 + β ^ 2))
      = (α ^ 2 / (v ^ 2 + α ^ 2) - β ^ 2 / (v ^ 2 + β ^ 2)) / (α ^ 2 - β ^ 2) := by
  have h1 : v ^ 2 + α ^ 2 ≠ 0 := by positivity
  have h2 : v ^ 2 + β ^ 2 ≠ 0 := by positivity
  have h3 : α ^ 2 - β ^ 2 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- Partial fractions for the second elementary integral. -/
theorem partial_fractions_one (v α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α ^ 2 ≠ β ^ 2) :
    1 / ((v ^ 2 + α ^ 2) * (v ^ 2 + β ^ 2))
      = (1 / (v ^ 2 + β ^ 2) - 1 / (v ^ 2 + α ^ 2)) / (α ^ 2 - β ^ 2) := by
  have h1 : v ^ 2 + α ^ 2 ≠ 0 := by positivity
  have h2 : v ^ 2 + β ^ 2 ≠ 0 := by positivity
  have h3 : α ^ 2 - β ^ 2 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- With `∫₀^∞ dv/(v² + c²) = π/(2c)`, the first elementary integral is `π/(2(α+β))`. -/
theorem elementary_sq (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α ^ 2 ≠ β ^ 2) :
    (α ^ 2 * (π / (2 * α)) - β ^ 2 * (π / (2 * β))) / (α ^ 2 - β ^ 2) = π / (2 * (α + β)) := by
  have h3 : α ^ 2 - β ^ 2 ≠ 0 := sub_ne_zero.mpr h
  have h4 : α - β ≠ 0 := by
    intro h'; apply h3; rw [show α = β by linarith]; ring
  have h5 : α + β ≠ 0 := by positivity
  have h6 : α ^ 2 - β ^ 2 = (α - β) * (α + β) := by ring
  rw [h6]
  field_simp

/-- With the same integral, the second elementary integral is `π/(2αβ(α+β))`. -/
theorem elementary_one (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α ^ 2 ≠ β ^ 2) :
    (π / (2 * β) - π / (2 * α)) / (α ^ 2 - β ^ 2) = π / (2 * α * β * (α + β)) := by
  have h3 : α ^ 2 - β ^ 2 ≠ 0 := sub_ne_zero.mpr h
  have h4 : α - β ≠ 0 := by
    intro h'; apply h3; rw [show α = β by linarith]; ring
  have h5 : α + β ≠ 0 := by positivity
  have h6 : α ^ 2 - β ^ 2 = (α - β) * (α + β) := by ring
  rw [h6]
  field_simp

/-- The integrand for `N₁` in the form to which `elementary_sq` applies, `α = coth x`.
Here `c = cosh x`, `s = sinh x`. -/
theorem kernel_N1 (v c s σ : ℝ) (hc : 0 < c) (hs : 0 < s) (hσ : 0 < σ) :
    v ^ 2 * s / ((c ^ 2 + v ^ 2 * s ^ 2) * (v ^ 2 + σ ^ 2))
      = 1 / s * (v ^ 2 / ((v ^ 2 + (c / s) ^ 2) * (v ^ 2 + σ ^ 2))) := by
  have h1 : c ^ 2 + v ^ 2 * s ^ 2 ≠ 0 := by positivity
  have h2 : v ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have h3 : v ^ 2 + (c / s) ^ 2 ≠ 0 := by positivity
  have h4 : v ^ 2 * s ^ 2 + c ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Laplace transform of the mixture for `N₁` is `e^x / (cosh x + σ sinh x)`,
which is `E[e^{-b N₁}]` from Corollary 10. -/
theorem laplace_N1 (E c s σ : ℝ) (hc : 0 < c) (hs : 0 < s) (hσ : 0 < σ) :
    2 / π * E * (1 / s * (π / (2 * (c / s + σ)))) = E / (c + σ * s) := by
  have h1 : c / s + σ ≠ 0 := by positivity
  have h2 : c + σ * s ≠ 0 := by positivity
  have h3 : π ≠ 0 := pi_ne_zero
  field_simp

/-- The integrand for `N₂` in the form to which the elementary integrals apply. -/
theorem kernel_N2 (v c s σ : ℝ) (hc : 0 < c) (hs : 0 < s) (hσ : 0 < σ) :
    (v ^ 2 * (c - 1) + c) / ((c ^ 2 + v ^ 2 * s ^ 2) * (v ^ 2 + σ ^ 2))
      = 1 / s ^ 2 * ((c - 1) * (v ^ 2 / ((v ^ 2 + (c / s) ^ 2) * (v ^ 2 + σ ^ 2)))
          + c * (1 / ((v ^ 2 + (c / s) ^ 2) * (v ^ 2 + σ ^ 2)))) := by
  have h1 : c ^ 2 + v ^ 2 * s ^ 2 ≠ 0 := by positivity
  have h2 : v ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have h3 : v ^ 2 + (c / s) ^ 2 ≠ 0 := by positivity
  have h4 : v ^ 2 * s ^ 2 + c ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Laplace transform of the mixture for `N₂`. -/
theorem laplace_N2 (c s σ : ℝ) (hc : 0 < c) (hs : 0 < s) (hσ : 0 < σ) :
    2 / π * (1 / s ^ 2 * ((c - 1) * (π / (2 * (c / s + σ)))
        + c * (π / (2 * (c / s) * σ * (c / s + σ)))))
      = ((c - 1) / s + 1 / σ) / (c + σ * s) := by
  have h1 : c / s + σ ≠ 0 := by positivity
  have h2 : c + σ * s ≠ 0 := by positivity
  have h3 : π ≠ 0 := pi_ne_zero
  field_simp

/-- It differs from `E[e^{-b N₂}]` of Corollary 10 exactly by the atom `(c-1)/s = tanh(x/2)`. -/
theorem laplace_N2_atom (c s σ : ℝ) (hc : 0 < c) (hs : 0 < s) (hσ : 0 < σ)
    (h : c ^ 2 - s ^ 2 = 1) :
    ((c - 1) / s + 1 / σ) / (c + σ * s)
      = (s + σ * (c - 1) + 1 / σ) / (c + σ * s) - (c - 1) / s := by
  have h2 : c + σ * s ≠ 0 := by positivity
  have h3 : s ^ 2 = c ^ 2 - 1 := by linarith
  field_simp
  ring_nf
  nlinarith [h3]

/-- `(cosh x - 1)/sinh x = tanh(x/2)`. -/
theorem cosh_sub_one_div_sinh (x : ℝ) (hx : 0 < x) : (cosh x - 1) / sinh x = tanh (x / 2) := by
  have hx2 : x = 2 * (x / 2) := by ring
  have hs : 0 < sinh (x / 2) := sinh_pos_iff.mpr (by linarith)
  have hc : 0 < cosh (x / 2) := cosh_pos _
  have hsq : cosh (x / 2) ^ 2 - sinh (x / 2) ^ 2 = 1 := by
    have := cosh_sq (x / 2); linarith
  conv_lhs => rw [hx2, cosh_two_mul, sinh_two_mul]
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [hsq]

/-! ## Theorem 12: the last zero -/

/-- The inner integral in the computation of `P(τ⁺ > g)`. -/
theorem integral_inner (x : ℝ) :
    ∫ y in (0 : ℝ)..x, exp (-y) * (1 - exp (-2 * (x - y))) = (1 - exp (-x)) ^ 2 := by
  have hder : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun y => -exp (-y) - exp (-2 * x) * exp y)
        (exp (-y) * (1 - exp (-2 * (x - y)))) y := by
    intro y _
    have h := ((hasDerivAt_exp_neg y).neg).sub ((Real.hasDerivAt_exp y).const_mul (exp (-2 * x)))
    refine h.congr_deriv ?_
    have e : exp (-2 * (x - y)) = exp (-2 * x) * exp y * exp y := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have e2 : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
    rw [e]
    linear_combination (exp (-2 * x) * exp y) * e2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · have e1 : exp (-2 * x) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    simp only [neg_zero, exp_zero, mul_one]
    rw [e1]
    linear_combination (-exp (-x)) * e2
  · apply Continuous.intervalIntegrable
    fun_prop

/-- `(1 - e^{-x})² / (1 - e^{-2x}) = (1 - e^{-x}) / (1 + e^{-x})`. -/
theorem ratio_inner (x : ℝ) (hx : 0 < x) :
    (1 - exp (-x)) ^ 2 / (1 - exp (-2 * x)) = (1 - exp (-x)) / (1 + exp (-x)) := by
  have e1 : exp (-2 * x) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
  have hlt : exp (-x) < 1 := by
    have := Real.exp_lt_exp.mpr (show -x < 0 by linarith)
    simpa using this
  have hpos : 0 < exp (-x) := exp_pos _
  have h1 : 1 - exp (-x) ≠ 0 := by linarith
  have h2 : 1 + exp (-x) ≠ 0 := by linarith
  have h3 : 1 - exp (-x) * exp (-x) ≠ 0 := by
    have : (1 - exp (-x) * exp (-x)) = (1 - exp (-x)) * (1 + exp (-x)) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  rw [e1, div_eq_div_iff h3 h2]
  ring

/-- `(1 - e^{-x}) / (1 + e^{-x}) = tanh(x/2)`. -/
theorem tanh_half (x : ℝ) : (1 - exp (-x)) / (1 + exp (-x)) = tanh (x / 2) := by
  have e1 : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
  have hp : 0 < exp (x / 2) := exp_pos _
  have hn : 0 < exp (-(x / 2)) := exp_pos _
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, e1]
  have h1 : 1 + exp (-(x / 2)) * exp (-(x / 2)) ≠ 0 := by positivity
  have h2 : (exp (x / 2) + exp (-(x / 2))) / 2 ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  linear_combination (-exp (-(x / 2))) * e2

/-- After the substitution `u = e^{-x}`: `∫₀¹ (1-u)/(1+u) du = 2 log 2 - 1`.
Hence `P(g > τ⁺) = 2 - 2 log 2`. -/
theorem integral_last_zero : ∫ u in (0 : ℝ)..1, (1 - u) / (1 + u) = 2 * log 2 - 1 := by
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => 2 * log (1 + u) - u) ((1 - u) / (1 + u)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hpos : (1 + u) ≠ 0 := by linarith [hu.1]
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    have h := ((h1.log hpos).const_mul 2).sub (hasDerivAt_id u)
    refine h.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · norm_num
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.div (f := fun u : ℝ => 1 - u) (g := fun u : ℝ => 1 + u)
      (continuous_const.sub continuous_id).continuousOn
      (continuous_const.add continuous_id).continuousOn ?_
    intro u hu
    have h0 : (0 : ℝ) < 1 + u := by linarith [hu.1]
    exact ne_of_gt h0

/-- The integral in the computation of `P(A⁺ > g | B₁ > 0)`, after `s = cos² φ`:
`∫₀^{π/4} 2 tan² φ dφ = 2 - π/2`, with `2 tan² = 2/cos² - 2`. -/
theorem integral_tan_sq : ∫ φ in (0 : ℝ)..(π / 4), (2 * (1 / cos φ ^ 2) - 2) = 2 - π / 2 := by
  have hcos : ∀ φ ∈ Set.uIcc (0 : ℝ) (π / 4), cos φ ≠ 0 := by
    intro φ hφ
    rw [Set.uIcc_of_le (by positivity)] at hφ
    apply ne_of_gt
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [hφ.1, hφ.2, pi_pos]
  have hder : ∀ φ ∈ Set.uIcc (0 : ℝ) (π / 4),
      HasDerivAt (fun φ => 2 * tan φ - 2 * φ) (2 * (1 / cos φ ^ 2) - 2) φ := by
    intro φ hφ
    have h := ((hasDerivAt_tan (hcos φ hφ)).const_mul 2).sub ((hasDerivAt_id φ).const_mul 2)
    refine h.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · rw [tan_pi_div_four]; simp; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div continuousOn_const
    · exact (continuous_cos.pow 2).continuousOn
    · intro φ hφ
      exact pow_ne_zero 2 (hcos φ hφ)

theorem two_tan_sq (φ : ℝ) (h : cos φ ≠ 0) : 2 * tan φ ^ 2 = 2 * (1 / cos φ ^ 2) - 2 := by
  rw [tan_eq_sin_div_cos]
  have := sin_sq_add_cos_sq φ
  field_simp
  linarith

/-- `P(A⁺ > g | B₁ > 0) = 1/2 + (1/π)(2 - π/2) = 2/π`, so `P(A⁺ > g) = 1/π`. -/
theorem last_zero_arithmetic :
    1 / 2 + 1 / π * (2 - π / 2) = 2 / π ∧ 1 / 2 * (2 / π) = 1 / π := by
  have h : π ≠ 0 := pi_ne_zero
  constructor
  · field_simp
    ring
  · field_simp

/-- The numerical values quoted in Theorem 12. -/
theorem last_zero_numerics :
    0.6816 < 1 - 1 / π ∧ 1 - 1 / π < 0.6818 ∧
    0.6137 < 2 - 2 * log 2 ∧ 2 - 2 * log 2 < 0.6138 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have h3 := log_two_gt_d9
  have h4 := log_two_lt_d9
  have hπ : 0 < π := pi_pos
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · have : 1 / π < 0.3184 := by rw [div_lt_iff₀ hπ]; linarith
    linarith
  · have : 0.3182 < 1 / π := by rw [lt_div_iff₀ hπ]; linarith
    linarith

/-! ## Appendix A -/

/-- The numerator of `∂R₁/∂X`; `c = cosh X`, `s = sinh X`. -/
theorem R1_derivative_numerator (ω c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) :
    (ω * c + s) * (ω * (ω * c + s)) - (ω * s + c - 1 + ω ^ 2) * (ω * (ω * s + c))
      = ω * (ω ^ 2 - 1) * (1 - ω * s - c) := by
  linear_combination (ω * (ω ^ 2 - 1)) * h

/-- It is non-positive, so `R₁` is decreasing in `x`. -/
theorem R1_derivative_numerator_nonpos (ω c s : ℝ) (hω : 1 ≤ ω) (hc : 1 ≤ c) (hs : 0 ≤ s) :
    ω * (ω ^ 2 - 1) * (1 - ω * s - c) ≤ 0 := by
  have h1 : 0 ≤ ω * (ω ^ 2 - 1) := by
    have : 0 ≤ ω ^ 2 - 1 := by nlinarith
    positivity
  have h2 : 1 - ω * s - c ≤ 0 := by
    have : 0 ≤ ω * s := by positivity
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-- From the enclosures of `I₁` and `I₂` to the bounds (3) on `p₁` and `p₂`. -/
theorem bounds_p (I₁ I₂ : ℝ) (h1 : 0.692636 ≤ I₁) (h1' : I₁ ≤ 0.695243)
    (h2 : 0.710236 ≤ I₂) (h2' : I₂ ≤ 0.712425) :
    (0.557394 ≤ 1 - 2 / π * I₁ ∧ 1 - 2 / π * I₁ ≤ 0.559055) ∧
    (0.546456 ≤ 1 - 2 / π * I₂ ∧ 1 - 2 / π * I₂ ≤ 0.547850) := by
  have hπ : 0 < π := pi_pos
  have hgt := pi_gt_d6
  have hlt := pi_lt_d6
  have key : ∀ I lo hi : ℝ, lo * π ≤ 2 * I → 2 * I ≤ hi * π →
      1 - hi ≤ 1 - 2 / π * I ∧ 1 - 2 / π * I ≤ 1 - lo := by
    intro I lo hi hlo hhi
    have e : 2 / π * I = 2 * I / π := by ring
    rw [e]
    constructor
    · have : 2 * I / π ≤ hi := by rw [div_le_iff₀ hπ]; exact hhi
      linarith
    · have : lo ≤ 2 * I / π := by rw [le_div_iff₀ hπ]; exact hlo
      linarith
  constructor
  · have := key I₁ 0.440945 0.442606 (by nlinarith) (by nlinarith)
    constructor <;> linarith [this.1, this.2]
  · have := key I₂ 0.452150 0.453544 (by nlinarith) (by nlinarith)
    constructor <;> linarith [this.1, this.2]

end ArcsineCycle
