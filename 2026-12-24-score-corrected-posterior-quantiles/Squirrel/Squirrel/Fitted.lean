import Squirrel.Examples
/-!
* `fitted`, `methodReference`: every reference that step 2 of the method can fit with a negative
  coefficient of `z_j` is a positive differentiable probability density, so Theorem 1 applies to it.
* `weighted_exact`: a weighted mean of the plain and the corrected value has the right mean
  (the sentence after Proposition 5).
-/
open MeasureTheory Set Filter Topology Real
namespace Squirrel

lemma primitive_deriv {r : ℝ → ℝ} (hr : Continuous r) (z : ℝ) :
    HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, r t) (r z) z :=
  intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
    (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt

/-- `∫₀ᶻ r ≤ c z²/2 + K |z|` if `r` differs from `c z` by at most `K`. -/
lemma primitive_le {r : ℝ → ℝ} (hr : Continuous r) {c K : ℝ} (hb : ∀ z, |r z - c * z| ≤ K) (z : ℝ) :
    ∫ t in (0 : ℝ)..z, r t ≤ c * z ^ 2 / 2 + K * |z| := by
  have h1 : ∫ t in (0 : ℝ)..z, r t = (∫ t in (0 : ℝ)..z, (r t - c * t)) + c * z ^ 2 / 2 := by
    have hl : IntervalIntegrable (fun t : ℝ => c * t) volume 0 z :=
      (by fun_prop : Continuous fun t : ℝ => c * t).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) hl,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := z) (C := K)
    (f := fun t => r t - c * t) fun t _ => hb t
  rw [sub_zero] at h2
  have := (le_abs_self _).trans h2
  linarith

lemma integrable_exp_primitive {r : ℝ → ℝ} (hr : Continuous r) {c K : ℝ} (hc : c < 0)
    (hb : ∀ z, |r z - c * z| ≤ K) : Integrable fun z => exp (∫ t in (0 : ℝ)..z, r t) := by
  have hcont : Continuous fun z => exp (∫ t in (0 : ℝ)..z, r t) :=
    (continuous_iff_continuousAt.2 fun z => (primitive_deriv hr z).continuousAt).rexp
  have hg := (integrable_exp_neg_mul_sq (b := -c / 4) (by linarith)).const_mul (exp (-K ^ 2 / c))
  refine hg.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
  refine (primitive_le hr hb z).trans ?_
  have hK : K * |z| ≤ -K ^ 2 / c + -(c / 4) * |z| ^ 2 := by
    have h : 0 ≤ (K + c / 2 * |z|) ^ 2 / -c := by
      have : 0 < -c := by linarith
      positivity
    have e : (K + c / 2 * |z|) ^ 2 / -c = -K ^ 2 / c - K * |z| - c / 4 * |z| ^ 2 := by
      have := hc.ne
      field_simp; ring
    linarith
  rw [sq_abs] at hK
  linarith

/-- The reference whose score is a given continuous function `r` with `|r z - c z| ≤ K`, `c < 0`. -/
noncomputable def fitted (r : ℝ → ℝ) (hr : Continuous r) (c K : ℝ) (hc : c < 0)
    (hb : ∀ z, |r z - c * z| ≤ K) : Reference where
  ρ z := exp (∫ t in (0 : ℝ)..z, r t) / ∫ y, exp (∫ t in (0 : ℝ)..y, r t)
  r := r
  pos z := div_pos (exp_pos _) (integral_exp_pos (integrable_exp_primitive hr hc hb))
  hasDeriv z := ((primitive_deriv hr z).exp.div_const _).congr_deriv (by ring)
  integrable := (integrable_exp_primitive hr hc hb).div_const _
  total := by
    rw [integral_div, div_self (integral_exp_pos (integrable_exp_primitive hr hc hb)).ne']

/-- The five functions of `z_j` in step 2: `1, z, tanh z, 1/(1+z²), z/(1+z²)`. -/
noncomputable def methodScore (b : Fin 5 → ℝ) (z : ℝ) : ℝ :=
  b 0 + b 1 * z + b 2 * Real.tanh z + b 3 * (1 / (1 + z ^ 2)) + b 4 * (z / (1 + z ^ 2))

lemma continuous_methodScore (b : Fin 5 → ℝ) : Continuous (methodScore b) := by
  have h : ∀ z : ℝ, 1 + z ^ 2 ≠ 0 := fun z => by positivity
  have ht : Continuous Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'
  have hd : Continuous fun z : ℝ => 1 + z ^ 2 := by fun_prop
  have h1 : Continuous fun z : ℝ => 1 / (1 + z ^ 2) := continuous_const.div hd h
  have h2 : Continuous fun z : ℝ => z / (1 + z ^ 2) := continuous_id.div hd h
  unfold methodScore
  fun_prop

/-- Every fitted score with a negative coefficient of `z_j` is the score of a density to which
Theorem 1 applies. -/
noncomputable def methodReference (b : Fin 5 → ℝ) (hb : b 1 < 0) : Reference :=
  fitted (methodScore b) (continuous_methodScore b) (b 1) (|b 0| + |b 2| + |b 3| + |b 4|) hb fun z => by
    have h0 : 0 < 1 + z ^ 2 := by positivity
    have t1 : |Real.tanh z| ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (cosh_pos z), div_le_one (cosh_pos z)]
      rw [abs_le]; constructor <;> nlinarith [Real.exp_pos z, Real.exp_pos (-z), Real.sinh_eq z, Real.cosh_eq z]
    have t2 : |1 / (1 + z ^ 2)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one h0]; nlinarith [sq_nonneg z]
    have t3 : |z / (1 + z ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos h0, div_le_one h0]
      nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z]
    have e : methodScore b z - b 1 * z = b 0 + b 2 * Real.tanh z + b 3 * (1 / (1 + z ^ 2))
        + b 4 * (z / (1 + z ^ 2)) := by unfold methodScore; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) t1
    · exact mul_le_of_le_one_right (abs_nonneg _) t2
    · exact mul_le_of_le_one_right (abs_nonneg _) t3

/-- A weighted mean of the plain and the corrected value, with a weight `w` that does not depend on
the draw, has mean `P(x_j ≤ q)`: `V` is the bracketed term `u·s + div u - r(x_j)`. -/
theorem weighted_exact {ι : Type*} [Fintype ι] (j : ι) (R : Reference) (q w : ℝ)
    {p V : (ι → ℝ) → ℝ} (hp : Integrable p) (h1 : ∫ x, p x = 1)
    (hV : Integrable fun x => R.stein q (x j) * V x * p x)
    (id : ∫ x in {x : ι → ℝ | x j ≤ q}, p x = R.F q - ∫ x, R.stein q (x j) * V x * p x) :
    ∫ x, ((1 - w) * {x : ι → ℝ | x j ≤ q}.indicator 1 x
        + w * (R.F q - R.stein q (x j) * V x)) * p x = ∫ x in {x : ι → ℝ | x j ≤ q}, p x := by
  have hS : MeasurableSet {x : ι → ℝ | x j ≤ q} := measurableSet_le (measurable_pi_apply j) measurable_const
  have e : (fun x : ι → ℝ => ((1 - w) * {x : ι → ℝ | x j ≤ q}.indicator 1 x
        + w * (R.F q - R.stein q (x j) * V x)) * p x)
      = fun x => (1 - w) * {x : ι → ℝ | x j ≤ q}.indicator p x
          + (w * R.F q * p x - w * (R.stein q (x j) * V x * p x)) := by
    funext x
    by_cases hx : x ∈ {x : ι → ℝ | x j ≤ q}
    · simp only [indicator_of_mem hx, Pi.one_apply]; ring
    · simp only [indicator_of_notMem hx]; ring
  have i1 : Integrable fun x => (1 - w) * {x : ι → ℝ | x j ≤ q}.indicator p x :=
    (hp.indicator hS).const_mul _
  have i2 : Integrable fun x => w * R.F q * p x := hp.const_mul _
  have i3 : Integrable fun x => w * (R.stein q (x j) * V x * p x) := hV.const_mul _
  have i4 : Integrable fun x => w * R.F q * p x - w * (R.stein q (x j) * V x * p x) := i2.sub i3
  rw [e, integral_add i1 i4, integral_sub i2 i3, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator hS, h1]
  linear_combination (-w) * id

end Squirrel
