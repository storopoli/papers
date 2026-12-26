import Mathlib.Analysis.Calculus.ParametricIntegral
import Squirrel.Examples
/-!
* `marginal_density_formula`: the formula for `p_j` after Theorem 1, with the exchange of
  derivative and expectation.
* `jump_example`: the density proportional to `φ(x)(1 + 1(x > 0))` of the section on limits.
-/
open MeasureTheory Set Filter Topology Real
namespace Squirrel

namespace Reference
variable (R : Reference)

lemma F_mono : Monotone R.F := monotone_of_deriv_nonneg
  (fun x => (R.hasDerivAt_F x).differentiableAt)
  (fun x => by rw [(R.hasDerivAt_F x).deriv]; exact (R.pos x).le)

lemma stein_diff (x q₁ q₂ : ℝ) : R.stein q₂ x - R.stein q₁ x
    = ((R.F (min x q₂) - R.F (min x q₁)) - R.F x * (R.F q₂ - R.F q₁)) / R.ρ x := by
  simp only [stein]; ring

/-- On `[a, b]`, `q ↦ f_q(x)` is Lipschitz, with a constant that is a multiple of
`f_a(x) + f_b(x)`, uniformly in `x`. -/
lemma stein_lipschitz (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x, ∀ q₁ ∈ Icc a b, ∀ q₂ ∈ Icc a b,
    |R.stein q₂ x - R.stein q₁ x| ≤ C * (R.stein a x + R.stein b x) * |q₂ - q₁| := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) R.continuous_ρ.continuousOn
  have hM0 : ∀ y ∈ Icc a b, R.ρ y ≤ M := fun y hy => (le_abs_self _).trans (hM y hy)
  set c := R.F a * (1 - R.F b) with hc
  have hc0 : 0 < c := mul_pos (R.F_pos a) (by linarith [R.F_lt_one b])
  refine ⟨|M| / c, by positivity, fun x => ?_⟩
  -- it is enough to treat `q₁ ≤ q₂`
  have key : ∀ q₁ ∈ Icc a b, ∀ q₂ ∈ Icc a b, q₁ ≤ q₂ →
      |R.stein q₂ x - R.stein q₁ x| ≤ |M| / c * (R.stein a x + R.stein b x) * |q₂ - q₁| := by
    intro q₁ h₁ q₂ h₂ h
    have hΔ0 : 0 ≤ R.F q₂ - R.F q₁ := sub_nonneg.2 (R.F_mono h)
    have hΔ : R.F q₂ - R.F q₁ ≤ |M| * |q₂ - q₁| := by
      have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := R.F) (f' := R.ρ)
        (C := |M|) (fun y _ => (R.hasDerivAt_F y).hasDerivWithinAt)
        (fun y hy => (hM y hy).trans (le_abs_self M)) h₁ h₂
      exact (le_abs_self _).trans this
    have hρ := R.pos x
    have hFx0 := R.F_pos x
    have hFx1 := R.F_lt_one x
    -- the bound on the numerator, in units of `f_a + f_b`
    have num : |(R.F (min x q₂) - R.F (min x q₁)) - R.F x * (R.F q₂ - R.F q₁)| * c
        ≤ (R.F q₂ - R.F q₁) * ((R.F (min x a) - R.F x * R.F a) + (R.F (min x b) - R.F x * R.F b)) := by
      have hab : a ≤ b := h₁.1.trans h₁.2
      have hFa := R.F_pos a
      have hFb := R.F_lt_one b
      have hFab := R.F_mono hab
      have pa : 0 ≤ R.F (min x a) - R.F x * R.F a := by
        have := (R.stein_pos a x).le
        rw [stein] at this
        exact (div_nonneg_iff.1 this).elim (·.1) fun h => absurd h.2 (not_le.2 hρ)
      have pb : 0 ≤ R.F (min x b) - R.F x * R.F b := by
        have := (R.stein_pos b x).le
        rw [stein] at this
        exact (div_nonneg_iff.1 this).elim (·.1) fun h => absurd h.2 (not_le.2 hρ)
      rcases lt_or_ge x a with hx | hx
      · -- `x` below `[a, b]`
        have e1 : min x q₁ = x := min_eq_left (hx.le.trans h₁.1)
        have e2 : min x q₂ = x := min_eq_left (hx.le.trans h₂.1)
        have e3 : min x b = x := min_eq_left (hx.le.trans hab)
        rw [e1, e2, sub_self, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hFx0.le hΔ0), e3]
        rw [e3] at pb
        calc R.F x * (R.F q₂ - R.F q₁) * c
            = (R.F q₂ - R.F q₁) * (R.F a * (R.F x - R.F x * R.F b)) := by rw [hc]; ring
          _ ≤ (R.F q₂ - R.F q₁) * (1 * (R.F x - R.F x * R.F b)) := by
              gcongr; exact (R.F_lt_one a).le
          _ ≤ _ := by gcongr; linarith
      · rcases lt_or_ge b x with hx' | hx'
        · -- `x` above `[a, b]`
          have e1 : min x q₁ = q₁ := min_eq_right (h₁.2.trans hx'.le)
          have e2 : min x q₂ = q₂ := min_eq_right (h₂.2.trans hx'.le)
          have e3 : min x a = a := min_eq_right hx
          rw [e1, e2, e3, show R.F q₂ - R.F q₁ - R.F x * (R.F q₂ - R.F q₁)
            = (1 - R.F x) * (R.F q₂ - R.F q₁) by ring,
            abs_of_nonneg (mul_nonneg (by linarith) hΔ0)]
          rw [e3] at pa
          calc (1 - R.F x) * (R.F q₂ - R.F q₁) * c
              = (R.F q₂ - R.F q₁) * ((1 - R.F b) * (R.F a - R.F x * R.F a)) := by rw [hc]; ring
            _ ≤ (R.F q₂ - R.F q₁) * (1 * (R.F a - R.F x * R.F a)) := by
                gcongr; linarith [R.F_pos b]
            _ ≤ _ := by gcongr; linarith
        · -- `x` inside
          have m1 : R.F (min x q₁) ≤ R.F (min x q₂) := R.F_mono (min_le_min le_rfl h)
          have m2 : R.F (min x q₂) - R.F (min x q₁) ≤ R.F q₂ - R.F q₁ := by
            rcases le_total x q₁ with h' | h'
            · rw [min_eq_left h', min_eq_left (h'.trans h), sub_self]; exact hΔ0
            · rw [min_eq_right h']; gcongr; exact R.F_mono (min_le_right _ _)
          have b1 : |(R.F (min x q₂) - R.F (min x q₁)) - R.F x * (R.F q₂ - R.F q₁)|
              ≤ R.F q₂ - R.F q₁ := by
            rw [abs_le]; constructor <;> nlinarith
          have e3 : min x a = a := min_eq_right hx
          have hFxb := R.F_mono hx'
          rw [e3] at pa ⊢
          calc _ ≤ (R.F q₂ - R.F q₁) * c := by gcongr
            _ ≤ _ := by gcongr; rw [hc]; nlinarith
    rw [stein_diff, abs_div, abs_of_pos hρ]
    have e : R.stein a x + R.stein b x
        = ((R.F (min x a) - R.F x * R.F a) + (R.F (min x b) - R.F x * R.F b)) / R.ρ x := by
      simp only [stein]; ring
    have hs : 0 ≤ (R.F (min x a) - R.F x * R.F a) + (R.F (min x b) - R.F x * R.F b) := by
      have := (add_pos (R.stein_pos a x) (R.stein_pos b x)).le
      rw [e] at this
      exact (div_nonneg_iff.1 this).elim (·.1) fun h => absurd h.2 (not_le.2 hρ)
    rw [e, show ∀ A B D : ℝ, |M| / c * (A / B) * D = (|M| * D * A / c) / B from fun A B D => by ring]
    gcongr
    rw [le_div_iff₀ hc0]
    refine num.trans ?_
    gcongr
  intro q₁ h₁ q₂ h₂
  rcases le_total q₁ q₂ with h | h
  · exact key q₁ h₁ q₂ h₂ h
  · rw [abs_sub_comm, abs_sub_comm q₂]; exact key q₂ h₂ q₁ h₁ h

end Reference

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If the identity holds at every level `q`, with an integrand `f_q(x_j) B(x)`, it can be
differentiated in `q`. -/
theorem hasDerivAt_expectation (j : ι) (R : Reference) {B : (ι → ℝ) → ℝ}
    (hB : ∀ q, Integrable fun x => R.stein q (x j) * B x) (q : ℝ) :
    Integrable (fun x => R.ρ q * ((Iic (x j)).indicator 1 q - R.F (x j)) / R.ρ (x j) * B x) ∧
    HasDerivAt (fun q => ∫ x, R.stein q (x j) * B x)
      (∫ x, R.ρ q * ((Iic (x j)).indicator 1 q - R.F (x j)) / R.ρ (x j) * B x) q := by
  obtain ⟨C, hC0, hC⟩ := R.stein_lipschitz (q - 1) (q + 1)
  have hpos : ∀ y x, 0 < R.stein y x := R.stein_pos
  have hinv : Measurable fun x : ι → ℝ => (R.stein 0 (x j))⁻¹ :=
    ((R.continuous_stein 0).measurable.comp (measurable_pi_apply j)).inv
  have hBm : AEStronglyMeasurable B := by
    have h : AEStronglyMeasurable (fun x : ι → ℝ => R.stein 0 (x j) * B x * (R.stein 0 (x j))⁻¹) :=
      (hB 0).1.mul hinv.aestronglyMeasurable
    refine h.congr (ae_of_all _ fun x => ?_)
    have := (hpos 0 (x j)).ne'
    change R.stein 0 (x j) * B x * (R.stein 0 (x j))⁻¹ = B x
    field_simp
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := fun x => C * (R.stein (q - 1) (x j) + R.stein (q + 1) (x j)) * |B x|)
    (s := Icc (q - 1) (q + 1)) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (hB y).1) (hB q) ?_ ?_ ?_ ?_
  · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_) hBm
    have h1 : Measurable fun x : ι → ℝ => (Iic (x j)).indicator (1 : ℝ → ℝ) q := by
      have : (fun x : ι → ℝ => (Iic (x j)).indicator (1 : ℝ → ℝ) q)
          = {x : ι → ℝ | q ≤ x j}.indicator 1 := by
        funext x; simp [indicator, mem_Iic]
      rw [this]
      exact measurable_one.indicator (measurableSet_le measurable_const (measurable_pi_apply j))
    have h2 : Measurable fun x : ι → ℝ => R.F (x j) := R.continuous_F.measurable.comp (measurable_pi_apply j)
    have h3 : Measurable fun x : ι → ℝ => R.ρ (x j) := R.continuous_ρ.measurable.comp (measurable_pi_apply j)
    exact ((h1.sub h2).const_mul _).div h3
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul fun q₂ h₂ q₁ h₁ => ?_
    have h := hC (x j) q₁ h₁ q₂ h₂
    have h0 : 0 ≤ C * (R.stein (q - 1) (x j) + R.stein (q + 1) (x j)) :=
      mul_nonneg hC0 (add_pos (hpos _ _) (hpos _ _)).le
    rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg h0 (abs_nonneg _))]
    calc _ ≤ C * (R.stein (q - 1) (x j) + R.stein (q + 1) (x j)) * |q₂ - q₁| * |B x| := by gcongr
      _ = _ := by ring
  · have h := (((hB (q - 1)).norm.add (hB (q + 1)).norm)).const_mul C
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (hpos _ _)]
    ring
  · have hne : ∀ᵐ x : ι → ℝ, x j ≠ q := by
      rw [volume_pi]; exact Measure.ae_eval_ne (μ := fun _ : ι => (volume : Measure ℝ)) j q
    filter_upwards [hne] with x hx
    exact (R.hasDerivAt_stein_level (Ne.symm hx)).mul_const _

/-- **The formula for the marginal density** after Theorem 1, for a coordinate and any direction
field: under the hypotheses of Theorem 1 at every `q`, the distribution function of `x_j` is
differentiable at every `q`, with derivative
`ρ(q) - E[ρ(q)/ρ(x_j) (1(q ≤ x_j) - F(x_j)) (u·s + div u - r(x_j))]`. -/
theorem marginal_density_formula (j : ι) (R : Reference)
    {p : (ι → ℝ) → ℝ} {u s du : (ι → ℝ) → ι → ℝ} (hu : ∀ x, u x j = 1)
    (hs : ∀ k x, HasLineDerivAt ℝ p (s x k * p x) x (Pi.single k 1))
    (hdu : ∀ k x, HasLineDerivAt ℝ (fun x => u x k) (du x k) x (Pi.single k 1))
    (hp : Integrable p) (h1 : ∫ x, p x = 1)
    (ir : ∀ q, Integrable fun x => R.stein q (x j) * R.r (x j) * p x)
    (i0 : ∀ q k, Integrable fun x => R.stein q (x j) * u x k * p x)
    (i1 : ∀ q k, Integrable fun x => R.stein q (x j) * du x k * p x)
    (i2 : ∀ q k, Integrable fun x => R.stein q (x j) * u x k * (s x k * p x)) (q : ℝ) :
    HasDerivAt (fun q => ∫ x in {x : ι → ℝ | x j ≤ q}, p x)
      (R.ρ q - ∫ x, R.ρ q / R.ρ (x j) * ((if q ≤ x j then 1 else 0) - R.F (x j))
        * ((∑ k, u x k * s x k) + (∑ k, du x k) - R.r (x j)) * p x) q := by
  set B : (ι → ℝ) → ℝ :=
    fun x => ((∑ k, u x k * s x k) + (∑ k, du x k) - R.r (x j)) * p x with hBdef
  have hB : ∀ q, Integrable fun x => R.stein q (x j) * B x := fun q => by
    refine (((integrable_finsetSum Finset.univ fun k _ => i2 q k).add
      (integrable_finsetSum Finset.univ fun k _ => i1 q k)).sub (ir q)).congr
        (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, hBdef]
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      show ∑ k, R.stein q (x j) * u x k * (s x k * p x)
        = R.stein q (x j) * (∑ k, u x k * s x k) * p x by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring]
    ring
  have hid : ∀ q, ∫ x in {x : ι → ℝ | x j ≤ q}, p x
      = R.F q - ∫ x, R.stein q (x j) * B x := fun q => by
    have hfs : Integrable fun x => R.stein q (x j) * (s x j - R.r (x j)) * p x := by
      refine ((i2 q j).sub (ir q)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, hu]; ring
    rw [theorem1 j R q hu hs hdu hp h1 (by simpa [hu] using i0 q j) hfs (i0 q) (i1 q) (i2 q)]
    simp only [hBdef, mul_assoc]
  have h := (R.hasDerivAt_F q).sub (hasDerivAt_expectation j R hB q).2
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun q => hid q)).congr_deriv ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hBdef, indicator, mem_Iic, Pi.one_apply]
  ring

/-! ### A density with a jump -/

/-- The density proportional to `φ(x)(1 + 1(x > 0))`. -/
noncomputable def jumpDensity (x : ℝ) : ℝ := 2 / 3 * (gauss.ρ x * (1 + (Ioi 0).indicator 1 x))

/-- The example of the section on limits: a positive density, whose score is `-x` wherever it
exists, so that every corrected value is `F(0) = 1/2`; but `P(x ≤ 0) = 1/3`. -/
theorem jump_example :
    (∀ x, 0 < jumpDensity x) ∧ Integrable jumpDensity ∧ ∫ x, jumpDensity x = 1 ∧
    (∀ x, x ≠ 0 → HasDerivAt jumpDensity (-x * jumpDensity x) x) ∧
    (∀ x, gauss.F 0 - gauss.stein 0 x * (-x - gauss.r x) = 1 / 2) ∧
    ∫ x in Iic 0, jumpDensity x = 1 / 3 := by
  have hF : gauss.F 0 = 1 / 2 := by have := gauss_F_neg 0; rw [neg_zero] at this; linarith
  have hr : ∀ x, gauss.r x = -x := fun _ => rfl
  have hle : ∫ x in Iic (0 : ℝ), jumpDensity x = 1 / 3 := by
    have : ∫ x in Iic (0 : ℝ), jumpDensity x = ∫ x in Iic (0 : ℝ), 2 / 3 * gauss.ρ x :=
      setIntegral_congr_fun measurableSet_Iic fun x hx => by
        simp [jumpDensity, indicator, not_lt.2 (mem_Iic.1 hx)]
    rw [this, integral_const_mul, show ∫ x in Iic (0 : ℝ), gauss.ρ x = gauss.F 0 from rfl, hF]
    norm_num
  have hgt : ∫ x in Ioi (0 : ℝ), jumpDensity x = 2 / 3 := by
    have : ∫ x in Ioi (0 : ℝ), jumpDensity x = ∫ x in Ioi (0 : ℝ), 4 / 3 * gauss.ρ x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp only [jumpDensity, indicator_of_mem hx, Pi.one_apply]; ring
    have h2 := gauss.F_add 0
    rw [this, integral_const_mul]
    linarith
  have hint : Integrable jumpDensity := by
    have h := (gauss.integrable.add (gauss.integrable.indicator (measurableSet_Ioi (a := (0 : ℝ))))).const_mul (2 / 3)
    refine h.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [jumpDensity, Pi.add_apply, indicator_of_mem hx, Pi.one_apply]; ring
    · simp only [jumpDensity, Pi.add_apply, indicator_of_notMem hx]; ring
  refine ⟨fun x => ?_, hint, ?_, fun x hx => ?_, fun x => by rw [hr, sub_self, mul_zero, sub_zero, hF], hle⟩
  · have := gauss.pos x
    have h0 : 0 ≤ (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) x := indicator_nonneg (fun _ _ => zero_le_one) x
    unfold jumpDensity; positivity
  · rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hle, hgt]
    norm_num
  · have hc : (fun y => (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) y)
        =ᶠ[𝓝 x] fun _ => (Ioi (0 : ℝ)).indicator 1 x := by
      rcases lt_or_gt_of_ne hx with h | h
      · filter_upwards [Iio_mem_nhds h] with y hy
        simp [indicator, not_lt.2 (mem_Iio.1 hy).le, not_lt.2 h.le]
      · filter_upwards [Ioi_mem_nhds h] with y hy
        simp [indicator, mem_Ioi.1 hy, h]
    have h := ((gauss.hasDeriv x).mul_const (1 + (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) x)).const_mul (2 / 3)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hc] with y hy
      simp only [jumpDensity, hy]
    · rw [hr]; simp only [jumpDensity]; ring

end Squirrel
