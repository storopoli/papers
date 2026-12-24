import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Reference densities and the solution of the Stein equation
-/

open MeasureTheory Set Filter Topology Real

namespace Squirrel

/-- A positive, differentiable probability density on the line, with score `r = (log ρ)'`. -/
structure Reference where
  ρ : ℝ → ℝ
  r : ℝ → ℝ
  pos : ∀ x, 0 < ρ x
  hasDeriv : ∀ x, HasDerivAt ρ (r x * ρ x) x
  integrable : Integrable ρ
  total : ∫ x, ρ x = 1

namespace Reference

variable (R : Reference)

/-- The distribution function of the reference. -/
noncomputable def F (x : ℝ) : ℝ := ∫ t in Iic x, R.ρ t

/-- A solution of the Stein equation `f' + r f = 1(x ≤ q) - F q`. It is bounded for the normal
reference (`stein_gauss_le`), but not for every reference. -/
noncomputable def stein (q x : ℝ) : ℝ := (R.F (min x q) - R.F x * R.F q) / R.ρ x

lemma continuous_ρ : Continuous R.ρ :=
  continuous_iff_continuousAt.2 fun x => (R.hasDeriv x).continuousAt

lemma hasDerivAt_F (x : ℝ) : HasDerivAt R.F (R.ρ x) x := by
  have h : R.F = fun x => R.F 0 + ∫ t in (0 : ℝ)..x, R.ρ t := by
    funext y
    have := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := R.ρ) (a := 0) (b := y)
      R.integrable.integrableOn R.integrable.integrableOn
    simp only [F]
    linarith
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (R.continuous_ρ.intervalIntegrable _ _)
    (R.continuous_ρ.stronglyMeasurableAtFilter _ _) R.continuous_ρ.continuousAt).const_add _

lemma continuous_F : Continuous R.F :=
  continuous_iff_continuousAt.2 fun x => (R.hasDerivAt_F x).continuousAt

lemma F_add (x : ℝ) : R.F x + ∫ t in Ioi x, R.ρ t = 1 := by
  have h := setIntegral_union (μ := volume) (f := R.ρ) (Iic_disjoint_Ioi (le_refl x))
    measurableSet_Ioi R.integrable.integrableOn R.integrable.integrableOn
  rw [Iic_union_Ioi, setIntegral_univ, R.total] at h
  exact h.symm

lemma F_pos (x : ℝ) : 0 < R.F x := by
  rw [F, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (R.pos t).le)
    R.integrable.integrableOn]
  have : Function.support R.ρ = univ := by ext t; simp [(R.pos t).ne']
  simp [this]

lemma F_lt_one (x : ℝ) : R.F x < 1 := by
  have h : 0 < ∫ t in Ioi x, R.ρ t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (R.pos t).le)
      R.integrable.integrableOn]
    have : Function.support R.ρ = univ := by ext t; simp [(R.pos t).ne']
    simp [this]
  linarith [R.F_add x]

lemma tendsto_F_atBot : Tendsto R.F atBot (𝓝 0) :=
  tendsto_integral_Iic_zero (μ := volume) (f := R.ρ) tendsto_id

lemma continuous_stein (q : ℝ) : Continuous (R.stein q) :=
  ((R.continuous_F.comp (continuous_id.min continuous_const)).sub
    (R.continuous_F.mul continuous_const)).div R.continuous_ρ fun x => (R.pos x).ne'

/-- The Stein equation, away from the kink at `q`. -/
lemma hasDerivAt_stein {q x : ℝ} (hx : x ≠ q) :
    HasDerivAt (R.stein q)
      ((Iic q).indicator 1 x - R.F q - R.r x * R.stein q x) x := by
  have hρ := (R.pos x).ne'
  rcases lt_or_gt_of_ne hx with h | h
  · have hd := ((R.hasDerivAt_F x).sub ((R.hasDerivAt_F x).mul_const (R.F q))).div
      (R.hasDeriv x) hρ
    have he : R.stein q =ᶠ[𝓝 x] fun y => (R.F y - R.F y * R.F q) / R.ρ y := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [stein, min_eq_left (le_of_lt (mem_Iio.1 hy))]
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    simp only [stein, min_eq_left h.le, indicator_of_mem (mem_Iic.2 h.le), Pi.one_apply,
      Pi.sub_apply]
    field_simp
  · have hd := ((hasDerivAt_const x (R.F q)).sub ((R.hasDerivAt_F x).mul_const (R.F q))).div
      (R.hasDeriv x) hρ
    have he : R.stein q =ᶠ[𝓝 x] fun y => (R.F q - R.F y * R.F q) / R.ρ y := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [stein, min_eq_right (le_of_lt (mem_Ioi.1 hy))]
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    have : x ∉ Iic q := by simpa using h
    simp only [stein, min_eq_right h.le, indicator_of_notMem this, Pi.sub_apply]
    field_simp
    ring

lemma stein_pos (q x : ℝ) : 0 < R.stein q x := by
  refine div_pos ?_ (R.pos x)
  rcases le_total x q with h | h
  · rw [min_eq_left h]; nlinarith [R.F_pos x, R.F_lt_one q]
  · rw [min_eq_right h]; nlinarith [R.F_pos q, R.F_lt_one x]

/-- Differentiating in the level `q` gives the density form of Purohit, Schultz and Kofke. -/
lemma hasDerivAt_stein_level {q x : ℝ} (hx : q ≠ x) :
    HasDerivAt (fun q => R.stein q x)
      (R.ρ q * ((Iic x).indicator 1 q - R.F x) / R.ρ x) q := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hd := ((R.hasDerivAt_F q).sub ((R.hasDerivAt_F q).const_mul (R.F x))).div_const (R.ρ x)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds h] with y hy
      simp [stein, min_eq_right (le_of_lt (mem_Iio.1 hy))]
    · simp only [indicator_of_mem (mem_Iic.2 h.le), Pi.one_apply]; ring
  · have hd := ((hasDerivAt_const q (R.F x)).sub
      ((R.hasDerivAt_F q).const_mul (R.F x))).div_const (R.ρ x)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds h] with y hy
      simp [stein, min_eq_left (le_of_lt (mem_Ioi.1 hy))]
    · have : q ∉ Iic x := by simpa using h
      simp only [indicator_of_notMem this]; ring

/-- The reference with location `m` and scale `σ`. -/
noncomputable def affine (m σ : ℝ) (hσ : 0 < σ) : Reference where
  ρ x := R.ρ ((x - m) / σ) / σ
  r x := R.r ((x - m) / σ) / σ
  pos x := div_pos (R.pos _) hσ
  hasDeriv x := by
    have h : HasDerivAt (fun x : ℝ => (x - m) / σ) (1 / σ) x :=
      ((hasDerivAt_id x).sub_const m).div_const σ
    refine (((R.hasDeriv _).comp x h).div_const σ).congr_deriv ?_
    ring
  integrable := by
    have := ((R.integrable.comp_div hσ.ne').comp_sub_right m).div_const σ
    exact this
  total := by
    have h := integral_sub_right_eq_self (μ := volume) (fun x => R.ρ (x / σ) / σ) m
    rw [h, integral_div, Measure.integral_comp_div, R.total, abs_of_pos hσ, smul_eq_mul, mul_one,
      div_self hσ.ne']

lemma F_affine (m σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    (R.affine m σ hσ).F x = R.F ((x - m) / σ) := by
  have hd : ∀ y, HasDerivAt (fun y => (R.affine m σ hσ).F y - R.F ((y - m) / σ)) 0 y := by
    intro y
    have h : HasDerivAt (fun x : ℝ => (x - m) / σ) (1 / σ) y :=
      ((hasDerivAt_id y).sub_const m).div_const σ
    refine (((R.affine m σ hσ).hasDerivAt_F y).sub ((R.hasDerivAt_F _).comp y h)).congr_deriv ?_
    simp only [affine]; ring
  have hc : ∀ y, (R.affine m σ hσ).F y - R.F ((y - m) / σ)
      = (R.affine m σ hσ).F x - R.F ((x - m) / σ) := fun y =>
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y x
  have l1 : Tendsto (R.affine m σ hσ).F atBot (𝓝 0) := (R.affine m σ hσ).tendsto_F_atBot
  have l2 : Tendsto (fun y => R.F ((y - m) / σ)) atBot (𝓝 0) :=
    R.tendsto_F_atBot.comp ((tendsto_atBot_add_const_right _ (-m) tendsto_id).atBot_div_const hσ)
  have l := (l1.sub l2).congr hc
  have := tendsto_nhds_unique l tendsto_const_nhds
  linarith

lemma stein_affine (m σ : ℝ) (hσ : 0 < σ) (q x : ℝ) :
    (R.affine m σ hσ).stein q x = σ * R.stein ((q - m) / σ) ((x - m) / σ) := by
  have hmin : (min x q - m) / σ = min ((x - m) / σ) ((q - m) / σ) := by
    rcases le_total x q with h | h
    · rw [min_eq_left h, min_eq_left (by gcongr)]
    · rw [min_eq_right h, min_eq_right (by gcongr)]
  have := (R.pos ((x - m) / σ)).ne'
  simp only [stein, F_affine, hmin]
  simp only [affine]
  field_simp

end Reference


end Squirrel
