import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The limit constants `p₁` and `p₂` are larger than `1/2`

Theorem 6 of the paper gives the limits of the two unfair games as `p_j = 1 - (2/π) I_j`, where
`I_j` is the integral of `K_j(x, v) R_j(x, √(2 + v²))` over `x, v > 0`.  This file proves
`I₁ ≤ 0.774` and `I₂ ≤ 0.7827`, both below `π/4 = 0.7853…`, by the argument of Appendix C, and
deduces `p₁ > 1/2` and `p₂ > 1/2` (`half_lt_p₁`, `half_lt_p₂`).  No numerical integration is
used.  The integrals are Lebesgue integrals in Mathlib's sense, and the integrands are shown to
be integrable, so the bounds are not vacuous.

The notation is that of the paper: `r = √(1 + v²)`, `ω = √(2 + v²)`, `s = v / r`.
-/

open Real MeasureTheory Set Filter Topology

namespace ArcsineCycle.Limit

/-! ## The integrals -/

/-- The kernel `K₁` of Theorem 6. -/
noncomputable def K₁ (x v : ℝ) : ℝ :=
  v ^ 2 * sinh x / ((1 + v ^ 2) * (cosh x ^ 2 + v ^ 2 * sinh x ^ 2))

/-- The Laplace transform `R₁` of Theorem 6. -/
noncomputable def R₁ (x ω : ℝ) : ℝ :=
  (ω * sinh (ω * x) + cosh (ω * x) - 1 + ω ^ 2) / (ω * (ω * cosh (ω * x) + sinh (ω * x)))

/-- The kernel `K₂` of Theorem 6. -/
noncomputable def K₂ (x v : ℝ) : ℝ :=
  (v ^ 2 * (cosh x - 1) + cosh x) / ((1 + v ^ 2) * (cosh x ^ 2 + v ^ 2 * sinh x ^ 2))

/-- The Laplace transform `R₂` of Theorem 6. -/
noncomputable def R₂ (x ω : ℝ) : ℝ := ω / (ω * cosh (ω * x) + sinh (ω * x))

/-- The integral `I₁` of Theorem 6. -/
noncomputable def I₁ : ℝ := ∫ x in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), K₁ x v * R₁ x √(2 + v ^ 2)

/-- The integral `I₂` of Theorem 6. -/
noncomputable def I₂ : ℝ := ∫ x in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), K₂ x v * R₂ x √(2 + v ^ 2)

/-- The limit of `P(Alice beats Bob)`. -/
noncomputable def p₁ : ℝ := 1 - 2 / π * I₁

/-- The limit of `P(Bob beats Carol)`. -/
noncomputable def p₂ : ℝ := 1 - 2 / π * I₂

/-! ## Tools for lower integrals -/

/-- An upper bound for `∫ f` over `(a, ∞)` from an antiderivative `G` of a nonnegative majorant
`g`, when `G ≤ H` and `H → L` at infinity. -/
theorem lintegral_Ioi_le {f g G H : ℝ → ℝ} {a L : ℝ} (hc : ContinuousOn G (Ici a))
    (hd : ∀ x ∈ Ioi a, HasDerivAt G (g x) x) (hg : ∀ x ∈ Ioi a, 0 ≤ g x)
    (hfg : ∀ x ∈ Ioi a, f x ≤ g x) (hGH : ∀ᶠ x in atTop, G x ≤ H x)
    (hH : Tendsto H atTop (𝓝 L)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (L - G a) := by
  have hmono : MonotoneOn G (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) hc ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x hx).deriv]
      exact hg x hx
  have hle : ∀ x ∈ Ici a, G x ≤ L := by
    intro x hx
    refine ge_of_tendsto hH ?_
    filter_upwards [hGH, eventually_ge_atTop x] with y hy hxy
    exact (hmono hx (le_trans hx hxy) hxy).trans hy
  have hm : Monotone fun x => G (max a x) := fun x y h =>
    hmono (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl h)
  have hb : BddAbove (range fun x => G (max a x)) :=
    ⟨L, by rintro _ ⟨x, rfl⟩; exact hle _ (mem_Ici.2 (le_max_left _ _))⟩
  have ht : Tendsto G atTop (𝓝 (⨆ x, G (max a x))) := by
    refine (tendsto_atTop_ciSup hm hb).congr' ?_
    filter_upwards [eventually_ge_atTop a] with x hx
    rw [max_eq_right hx]
  have hl : (⨆ x, G (max a x)) ≤ L := ciSup_le fun x => hle _ (mem_Ici.2 (le_max_left _ _))
  have hint := integrableOn_Ioi_deriv_of_nonneg (hc a self_mem_Ici) hd hg ht
  calc ∫⁻ x in Ioi a, ENNReal.ofReal (f x) ≤ ∫⁻ x in Ioi a, ENNReal.ofReal (g x) :=
        setLIntegral_mono' measurableSet_Ioi fun x hx => ENNReal.ofReal_le_ofReal (hfg x hx)
    _ = ENNReal.ofReal (∫ x in Ioi a, g x) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hg x hx
    _ ≤ _ := by
        rw [integral_Ioi_of_hasDerivAt_of_tendsto (hc a self_mem_Ici) hd hint ht]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The same bound on a bounded interval. -/
theorem lintegral_Ioc_le {f g G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ x ∈ Ioc a b, 0 ≤ g x) (hfg : ∀ x ∈ Ioc a b, f x ≤ g x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (G b - G a) := by
  have hi : IntervalIntegrable g volume a b :=
    (hgc.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  calc ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) ≤ ∫⁻ x in Ioc a b, ENNReal.ofReal (g x) :=
        setLIntegral_mono' measurableSet_Ioc fun x hx => ENNReal.ofReal_le_ofReal (hfg x hx)
    _ = ENNReal.ofReal (∫ x in Ioc a b, g x) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hi)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hg x hx
    _ = _ := by
        rw [← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi]
        rwa [uIcc_of_le hab]

/-- Tonelli: a bound for the integral over `x` for every `v`, followed by a bound for the integral
over `v`, gives integrability on the quadrant and a bound for the iterated integral. -/
theorem double_integral_le {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : Measurable (Function.uncurry f)) (hf : ∀ x > 0, ∀ v > 0, 0 ≤ f x v)
    (hin : ∀ v > 0, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x v) ≤ ENNReal.ofReal (g v))
    (hout : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (g v) ≤ ENNReal.ofReal C) :
    IntegrableOn (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), f x v ≤ C := by
  have key : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (Function.uncurry f p)
      ≤ ENNReal.ofReal C := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
    exact (setLIntegral_mono' measurableSet_Ioi fun v hv => hin v (mem_Ioi.1 hv)).trans hout
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))] Function.uncurry f := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact hf _ hp.1 _ hp.2
  have hint : IntegrableOn (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0) :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hnn]
      exact key.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have h1 : ∫ x in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), f x v
      = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Function.uncurry f p := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
    rfl
  rw [h1, integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC key

/-! ## Alice against Bob: `I₁ < π/4` -/

theorem hasDerivAt_r (v : ℝ) : HasDerivAt (fun v : ℝ => √(1 + v ^ 2)) (v / √(1 + v ^ 2)) v := by
  have h : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add 1
  convert h.sqrt (by positivity) using 1
  field_simp

theorem hasDerivAt_ω (v : ℝ) : HasDerivAt (fun v : ℝ => √(2 + v ^ 2)) (v / √(2 + v ^ 2)) v := by
  have h : HasDerivAt (fun v : ℝ => 2 + v ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add 2
  convert h.sqrt (by positivity) using 1
  field_simp

/-- `R₁ ≤ 1/ω + (1 - 1/ω) / cosh ωx` -/
theorem R₁_le {x ω : ℝ} (hx : 0 < x) (hω : 1 < ω) :
    R₁ x ω ≤ 1 / ω + (1 - 1 / ω) / cosh (ω * x) := by
  have hω0 : 0 < ω := by linarith
  have hS : 0 < sinh (ω * x) := sinh_pos_iff.2 (by positivity)
  have hC : 1 ≤ cosh (ω * x) := one_le_cosh _
  have hC0 : 0 < cosh (ω * x) := by linarith
  have h1 : cosh (ω * x) ^ 2 = 1 + sinh (ω * x) ^ 2 := by rw [cosh_sq]; ring
  have hCS : sinh (ω * x) < cosh (ω * x) := sinh_lt_cosh _
  unfold R₁
  generalize sinh (ω * x) = S at *
  generalize cosh (ω * x) = C at *
  have e : 1 / ω + (1 - 1 / ω) / C - (ω * S + C - 1 + ω ^ 2) / (ω * (ω * C + S))
      = (ω - 1) * ((C - S) * (C - 1)) / (ω * C * (ω * C + S)) := by
    field_simp
    ring
  have : 0 ≤ (ω - 1) * ((C - S) * (C - 1)) / (ω * C * (ω * C + S)) := by
    have := mul_nonneg (sub_nonneg.2 hω.le) (mul_nonneg (sub_nonneg.2 hCS.le) (sub_nonneg.2 hC))
    positivity
  linarith

/-- `∫ K₁ dx ≤ v arsinh v / r³` (with equality, which is not needed). -/
theorem lintegral_K₁ {v : ℝ} (hv : 0 < v) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K₁ x v)
      ≤ ENNReal.ofReal (v / √(1 + v ^ 2) ^ 3 * arsinh v) := by
  have hr : 0 < √(1 + v ^ 2) := by positivity
  have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := sq_sqrt (by positivity)
  have hrv : v < √(1 + v ^ 2) := lt_sqrt_of_sq_lt (by linarith)
  have hars : arsinh v = log (v + √(1 + v ^ 2)) := rfl
  set r := √(1 + v ^ 2) with hrdef
  have hpos : ∀ x : ℝ, 0 < r * cosh x - v := fun x => by nlinarith [one_le_cosh x]
  have hpos' : ∀ x : ℝ, 0 < r * cosh x + v := fun x => by nlinarith [one_le_cosh x]
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun x => v / (2 * r ^ 3) * (log (r * cosh x - v) - log (r * cosh x + v))) (K₁ x v) x := by
    intro x
    have h1 := (((hasDerivAt_cosh x).const_mul r).sub_const v).log (hpos x).ne'
    have h2 := (((hasDerivAt_cosh x).const_mul r).add_const v).log (hpos' x).ne'
    convert (h1.sub h2).const_mul (v / (2 * r ^ 3)) using 1
    have hden : (1 + v ^ 2) * (cosh x ^ 2 + v ^ 2 * sinh x ^ 2)
        = r ^ 2 * ((r * cosh x - v) * (r * cosh x + v)) := by
      have : (r * cosh x - v) * (r * cosh x + v) = r ^ 2 * cosh x ^ 2 - v ^ 2 := by ring
      rw [this, hr2, sinh_sq]; ring
    have h3 := (hpos x).ne'
    have h4 := (hpos' x).ne'
    unfold K₁
    rw [hden]
    field_simp
    ring
  have key := lintegral_Ioi_le (f := fun x => K₁ x v) (g := fun x => K₁ x v) (H := fun _ => 0)
    (a := 0) (L := 0)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    (fun x hx => by
      have : 0 < sinh x := sinh_pos_iff.2 hx
      unfold K₁; positivity)
    (fun x _ => le_rfl)
    (Eventually.of_forall fun x => by
      have : log (r * cosh x - v) ≤ log (r * cosh x + v) := log_le_log (hpos x) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    tendsto_const_nhds
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h5 : log (r - v) = - log (v + r) := by
    rw [← log_inv]
    congr 1
    have : v + r ≠ 0 := by positivity
    field_simp
    nlinarith
  simp only [cosh_zero, mul_one]
  rw [hars, h5, add_comm r v]
  field_simp
  ring

/-- `z - z³/6 ≤ arctan (sinh z)` -/
theorem gd_ge {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 6 ≤ arctan (sinh z) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => arctan (sinh t) - (t - t ^ 3 / 6))
      (1 / cosh t - (1 - t ^ 2 / 2)) t := by
    intro t
    have h1 := (hasDerivAt_sinh t).arctan
    have h2 := (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)
    refine (h1.fun_sub h2).congr_deriv ?_
    have : cosh t ≠ 0 := (cosh_pos t).ne'
    rw [show 1 + sinh t ^ 2 = cosh t ^ 2 by rw [cosh_sq]; ring]
    norm_num
    field_simp
    ring
  have hm : Monotone (fun t => arctan (sinh t) - (t - t ^ 3 / 6)) := by
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    have h1 := cosh_le_exp_half_sq t
    have h2 : 1 - t ^ 2 / 2 ≤ exp (-(t ^ 2 / 2)) := by
      have := add_one_le_exp (-(t ^ 2 / 2)); linarith
    have h3 : exp (-(t ^ 2 / 2)) ≤ 1 / cosh t := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (cosh_pos t) h1
    linarith
  have := hm hz
  simp at this
  linarith

theorem sinh_le_mul_cosh {x ω : ℝ} (hx : 0 ≤ x) (hω : 1 ≤ ω) : sinh x ≤ x * cosh (ω * x) := by
  have hm : MonotoneOn (fun t => t * cosh t - sinh t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    have : HasDerivAt (fun t => t * cosh t - sinh t) (1 * cosh t + t * sinh t - cosh t) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
    rw [this.deriv]
    have h0 : 0 < sinh t := sinh_pos_iff.2 ht
    have h1 : 0 < t := ht
    nlinarith [mul_pos h1 h0]
  have h1 := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  have h2 : cosh x ≤ cosh (ω * x) := cosh_le_cosh.2 (by
    rw [abs_of_nonneg hx, abs_of_nonneg (by positivity)]; nlinarith)
  simp at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hx]

/-- `∫ K₁ / cosh ωx dx ≤ (v²/r⁴) (π r/(4ω) - 0.109)`. -/
theorem lintegral_K₁_sech {v : ℝ} (hv : 0 < v) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K₁ x v / cosh (√(2 + v ^ 2) * x))
      ≤ ENNReal.ofReal (v ^ 2 / (1 + v ^ 2) ^ 2 *
        (π / 4 * (√(1 + v ^ 2) / √(2 + v ^ 2)) - 109 / 1000)) := by
  have hr : 0 < √(1 + v ^ 2) := by positivity
  have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := sq_sqrt (by positivity)
  have hw : 0 < √(2 + v ^ 2) := by positivity
  have hw2 : √(2 + v ^ 2) ^ 2 = 2 + v ^ 2 := sq_sqrt (by positivity)
  have hrw : √(1 + v ^ 2) ≤ √(2 + v ^ 2) := sqrt_le_sqrt (by linarith)
  have hr1 : 1 ≤ √(1 + v ^ 2) := one_le_sqrt.2 (by nlinarith)
  set r := √(1 + v ^ 2) with hrdef
  set w := √(2 + v ^ 2) with hwdef
  have hK : ∀ x : ℝ, K₁ x v = v ^ 2 / r ^ 2 * (sinh x / (1 + (r * sinh x) ^ 2)) := by
    intro x
    unfold K₁
    rw [mul_pow, hr2, cosh_sq]
    have : 1 + (1 + v ^ 2) * sinh x ^ 2 ≠ 0 := by positivity
    have : sinh x ^ 2 + 1 + v ^ 2 * sinh x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hx1 : (0 : ℝ) ≤ 2 / (5 * r) := by positivity
  -- the two bounds for the integrand
  have hb1 : ∀ x : ℝ, 0 < x → K₁ x v / cosh (w * x) ≤ v ^ 2 / r ^ 2 * x := by
    intro x hx
    have hs : 0 < sinh x := sinh_pos_iff.2 hx
    rw [hK, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (cosh_pos _)]
    refine (div_le_self hs.le (by nlinarith [sq_nonneg (r * sinh x)])).trans
      (sinh_le_mul_cosh hx.le (hr1.trans hrw))
  have hb2 : ∀ x : ℝ, 0 < x → K₁ x v / cosh (w * x) ≤ v ^ 2 / (2 * r ^ 3) / cosh (w * x) := by
    intro x hx
    refine div_le_div_of_nonneg_right ?_ (cosh_pos _).le
    rw [hK, show v ^ 2 / (2 * r ^ 3) = v ^ 2 / r ^ 2 * (1 / (2 * r)) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (r * sinh x - 1)]
  have h1 := lintegral_Ioc_le (f := fun x => K₁ x v / cosh (w * x))
    (g := fun x => v ^ 2 / r ^ 2 * x) (G := fun x => v ^ 2 / r ^ 2 * (x ^ 2 / 2)) hx1
    (fun x _ => by
      convert ((hasDerivAt_pow 2 x).div_const 2).const_mul (v ^ 2 / r ^ 2) using 1
      norm_num)
    (by fun_prop) (fun x hx => by have := hx.1; positivity) (fun x hx => hb1 x hx.1)
  have h2 := lintegral_Ioi_le (f := fun x => K₁ x v / cosh (w * x))
    (g := fun x => v ^ 2 / (2 * r ^ 3) / cosh (w * x))
    (G := fun x => v ^ 2 / (2 * r ^ 3 * w) * arctan (sinh (w * x)))
    (H := fun _ => v ^ 2 / (2 * r ^ 3 * w) * (π / 2)) (a := 2 / (5 * r))
    (L := v ^ 2 / (2 * r ^ 3 * w) * (π / 2))
    (by fun_prop)
    (fun x _ => by
      have h := ((((hasDerivAt_id' x).const_mul w).sinh).arctan).const_mul (v ^ 2 / (2 * r ^ 3 * w))
      refine h.congr_deriv ?_
      have : cosh (w * x) ≠ 0 := (cosh_pos _).ne'
      rw [show 1 + sinh (w * x) ^ 2 = cosh (w * x) ^ 2 by rw [cosh_sq]; ring]
      field_simp)
    (fun x _ => by have := cosh_pos (w * x); positivity)
    (fun x hx => hb2 x (hx1.trans_lt hx))
    (Eventually.of_forall fun x => mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le
      (by positivity))
    tendsto_const_nhds
  rw [← Ioc_union_Ioi_eq_Ioi hx1, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine (add_le_add h1 h2).trans ?_
  have hgd := gd_ge (z := w * (2 / (5 * r))) (by positivity)
  have hw2r : w ^ 2 ≤ 2 * r ^ 2 := by rw [hw2, hr2]; nlinarith
  rw [← ENNReal.ofReal_add (by simp; positivity) (by
    rw [← mul_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (arctan_lt_pi_div_two _).le))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : w * (2 / (5 * r)) = 2 / 5 * (w / r) := by field_simp
  have hbig : 0 ≤ v ^ 2 / r ^ 4 := by positivity
  have hfin : 109 / 1000 + 2 / 25 ≤ r / (2 * w) * arctan (sinh (w * (2 / (5 * r)))) := by
    calc (109 : ℝ) / 1000 + 2 / 25 ≤ 1 / 5 - (w / r) ^ 2 * (2 / 375) := by
          have : (w / r) ^ 2 ≤ 2 := by rw [div_pow, div_le_iff₀ (by positivity)]; exact hw2r
          linarith
      _ = r / (2 * w) * (w * (2 / (5 * r)) - (w * (2 / (5 * r))) ^ 3 / 6) := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgd (by positivity)
  have e : v ^ 2 / (1 + v ^ 2) ^ 2 * (π / 4 * (r / w) - 109 / 1000)
      - (v ^ 2 / r ^ 2 * ((2 / (5 * r)) ^ 2 / 2) - v ^ 2 / r ^ 2 * ((0:ℝ) ^ 2 / 2)
        + (v ^ 2 / (2 * r ^ 3 * w) * (π / 2)
          - v ^ 2 / (2 * r ^ 3 * w) * arctan (sinh (w * (2 / (5 * r))))))
      = v ^ 2 / r ^ 4 *
          (r / (2 * w) * arctan (sinh (w * (2 / (5 * r)))) - (109 / 1000 + 2 / 25)) := by
    rw [← hr2]
    field_simp
    ring
  have := mul_nonneg hbig (sub_nonneg.2 hfin)
  linarith

/-- `s = v / √(1 + v²)` has derivative `1 / √(1 + v²)³`. -/
theorem hasDerivAt_s (v : ℝ) :
    HasDerivAt (fun v : ℝ => v / √(1 + v ^ 2)) (1 / √(1 + v ^ 2) ^ 3) v := by
  have hr : 0 < √(1 + v ^ 2) := by positivity
  have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := sq_sqrt (by positivity)
  refine ((hasDerivAt_id' v).fun_div (hasDerivAt_r v) hr.ne').congr_deriv ?_
  field_simp
  linarith

theorem tendsto_s : Tendsto (fun v : ℝ => v / √(1 + v ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun v : ℝ => √(1 - (1 + v ^ 2)⁻¹)) atTop (𝓝 √(1 - 0)) := by
    refine (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ?_)).sqrt
    exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  rw [sub_zero, sqrt_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with v hv
  rw [show 1 - (1 + v ^ 2)⁻¹ = v ^ 2 / (1 + v ^ 2) by field_simp; ring,
    sqrt_div' _ (by positivity), sqrt_sq hv]

/-- `∫ v arsinh v / (r³ ω) dv ≤ π/4 - (log 2)/2`. -/
theorem lintegral_L :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v / √(1 + v ^ 2) ^ 3 * arsinh v / √(2 + v ^ 2))
      ≤ ENNReal.ofReal (π / 4 - log 2 / 2) := by
  have hr : ∀ v : ℝ, 0 < √(1 + v ^ 2) := fun v => by positivity
  have hr2 : ∀ v : ℝ, √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := fun v => sq_sqrt (by positivity)
  have hw : ∀ v : ℝ, 0 < √(2 + v ^ 2) := fun v => by positivity
  have hw2 : ∀ v : ℝ, √(2 + v ^ 2) ^ 2 = 2 + v ^ 2 := fun v => sq_sqrt (by positivity)
  have h2 : 0 < √(2 : ℝ) := by positivity
  have h22 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsw : ∀ v : ℝ, √(1 + (v / √2) ^ 2) = √(2 + v ^ 2) / √2 := fun v => by
    rw [← sqrt_div (by positivity), div_pow, h22]; congr 1; ring
  set G : ℝ → ℝ := fun v => arctan (v / √(2 + v ^ 2)) + arsinh (v / √2)
    - √(2 + v ^ 2) / √(1 + v ^ 2) * arsinh v with hG
  have hd : ∀ v : ℝ, HasDerivAt G (v / √(1 + v ^ 2) ^ 3 * arsinh v / √(2 + v ^ 2)) v := by
    intro v
    have e1 := ((hasDerivAt_id' v).fun_div (hasDerivAt_ω v) (hw v).ne').arctan
    have e2 := ((hasDerivAt_id' v).div_const √2).arsinh
    have e3 := ((hasDerivAt_ω v).fun_div (hasDerivAt_r v) (hr v).ne').fun_mul (hasDerivAt_arsinh v)
    refine ((e1.fun_add e2).fun_sub e3).congr_deriv ?_
    rw [hsw]
    have a1 := hr v
    have a2 := hr2 v
    have a3 := hw v
    have a4 := hw2 v
    generalize arsinh v = A
    have a5 : 1 + (v / √(2 + v ^ 2)) ^ 2 = 2 * √(1 + v ^ 2) ^ 2 / √(2 + v ^ 2) ^ 2 := by
      rw [div_pow, a4, a2]; field_simp; ring
    rw [a5]
    generalize √(1 + v ^ 2) = r at *
    generalize √(2 + v ^ 2) = w at *
    have a6 : w ^ 2 = r ^ 2 + 1 := by linarith
    have a7 : v ^ 2 = r ^ 2 - 1 := by linarith
    simp only [smul_eq_mul]
    field_simp
    ring_nf
    simp only [a6, a7]
    ring
  have key := lintegral_Ioi_le
    (f := fun v => v / √(1 + v ^ 2) ^ 3 * arsinh v / √(2 + v ^ 2))
    (g := fun v => v / √(1 + v ^ 2) ^ 3 * arsinh v / √(2 + v ^ 2))
    (G := G) (H := fun v => π / 4 + log ((1 + 1 / 2 * (v ^ 2)⁻¹) / √2)) (a := 0)
    (L := π / 4 + log ((1 + 1 / 2 * 0) / √2))
    (fun v _ => (hd v).continuousAt.continuousWithinAt) (fun v _ => hd v)
    (fun v hv => by
      have : 0 < v := hv
      have : 0 ≤ arsinh v := arsinh_nonneg_iff.2 this.le
      positivity)
    (fun _ _ => le_rfl)
    (by
      filter_upwards [eventually_gt_atTop 0] with v hv
      have a1 := hr v
      have a2 := hr2 v
      have a3 := hw v
      have a4 := hw2 v
      have b1 : arctan (v / √(2 + v ^ 2)) ≤ π / 4 := by
        rw [← arctan_one]
        refine arctan_le_arctan_iff.2 ((div_le_one a3).2 (le_sqrt_of_sq_le (by linarith)))
      have b2 : arsinh v ≤ √(2 + v ^ 2) / √(1 + v ^ 2) * arsinh v := by
        refine le_mul_of_one_le_left (arsinh_nonneg_iff.2 hv.le) ?_
        rw [one_le_div a1]
        exact sqrt_le_sqrt (by linarith)
      have b3 : arsinh (v / √2) - arsinh v ≤ log ((1 + 1 / 2 * (v ^ 2)⁻¹) / √2) := by
        rw [arsinh, arsinh, hsw, ← log_div (by positivity) (by positivity)]
        refine log_le_log (by positivity) ?_
        have c1 : √(2 + v ^ 2) ≤ v + v⁻¹ := by
          refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have : (v + v⁻¹) ^ 2 = v ^ 2 + 2 + (v⁻¹) ^ 2 := by field_simp; ring
          rw [this]; nlinarith [sq_nonneg v⁻¹]
        have c2 : v ≤ √(1 + v ^ 2) := le_sqrt_of_sq_le (by linarith)
        rw [div_le_iff₀ (by positivity), ← add_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ h2.le
        calc v + √(2 + v ^ 2) ≤ 2 * v + v⁻¹ := by linarith
          _ = (1 + 1 / 2 * (v ^ 2)⁻¹) * (v + v) := by field_simp; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      simp only [hG]
      linarith)
    (by
      refine tendsto_const_nhds.add (Tendsto.log ?_ (by positivity))
      refine Tendsto.div_const (tendsto_const_nhds.add (Tendsto.const_mul _ ?_)) _
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [hG]
  rw [mul_zero, add_zero, one_div, log_inv, log_sqrt (by norm_num)]
  simp
  ring

/-- The outer integral of the second part of the bound for `K₁ R₁`. -/
theorem lintegral_J :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal ((1 - 1 / √(2 + v ^ 2)) * (v ^ 2 / (1 + v ^ 2) ^ 2 *
        (π / 4 * (√(1 + v ^ 2) / √(2 + v ^ 2)) - 109 / 1000)))
      ≤ ENNReal.ofReal
        (13 * π ^ 2 / 224 - 109 * π / 4000 - 197 * π / 3360 + 109 * 31 / 105000) := by
  have hr : ∀ v : ℝ, 0 < √(1 + v ^ 2) := fun v => by positivity
  have hr2 : ∀ v : ℝ, √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := fun v => sq_sqrt (by positivity)
  have hw : ∀ v : ℝ, 0 < √(2 + v ^ 2) := fun v => by positivity
  have hw2 : ∀ v : ℝ, √(2 + v ^ 2) ^ 2 = 2 + v ^ 2 := fun v => sq_sqrt (by positivity)
  -- the polynomial part of the antiderivative, in `s = v / √(1 + v²)`
  set p : ℝ → ℝ := fun s => -(π / 4) * (s ^ 3 / 6 + s ^ 5 / 20 + s ^ 7 / 56)
    + 109 / 1000 * (5 * s ^ 3 / 21 + 2 * s ^ 5 / 35) with hp
  set p' : ℝ → ℝ := fun s => s ^ 2 * (-(π / 4) * (1 / 2 + s ^ 2 / 4 + s ^ 4 / 8)
    + 109 / 1000 * (5 / 7 + 2 / 7 * s ^ 2)) with hp'
  have hpd : ∀ s, HasDerivAt p (p' s) s := by
    intro s
    have h3 := hasDerivAt_pow 3 s
    have h5 := hasDerivAt_pow 5 s
    have h7 := hasDerivAt_pow 7 s
    refine (((((h3.div_const 6).fun_add (h5.div_const 20)).fun_add (h7.div_const 56)).const_mul
      (-(π / 4))).fun_add ((((h3.const_mul 5).div_const 21).fun_add
      ((h5.const_mul 2).div_const 35)).const_mul (109 / 1000))).congr_deriv ?_
    simp only [hp']
    norm_num
    ring
  set G : ℝ → ℝ := fun v => (5 * π / 28 - 109 / 1000) * ((arctan v - v / (1 + v ^ 2)) / 2)
    + π / 14 * ((3 * arctan v - v * (5 * v ^ 2 + 3) / (1 + v ^ 2) ^ 2) / 8)
    + p (v / √(1 + v ^ 2)) with hG
  set M : ℝ → ℝ := fun v => (5 * π / 28 - 109 / 1000) * (v ^ 2 / (1 + v ^ 2) ^ 2)
    + π / 14 * (v ^ 4 / (1 + v ^ 2) ^ 3)
    + p' (v / √(1 + v ^ 2)) * (1 / √(1 + v ^ 2) ^ 3) with hM
  have hd : ∀ v, HasDerivAt G (M v) v := by
    intro v
    have q1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add 1
    have q2 := (hasDerivAt_id' v).fun_div q1 (by positivity)
    have q3 := ((hasDerivAt_id' v).fun_mul
      (((hasDerivAt_pow 2 v).const_mul 5).add_const (3 : ℝ))).fun_div (q1.fun_pow 2) (by positivity)
    have q4 := (hpd (v / √(1 + v ^ 2))).comp v (hasDerivAt_s v)
    refine (((((hasDerivAt_arctan v).fun_sub q2).div_const 2).const_mul
      (5 * π / 28 - 109 / 1000)).fun_add
      ((((hasDerivAt_arctan v).const_mul 3).fun_sub q3).div_const 8 |>.const_mul
      (π / 14)) |>.fun_add q4).congr_deriv ?_
    simp only [hM]
    norm_num
    field_simp
    ring
  have hle : ∀ v > 0, (1 - 1 / √(2 + v ^ 2)) * (v ^ 2 / (1 + v ^ 2) ^ 2 *
        (π / 4 * (√(1 + v ^ 2) / √(2 + v ^ 2)) - 109 / 1000)) ≤ M v := by
    intro v hv
    have a1 := hr v
    have a2 := hr2 v
    have a3 := hw v
    have a4 := hw2 v
    simp only [hM, hp']
    set r := √(1 + v ^ 2)
    set w := √(2 + v ^ 2)
    set s := v / r with hs
    rw [← a2]
    have hs0 : 0 < s := by positivity
    have hsr : s ^ 2 * r ^ 2 = v ^ 2 := by rw [hs]; field_simp
    have hs1 : s ^ 2 < 1 := by rw [hs, div_pow, div_lt_one (by positivity)]; linarith
    have hrs : (r / w) ^ 2 * (2 - s ^ 2) = 1 := by
      rw [hs, div_pow, div_pow]; field_simp; nlinarith
    have hrw0 : 0 < r / w := by positivity
    have k1 : r / w ≤ 5 / 7 + 2 / 7 * s ^ 2 := by
      have h0 : 1 ≤ (5 / 7 + 2 / 7 * s ^ 2) ^ 2 * (2 - s ^ 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hs1.le) (sq_nonneg s),
          mul_nonneg (mul_nonneg (sub_nonneg.2 hs1.le) (sq_nonneg s)) (sub_nonneg.2 hs1.le)]
      have h1 : (r / w) ^ 2 ≤ (5 / 7 + 2 / 7 * s ^ 2) ^ 2 := by
        have : (0 : ℝ) < 2 - s ^ 2 := by linarith
        exact le_of_mul_le_mul_right (by linarith) this
      exact (sq_le_sq₀ hrw0.le (by positivity)).1 h1
    have k2 : 1 / 2 + s ^ 2 / 4 + s ^ 4 / 8 ≤ (r / w) ^ 2 := by
      have h0 : (1 / 2 + s ^ 2 / 4 + s ^ 4 / 8) * (2 - s ^ 2) ≤ 1 := by
        nlinarith [pow_nonneg hs0.le 6]
      have : (0 : ℝ) < 2 - s ^ 2 := by linarith
      exact le_of_mul_le_mul_right (by linarith) this
    have e1 : 1 / w = 1 / r * (r / w) := by field_simp
    have e2 : v ^ 2 / (r ^ 2) ^ 2 = s ^ 2 / r ^ 2 := by rw [← hsr]; field_simp
    have e3 : v ^ 4 / (r ^ 2) ^ 3 = s ^ 4 / r ^ 2 := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, ← hsr]; field_simp
    rw [e1, e2, e3]
    generalize r / w = t at *
    have hπ := pi_pos
    have m1 : 0 ≤ s ^ 2 / r ^ 2 * (π / 4) * (5 / 7 + 2 / 7 * s ^ 2 - t) :=
      mul_nonneg (by positivity) (by linarith)
    have m2 : 0 ≤ s ^ 2 / r ^ 3 * (π / 4) * (t ^ 2 - (1 / 2 + s ^ 2 / 4 + s ^ 4 / 8)) :=
      mul_nonneg (by positivity) (by linarith)
    have m3 : 0 ≤ s ^ 2 / r ^ 3 * (109 / 1000) * (5 / 7 + 2 / 7 * s ^ 2 - t) :=
      mul_nonneg (by positivity) (by linarith)
    refine le_of_sub_nonneg ((add_nonneg (add_nonneg m1 m2) m3).trans_eq ?_)
    field_simp
    ring
  have key := lintegral_Ioi_le (G := G) (g := M) (a := 0)
    (H := fun v => (5 * π / 28 - 109 / 1000) * (π / 4) + π / 14 * (3 * π / 16)
      + p (v / √(1 + v ^ 2)))
    (L := (5 * π / 28 - 109 / 1000) * (π / 4) + π / 14 * (3 * π / 16) + p 1)
    (fun v _ => (hd v).continuousAt.continuousWithinAt) (fun v _ => hd v)
    (fun v hv => by
      refine le_trans ?_ (hle v hv)
      have a1 := hr v
      have a3 := hw v
      have h1 : 1 / √(2 + v ^ 2) ≤ 1 := by
        rw [div_le_one a3]; exact one_le_sqrt.2 (by nlinarith)
      have h2 : 1 / 2 ≤ √(1 + v ^ 2) / √(2 + v ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) a3, one_mul]
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, hr2]; nlinarith
      have h3 := pi_gt_three
      have h4 : 0 ≤ π / 4 * (√(1 + v ^ 2) / √(2 + v ^ 2)) - 109 / 1000 := by nlinarith
      exact mul_nonneg (by linarith) (mul_nonneg (by positivity) h4))
    (fun v hv => hle v hv)
    (by
      filter_upwards [eventually_gt_atTop 0] with v hv
      have h1 := (arctan_lt_pi_div_two v).le
      have h2 : 0 ≤ v / (1 + v ^ 2) := by positivity
      have h3 : 0 ≤ v * (5 * v ^ 2 + 3) / (1 + v ^ 2) ^ 2 := by positivity
      have h4 := pi_gt_three
      have c1 : (arctan v - v / (1 + v ^ 2)) / 2 ≤ π / 4 := by linarith
      have c2 : (3 * arctan v - v * (5 * v ^ 2 + 3) / (1 + v ^ 2) ^ 2) / 8 ≤ 3 * π / 16 := by
        linarith
      have d1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 5 * π / 28 - 109 / 1000 by linarith)
      have d2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ π / 14 by positivity)
      simp only [hG]
      linarith)
    (tendsto_const_nhds.add (((hpd 1).continuousAt.tendsto).comp tendsto_s))
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [hG, hp]
  norm_num
  ring

theorem one_lt_ω (v : ℝ) : 1 < √(2 + v ^ 2) := by
  rw [lt_sqrt (by norm_num)]; nlinarith [sq_nonneg v]

/-- Subadditivity of the lower integral of the positive part. -/
theorem lintegral_add_le' {f g : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x + g x)
      ≤ (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x)) +
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x) := by
  rw [← lintegral_add_left hf.ennreal_ofReal]
  exact lintegral_mono fun x => ENNReal.ofReal_add_le

theorem measurable_K₁ (v : ℝ) : Measurable fun x => K₁ x v := by
  unfold K₁; fun_prop

/-- The integrand of `I₁` is integrable and `I₁ ≤ 0.774`. -/
theorem I₁_bound : IntegrableOn (Function.uncurry fun x v => K₁ x v * R₁ x √(2 + v ^ 2))
      (Ioi 0 ×ˢ Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), K₁ x v * R₁ x √(2 + v ^ 2) ≤ 774 / 1000 := by
  have hKpos : ∀ x > 0, ∀ v : ℝ, 0 ≤ K₁ x v := by
    intro x hx v
    have : 0 < sinh x := sinh_pos_iff.2 hx
    unfold K₁; positivity
  refine double_integral_le (g := fun v => v / √(1 + v ^ 2) ^ 3 * arsinh v / √(2 + v ^ 2)
      + (1 - 1 / √(2 + v ^ 2)) * (v ^ 2 / (1 + v ^ 2) ^ 2 *
        (π / 4 * (√(1 + v ^ 2) / √(2 + v ^ 2)) - 109 / 1000))) (by norm_num) ?_ ?_ ?_ ?_
  · unfold K₁ R₁ Function.uncurry; fun_prop
  · intro x hx v _
    refine mul_nonneg (hKpos x hx v) ?_
    have hw := one_lt_ω v
    have h1 : 0 < sinh (√(2 + v ^ 2) * x) := sinh_pos_iff.2 (by positivity)
    have h2 := one_le_cosh (√(2 + v ^ 2) * x)
    unfold R₁
    refine div_nonneg ?_ (by positivity)
    have : 0 ≤ √(2 + v ^ 2) * sinh (√(2 + v ^ 2) * x) + √(2 + v ^ 2) ^ 2 := by positivity
    linarith
  · intro v hv
    have hw := one_lt_ω v
    have hw0 : 0 < √(2 + v ^ 2) := by linarith
    have hw1 : 0 ≤ 1 - 1 / √(2 + v ^ 2) := by
      rw [sub_nonneg, div_le_one hw0]; exact hw.le
    set w := √(2 + v ^ 2) with hwdef
    have hr1 : (1 / 2 : ℝ) ≤ √(1 + v ^ 2) / w := by
      rw [div_le_div_iff₀ (by norm_num) hw0, one_mul, hwdef]
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (by positivity)]; nlinarith
    calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K₁ x v * R₁ x w)
        ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
            (1 / w * K₁ x v + (1 - 1 / w) * (K₁ x v / cosh (w * x))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx => ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_mul_of_nonneg_left (R₁_le hx hw) (hKpos x hx v)).trans (le_of_eq ?_)
          ring
      _ ≤ (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / w * K₁ x v)) +
            ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - 1 / w) * (K₁ x v / cosh (w * x))) :=
          lintegral_add_le' ((measurable_K₁ v).const_mul _)
      _ ≤ ENNReal.ofReal (1 / w * (v / √(1 + v ^ 2) ^ 3 * arsinh v)) + ENNReal.ofReal
            ((1 - 1 / w) * (v ^ 2 / (1 + v ^ 2) ^ 2 *
              (π / 4 * (√(1 + v ^ 2) / w) - 109 / 1000))) := by
          simp_rw [ENNReal.ofReal_mul (show 0 ≤ 1 / w by positivity), ENNReal.ofReal_mul hw1]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          · exact lintegral_K₁ hv
          · exact lintegral_K₁_sech hv
      _ = _ := by
          rw [← ENNReal.ofReal_add]
          · congr 1; ring
          · have := arsinh_nonneg_iff.2 hv.le
            positivity
          · refine mul_nonneg hw1 (mul_nonneg (by positivity) ?_)
            nlinarith [pi_gt_three]
  · have hlog := log_two_gt_d9
    have hlog' := log_two_lt_d9
    have h3 := pi_gt_d4
    have h4 := pi_lt_d4
    have hm : Measurable fun v : ℝ => v / √(1 + v ^ 2) ^ 3 * arsinh v / √(2 + v ^ 2) := by
      have : Measurable arsinh := continuous_arsinh.measurable
      fun_prop
    refine (lintegral_add_le' hm).trans ((add_le_add lintegral_L lintegral_J).trans ?_)
    rw [← ENNReal.ofReal_add (by linarith) (by nlinarith [pi_pos])]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_pos pi_pos (sub_pos.2 h4)]

/-! ## Bob against Carol: `I₂ < π/4` -/

theorem half_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h : cosh x = 1 + 2 * sinh (x / 2) ^ 2 := by
    have := cosh_two_mul (x / 2)
    rw [cosh_sq, mul_div_cancel₀ x two_ne_zero] at this
    linarith
  have h1 : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (sinh _), abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (self_le_sinh_iff.2 (abs_nonneg _)) 2
  rw [h]; nlinarith

/-- `cosh au ≥ cosh u + (a² - 1)(u/2) sinh u` -/
theorem cosh_mul_ge {a u : ℝ} :
    cosh u + (a ^ 2 - 1) * (u / 2 * sinh u) ≤ cosh (a * u) := by
  have h1 := hasSum_cosh (a * u)
  have h2 := hasSum_cosh u
  have h3 : HasSum (fun n : ℕ => (n : ℝ) * u ^ (2 * n) / (2 * n).factorial) (u / 2 * sinh u) := by
    rw [← hasSum_nat_add_iff' 1]
    have := (hasSum_sinh u).mul_left (u / 2)
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, zero_div,
      sub_zero]
    convert this using 2 with n
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ]
    have : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine hasSum_le (fun n => ?_) (h2.add (h3.mul_left (a ^ 2 - 1))) h1
  have hb : 1 + (n : ℝ) * (a ^ 2 - 1) ≤ (a ^ 2) ^ n := by
    have := one_add_mul_le_pow (a := a ^ 2 - 1) (by nlinarith) n
    simpa using this
  have hp : 0 ≤ u ^ (2 * n) / ((2 * n).factorial : ℝ) :=
    div_nonneg ((even_two_mul n).pow_nonneg u) (by positivity)
  have := mul_le_mul_of_nonneg_right hb hp
  rw [mul_pow, pow_mul a]
  calc _ = (1 + (n : ℝ) * (a ^ 2 - 1)) * (u ^ (2 * n) / ((2 * n).factorial : ℝ)) := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem sinh_mul_ge {a u : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ u) : a * sinh u ≤ sinh (a * u) := by
  refine hasSum_le (fun n => ?_) ((hasSum_sinh u).mul_left a) (hasSum_sinh (a * u))
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by omega)) (by positivity)

theorem three_mul_cosh_le {u : ℝ} (hu : 0 ≤ u) : 3 * u * cosh u ≤ (3 + u ^ 2) * sinh u := by
  have g1 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ t * cosh t - sinh t := by
    have hm : MonotoneOn (fun t => t * cosh t - sinh t) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro t ht
      rw [interior_Ici] at ht
      have h : HasDerivAt (fun t => t * cosh t - sinh t) (1 * cosh t + t * sinh t - cosh t) t :=
        ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).fun_sub (hasDerivAt_sinh t)
      rw [h.deriv]
      have h0 : 0 < sinh t := sinh_pos_iff.2 ht
      have h1 : 0 < t := ht
      nlinarith [mul_pos h1 h0]
    intro t ht
    simpa using hm self_mem_Ici ht ht
  have hm : MonotoneOn (fun t => (3 + t ^ 2) * sinh t - 3 * t * cosh t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    have h := (((hasDerivAt_pow 2 t).const_add 3).fun_mul (hasDerivAt_sinh t)).fun_sub
      (((hasDerivAt_id' t).const_mul 3).fun_mul (hasDerivAt_cosh t))
    rw [h.deriv]
    have h1 : 0 < t := ht
    have := mul_nonneg h1.le (g1 t h1.le)
    norm_num
    nlinarith
  have := hm self_mem_Ici (mem_Ici.2 hu) hu
  simp at this
  linarith

/-- The lower bound for `1 / R₂`, with `u = r x`, `q = 1/r` and `a = ω/r`. -/
theorem denom_ge {q u a : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (ha : 1 ≤ a) (ha2 : a ^ 2 = 1 + q ^ 2) :
    cosh u + q * sinh u + q ^ 2 * (u ^ 2 / 4 * exp u)
      ≤ (cosh (a * u) + q / a * sinh (a * u)) * (1 + q ^ 2 * u ^ 4 / 4) := by
  have hS : 0 ≤ sinh u := sinh_nonneg_iff.2 hu
  have hC : 0 < cosh u := cosh_pos u
  have hSC : sinh u ≤ cosh u := (sinh_lt_cosh u).le
  have h1 : cosh u + q * sinh u + q ^ 2 * (u / 2 * sinh u)
      ≤ cosh (a * u) + q / a * sinh (a * u) := by
    have e1 := cosh_mul_ge (a := a) (u := u)
    have e2 := mul_le_mul_of_nonneg_left (sinh_mul_ge ha hu) (show 0 ≤ q / a by positivity)
    have e3 : q / a * (a * sinh u) = q * sinh u := by field_simp
    rw [ha2] at e1
    linarith
  have h2 : u ^ 2 / 4 * exp u ≤ u / 2 * sinh u + u ^ 4 / 4 * cosh u := by
    rw [← cosh_add_sinh]
    have : 0 ≤ (2 - u) * sinh u + (u ^ 3 - u) * cosh u := by
      rcases le_total u 2 with h | h
      · have h3 := mul_le_mul_of_nonneg_left (three_mul_cosh_le hu) (sub_nonneg.2 h)
        have h4 : 0 ≤ u * cosh u * (u ^ 4 + 2 * u ^ 2 - 3 * u + 3) := by
          refine mul_nonneg (by positivity) ?_
          nlinarith [sq_nonneg (u - 3 / 4), sq_nonneg (u ^ 2)]
        have h5 : 0 ≤ (3 + u ^ 2) * ((2 - u) * sinh u + (u ^ 3 - u) * cosh u) := by nlinarith
        exact nonneg_of_mul_nonneg_right h5 (by positivity)
      · have h3 := mul_le_mul_of_nonneg_left hSC (sub_nonneg.2 h)
        have h4 : 0 ≤ (u ^ 3 - 2 * u + 2) * cosh u := by
          refine mul_nonneg ?_ hC.le
          nlinarith [mul_nonneg hu (sub_nonneg.2 h)]
        nlinarith
    nlinarith [mul_nonneg hu this]
  have h3 : 0 ≤ q ^ 2 * u ^ 4 / 4 := by positivity
  have h4 : cosh u ≤ cosh u + q * sinh u + q ^ 2 * (u / 2 * sinh u) := by
    have : 0 ≤ q * sinh u + q ^ 2 * (u / 2 * sinh u) := by positivity
    linarith
  calc _ ≤ (cosh u + q * sinh u + q ^ 2 * (u / 2 * sinh u)) + cosh u * (q ^ 2 * u ^ 4 / 4) := by
        have := mul_le_mul_of_nonneg_left h2 (sq_nonneg q)
        linarith
    _ ≤ (cosh u + q * sinh u + q ^ 2 * (u / 2 * sinh u)) * (1 + q ^ 2 * u ^ 4 / 4) := by
        have := mul_le_mul_of_nonneg_right h4 h3
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `1 / (C + q S + q² Y)` is at most its chord between `q = 0` and `q = 1`, for
`Y = (u²/4) eᵘ`. -/
theorem chord {q u : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hu : 0 ≤ u) :
    1 / (cosh u + q * sinh u + q ^ 2 * (u ^ 2 / 4 * exp u))
      ≤ (1 - q) / cosh u + q * (exp (-u) / (1 + u ^ 2 / 4)) := by
  have hS : u ≤ sinh u := self_le_sinh_iff.2 hu
  have hS0 : 0 ≤ sinh u := hu.trans hS
  have hC : 0 < cosh u := cosh_pos u
  have hE : exp u = cosh u + sinh u := (cosh_add_sinh u).symm
  have hEm : exp (-u) = 1 / exp u := by rw [exp_neg, one_div]
  have hE0 := exp_pos u
  have hCS : (cosh u - sinh u) * exp u = 1 := by rw [cosh_sub_sinh, ← exp_add]; simp
  rw [hEm]
  set Y := u ^ 2 / 4 * exp u with hY
  have hY0 : 0 ≤ Y := by positivity
  have e1 : (1 - q) / cosh u + q * (1 / exp u / (1 + u ^ 2 / 4))
      = ((1 - q) * (exp u + Y) + q * cosh u) / (cosh u * (exp u + Y)) := by
    rw [hY]; field_simp
  have hYb : Y * (cosh u - sinh u) ≤ sinh u ^ 2 := by
    have : Y * (cosh u - sinh u) = u ^ 2 / 4 := by rw [hY]; linear_combination u ^ 2 / 4 * hCS
    rw [this]; nlinarith
  rw [e1, div_le_div_iff₀ (by positivity) (by positivity), hE]
  have : 0 ≤ q * (1 - q) * ((sinh u + Y) ^ 2 - Y * (cosh u + (1 - q) * (sinh u + Y))) := by
    refine mul_nonneg (mul_nonneg hq (sub_nonneg.2 hq1)) ?_
    nlinarith [mul_nonneg hq (mul_nonneg hY0 (add_nonneg hS0 hY0))]
  nlinarith

/-- The polynomial inequality behind `(eᵘ (1 + u²)(1 + u²/4))⁻¹ ≤ -(e⁻ᵘ ρ(u))'` for
`ρ(u) = 5.7 / (10 + 8u + 9u² + 6u³)`. -/
theorem rational_bound {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 57 / 10 * ((10 + 8 * u + 9 * u ^ 2 + 6 * u ^ 3) + (8 + 18 * u + 18 * u ^ 2))
        * ((1 + u ^ 2) * (4 + u ^ 2)) - 4 * (10 + 8 * u + 9 * u ^ 2 + 6 * u ^ 3) ^ 2 := by
  rcases le_total u 1 with h | h
  · have h' := sub_nonneg.2 h
    have t : ∀ k l : ℕ, 0 ≤ u ^ k * (1 - u) ^ l := fun k l =>
      mul_nonneg (pow_nonneg hu k) (pow_nonneg h' l)
    linarith [t 0 7, t 1 6, t 2 5, t 3 4, t 4 3, t 5 2, t 6 1, t 7 0]
  · obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ u = 1 + t := ⟨u - 1, sub_nonneg.2 h, by ring⟩
    have t' : ∀ k : ℕ, 0 ≤ t ^ k := fun k => pow_nonneg ht k
    linarith [t' 1, t' 2, t' 3, t' 4, t' 5, t' 6, t' 7]

/-- The pointwise bound for the integrand of `I₂`, with `u = r x` and `q = 1/r`. -/
theorem K₂R₂_le {x v : ℝ} (hx : 0 < x) :
    K₂ x v * R₂ x √(2 + v ^ 2) ≤ 1 / (2 * √(1 + v ^ 2) ^ 2) * (R₂ x √(2 + v ^ 2)
      + (1 - 1 / √(1 + v ^ 2)) *
          (1 / ((1 + (√(1 + v ^ 2) * x) ^ 2) * (1 + (√(1 + v ^ 2) * x) ^ 2 / 2)))
      + 1 / √(1 + v ^ 2) * (exp (-(√(1 + v ^ 2) * x))
          / ((1 + (√(1 + v ^ 2) * x) ^ 2) * (1 + (√(1 + v ^ 2) * x) ^ 2 / 4)))) := by
  have hr : 0 < √(1 + v ^ 2) := by positivity
  have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := sq_sqrt (by positivity)
  have hr1 : 1 ≤ √(1 + v ^ 2) := one_le_sqrt.2 (by nlinarith)
  have hw : 0 < √(2 + v ^ 2) := by positivity
  have hw2 : √(2 + v ^ 2) ^ 2 = 2 + v ^ 2 := sq_sqrt (by positivity)
  have hrw : √(1 + v ^ 2) ≤ √(2 + v ^ 2) := sqrt_le_sqrt (by linarith)
  set r := √(1 + v ^ 2) with hrdef
  set w := √(2 + v ^ 2) with hwdef
  have hu : 0 < r * x := by positivity
  have hq0 : 0 < 1 / r := by positivity
  have hq1 : 1 / r ≤ 1 := by rw [div_le_one hr]; exact hr1
  have hSw : 0 < sinh (w * x) := sinh_pos_iff.2 (by positivity)
  have hCw := cosh_pos (w * x)
  have hR : 0 < R₂ x w := by unfold R₂; positivity
  -- the denominator of `R₂`
  have h1 := denom_ge (q := 1 / r) (u := r * x) (a := w / r) hq0 hu.le
    (by rw [one_le_div hr]; exact hrw)
    (by rw [div_pow, div_pow, hw2]; field_simp; linarith)
  rw [show w / r * (r * x) = w * x by field_simp, show 1 / r / (w / r) = 1 / w by field_simp] at h1
  have hRe : cosh (w * x) + 1 / w * sinh (w * x) = 1 / R₂ x w := by unfold R₂; field_simp
  rw [hRe] at h1
  -- the factor `K₂`
  set A := 1 + (r * x) ^ 2 with hA
  set B := 1 + (1 / r) ^ 2 * (r * x) ^ 4 / 4 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hK : K₂ x v ≤ 1 / (2 * r ^ 2) * (1 + 1 / (A * B)) := by
    have hsx : x ^ 2 ≤ sinh x ^ 2 := pow_le_pow_left₀ hx.le (self_le_sinh_iff.2 hx.le) 2
    have hcx := half_sq_le_cosh x
    have hcc : cosh x ^ 2 = sinh x ^ 2 + 1 := cosh_sq x
    have hD : 0 < 1 + r ^ 2 * sinh x ^ 2 := by positivity
    have e : K₂ x v = 1 / (2 * r ^ 2) *
        (1 + (1 - r ^ 2 * (cosh x - 1) ^ 2) / (1 + r ^ 2 * sinh x ^ 2)) := by
      have : cosh x ^ 2 + v ^ 2 * sinh x ^ 2 = 1 + r ^ 2 * sinh x ^ 2 := by rw [hr2, hcc]; ring
      unfold K₂
      rw [this, ← hr2]
      field_simp
      rw [hr2]
      linear_combination (1 + v ^ 2) * hcc
    rw [e]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    have hB' : B ≤ 1 + r ^ 2 * (cosh x - 1) ^ 2 := by
      have : (x ^ 2 / 2) ^ 2 ≤ (cosh x - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e2 : B = 1 + r ^ 2 * (x ^ 2 / 2) ^ 2 := by rw [hB]; field_simp; ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left this (sq_nonneg r)
      linarith
    have hA' : A ≤ 1 + r ^ 2 * sinh x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsx (sq_nonneg r)
      rw [hA, mul_pow]; linarith
    have hz : 0 ≤ r ^ 2 * (cosh x - 1) ^ 2 := by positivity
    generalize r ^ 2 * (cosh x - 1) ^ 2 = z at *
    rw [div_le_div_iff₀ hD (by positivity), one_mul]
    rcases le_total z 1 with h | h
    · calc (1 - z) * (A * B) = A * ((1 - z) * B) := by ring
        _ ≤ A * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hA0.le
            nlinarith [mul_le_mul_of_nonneg_left hB' (sub_nonneg.2 h)]
        _ ≤ _ := by linarith
    · have : (1 - z) * (A * B) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
  have h2 := chord (q := 1 / r) (u := r * x) hq0.le hq1 hu.le
  have hDpos : 0 < cosh (r * x) + 1 / r * sinh (r * x)
      + (1 / r) ^ 2 * ((r * x) ^ 2 / 4 * exp (r * x)) := by
    have := sinh_pos_iff.2 hu
    have := cosh_pos (r * x)
    positivity
  have h3 : R₂ x w / B ≤ (1 - 1 / r) * (1 / (1 + (r * x) ^ 2 / 2))
      + 1 / r * (exp (-(r * x)) / (1 + (r * x) ^ 2 / 4)) := by
    have h4 : R₂ x w / B ≤ 1 / (cosh (r * x) + 1 / r * sinh (r * x)
        + (1 / r) ^ 2 * ((r * x) ^ 2 / 4 * exp (r * x))) := by
      rw [div_le_div_iff₀ hB0 hDpos, one_mul]
      have := mul_le_mul_of_nonneg_left h1 hR.le
      refine this.trans (le_of_eq ?_)
      field_simp
    refine (h4.trans h2).trans (add_le_add ?_ le_rfl)
    rw [div_eq_mul_one_div (1 - 1 / r)]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (half_sq_le_cosh _)) (sub_nonneg.2 hq1)
  calc K₂ x v * R₂ x w ≤ 1 / (2 * r ^ 2) * (1 + 1 / (A * B)) * R₂ x w :=
        mul_le_mul_of_nonneg_right hK hR.le
    _ = 1 / (2 * r ^ 2) * (R₂ x w + 1 / A * (R₂ x w / B)) := by field_simp
    _ ≤ 1 / (2 * r ^ 2) * (R₂ x w + 1 / A * ((1 - 1 / r) * (1 / (1 + (r * x) ^ 2 / 2))
      + 1 / r * (exp (-(r * x)) / (1 + (r * x) ^ 2 / 4)))) := by gcongr
    _ = _ := by
        congr 1
        field_simp
        ring

/-- `∫ R₂ dx = (π/2 - arctan (1/r)) / r` -/
theorem lintegral_R₂ (v : ℝ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (R₂ x √(2 + v ^ 2))
      ≤ ENNReal.ofReal (1 / √(1 + v ^ 2) * (π / 2 - arctan (1 / √(1 + v ^ 2)))) := by
  have hr : 0 < √(1 + v ^ 2) := by positivity
  have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := sq_sqrt (by positivity)
  have hw : 0 < √(2 + v ^ 2) := by positivity
  have hw2 : √(2 + v ^ 2) ^ 2 = 2 + v ^ 2 := sq_sqrt (by positivity)
  set r := √(1 + v ^ 2)
  set w := √(2 + v ^ 2)
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
      (fun x => 1 / r * arctan (1 / r * (w * sinh (w * x) + cosh (w * x)))) (R₂ x w) x := by
    intro x hx
    have h0 := (hasDerivAt_id' x).const_mul w
    refine ((((h0.sinh.const_mul w).fun_add h0.cosh).const_mul (1 / r)).arctan.const_mul
      (1 / r)).congr_deriv ?_
    have hS : 0 < sinh (w * x) := sinh_pos_iff.2 (mul_pos hw hx)
    have hC := cosh_pos (w * x)
    have hcc := cosh_sq (w * x)
    unfold R₂
    generalize sinh (w * x) = S at *
    generalize cosh (w * x) = C at *
    have e : 1 + (1 / r * (w * S + C)) ^ 2 = (w * C + S) ^ 2 / r ^ 2 := by
      have hrw : r ^ 2 = w ^ 2 - 1 := by linarith
      field_simp
      linear_combination hrw + (1 - w ^ 2) * hcc
    rw [e]
    field_simp
  have key := lintegral_Ioi_le (f := fun x => R₂ x w) (g := fun x => R₂ x w)
    (H := fun _ => 1 / r * (π / 2)) (L := 1 / r * (π / 2)) (a := 0)
    (by fun_prop) hd
    (fun x hx => by
      have hS : 0 < sinh (w * x) := sinh_pos_iff.2 (mul_pos hw hx)
      have hC := cosh_pos (w * x)
      unfold R₂; positivity)
    (fun x _ => le_rfl)
    (Eventually.of_forall fun x => mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le
      (by positivity))
    tendsto_const_nhds
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp
  ring

/-- `∫ dx / ((1 + u²)(1 + u²/2)) = (π - π/√2)/r` for `u = r x`. -/
theorem lintegral_two_arctan {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 2)))
      ≤ ENNReal.ofReal (1 / r * (π - π / √2)) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hrt : Tendsto (fun x : ℝ => r * x) atTop atTop := tendsto_id.const_mul_atTop hr
  have hat := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have key := lintegral_Ioi_le
    (f := fun x => 1 / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 2)))
    (g := fun x => 1 / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 2)))
    (G := fun x => 1 / r * (2 * arctan (r * x) - √2 * arctan (r * x / √2)))
    (H := fun x => 1 / r * (2 * arctan (r * x) - √2 * arctan (r * x / √2)))
    (L := 1 / r * (2 * (π / 2) - √2 * (π / 2))) (a := 0)
    (by fun_prop)
    (fun x _ => by
      have h0 := (hasDerivAt_id' x).const_mul r
      refine (((h0.arctan.const_mul 2).fun_sub ((h0.div_const √2).arctan.const_mul √2)).const_mul
        (1 / r)).congr_deriv ?_
      rw [div_pow, h22]
      field_simp
      ring)
    (fun x _ => by positivity) (fun x _ => le_rfl) (Eventually.of_forall fun x => le_rfl)
    (((hat.comp hrt).const_mul 2).sub
      ((hat.comp (hrt.atTop_div_const h2)).const_mul √2) |>.const_mul (1 / r))
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have e : π / √2 = √2 * (π / 2) := by field_simp; rw [h22]
  rw [e]
  simp
  ring_nf
  simp

/-- `∫ e⁻ᵘ dx / ((1 + u²)(1 + u²/4)) ≤ 0.57/r` for `u = r x`. -/
theorem lintegral_exp {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
        (exp (-(r * x)) / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 4)))
      ≤ ENNReal.ofReal (1 / r * (57 / 100)) := by
  set P : ℝ → ℝ := fun u => 10 + 8 * u + 9 * u ^ 2 + 6 * u ^ 3 with hP
  set P' : ℝ → ℝ := fun u => 8 + 18 * u + 18 * u ^ 2 with hP'
  have hPd : ∀ u, HasDerivAt P (P' u) u := by
    intro u
    refine ((((hasDerivAt_id' u).const_mul 8).const_add 10).fun_add
      ((hasDerivAt_pow 2 u).const_mul 9)).fun_add ((hasDerivAt_pow 3 u).const_mul 6)
      |>.congr_deriv ?_
    simp only [hP']; norm_num; ring
  have hP0 : ∀ u, 0 ≤ u → 0 < P u := fun u hu => by simp only [hP]; positivity
  have hP0' : ∀ u, 0 ≤ u → 0 < P' u := fun u hu => by simp only [hP']; positivity
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x => -(1 / r) * (exp (-(r * x)) * (57 / 10 / P (r * x))))
      (exp (-(r * x)) * (57 / 10 * (P (r * x) + P' (r * x)) / P (r * x) ^ 2)) x := by
    intro x hx
    have h0 := (hasDerivAt_id' x).const_mul r
    have h1 := hP0 (r * x) (by positivity)
    have h3 := (hPd (r * x)).comp x h0
    refine ((h0.fun_neg.exp.fun_mul (h3.fun_inv h1.ne' |>.const_mul (57 / 10))).const_mul
      (-(1 / r))).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp only [Function.comp]
      field_simp
      ring
    · exact Eventually.of_forall fun y => by simp [div_eq_mul_inv]
  have key := lintegral_Ioi_le
    (f := fun x => exp (-(r * x)) / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 4)))
    (H := fun _ => 0) (L := 0) (a := 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x (le_of_lt hx))
    (fun x hx => by
      have hu : 0 ≤ r * x := mul_nonneg hr.le (le_of_lt hx)
      have h1 := hP0 _ hu
      have h2 := hP0' _ hu
      positivity)
    (fun x hx => by
      have hu : 0 ≤ r * x := mul_nonneg hr.le (le_of_lt hx)
      have h1 := hP0 _ hu
      have h2 := rational_bound hu
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [hP, hP'] at *
      linarith)
    (by
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 := hP0 (r * x) (by positivity)
      have h2 := exp_pos (-(r * x))
      have : 0 ≤ 1 / r * (exp (-(r * x)) * (57 / 10 / P (r * x))) := by positivity
      linarith)
    tendsto_const_nhds
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [hP, mul_zero, neg_zero, exp_zero]
  ring

/-- The integral over `x` in game B. -/
theorem lintegral_K₂R₂ (v : ℝ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K₂ x v * R₂ x √(2 + v ^ 2))
      ≤ ENNReal.ofReal (1 / 2 * ((π / 2 - arctan (1 / √(1 + v ^ 2))) / √(1 + v ^ 2) ^ 3
        + (π - π / √2) * (1 / √(1 + v ^ 2) ^ 3 - 1 / √(1 + v ^ 2) ^ 4)
        + 57 / 100 / √(1 + v ^ 2) ^ 4)) := by
  have hr : 0 < √(1 + v ^ 2) := by positivity
  have hr1 : 1 ≤ √(1 + v ^ 2) := one_le_sqrt.2 (by nlinarith)
  have hR := lintegral_R₂ v
  have hK := fun x hx => K₂R₂_le (x := x) (v := v) hx
  have hmR : Measurable fun x => R₂ x √(2 + v ^ 2) := by unfold R₂; fun_prop
  set r := √(1 + v ^ 2)
  have hq1 : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr]; exact hr1
  have hβ : 0 ≤ π - π / √2 :=
    sub_nonneg.2 (div_le_self pi_pos.le (one_le_sqrt.2 (by norm_num)))
  have hat : 0 ≤ π / 2 - arctan (1 / r) := sub_nonneg.2 (arctan_lt_pi_div_two _).le
  have hc : 0 ≤ 1 / (2 * r ^ 2) := by positivity
  calc _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * r ^ 2) * (R₂ x √(2 + v ^ 2)
        + (1 - 1 / r) * (1 / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 2)))
        + 1 / r * (exp (-(r * x)) / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 4))))) :=
        setLIntegral_mono' measurableSet_Ioi fun x hx => ENNReal.ofReal_le_ofReal (hK x hx)
    _ = ENNReal.ofReal (1 / (2 * r ^ 2)) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (R₂ x √(2 + v ^ 2)
        + (1 - 1 / r) * (1 / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 2)))
        + 1 / r * (exp (-(r * x)) / ((1 + (r * x) ^ 2) * (1 + (r * x) ^ 2 / 4)))) := by
        simp_rw [ENNReal.ofReal_mul hc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (1 / (2 * r ^ 2)) * (ENNReal.ofReal (1 / r * (π / 2 - arctan (1 / r)))
        + ENNReal.ofReal (1 - 1 / r) * ENNReal.ofReal (1 / r * (π - π / √2))
        + ENNReal.ofReal (1 / r) * ENNReal.ofReal (1 / r * (57 / 100))) := by
        refine mul_le_mul_right ?_ _
        refine (lintegral_add_le' (hmR.add (by fun_prop))).trans (add_le_add
          ((lintegral_add_le' hmR).trans (add_le_add hR ?_)) ?_)
        · simp_rw [ENNReal.ofReal_mul hq1]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (lintegral_two_arctan hr) _
        · simp_rw [ENNReal.ofReal_mul (show 0 ≤ 1 / r by positivity)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul_right ((lintegral_exp hr).trans (le_of_eq ?_)) _
          rw [ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        rw [← ENNReal.ofReal_mul hq1, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc]
        congr 1
        field_simp

/-- The outer integral in game B. -/
theorem lintegral_outer_B :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal
        (1 / 2 * ((π / 2 - arctan (1 / √(1 + v ^ 2))) / √(1 + v ^ 2) ^ 3
        + (π - π / √2) * (1 / √(1 + v ^ 2) ^ 3 - 1 / √(1 + v ^ 2) ^ 4)
        + 57 / 100 / √(1 + v ^ 2) ^ 4))
      ≤ ENNReal.ofReal ((π - π / √2) - π / 8 * ((π - π / √2) - 57 / 100)) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have h2l : (14 / 10 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have hβ1 : 57 / 100 ≤ π - π / √2 := by
    have : π / √2 ≤ π / (14 / 10) := div_le_div_of_nonneg_left pi_pos.le (by norm_num) h2l
    linarith [pi_gt_three]
  have e2 : π / √2 = √2 * (π / 2) := by field_simp; rw [h22]
  rw [e2] at hβ1 ⊢
  set β := π - √2 * (π / 2) with hβ
  set G : ℝ → ℝ := fun v => 1 / 2 * (v / √(1 + v ^ 2) * (π / 2 - arctan (1 / √(1 + v ^ 2)))
    - √2 * arctan (v / √2) + arctan v + β * (v / √(1 + v ^ 2))
    - (β - 57 / 100) * ((arctan v + v / (1 + v ^ 2)) / 2)) with hG
  have hat := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have hrt : Tendsto (fun v : ℝ => √(1 + v ^ 2)) atTop atTop :=
    tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
  have hat0 : Tendsto (fun v : ℝ => arctan (1 / √(1 + v ^ 2))) atTop (𝓝 0) := by
    have := (continuous_arctan.tendsto 0).comp (tendsto_inv_atTop_zero.comp hrt)
    rw [arctan_zero] at this
    refine this.congr fun v => by simp [Function.comp]
  have key := lintegral_Ioi_le (G := G) (a := 0)
    (f := fun v => 1 / 2 * ((π / 2 - arctan (1 / √(1 + v ^ 2))) / √(1 + v ^ 2) ^ 3
        + β * (1 / √(1 + v ^ 2) ^ 3 - 1 / √(1 + v ^ 2) ^ 4) + 57 / 100 / √(1 + v ^ 2) ^ 4))
    (g := fun v => 1 / 2 * ((π / 2 - arctan (1 / √(1 + v ^ 2))) / √(1 + v ^ 2) ^ 3
        + β * (1 / √(1 + v ^ 2) ^ 3 - 1 / √(1 + v ^ 2) ^ 4) + 57 / 100 / √(1 + v ^ 2) ^ 4))
    (H := fun v => 1 / 2 * (v / √(1 + v ^ 2) * (π / 2 - arctan (1 / √(1 + v ^ 2)))
    - √2 * arctan (v / √2) + arctan v + β * (v / √(1 + v ^ 2))
    - (β - 57 / 100) * (arctan v / 2)))
    (L := 1 / 2 * (1 * (π / 2 - 0) - √2 * (π / 2) + π / 2 + β * 1 - (β - 57 / 100) * (π / 2 / 2)))
    (by
      have : ∀ v : ℝ, √(1 + v ^ 2) ≠ 0 := fun v => by positivity
      have : ∀ v : ℝ, 1 + v ^ 2 ≠ 0 := fun v => by positivity
      simp only [hG]
      fun_prop (disch := simp_all))
    (fun v _ => by
      have hr : 0 < √(1 + v ^ 2) := by positivity
      have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := sq_sqrt (by positivity)
      have d1 := ((hasDerivAt_const v (1 : ℝ)).fun_div (hasDerivAt_r v) hr.ne').arctan
      have d2 := (hasDerivAt_s v).fun_mul (d1.const_sub (π / 2))
      have d3 := ((hasDerivAt_id' v).div_const √2).arctan.const_mul √2
      have q1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * v) v := by
        simpa using (hasDerivAt_pow 2 v).const_add 1
      have d4 := (hasDerivAt_id' v).fun_div q1 (by positivity)
      refine (((((d2.fun_sub d3).fun_add (hasDerivAt_arctan v)).fun_add
        ((hasDerivAt_s v).const_mul β)).fun_sub ((((hasDerivAt_arctan v).fun_add d4).div_const
          2).const_mul (β - 57 / 100))).const_mul (1 / 2)).congr_deriv ?_
      have r3 : √(1 + v ^ 2) ^ 4 = (1 + v ^ 2) ^ 2 := by
        rw [show √(1 + v ^ 2) ^ 4 = (√(1 + v ^ 2) ^ 2) ^ 2 by ring, hr2]
      have t1 : v / √(1 + v ^ 2) * -(1 / (1 + (1 / √(1 + v ^ 2)) ^ 2)
          * ((0 * √(1 + v ^ 2) - 1 * (v / √(1 + v ^ 2))) / √(1 + v ^ 2) ^ 2))
          = v ^ 2 / ((1 + v ^ 2) * (2 + v ^ 2)) := by
        have : 1 + (1 / √(1 + v ^ 2)) ^ 2 = (2 + v ^ 2) / (1 + v ^ 2) := by
          rw [div_pow, hr2]; field_simp; ring
        rw [this, hr2]
        have : v / √(1 + v ^ 2) * (v / √(1 + v ^ 2)) = v ^ 2 / (1 + v ^ 2) := by
          rw [div_mul_div_comm, ← sq, ← sq, hr2]
        calc _ = 1 / ((2 + v ^ 2) / (1 + v ^ 2)) * (v / √(1 + v ^ 2) * (v / √(1 + v ^ 2)))
              / (1 + v ^ 2) := by ring
          _ = _ := by rw [this]; field_simp
      rw [t1, r3, div_pow, h22]
      field_simp
      ring)
    (fun v _ => by
      have hr : 0 < √(1 + v ^ 2) := by positivity
      have hr1 : 1 ≤ √(1 + v ^ 2) := one_le_sqrt.2 (by nlinarith)
      have h1 : 0 ≤ π / 2 - arctan (1 / √(1 + v ^ 2)) :=
        sub_nonneg.2 (arctan_lt_pi_div_two _).le
      have h3 : 0 ≤ 1 / √(1 + v ^ 2) ^ 3 - 1 / √(1 + v ^ 2) ^ 4 :=
        sub_nonneg.2 (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ hr1 (by norm_num)))
      have h4 : 0 ≤ β := by linarith
      positivity)
    (fun v _ => le_rfl)
    (by
      filter_upwards [eventually_ge_atTop 0] with v hv
      have h1 : 0 ≤ (β - 57 / 100) * (v / (1 + v ^ 2) / 2) :=
        mul_nonneg (by linarith) (by positivity)
      simp only [hG]
      linarith)
    ((((((tendsto_s.mul (hat0.const_sub (π / 2))).sub
      ((hat.comp (tendsto_id.atTop_div_const h2)).const_mul √2)).add hat).add
      (tendsto_s.const_mul β)).sub ((hat.div_const 2).const_mul (β - 57 / 100))).const_mul (1 / 2))
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp [hG]
  rw [hβ]
  ring

/-- The integrand of `I₂` is integrable and `I₂ ≤ 0.7827`. -/
theorem I₂_bound : IntegrableOn (Function.uncurry fun x v => K₂ x v * R₂ x √(2 + v ^ 2))
      (Ioi 0 ×ˢ Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), K₂ x v * R₂ x √(2 + v ^ 2) ≤ 7827 / 10000 := by
  refine double_integral_le (by norm_num) ?_ ?_ (fun v _ => lintegral_K₂R₂ v)
    (lintegral_outer_B.trans (ENNReal.ofReal_le_ofReal ?_))
  · unfold K₂ R₂ Function.uncurry; fun_prop
  · intro x hx v _
    have h1 : 0 < sinh (√(2 + v ^ 2) * x) := sinh_pos_iff.2 (by positivity)
    have h2 : 0 ≤ cosh x - 1 := sub_nonneg.2 (one_le_cosh x)
    unfold K₂ R₂
    positivity
  · have h3 := pi_gt_d4
    have h4 := pi_lt_d4
    have h5 : √2 ≤ 141422 / 100000 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h6 : π / (141422 / 100000) ≤ π / √2 :=
      div_le_div_of_nonneg_left pi_pos.le (by positivity) h5
    have h7 : π - π / √2 ≤ 9202 / 10000 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h7) (show 0 ≤ 1 - π / 8 by linarith)]

/-! ## The conclusion -/

theorem I₁_lt : I₁ < π / 4 := by
  have h := I₁_bound.2
  have := pi_gt_d4
  unfold I₁
  linarith

theorem I₂_lt : I₂ < π / 4 := by
  have h := I₂_bound.2
  have := pi_gt_d4
  unfold I₂
  linarith

theorem p₁_gt : 507 / 1000 < p₁ := by
  have h : I₁ ≤ 774 / 1000 := I₁_bound.2
  have hπ := pi_gt_d4
  have : 2 / π * I₁ < 493 / 1000 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    linarith
  unfold p₁
  linarith

theorem p₂_gt : 501 / 1000 < p₂ := by
  have h : I₂ ≤ 7827 / 10000 := I₂_bound.2
  have hπ := pi_gt_d4
  have : 2 / π * I₂ < 499 / 1000 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    linarith
  unfold p₂
  linarith

/-- In the limit, Alice beats Bob with probability more than `1/2`. -/
theorem half_lt_p₁ : 1 / 2 < p₁ := lt_trans (by norm_num) p₁_gt

/-- In the limit, Bob beats Carol with probability more than `1/2`. -/
theorem half_lt_p₂ : 1 / 2 < p₂ := lt_trans (by norm_num) p₂_gt

end ArcsineCycle.Limit
