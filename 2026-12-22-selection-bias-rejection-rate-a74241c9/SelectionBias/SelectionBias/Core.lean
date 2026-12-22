import Mathlib

/-!
# The core inequality

`μ` is the law of the first trait, `ν` the law of the second, and `w x y ∈ [0, 1]` is the
probability that somebody with traits `(x, y)` is admitted. Everything here is stated with plain
integrals; `SelectionBias.Main` rephrases it with covariances under the law of the admitted.
-/

open MeasureTheory Function

namespace SelectionBias

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure 𝒳} {ν : Measure 𝒴} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A selection rule: a measurable admission probability. -/
structure Rule (w : 𝒳 → 𝒴 → ℝ) : Prop where
  meas : Measurable (uncurry w)
  nonneg : ∀ x y, 0 ≤ w x y
  le_one : ∀ x y, w x y ≤ 1

/-- The share of the population that is admitted. -/
noncomputable def rate (μ : Measure 𝒳) (ν : Measure 𝒴) (w : 𝒳 → 𝒴 → ℝ) : ℝ :=
  ∫ p, w p.1 p.2 ∂(μ.prod ν)

/-- The only consequence of monotonicity that the proof uses: any two sections `w x`, `w x'`
are nonnegatively correlated. -/
def Associated (ν : Measure 𝒴) (w : 𝒳 → 𝒴 → ℝ) : Prop :=
  ∀ x x', (∫ y, w x y ∂ν) * (∫ y, w x' y ∂ν) ≤ ∫ y, w x y * w x' y ∂ν

namespace Rule

variable {w : 𝒳 → 𝒴 → ℝ}

lemma meas_left (hw : Rule w) (x : 𝒳) : Measurable (w x) :=
  hw.meas.comp measurable_prodMk_left

lemma meas_right (hw : Rule w) (y : 𝒴) : Measurable (fun x ↦ w x y) :=
  hw.meas.comp measurable_prodMk_right

lemma abs_le_one (hw : Rule w) (x : 𝒳) (y : 𝒴) : ‖w x y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonneg x y)]; exact hw.le_one x y

lemma integrable_left (hw : Rule w) (x : 𝒳) : Integrable (w x) ν :=
  .of_bound (hw.meas_left x).aestronglyMeasurable 1 (.of_forall (hw.abs_le_one x))

lemma integrable_right (hw : Rule w) (y : 𝒴) : Integrable (fun x ↦ w x y) μ :=
  .of_bound (hw.meas_right y).aestronglyMeasurable 1 (.of_forall fun x ↦ hw.abs_le_one x y)

lemma integrable (hw : Rule w) : Integrable (fun p : 𝒳 × 𝒴 ↦ w p.1 p.2) (μ.prod ν) :=
  .of_bound hw.meas.aestronglyMeasurable 1 (.of_forall fun p ↦ hw.abs_le_one p.1 p.2)

lemma integrable_mul (hw : Rule w) (x x' : 𝒳) : Integrable (fun y ↦ w x y * w x' y) ν :=
  .of_bound ((hw.meas_left x).mul (hw.meas_left x')).aestronglyMeasurable 1 <|
    .of_forall fun y ↦ by
      rw [norm_mul]
      nlinarith [hw.abs_le_one x y, hw.abs_le_one x' y, norm_nonneg (w x y), norm_nonneg (w x' y)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma rate_nonneg (hw : Rule w) : 0 ≤ rate μ ν w :=
  integral_nonneg fun p ↦ hw.nonneg p.1 p.2

lemma rate_le_one (hw : Rule w) : rate μ ν w ≤ 1 := by
  have := integral_mono (hw.integrable (μ := μ) (ν := ν)) (integrable_const 1)
    fun p ↦ hw.le_one p.1 p.2
  simpa [rate] using this

end Rule

/-- Twice the covariance as an integral over independent pairs. -/
lemma integral_pair {u v : 𝒴 → ℝ} (hu : Integrable u ν) (hv : Integrable v ν)
    (huv : Integrable (fun y ↦ u y * v y) ν) :
    Integrable (fun p : 𝒴 × 𝒴 ↦ (u p.1 - u p.2) * (v p.1 - v p.2)) (ν.prod ν) ∧
    ∫ p : 𝒴 × 𝒴, (u p.1 - u p.2) * (v p.1 - v p.2) ∂(ν.prod ν)
      = 2 * (∫ y, u y * v y ∂ν) - 2 * ((∫ y, u y ∂ν) * ∫ y, v y ∂ν) := by
  have h1 : Integrable (fun p : 𝒴 × 𝒴 ↦ u p.1 * v p.1) (ν.prod ν) := huv.comp_fst ν
  have h2 : Integrable (fun p : 𝒴 × 𝒴 ↦ u p.2 * v p.2) (ν.prod ν) := huv.comp_snd ν
  have h3 : Integrable (fun p : 𝒴 × 𝒴 ↦ u p.1 * v p.2) (ν.prod ν) := hu.mul_prod hv
  have h4 : Integrable (fun p : 𝒴 × 𝒴 ↦ v p.1 * u p.2) (ν.prod ν) := hv.mul_prod hu
  have e : (fun p : 𝒴 × 𝒴 ↦ (u p.1 - u p.2) * (v p.1 - v p.2)) = fun p ↦
      ((u p.1 * v p.1 + u p.2 * v p.2) - (u p.1 * v p.2 + v p.1 * u p.2)) := by ext p; ring
  refine ⟨by rw [e]; exact (h1.add h2).sub (h3.add h4), ?_⟩
  calc
    _ = ∫ p : 𝒴 × 𝒴, ((u p.1 * v p.1 + u p.2 * v p.2)
        - (u p.1 * v p.2 + v p.1 * u p.2)) ∂(ν.prod ν) := by rw [e]
    _ = (∫ p : 𝒴 × 𝒴, (u p.1 * v p.1 + u p.2 * v p.2) ∂(ν.prod ν))
        - ∫ p : 𝒴 × 𝒴, (u p.1 * v p.2 + v p.1 * u p.2) ∂(ν.prod ν) :=
      integral_sub (h1.add h2) (h3.add h4)
    _ = ((∫ p : 𝒴 × 𝒴, u p.1 * v p.1 ∂(ν.prod ν)) + ∫ p : 𝒴 × 𝒴, u p.2 * v p.2 ∂(ν.prod ν))
        - ((∫ p : 𝒴 × 𝒴, u p.1 * v p.2 ∂(ν.prod ν))
          + ∫ p : 𝒴 × 𝒴, v p.1 * u p.2 ∂(ν.prod ν)) := by
      congr 1
      · exact integral_add h1 h2
      · exact integral_add h3 h4
    _ = _ := by
      rw [integral_prod_mul u v, integral_prod_mul v u,
        integral_fun_fst (fun y ↦ u y * v y), integral_fun_snd (fun y ↦ u y * v y)]
      simp; ring

omit [MeasurableSpace 𝒴] in
/-- Two monotone functions move together. -/
lemma comonotone_nonneg [LinearOrder 𝒴] {u v : 𝒴 → ℝ} (hu : Monotone u) (hv : Monotone v)
    (p : 𝒴 × 𝒴) : 0 ≤ (u p.1 - u p.2) * (v p.1 - v p.2) := by
  rcases le_total p.1 p.2 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hu h)) (sub_nonpos.2 (hv h))
  · exact mul_nonneg (sub_nonneg.2 (hu h)) (sub_nonneg.2 (hv h))

/-- Chebyshev's association inequality: two monotone bounded functions of the same random
variable are nonnegatively correlated. -/
theorem Associated.of_monotone [LinearOrder 𝒴] {w : 𝒳 → 𝒴 → ℝ} (hw : Rule w)
    (hmono : ∀ x, Monotone (w x)) : Associated ν w := by
  intro x x'
  have e := (integral_pair (hw.integrable_left (ν := ν) x) (hw.integrable_left x')
    (hw.integrable_mul x x')).2
  have : 0 ≤ ∫ p : 𝒴 × 𝒴, (w x p.1 - w x p.2) * (w x' p.1 - w x' p.2) ∂(ν.prod ν) :=
    integral_nonneg (comonotone_nonneg (hmono x) (hmono x'))
  linarith

/-- The pointwise step. Read `b` as the admission rate at `y`, `m` and `n` as the first two
moments of `F` among the admitted at `y`. -/
lemma pointwise {b m n g β : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (hn : 0 ≤ n)
    (hm : m ^ 2 ≤ n * b) :
    2 * (g * m) ≤ g ^ 2 * b + (n - (n * b - m ^ 2) / β) := by
  rcases hb.eq_or_lt with rfl | hb
  · have : m = 0 := by nlinarith [sq_nonneg m]
    subst this; simpa using hn
  · have h1 : (n * b - m ^ 2) / β ≤ (n * b - m ^ 2) / b :=
      div_le_div_of_nonneg_left (by linarith) hb hbβ
    have h2 : (n * b - m ^ 2) / b = n - m ^ 2 / b := by field_simp
    have h3 : 2 * (g * m) ≤ g ^ 2 * b + m ^ 2 / b := by
      have : 0 ≤ (g * b - m) ^ 2 / b := by positivity
      have e : (g * b - m) ^ 2 / b = g ^ 2 * b - 2 * (g * m) + m ^ 2 / b := by field_simp; ring
      linarith
    linarith

section Core

variable {w : 𝒳 → 𝒴 → ℝ} {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}

/-- If `F² w` is integrable, so is `F w`. -/
lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f u : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hu : AEStronglyMeasurable u P)
    (h0 : ∀ ω, 0 ≤ u ω) (hui : Integrable u P)
    (h : Integrable (fun ω ↦ f ω ^ 2 * u ω) P) : Integrable (fun ω ↦ f ω * u ω) P := by
  refine (h.add hui).mono' (hf.mul hu) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
  have : |f ω| ≤ f ω ^ 2 + 1 := by nlinarith [sq_abs (f ω), sq_nonneg (|f ω| - 1)]
  nlinarith [h0 ω, mul_le_mul_of_nonneg_right this (h0 ω)]

/-- Cauchy–Schwarz with a nonnegative weight. -/
lemma sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f u : Ω → ℝ} (h0 : ∀ ω, 0 ≤ u ω) (hui : Integrable u P)
    (h1 : Integrable (fun ω ↦ f ω * u ω) P) (h2 : Integrable (fun ω ↦ f ω ^ 2 * u ω) P) :
    (∫ ω, f ω * u ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 * u ω ∂P) * ∫ ω, u ω ∂P := by
  have key : ∀ s : ℝ, 0 ≤ (∫ ω, u ω ∂P) * (s * s) + (-2 * ∫ ω, f ω * u ω ∂P) * s
      + ∫ ω, f ω ^ 2 * u ω ∂P := fun s ↦ by
    have : 0 ≤ ∫ ω, (f ω - s) ^ 2 * u ω ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (h0 ω)
    have e : ∫ ω, (f ω - s) ^ 2 * u ω ∂P
        = (∫ ω, f ω ^ 2 * u ω ∂P) - 2 * s * (∫ ω, f ω * u ω ∂P) + s ^ 2 * ∫ ω, u ω ∂P := by
      calc
        _ = ∫ ω, ((f ω ^ 2 * u ω - 2 * s * (f ω * u ω)) + s ^ 2 * u ω) ∂P := by
          congr 1; ext ω; ring
        _ = (∫ ω, (f ω ^ 2 * u ω - 2 * s * (f ω * u ω)) ∂P) + ∫ ω, s ^ 2 * u ω ∂P :=
          integral_add (h2.sub (h1.const_mul _)) (hui.const_mul _)
        _ = ((∫ ω, f ω ^ 2 * u ω ∂P) - ∫ ω, 2 * s * (f ω * u ω) ∂P) + ∫ ω, s ^ 2 * u ω ∂P := by
          congr 1; exact integral_sub h2 (h1.const_mul _)
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    rw [e] at this
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  linarith

/-- The pair `(x, x')`, weighted by the covariance of their sections. -/
noncomputable def pairGap (ν : Measure 𝒴) (w : 𝒳 → 𝒴 → ℝ) (F : 𝒳 → ℝ) (z : 𝒳 × 𝒳) : ℝ :=
  (F z.1 - F z.2) ^ 2
    * ((∫ y, w z.1 y * w z.2 y ∂ν) - (∫ y, w z.1 y ∂ν) * ∫ y, w z.2 y ∂ν)

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure ν] in
lemma pairGap_nonneg (ha : Associated ν w) (z : 𝒳 × 𝒳) : 0 ≤ pairGap ν w F z :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.2 (ha z.1 z.2))

/-- Averaging over the pair `(x, x')` first. -/
lemma pair_identity (hw : Rule w) (hF : Measurable F)
    (hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 ^ 2 * w p.1 p.2) (μ.prod ν))
    (hF0 : ∫ p, F p.1 * w p.1 p.2 ∂(μ.prod ν) = 0) :
    Integrable (pairGap ν w F) (μ.prod μ) ∧
    ∫ z, pairGap ν w F z ∂(μ.prod μ)
      = 2 * ((∫ y, ((∫ x, F x ^ 2 * w x y ∂μ) * (∫ x, w x y ∂μ)
          - (∫ x, F x * w x y ∂μ) ^ 2) ∂ν)
        - rate μ ν w * ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν)) := by
  set T := μ.prod μ
  -- the three integrands on `(x, x', y)`
  let A : (𝒳 × 𝒳) × 𝒴 → ℝ := fun q ↦ F q.1.1 ^ 2 * (w q.1.1 q.2 * w q.1.2 q.2)
  let A' : (𝒳 × 𝒳) × 𝒴 → ℝ := fun q ↦ F q.1.2 ^ 2 * (w q.1.1 q.2 * w q.1.2 q.2)
  let B : (𝒳 × 𝒳) × 𝒴 → ℝ := fun q ↦ F q.1.1 * F q.1.2 * (w q.1.1 q.2 * w q.1.2 q.2)
  have mw1 : Measurable (fun q : (𝒳 × 𝒳) × 𝒴 ↦ w q.1.1 q.2) :=
    hw.meas.comp (measurable_fst.fst.prodMk measurable_snd)
  have mw2 : Measurable (fun q : (𝒳 × 𝒳) × 𝒴 ↦ w q.1.2 q.2) :=
    hw.meas.comp (measurable_fst.snd.prodMk measurable_snd)
  have mF1 : Measurable (fun q : (𝒳 × 𝒳) × 𝒴 ↦ F q.1.1) := hF.comp measurable_fst.fst
  have mF2 : Measurable (fun q : (𝒳 × 𝒳) × 𝒴 ↦ F q.1.2) := hF.comp measurable_fst.snd
  have i1 : Integrable (fun q : (𝒳 × 𝒳) × 𝒴 ↦ F q.1.1 ^ 2 * w q.1.1 q.2) (T.prod ν) :=
    ((measurePreserving_fst (μ := μ) (ν := μ)).prod (.id ν)).integrable_comp_of_integrable hF2
  have i2 : Integrable (fun q : (𝒳 × 𝒳) × 𝒴 ↦ F q.1.2 ^ 2 * w q.1.2 q.2) (T.prod ν) :=
    ((measurePreserving_snd (μ := μ) (ν := μ)).prod (.id ν)).integrable_comp_of_integrable hF2
  have hww : ∀ x x' y, 0 ≤ w x y * w x' y := fun x x' y ↦ mul_nonneg (hw.nonneg _ _) (hw.nonneg _ _)
  have hwl : ∀ x x' y, w x y * w x' y ≤ w x y := fun x x' y ↦
    mul_le_of_le_one_right (hw.nonneg _ _) (hw.le_one _ _)
  have hwr : ∀ x x' y, w x y * w x' y ≤ w x' y := fun x x' y ↦
    mul_le_of_le_one_left (hw.nonneg _ _) (hw.le_one _ _)
  have iA : Integrable A (T.prod ν) := by
    refine i1.mono' ((mF1.pow_const 2).mul (mw1.mul mw2)).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hww _ _ _))]
    exact mul_le_mul_of_nonneg_left (hwl _ _ _) (sq_nonneg _)
  have iA' : Integrable A' (T.prod ν) := by
    refine i2.mono' ((mF2.pow_const 2).mul (mw1.mul mw2)).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hww _ _ _))]
    exact mul_le_mul_of_nonneg_left (hwr _ _ _) (sq_nonneg _)
  have iB : Integrable B (T.prod ν) := by
    refine (iA.add iA').mono' ((mF1.mul mF2).mul (mw1.mul mw2)).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    simp only [B, A, A', Pi.add_apply]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hww _ _ _), ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hww _ _ _)
    rw [abs_mul]
    nlinarith [sq_abs (F q.1.1), sq_abs (F q.1.2), sq_nonneg (|F q.1.1| - |F q.1.2|),
      abs_nonneg (F q.1.1), abs_nonneg (F q.1.2)]
  -- right-hand side as an integral over `(x, x', y)`
  have hR : ∫ y, ((∫ x, F x ^ 2 * w x y ∂μ) * (∫ x, w x y ∂μ) - (∫ x, F x * w x y ∂μ) ^ 2) ∂ν
      = (∫ q, A q ∂(T.prod ν)) - ∫ q, B q ∂(T.prod ν) := by
    have e1 : ∀ y, (∫ x, F x ^ 2 * w x y ∂μ) * (∫ x, w x y ∂μ) = ∫ z, A (z, y) ∂T := fun y ↦ by
      rw [← integral_prod_mul (fun x ↦ F x ^ 2 * w x y) (fun x ↦ w x y)]
      congr 1; ext z; simp only [A]; ring
    have e2 : ∀ y, (∫ x, F x * w x y ∂μ) ^ 2 = ∫ z, B (z, y) ∂T := fun y ↦ by
      rw [sq, ← integral_prod_mul (fun x ↦ F x * w x y) (fun x ↦ F x * w x y)]
      congr 1; ext z; simp only [B]; ring
    simp_rw [e1, e2]
    rw [integral_sub iA.integral_prod_right iB.integral_prod_right, integral_prod_symm A iA,
      integral_prod_symm B iB]
  -- symmetry in `(x, x')`
  have hS : ∫ q, A q ∂(T.prod ν) = ∫ q, A' q ∂(T.prod ν) := by
    have hsw : MeasurePreserving (Prod.map (Prod.swap : 𝒳 × 𝒳 → 𝒳 × 𝒳) (id : 𝒴 → 𝒴))
        (T.prod ν) (T.prod ν) :=
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (.id ν)
    have := hsw.integral_comp
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl 𝒴)).measurableEmbedding) A'
    rw [← this]; congr 1; ext q; simp only [A, A', Prod.map, Prod.swap, id]; ring
  -- the two admission rates
  set a : 𝒳 → ℝ := fun x ↦ ∫ y, w x y ∂ν with ha_def
  have ha0 : ∀ x, 0 ≤ a x := fun x ↦ integral_nonneg (hw.nonneg x)
  have eN : ∫ x, F x ^ 2 * a x ∂μ = ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν) := by
    rw [integral_prod _ hF2]; congr 1; ext x; exact (integral_const_mul (F x ^ 2) (w x)).symm
  have eα : ∫ x, a x ∂μ = rate μ ν w := (integral_prod _ hw.integrable).symm
  have iFw : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 * w p.1 p.2) (μ.prod ν) :=
    integrable_mul_of_sq (hF.comp measurable_fst).aestronglyMeasurable
      hw.meas.aestronglyMeasurable (fun p ↦ hw.nonneg _ _) hw.integrable hF2
  have eM : ∫ x, F x * a x ∂μ = 0 := by
    rw [← hF0, integral_prod _ iFw]; congr 1; ext x; exact (integral_const_mul (F x) (w x)).symm
  have ja : Integrable a μ := hw.integrable.integral_prod_left
  have jN : Integrable (fun x ↦ F x ^ 2 * a x) μ := by
    exact hF2.integral_prod_left.congr (.of_forall fun x ↦ integral_const_mul (F x ^ 2) (w x))
  have jM : Integrable (fun x ↦ F x * a x) μ := by
    exact iFw.integral_prod_left.congr (.of_forall fun x ↦ integral_const_mul (F x) (w x))
  -- compare the two quadratic forms
  let C : (𝒳 × 𝒳) × 𝒴 → ℝ := fun q ↦ (F q.1.1 - F q.1.2) ^ 2 * (w q.1.1 q.2 * w q.1.2 q.2)
  have hC : C = fun q ↦ (A q + A' q) - 2 * B q := by ext q; simp only [A, A', B, C]; ring
  have iC : Integrable C (T.prod ν) := by
    rw [hC]; exact (iA.add iA').sub (iB.const_mul 2)
  have eC : ∫ q, C q ∂(T.prod ν) = 2 * ((∫ q, A q ∂(T.prod ν)) - ∫ q, B q ∂(T.prod ν)) := by
    calc ∫ q, C q ∂(T.prod ν) = ∫ q, ((A q + A' q) - 2 * B q) ∂(T.prod ν) := by rw [hC]
      _ = (∫ q, (A q + A' q) ∂(T.prod ν)) - ∫ q, 2 * B q ∂(T.prod ν) :=
        integral_sub (iA.add iA') (iB.const_mul 2)
      _ = _ := by rw [integral_add iA iA', integral_const_mul, ← hS]; ring
  let D : 𝒳 × 𝒳 → ℝ := fun z ↦ (F z.1 - F z.2) ^ 2 * (a z.1 * a z.2)
  have d1 : Integrable (fun z : 𝒳 × 𝒳 ↦ (F z.1 ^ 2 * a z.1) * a z.2) T := jN.mul_prod ja
  have d2 : Integrable (fun z : 𝒳 × 𝒳 ↦ a z.1 * (F z.2 ^ 2 * a z.2)) T := ja.mul_prod jN
  have d3 : Integrable (fun z : 𝒳 × 𝒳 ↦ (F z.1 * a z.1) * (F z.2 * a z.2)) T := jM.mul_prod jM
  have hD : D = fun z ↦ ((F z.1 ^ 2 * a z.1) * a z.2 + a z.1 * (F z.2 ^ 2 * a z.2))
      - 2 * ((F z.1 * a z.1) * (F z.2 * a z.2)) := by ext z; simp only [D]; ring
  have iD : Integrable D T := by rw [hD]; exact (d1.add d2).sub (d3.const_mul 2)
  have eD : ∫ z, D z ∂T
      = 2 * (rate μ ν w * ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν)) := by
    calc ∫ z, D z ∂T = ∫ z, (((F z.1 ^ 2 * a z.1) * a z.2 + a z.1 * (F z.2 ^ 2 * a z.2))
          - 2 * ((F z.1 * a z.1) * (F z.2 * a z.2))) ∂T := by rw [hD]
      _ = (∫ z, ((F z.1 ^ 2 * a z.1) * a z.2 + a z.1 * (F z.2 ^ 2 * a z.2)) ∂T)
          - ∫ z, 2 * ((F z.1 * a z.1) * (F z.2 * a z.2)) ∂T :=
        integral_sub (d1.add d2) (d3.const_mul 2)
      _ = _ := by
        rw [integral_add d1 d2, integral_const_mul,
          integral_prod_mul (fun x ↦ F x ^ 2 * a x) a, integral_prod_mul a (fun x ↦ F x ^ 2 * a x),
          integral_prod_mul (fun x ↦ F x * a x) (fun x ↦ F x * a x), eN, eα, eM]
        ring
  have hE : pairGap ν w F = fun z ↦ (∫ y, C (z, y) ∂ν) - D z := by
    ext z
    simp only [C, D, pairGap, a]
    rw [integral_const_mul]; ring
  have iCl : Integrable (fun z ↦ ∫ y, C (z, y) ∂ν) T := iC.integral_prod_left
  refine ⟨by rw [hE]; exact iCl.sub iD, ?_⟩
  rw [hE, integral_sub iCl iD, ← integral_prod C iC, eC, eD, hR]
  ring

/-- Association turns `∫ w x w x'` into the product of the two admission rates. -/
lemma pair_bound (hw : Rule w) (ha : Associated ν w) (hF : Measurable F)
    (hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 ^ 2 * w p.1 p.2) (μ.prod ν))
    (hF0 : ∫ p, F p.1 * w p.1 p.2 ∂(μ.prod ν) = 0) :
    rate μ ν w * ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν)
      ≤ ∫ y, ((∫ x, F x ^ 2 * w x y ∂μ) * (∫ x, w x y ∂μ) - (∫ x, F x * w x y ∂μ) ^ 2) ∂ν := by
  have h := (pair_identity hw hF hF2 hF0).2
  have h0 : 0 ≤ ∫ z, pairGap ν w F z ∂(μ.prod μ) := integral_nonneg (pairGap_nonneg ha)
  linarith

/-- What is left at `y` after the best use of `G` with slope `s`. -/
noncomputable def residual (μ : Measure 𝒳) (w : 𝒳 → 𝒴 → ℝ) (F : 𝒳 → ℝ) (G : 𝒴 → ℝ) (β s : ℝ)
    (y : 𝒴) : ℝ :=
  s ^ 2 * (G y ^ 2 * ∫ x, w x y ∂μ)
    + ((∫ x, F x ^ 2 * w x y ∂μ)
      - ((∫ x, F x ^ 2 * w x y ∂μ) * (∫ x, w x y ∂μ) - (∫ x, F x * w x y ∂μ) ^ 2) / β)
    - 2 * s * (G y * ∫ x, F x * w x y ∂μ)

/-- Cauchy–Schwarz at each `y`. -/
lemma sq_moment_le (hw : Rule w) (hF : Measurable F)
    (hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 ^ 2 * w p.1 p.2) (μ.prod ν)) :
    ∀ᵐ y ∂ν, (∫ x, F x * w x y ∂μ) ^ 2 ≤ (∫ x, F x ^ 2 * w x y ∂μ) * ∫ x, w x y ∂μ := by
  have iFw : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 * w p.1 p.2) (μ.prod ν) :=
    integrable_mul_of_sq (hF.comp measurable_fst).aestronglyMeasurable
      hw.meas.aestronglyMeasurable (fun p ↦ hw.nonneg _ _) hw.integrable hF2
  filter_upwards [hF2.prod_left_ae, iFw.prod_left_ae] with y h2 h1
  exact sq_integral_le (fun x ↦ hw.nonneg x y) (hw.integrable_right y) h1 h2

lemma residual_nonneg (hw : Rule w) (hF : Measurable F) {β : ℝ}
    (hb : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ β)
    (hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 ^ 2 * w p.1 p.2) (μ.prod ν)) (s : ℝ) :
    0 ≤ᵐ[ν] residual μ w F G β s := by
  filter_upwards [sq_moment_le hw hF hF2, hb] with y h1 h2
  have := pointwise (g := s * G y) (integral_nonneg fun x ↦ hw.nonneg x y) h2
    (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg (F x)) (hw.nonneg x y)) h1
  simp only [residual, Pi.zero_apply]
  linarith

lemma residual_integral (hw : Rule w) (hF : Measurable F) (hG : Measurable G) (β : ℝ)
    (hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 ^ 2 * w p.1 p.2) (μ.prod ν))
    (hG2 : Integrable (fun p : 𝒳 × 𝒴 ↦ G p.2 ^ 2 * w p.1 p.2) (μ.prod ν)) (s : ℝ) :
    Integrable (residual μ w F G β s) ν ∧
    ∫ y, residual μ w F G β s y ∂ν
      = s ^ 2 * (∫ p, G p.2 ^ 2 * w p.1 p.2 ∂(μ.prod ν))
        + ((∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν))
          - (∫ y, ((∫ x, F x ^ 2 * w x y ∂μ) * (∫ x, w x y ∂μ)
            - (∫ x, F x * w x y ∂μ) ^ 2) ∂ν) / β)
        - 2 * s * ∫ p, F p.1 * G p.2 * w p.1 p.2 ∂(μ.prod ν) := by
  set P := μ.prod ν
  set N := ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂P
  set V := ∫ p, G p.2 ^ 2 * w p.1 p.2 ∂P
  set K := ∫ p, F p.1 * G p.2 * w p.1 p.2 ∂P
  have iFw : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 * w p.1 p.2) P :=
    integrable_mul_of_sq (hF.comp measurable_fst).aestronglyMeasurable
      hw.meas.aestronglyMeasurable (fun p ↦ hw.nonneg _ _) hw.integrable hF2
  have iK : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 * G p.2 * w p.1 p.2) P := by
    refine (hF2.add hG2).mono' (((hF.comp measurable_fst).mul
      (hG.comp measurable_snd)).mul hw.meas).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw.nonneg _ _), ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg _ _)
    rw [abs_mul]
    nlinarith [sq_abs (F p.1), sq_abs (G p.2), sq_nonneg (|F p.1| - |G p.2|),
      abs_nonneg (F p.1), abs_nonneg (G p.2)]
  let n : 𝒴 → ℝ := fun y ↦ ∫ x, F x ^ 2 * w x y ∂μ
  let m : 𝒴 → ℝ := fun y ↦ ∫ x, F x * w x y ∂μ
  let b : 𝒴 → ℝ := fun y ↦ ∫ x, w x y ∂μ
  have jn : Integrable n ν := hF2.integral_prod_right
  have hn0 : ∀ y, 0 ≤ n y := fun y ↦
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw.nonneg _ _)
  have hb0 : ∀ y, 0 ≤ b y := fun y ↦ integral_nonneg fun x ↦ hw.nonneg _ _
  have hb1 : ∀ y, b y ≤ 1 := fun y ↦ by
    simpa [b] using integral_mono (hw.integrable_right (μ := μ) y) (integrable_const 1)
      fun x ↦ hw.le_one x y
  have mb : AEStronglyMeasurable b ν := hw.integrable.integral_prod_right.aestronglyMeasurable
  have mm : AEStronglyMeasurable m ν := iFw.integral_prod_right.aestronglyMeasurable
  have hcs : ∀ᵐ y ∂ν, m y ^ 2 ≤ n y * b y := sq_moment_le hw hF hF2
  have jnb : Integrable (fun y ↦ n y * b y) ν := by
    refine jn.mono' (jn.aestronglyMeasurable.mul mb) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn0 y) (hb0 y))]
    exact mul_le_of_le_one_right (hn0 y) (hb1 y)
  have jmm : Integrable (fun y ↦ m y ^ 2) ν := by
    refine jnb.mono' (mm.pow 2) ?_
    filter_upwards [hcs] with y hy
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have jd : Integrable (fun y ↦ n y * b y - m y ^ 2) ν := jnb.sub jmm
  have en : ∫ y, n y ∂ν = N := (integral_prod_symm _ hF2).symm
  have jV : Integrable (fun y ↦ G y ^ 2 * b y) ν := by
    exact hG2.integral_prod_right.congr
      (.of_forall fun y ↦ integral_const_mul (G y ^ 2) (fun x ↦ w x y))
  have eV : ∫ y, G y ^ 2 * b y ∂ν = V := by
    simp only [V]; rw [integral_prod_symm _ hG2]; congr 1; ext y
    exact (integral_const_mul (G y ^ 2) (fun x ↦ w x y)).symm
  have hslice : ∀ y, ∫ x, F x * G y * w x y ∂μ = G y * m y := fun y ↦ by
    rw [← integral_const_mul]; congr 1; ext x; ring
  have jK : Integrable (fun y ↦ G y * m y) ν :=
    iK.integral_prod_right.congr (.of_forall hslice)
  have eK : ∫ y, G y * m y ∂ν = K := by
    simp only [K]; rw [integral_prod_symm _ iK]; congr 1; ext y; exact (hslice y).symm
  have i1 : Integrable (fun y ↦ s ^ 2 * (G y ^ 2 * b y)) ν := jV.const_mul _
  have i2 : Integrable (fun y ↦ n y - (n y * b y - m y ^ 2) / β) ν := jn.sub (jd.div_const β)
  have i3 : Integrable (fun y ↦ 2 * s * (G y * m y)) ν := jK.const_mul _
  have i12 : Integrable
      (fun y ↦ s ^ 2 * (G y ^ 2 * b y) + (n y - (n y * b y - m y ^ 2) / β)) ν := i1.add i2
  refine ⟨i12.sub i3, ?_⟩
  calc ∫ y, residual μ w F G β s y ∂ν
      = (∫ y, (s ^ 2 * (G y ^ 2 * b y) + (n y - (n y * b y - m y ^ 2) / β)) ∂ν)
          - ∫ y, 2 * s * (G y * m y) ∂ν := integral_sub i12 i3
    _ = ((∫ y, s ^ 2 * (G y ^ 2 * b y) ∂ν) + ∫ y, (n y - (n y * b y - m y ^ 2) / β) ∂ν)
          - ∫ y, 2 * s * (G y * m y) ∂ν := by congr 1; exact integral_add i1 i2
    _ = ((∫ y, s ^ 2 * (G y ^ 2 * b y) ∂ν)
          + ((∫ y, n y ∂ν) - ∫ y, (n y * b y - m y ^ 2) / β ∂ν))
          - ∫ y, 2 * s * (G y * m y) ∂ν := by
        congr 2; exact integral_sub jn (jd.div_const β)
    _ = _ := by rw [integral_const_mul, integral_const_mul, eV, en, eK, integral_div]

/-- **Core inequality.** `β` bounds the admission rate at every `y`. -/
theorem core (hw : Rule w) (ha : Associated ν w) (hF : Measurable F) (hG : Measurable G)
    {β : ℝ} (hβ : 0 < β) (hb : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ β)
    (hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 ^ 2 * w p.1 p.2) (μ.prod ν))
    (hG2 : Integrable (fun p : 𝒳 × 𝒴 ↦ G p.2 ^ 2 * w p.1 p.2) (μ.prod ν))
    (hF0 : ∫ p, F p.1 * w p.1 p.2 ∂(μ.prod ν) = 0) :
    (∫ p, F p.1 * G p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2
      ≤ (1 - rate μ ν w / β) * (∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν))
        * ∫ p, G p.2 ^ 2 * w p.1 p.2 ∂(μ.prod ν) := by
  set α := rate μ ν w with hαd
  set N := ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν) with hN
  have key : ∀ s : ℝ, 0 ≤ (∫ p, G p.2 ^ 2 * w p.1 p.2 ∂(μ.prod ν)) * (s * s)
      + (-2 * ∫ p, F p.1 * G p.2 * w p.1 p.2 ∂(μ.prod ν)) * s + (1 - α / β) * N := fun s ↦ by
    have h1 := (residual_integral hw hF hG β hF2 hG2 s).2
    have h2 : 0 ≤ ∫ y, residual μ w F G β s y ∂ν :=
      integral_nonneg_of_ae (residual_nonneg hw hF hb hF2 s)
    have h3 := div_le_div_of_nonneg_right (pair_bound hw ha hF hF2 hF0) hβ.le
    rw [← hN] at h1 h3
    rw [← hαd] at h3
    have h5 : (1 - α / β) * N = N - α * N / β := by ring
    rw [h5]; linarith
  have := discrim_le_zero key
  rw [discrim] at this
  linarith

end Core

end SelectionBias
