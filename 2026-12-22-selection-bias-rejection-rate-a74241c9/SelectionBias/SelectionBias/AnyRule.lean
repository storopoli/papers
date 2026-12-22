import SelectionBias.Main
import SelectionBias.Quantile

/-!
# Controlling for a yes/no variable

Here the rule is arbitrary. Instead of looking only at the admitted, we control for admission:
the within-group covariances of the admitted and of the rejected are averaged with weights `α`
and `1 - α`. The resulting partial correlation is at most `√(max α (1 - α))`.
-/

open MeasureTheory ProbabilityTheory Function Set

namespace SelectionBias

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure 𝒳} {ν : Measure 𝒴} {w : 𝒳 → 𝒴 → ℝ}

/-- The rejected are the people admitted by the opposite rule. -/
def opp (w : 𝒳 → 𝒴 → ℝ) : 𝒳 → 𝒴 → ℝ := fun x y ↦ 1 - w x y

lemma Rule.opp (hw : Rule w) : Rule (opp w) where
  meas := measurable_const.sub hw.meas
  nonneg x y := sub_nonneg.2 (hw.le_one x y)
  le_one x y := sub_le_self _ (hw.nonneg x y)

/-- Two groups, each with a correlation at most `√M`, pooled. -/
lemma pool {K₁ K₀ N₁ N₀ V₁ V₀ M : ℝ} (hM : 0 ≤ M) (hN₁ : 0 ≤ N₁) (hN₀ : 0 ≤ N₀) (hV₁ : 0 ≤ V₁)
    (hV₀ : 0 ≤ V₀) (h₁ : K₁ ^ 2 ≤ M * N₁ * V₁) (h₀ : K₀ ^ 2 ≤ M * N₀ * V₀) :
    (K₁ + K₀) ^ 2 ≤ M * (N₁ + N₀) * (V₁ + V₀) := by
  have hx : 2 * (K₁ * K₀) ≤ M * (N₁ * V₀ + N₀ * V₁) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h2 : K₁ ^ 2 * K₀ ^ 2 ≤ (M * N₁ * V₁) * (M * N₀ * V₀) :=
      mul_le_mul h₁ h₀ (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (M * (N₁ * V₀ - N₀ * V₁))]
  nlinarith

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma rate_opp (hw : Rule w) : rate μ ν (opp w) = 1 - rate μ ν w := by
  unfold rate opp
  rw [integral_sub (integrable_const 1) hw.integrable]; simp

lemma Associated.opp (hw : Rule w) (ha : Associated ν w) : Associated ν (opp w) := by
  intro x x'
  have h1 := hw.integrable_left (ν := ν) x
  have h2 := hw.integrable_left (ν := ν) x'
  have h3 := hw.integrable_mul (ν := ν) x x'
  have e1 : ∀ x, ∫ y, SelectionBias.opp w x y ∂ν = 1 - ∫ y, w x y ∂ν := fun x ↦ by
    unfold SelectionBias.opp
    rw [integral_sub (integrable_const 1) (hw.integrable_left x)]; simp
  have e2 : ∫ y, SelectionBias.opp w x y * SelectionBias.opp w x' y ∂ν
      = 1 - (∫ y, w x y ∂ν) - (∫ y, w x' y ∂ν) + ∫ y, w x y * w x' y ∂ν := by
    calc _ = ∫ y, (((1 - w x y) - w x' y) + w x y * w x' y) ∂ν := by
          congr 1; ext y; simp only [SelectionBias.opp]; ring
      _ = (∫ y, ((1 - w x y) - w x' y) ∂ν) + ∫ y, w x y * w x' y ∂ν :=
          integral_add (((integrable_const 1).sub h1).sub h2) h3
      _ = _ := by
          congr 1
          have : ∫ y, ((1 - w x y) - w x' y) ∂ν = (∫ y, (1 - w x y) ∂ν) - ∫ y, w x' y ∂ν :=
            integral_sub ((integrable_const 1).sub h1) h2
          rw [this, integral_sub (integrable_const 1) h1]; simp
  rw [e1, e1, e2]
  linarith [ha x x']

section Moments

variable {f : 𝒳 → ℝ} {g : 𝒴 → ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma Rule.integrable_mul_of (hw : Rule w) {h : 𝒳 × 𝒴 → ℝ} (hh : Integrable h (μ.prod ν)) :
    Integrable (fun p ↦ h p * w p.1 p.2) (μ.prod ν) := by
  refine hh.abs.mono' (hh.aestronglyMeasurable.mul hw.meas.aestronglyMeasurable)
    (.of_forall fun p ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw.abs_le_one _ _)

/-- Second moments around arbitrary centres. -/
lemma integral_centred (hw : Rule w) {φ ψ : 𝒳 × 𝒴 → ℝ} (hφ : MemLp φ 2 (μ.prod ν))
    (hψ : MemLp ψ 2 (μ.prod ν)) (c d : ℝ) :
    ∫ p, (φ p - c) * (ψ p - d) * w p.1 p.2 ∂(μ.prod ν)
      = (∫ p, φ p * ψ p * w p.1 p.2 ∂(μ.prod ν)) - d * (∫ p, φ p * w p.1 p.2 ∂(μ.prod ν))
        - c * (∫ p, ψ p * w p.1 p.2 ∂(μ.prod ν)) + c * d * rate μ ν w := by
  have i1 := hw.integrable_mul_of (hφ.integrable_mul hψ)
  have i2 := (hw.integrable_mul_of (hφ.integrable (by norm_num))).const_mul d
  have i3 := (hw.integrable_mul_of (hψ.integrable (by norm_num))).const_mul c
  have i4 := (hw.integrable (μ := μ) (ν := ν)).const_mul (c * d)
  calc _ = ∫ p, (((φ p * ψ p * w p.1 p.2 - d * (φ p * w p.1 p.2)) - c * (ψ p * w p.1 p.2))
        + c * d * w p.1 p.2) ∂(μ.prod ν) := by congr 1; ext p; ring
    _ = (∫ p, ((φ p * ψ p * w p.1 p.2 - d * (φ p * w p.1 p.2)) - c * (ψ p * w p.1 p.2)) ∂(μ.prod ν))
        + ∫ p, c * d * w p.1 p.2 ∂(μ.prod ν) := integral_add ((i1.sub i2).sub i3) i4
    _ = ((∫ p, (φ p * ψ p * w p.1 p.2 - d * (φ p * w p.1 p.2)) ∂(μ.prod ν))
        - ∫ p, c * (ψ p * w p.1 p.2) ∂(μ.prod ν)) + ∫ p, c * d * w p.1 p.2 ∂(μ.prod ν) := by
      congr 1; exact integral_sub (i1.sub i2) i3
    _ = (((∫ p, φ p * ψ p * w p.1 p.2 ∂(μ.prod ν)) - ∫ p, d * (φ p * w p.1 p.2) ∂(μ.prod ν))
        - ∫ p, c * (ψ p * w p.1 p.2) ∂(μ.prod ν)) + ∫ p, c * d * w p.1 p.2 ∂(μ.prod ν) := by
      congr 2; exact integral_sub i1 i2
    _ = _ := by simp only [integral_const_mul]; rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma integral_opp (hw : Rule w) {h : 𝒳 × 𝒴 → ℝ} (hh : Integrable h (μ.prod ν)) :
    ∫ p, h p * opp w p.1 p.2 ∂(μ.prod ν)
      = (∫ p, h p ∂(μ.prod ν)) - ∫ p, h p * w p.1 p.2 ∂(μ.prod ν) := by
  rw [← integral_sub hh (hw.integrable_mul_of hh)]
  congr 1; ext p; simp only [opp]; ring

/-- One group, in terms of moments about zero. -/
lemma group_bound (hw : Rule w) (ha : Associated ν w) (hα : 0 < rate μ ν w)
    (hf : Measurable f) (hg : Measurable g) (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 ν) :
    ((∫ p, f p.1 * g p.2 * w p.1 p.2 ∂(μ.prod ν))
        - (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) * (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν))
          / rate μ ν w) ^ 2
      ≤ (1 - rate μ ν w)
        * ((∫ p, f p.1 * f p.1 * w p.1 p.2 ∂(μ.prod ν))
          - (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) ^ 2 / rate μ ν w)
        * ((∫ p, g p.2 * g p.2 * w p.1 p.2 ∂(μ.prod ν))
          - (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2 / rate μ ν w) ∧
    0 ≤ (∫ p, f p.1 * f p.1 * w p.1 p.2 ∂(μ.prod ν))
          - (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) ^ 2 / rate μ ν w ∧
    0 ≤ (∫ p, g p.2 * g p.2 * w p.1 p.2 ∂(μ.prod ν))
          - (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2 / rate μ ν w := by
  have lf : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (μ.prod ν) := hf2.comp_fst ν
  have lg : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (μ.prod ν) := hg2.comp_snd μ
  set α := rate μ ν w with hαd
  set a := ∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν) with had
  set b := ∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν) with hbd
  have e1 := integral_centred hw lf lg (a / α) (b / α)
  have e2 := integral_centred hw lf lf (a / α) (a / α)
  have e3 := integral_centred hw lg lg (b / α) (b / α)
  rw [← hαd] at e1 e2 e3
  rw [← had] at e1 e2
  rw [← hbd] at e1 e3
  have z : ∫ p : 𝒳 × 𝒴, (f p.1 - a / α) * w p.1 p.2 ∂(μ.prod ν) = 0 := by
    calc _ = ∫ p : 𝒳 × 𝒴, (f p.1 * w p.1 p.2 - a / α * w p.1 p.2) ∂(μ.prod ν) := by
          congr 1; ext p; ring
      _ = a - a / α * α := by
          rw [integral_sub (hw.integrable_mul_of (lf.integrable (by norm_num)))
            (hw.integrable.const_mul _), integral_const_mul]; rfl
      _ = 0 := by field_simp; ring
  have hb1 : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ 1 := .of_forall fun y ↦ by
    simpa using integral_mono (hw.integrable_right (μ := μ) y) (integrable_const 1)
      fun x ↦ hw.le_one x y
  have key := core hw ha (hf.sub_const (a / α)) (hg.sub_const (b / α)) one_pos hb1
    (hw.integrable_mul_of (lf.sub (memLp_const _)).integrable_sq)
    (hw.integrable_mul_of (lg.sub (memLp_const _)).integrable_sq) z
  have n1 : 0 ≤ ∫ p : 𝒳 × 𝒴, (f p.1 - a / α) ^ 2 * w p.1 p.2 ∂(μ.prod ν) :=
    integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hw.nonneg _ _)
  have n2 : 0 ≤ ∫ p : 𝒳 × 𝒴, (g p.2 - b / α) ^ 2 * w p.1 p.2 ∂(μ.prod ν) :=
    integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hw.nonneg _ _)
  simp only [sq] at key n1 n2 ⊢
  rw [e2] at n1
  rw [e3] at n2
  rw [e1, e2, e3, ← hαd, div_one] at key
  have hα0 := hα.ne'
  have r : ∀ E c d : ℝ, E - d / α * c - c / α * d + c / α * (d / α) * α = E - c * d / α := by
    intro E c d; field_simp; ring
  rw [r] at n1 n2
  rw [r, r, r] at key
  exact ⟨key, n1, n2⟩

/-- Both groups together, for a rule with associated sections. -/
lemma pooled_of_associated (hw : Rule w) (ha : Associated ν w) (hα : 0 < rate μ ν w)
    (hα1 : rate μ ν w < 1) (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 ν) (hf0 : ∫ x, f x ∂μ = 0) (hg0 : ∫ y, g y ∂ν = 0) :
    ((∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) * (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν))) ^ 2
      ≤ max (rate μ ν w) (1 - rate μ ν w)
        * (rate μ ν w * (1 - rate μ ν w) * (∫ x, f x * f x ∂μ)
            - (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) ^ 2)
        * (rate μ ν w * (1 - rate μ ν w) * (∫ y, g y * g y ∂ν)
            - (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2) ∧
    0 ≤ rate μ ν w * (1 - rate μ ν w) * (∫ x, f x * f x ∂μ)
          - (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) ^ 2 := by
  have lf : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (μ.prod ν) := hf2.comp_fst ν
  have lg : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (μ.prod ν) := hg2.comp_snd μ
  obtain ⟨k1, n1, v1⟩ := group_bound hw ha hα hf hg hf2 hg2
  have hα' : 0 < rate μ ν (opp w) := by rw [rate_opp hw]; linarith
  obtain ⟨k0, n0, v0⟩ := group_bound hw.opp (ha.opp hw) hα' hf hg hf2 hg2
  rw [rate_opp hw] at k0 n0 v0
  have o1 := integral_opp hw (μ := μ) (ν := ν) (lf.integrable (by norm_num))
  have o2 := integral_opp hw (μ := μ) (ν := ν) (lg.integrable (by norm_num))
  have o3 := integral_opp hw (μ := μ) (ν := ν) (lf.integrable_mul lg)
  have o4 := integral_opp hw (μ := μ) (ν := ν) (lf.integrable_mul lf)
  have o5 := integral_opp hw (μ := μ) (ν := ν) (lg.integrable_mul lg)
  simp only [Pi.mul_apply] at o3 o4 o5
  have z1 : ∫ p : 𝒳 × 𝒴, f p.1 ∂(μ.prod ν) = 0 := by rw [integral_fun_fst f]; simp [hf0]
  have z2 : ∫ p : 𝒳 × 𝒴, g p.2 ∂(μ.prod ν) = 0 := by rw [integral_fun_snd g]; simp [hg0]
  have z3 : ∫ p : 𝒳 × 𝒴, f p.1 * g p.2 ∂(μ.prod ν) = 0 := by rw [integral_prod_mul f g]; simp [hf0]
  have z4 : ∫ p : 𝒳 × 𝒴, f p.1 * f p.1 ∂(μ.prod ν) = ∫ x, f x * f x ∂μ := by
    rw [integral_fun_fst fun x ↦ f x * f x]; simp
  have z5 : ∫ p : 𝒳 × 𝒴, g p.2 * g p.2 ∂(μ.prod ν) = ∫ y, g y * g y ∂ν := by
    rw [integral_fun_snd fun y ↦ g y * g y]; simp
  rw [o1, o2, o3, z1, z2, z3] at k0
  rw [o4, z4] at k0 n0
  rw [o5, z5] at k0 v0
  rw [o1, z1] at n0
  rw [o2, z2] at v0
  set α := rate μ ν w
  set a := ∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)
  set b := ∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)
  set M := max α (1 - α)
  have hM1 : 1 - α ≤ M := le_max_right _ _
  have hM0 : 1 - (1 - α) ≤ M := by simp [M]
  have hP := pool (M := M) (hα.le.trans (le_max_left _ _)) n1 n0 v1 v0
    (k1.trans (by gcongr)) (k0.trans (by gcongr))
  have h1 : (1 - α) ≠ 0 := by linarith
  have h2 : α ≠ 0 := hα.ne'
  have hκ : 0 < α * (1 - α) := mul_pos hα (by linarith)
  have hscale := mul_le_mul_of_nonneg_left hP (sq_nonneg (α * (1 - α)))
  refine ⟨(le_of_eq ?_).trans (hscale.trans (le_of_eq ?_)),
    (mul_nonneg hκ.le (add_nonneg n1 n0)).trans (le_of_eq ?_)⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- Every rule can be replaced by one that admits, at each `x`, the same share of people but
takes those with the largest `g`. -/
lemma pooled_moments (hw : Rule w) (hα : 0 < rate μ ν w) (hα1 : rate μ ν w < 1)
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 ν) (hf0 : ∫ x, f x ∂μ = 0) (hg0 : ∫ y, g y ∂ν = 0)
    (hq : 0 ≤ ∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) :
    ((∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) * (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν))) ^ 2
      ≤ max (rate μ ν w) (1 - rate μ ν w)
        * (rate μ ν w * (1 - rate μ ν w) * (∫ x, f x * f x ∂μ)
            - (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) ^ 2)
        * (rate μ ν w * (1 - rate μ ν w) * (∫ y, g y * g y ∂ν)
            - (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2) := by
  have lf : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (μ.prod ν) := hf2.comp_fst ν
  have lg : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (μ.prod ν) := hg2.comp_snd μ
  set Q := quantile (ν.map g)
  -- a measurable version of the quantile function
  have hQm : AEMeasurable Q unif := aemeasurable_quantile
  let R := hQm.mk Q
  have hRm : Measurable R := hQm.measurable_mk
  have hQR : Q =ᵐ[unif] R := hQm.ae_eq_mk
  have hR2 : MemLp R 2 unif := (memLp_congr_ae hQR).1 (memLp_quantile hg hg2)
  have hR0 : ∫ v, R v ∂unif = 0 := by
    rw [← integral_congr_ae hQR, ← hg0]; exact integral_quantile hg measurable_id
  have hRR : ∫ v, R v * R v ∂unif = ∫ y, g y * g y ∂ν := by
    rw [← integral_quantile hg (φ := fun t ↦ t * t) (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hQR] with v hv; rw [← hv]
  -- the admission rate at `x`, and the new rule
  let a : 𝒳 → ℝ := fun x ↦ ∫ y, w x y ∂ν
  have ham : Measurable a := (hw.meas.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  have ha0 : ∀ x, 0 ≤ a x := fun x ↦ integral_nonneg (hw.nonneg x)
  have ha1 : ∀ x, a x ≤ 1 := fun x ↦ by
    simpa using integral_mono (hw.integrable_left (ν := ν) x) (integrable_const 1) (hw.le_one x)
  let t : 𝒳 → ℝ → ℝ := fun x v ↦ if 1 - a x < v then 1 else 0
  have ht : Rule t :=
    { meas := Measurable.ite (measurableSet_lt (measurable_const.sub (ham.comp measurable_fst))
        measurable_snd) measurable_const measurable_const
      nonneg := fun x v ↦ by simp only [t]; split_ifs <;> simp
      le_one := fun x v ↦ by simp only [t]; split_ifs <;> simp }
  have htm : ∀ x, Monotone (t x) := fun x v v' hv ↦ by
    simp only [t]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans_le hv) h2 | simp
  have hta : ∀ x, ∫ v, t x v ∂unif = a x := fun x ↦ integral_top (ha0 x) (ha1 x)
  have hrate : rate μ unif t = rate μ ν w := by
    rw [rate, rate, integral_prod _ ht.integrable, integral_prod _ hw.integrable]
    exact integral_congr_ae (.of_forall hta)
  have lf' : MemLp (fun p : 𝒳 × ℝ ↦ f p.1) 2 (μ.prod unif) := hf2.comp_fst unif
  have lR : MemLp (fun p : 𝒳 × ℝ ↦ R p.2) 2 (μ.prod unif) := hR2.comp_snd μ
  have hp : ∫ p, f p.1 * t p.1 p.2 ∂(μ.prod unif) = ∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν) := by
    rw [integral_prod _ (ht.integrable_mul_of (lf'.integrable (by norm_num))),
      integral_prod _ (hw.integrable_mul_of (lf.integrable (by norm_num)))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [integral_const_mul]
    rw [hta x]
  have hqq : ∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν) ≤ ∫ p, R p.2 * t p.1 p.2 ∂(μ.prod unif) := by
    have j1 := hw.integrable_mul_of (lg.integrable (by norm_num))
    have j2 := ht.integrable_mul_of (lR.integrable (by norm_num))
    rw [integral_prod _ j1, integral_prod _ j2]
    refine integral_mono j1.integral_prod_left j2.integral_prod_left fun x ↦ ?_
    refine (bathtub hg (hg2.integrable (by norm_num)) (hw.meas_left x) (hw.nonneg x)
      (hw.le_one x)).trans (le_of_eq ?_)
    refine integral_congr_ae ?_
    filter_upwards [hQR] with v hv
    simp only [t, a]; rw [← hv]
  obtain ⟨key, hn⟩ := pooled_of_associated ht (.of_monotone ht htm) (by rwa [hrate]) (by rwa [hrate])
    hf hRm hf2 hR2 hf0 hR0
  rw [hrate, hp, hRR] at key
  rw [hrate, hp] at hn
  -- monotonicity in the second main effect
  have hsq : (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2
      ≤ (∫ p, R p.2 * t p.1 p.2 ∂(μ.prod unif)) ^ 2 := pow_le_pow_left₀ hq hqq 2
  have hM : 0 ≤ max (rate μ ν w) (1 - rate μ ν w) := hα.le.trans (le_max_left _ _)
  rw [mul_pow] at key ⊢
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ ≤ _ := key
    _ ≤ _ := by gcongr

/-- The within-group covariance, averaged over the admitted and the rejected with weights `α` and
`1 - α`. Its normalised version is the partial correlation given admission. -/
noncomputable def within (μ : Measure 𝒳) (ν : Measure 𝒴) (w : 𝒳 → 𝒴 → ℝ) (φ ψ : 𝒳 × 𝒴 → ℝ) : ℝ :=
  rate μ ν w * cov[φ, ψ; admitted μ ν w]
    + (1 - rate μ ν w) * cov[φ, ψ; admitted μ ν (opp w)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma memLp_admitted (hw : Rule w) (hα : 0 < rate μ ν w) {φ : 𝒳 × 𝒴 → ℝ}
    (hφ : MemLp φ 2 (μ.prod ν)) : MemLp φ 2 (admitted μ ν w) := by
  have hac : admitted μ ν w ≪ μ.prod ν :=
    (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  exact (memLp_two_iff_integrable_sq (hφ.aestronglyMeasurable.mono_ac hac)).2
    ((integrable_admitted_iff hw hα).2 (hw.integrable_mul_of hφ.integrable_sq))

lemma rate_mul_cov (hw : Rule w) (hα : 0 < rate μ ν w) {φ ψ : 𝒳 × 𝒴 → ℝ}
    (hφ : MemLp φ 2 (μ.prod ν)) (hψ : MemLp ψ 2 (μ.prod ν)) :
    rate μ ν w * cov[φ, ψ; admitted μ ν w]
      = (∫ p, φ p * ψ p * w p.1 p.2 ∂(μ.prod ν))
        - (∫ p, φ p * w p.1 p.2 ∂(μ.prod ν)) * (∫ p, ψ p * w p.1 p.2 ∂(μ.prod ν))
          / rate μ ν w := by
  have := isProbabilityMeasure_admitted hw hα
  rw [covariance_eq_sub (memLp_admitted hw hα hφ) (memLp_admitted hw hα hψ),
    integral_admitted hw, integral_admitted hw, integral_admitted hw]
  simp only [Pi.mul_apply]
  have := hα.ne'
  field_simp

/-- `within` for centred variables that are functions of moments about zero. -/
lemma within_eq (hw : Rule w) (hα : 0 < rate μ ν w) (hα1 : rate μ ν w < 1) {φ ψ : 𝒳 × 𝒴 → ℝ}
    (hφ : MemLp φ 2 (μ.prod ν)) (hψ : MemLp ψ 2 (μ.prod ν))
    (hφ0 : ∫ p, φ p ∂(μ.prod ν) = 0) (hψ0 : ∫ p, ψ p ∂(μ.prod ν) = 0) :
    within μ ν w φ ψ = (∫ p, φ p * ψ p ∂(μ.prod ν))
      - (∫ p, φ p * w p.1 p.2 ∂(μ.prod ν)) * (∫ p, ψ p * w p.1 p.2 ∂(μ.prod ν))
          / (rate μ ν w * (1 - rate μ ν w)) := by
  have hα' : 0 < rate μ ν (opp w) := by rw [rate_opp hw]; linarith
  have h0 := rate_mul_cov hw.opp hα' hφ hψ
  rw [integral_opp hw (hφ.integrable (by norm_num)), integral_opp hw (hψ.integrable (by norm_num)),
    rate_opp hw, hφ0, hψ0] at h0
  have h3 := integral_opp hw (hφ.integrable_mul hψ)
  simp only [Pi.mul_apply] at h3
  rw [h3] at h0
  rw [within, rate_mul_cov hw hα hφ hψ, h0]
  have h1 : (1 - rate μ ν w) ≠ 0 := by linarith
  have h2 := hα.ne'
  field_simp
  ring

/-- Shifting the variables does not change `within`. -/
lemma within_sub_const (hw : Rule w) (hα : 0 < rate μ ν w) (hα1 : rate μ ν w < 1)
    {φ ψ : 𝒳 × 𝒴 → ℝ} (hφ : MemLp φ 2 (μ.prod ν)) (hψ : MemLp ψ 2 (μ.prod ν)) (c d : ℝ) :
    within μ ν w (fun p ↦ φ p - c) (fun p ↦ ψ p - d) = within μ ν w φ ψ := by
  have hα' : 0 < rate μ ν (opp w) := by rw [rate_opp hw]; linarith
  have := isProbabilityMeasure_admitted hw hα
  have := isProbabilityMeasure_admitted hw.opp hα'
  unfold within
  congr 2
  · rw [covariance_sub_const_left ((memLp_admitted hw hα hφ).integrable (by norm_num)),
      covariance_sub_const_right ((memLp_admitted hw hα hψ).integrable (by norm_num))]
  · rw [covariance_sub_const_left ((memLp_admitted hw.opp hα' hφ).integrable (by norm_num)),
      covariance_sub_const_right ((memLp_admitted hw.opp hα' hψ).integrable (by norm_num))]

lemma within_sq_le_of_centred (hw : Rule w) (hα : 0 < rate μ ν w) (hα1 : rate μ ν w < 1)
    (hf : Measurable f) (hg : Measurable g) (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 ν)
    (hf0 : ∫ x, f x ∂μ = 0) (hg0 : ∫ y, g y ∂ν = 0) :
    within μ ν w (fun p ↦ f p.1) (fun p ↦ g p.2) ^ 2
      ≤ max (rate μ ν w) (1 - rate μ ν w)
        * within μ ν w (fun p ↦ f p.1) (fun p ↦ f p.1)
        * within μ ν w (fun p ↦ g p.2) (fun p ↦ g p.2) := by
  have lf : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (μ.prod ν) := hf2.comp_fst ν
  have lg : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (μ.prod ν) := hg2.comp_snd μ
  have z1 : ∫ p : 𝒳 × 𝒴, f p.1 ∂(μ.prod ν) = 0 := by rw [integral_fun_fst f]; simp [hf0]
  have z2 : ∫ p : 𝒳 × 𝒴, g p.2 ∂(μ.prod ν) = 0 := by rw [integral_fun_snd g]; simp [hg0]
  have z3 : ∫ p : 𝒳 × 𝒴, f p.1 * g p.2 ∂(μ.prod ν) = 0 := by rw [integral_prod_mul f g]; simp [hf0]
  have z4 : ∫ p : 𝒳 × 𝒴, f p.1 * f p.1 ∂(μ.prod ν) = ∫ x, f x * f x ∂μ := by
    rw [integral_fun_fst fun x ↦ f x * f x]; simp
  have z5 : ∫ p : 𝒳 × 𝒴, g p.2 * g p.2 ∂(μ.prod ν) = ∫ y, g y * g y ∂ν := by
    rw [integral_fun_snd fun y ↦ g y * g y]; simp
  rw [within_eq hw hα hα1 lf lg z1 z2, within_eq hw hα hα1 lf lf z1 z1,
    within_eq hw hα hα1 lg lg z2 z2, z3, z4, z5]
  have key : ((∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) * (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν))) ^ 2
      ≤ max (rate μ ν w) (1 - rate μ ν w)
        * (rate μ ν w * (1 - rate μ ν w) * (∫ x, f x * f x ∂μ)
            - (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) ^ 2)
        * (rate μ ν w * (1 - rate μ ν w) * (∫ y, g y * g y ∂ν)
            - (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2) := by
    rcases le_total 0 (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) with hq | hq
    · exact pooled_moments hw hα hα1 hf hg hf2 hg2 hf0 hg0 hq
    · have e : ∫ p, (-g p.2) * w p.1 p.2 ∂(μ.prod ν) = -∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν) := by
        rw [← integral_neg]; congr 1; ext p; ring
      have := pooled_moments (g := fun y ↦ -g y) hw hα hα1 hf hg.neg hf2 hg2.neg hf0
        (by rw [integral_neg, hg0, neg_zero]) (by rw [e]; linarith)
      rw [e] at this
      simpa only [neg_mul_neg, neg_sq, mul_neg, neg_mul, neg_neg] using this
  generalize (∫ p, f p.1 * w p.1 p.2 ∂(μ.prod ν)) = a at key ⊢
  generalize (∫ p, g p.2 * w p.1 p.2 ∂(μ.prod ν)) = b at key ⊢
  have hκ : 0 < rate μ ν w * (1 - rate μ ν w) := mul_pos hα (by linarith)
  generalize rate μ ν w * (1 - rate μ ν w) = κ at key hκ ⊢
  have h2 := mul_le_mul_of_nonneg_left key (sq_nonneg κ⁻¹)
  refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_))
  · field_simp; ring
  · field_simp

end Moments

end SelectionBias
