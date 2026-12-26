import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.CDF
import Mathlib.Probability.CondVar
open MeasureTheory ProbabilityTheory Set Filter Function
noncomputable section
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}
  {ν : Measure Y} {κ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {w : X → Y → ℝ} {f : X → ℝ} {g : Y → ℝ} {β : ℝ}

/-! ### Setting -/

/-- An admission rule. Somebody with traits `x` and `y` is admitted with probability `w x y`. -/
structure Rule (w : X → Y → ℝ) : Prop where
  meas : Measurable (uncurry w)
  nn x y : 0 ≤ w x y
  le x y : w x y ≤ 1

/-- The law of the admitted, when somebody with traits `z` is admitted with probability `v z`. -/
def sel (κ : Measure Z) (v : Z → ℝ) : Measure Z :=
  κ.withDensity fun z ↦ (v z / ∫ z, v z ∂κ).toNNReal

/-! The rates `a(x)`, `b(y)` and `α`, and the law `P` of the admitted. -/
abbrev row (ν : Measure Y) (w : X → Y → ℝ) (x : X) : ℝ := ∫ y, w x y ∂ν
abbrev col (μ : Measure X) (w : X → Y → ℝ) (y : Y) : ℝ := ∫ x, w x y ∂μ
def rate (μ : Measure X) (ν : Measure Y) (w : X → Y → ℝ) : ℝ := ∫ p, w p.1 p.2 ∂μ.prod ν
def law (μ : Measure X) (ν : Measure Y) (w : X → Y → ℝ) : Measure (X × Y) :=
  sel (μ.prod ν) fun p ↦ w p.1 p.2
local notation "α" => rate μ ν w
local notation "P" => law μ ν w
local notation "f₁" => fun p : X × Y ↦ f (Prod.fst p)
local notation "g₂" => fun p : X × Y ↦ g (Prod.snd p)
local notation "w₂" => fun p : X × Y ↦ w (Prod.fst p) (Prod.snd p)

/-! ### Tools -/

lemma bdd {φ : X → ℝ} (m : Measurable φ) (h : ∀ x, |φ x| ≤ 1) : Integrable φ μ :=
  .of_bound m.aestronglyMeasurable 1 (.of_forall h)

lemma mul_le {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |s * t| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg t]

lemma lin {A B C : X → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ)
    (r s t : ℝ) : ∫ x, (r * A x + s * B x + t * C x) ∂μ
      = r * ∫ x, A x ∂μ + s * ∫ x, B x ∂μ + t * ∫ x, C x ∂μ := by
  simp only [← integral_const_mul]; rw [← integral_add (hA.const_mul r) (hB.const_mul s)]
  exact integral_add ((hA.const_mul r).add (hB.const_mul s)) (hC.const_mul t)

lemma var_line {φ ψ : X → ℝ} (h : MemLp φ 2 μ) (k : MemLp ψ 2 μ) (s : ℝ) :
    Var[fun x ↦ φ x - s * ψ x; μ] = Var[φ; μ] - 2 * s * cov[φ, ψ; μ] + s ^ 2 * Var[ψ; μ] := by
  rw [variance_fun_sub h (k.const_mul s), covariance_const_mul_right, variance_const_mul]; ring

lemma sq_le_of_line {A B C : ℝ} (h : ∀ s, 0 ≤ A - 2 * s * C + s ^ 2 * B) : C ^ 2 ≤ A * B := by
  have := discrim_le_zero (a := B) (b := -2 * C) (c := A) fun s ↦ by linarith [h s]
  rw [discrim] at this; linarith

lemma cs {φ ψ : X → ℝ} (h : MemLp φ 2 μ) (k : MemLp ψ 2 μ) :
    cov[φ, ψ; μ] ^ 2 ≤ Var[φ; μ] * Var[ψ; μ] :=
  sq_le_of_line fun s ↦ var_line h k s ▸ variance_nonneg _ _

lemma mul_int {v : X → ℝ} (hf : Measurable f) (i : Integrable (fun x ↦ f x ^ 2 * v x) μ)
    (j : Integrable v μ) (h : ∀ x, 0 ≤ v x) : Integrable (fun x ↦ f x * v x) μ :=
  (i.add j).mono' (hf.aestronglyMeasurable.mul j.aestronglyMeasurable) (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h x), Pi.add_apply, ← sq_abs (f x)]
    nlinarith [mul_nonneg (h x) (sq_nonneg (|f x| - 1)), mul_nonneg (h x) (sq_nonneg |f x|), h x])

lemma sel_law {v : Z → ℝ} (mv : Measurable v) (h0 : ∀ z, 0 ≤ v z) (hα : 0 < ∫ z, v z ∂κ) :
    IsProbabilityMeasure (sel κ v) ∧ ∀ h : Z → ℝ,
      ∫ z, h z ∂sel κ v = (∫ z, v z ∂κ)⁻¹ * ∫ z, h z * v z ∂κ ∧
      (Integrable h (sel κ v) → Integrable (fun z ↦ h z * v z) κ) := by
  set a := ∫ z, v z ∂κ with ha
  have m : Measurable fun z ↦ (v z / a).toNNReal := (mv.div_const _).real_toNNReal
  have n (h : Z → ℝ) z : (v z / a).toNNReal • h z = a⁻¹ * (h z * v z) := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (h0 _) hα.le), smul_eq_mul]; ring
  have I (h : Z → ℝ) : ∫ z, h z ∂sel κ v = a⁻¹ * ∫ z, h z * v z ∂κ := by
    simp only [← integral_const_mul, ← n]; exact integral_withDensity_eq_integral_smul m h
  refine ⟨⟨(ENNReal.toReal_eq_one_iff _).1 ?_⟩, fun h ↦ ⟨I h, fun i ↦ ?_⟩⟩
  · have := (I 1).trans ((congrArg _ (by simp [ha])).trans (inv_mul_cancel₀ hα.ne'))
    simpa [measureReal_def] using this
  · have := (integrable_withDensity_iff_integrable_smul m).1 i
    simp only [n] at this; simpa [hα.ne'] using this.const_mul a

namespace Rule
variable (hw : Rule w)
include hw
lemma abs (x y) : |w x y| ≤ 1 := abs_le.2 ⟨by linarith [hw.nn x y], hw.le x y⟩
lemma swap : Rule fun y x ↦ w x y :=
  ⟨hw.meas.comp measurable_swap, fun y x ↦ hw.nn x y, fun y x ↦ hw.le x y⟩
lemma int : Integrable (fun p : X × Y ↦ w p.1 p.2) (μ.prod ν) := bdd hw.meas fun _ ↦ hw.abs _ _
lemma intl (x) : Integrable (w x) ν := bdd hw.meas.of_uncurry_left (hw.abs x)
lemma int2 (x x') : Integrable (fun y ↦ w x y * w x' y) ν :=
  bdd (hw.meas.of_uncurry_left.mul hw.meas.of_uncurry_left) fun _ ↦ mul_le (hw.abs ..) (hw.abs ..)
lemma int3 : Integrable (fun q : (X × X) × Y ↦ w q.1.1 q.2 * w q.1.2 q.2) ((μ.prod μ).prod ν) :=
  bdd ((hw.meas.comp (f := fun q : (X × X) × Y ↦ (q.1.1, q.2)) (by fun_prop)).mul
    (hw.meas.comp (f := fun q : (X × X) × Y ↦ (q.1.2, q.2)) (by fun_prop))) fun _ ↦
      mul_le (hw.abs ..) (hw.abs ..)
lemma rows : Rule fun x (_ : Z) ↦ row ν w x where
  meas := hw.meas.stronglyMeasurable.integral_prod_right.measurable.comp measurable_fst
  nn x _ := integral_nonneg (hw.nn x)
  le x _ := (integral_mono (hw.intl x) (integrable_const 1) (hw.le x)).trans_eq (by simp)
lemma meas_row : Measurable (row ν w) := hw.rows.meas.comp (measurable_prodMk_right (y := ()))
lemma l2 : MemLp (row ν w) 2 μ :=
  .of_bound hw.meas_row.aestronglyMeasurable 1 (.of_forall fun x ↦ hw.rows.abs x ())
lemma mean_row : ∫ x, row ν w x ∂μ = α := (integral_prod _ hw.int).symm
lemma mean_col : ∫ y, col μ w y ∂ν = α := (integral_prod_symm _ hw.int).symm

lemma law (hα : 0 < α) : IsProbabilityMeasure P ∧ ∀ h : X × Y → ℝ,
    ∫ p, h p ∂P = α⁻¹ * ∫ p, h p * w p.1 p.2 ∂μ.prod ν ∧
      (Integrable h P → Integrable (fun p ↦ h p * w p.1 p.2) (μ.prod ν)) :=
  sel_law hw.meas (fun _ ↦ hw.nn _ _) hα
end Rule

/-- Lebesgue measure on `(0, 1)`. -/
def unif : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩
lemma unif_ae : ∀ᵐ u ∂unif, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

lemma unif_real {A : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ A ↔ a ≤ u ∧ u ≤ b) : unif.real A = max (b - a) 0 := by
  have e : unif.real A = unif.real (Icc a b) := measureReal_congr <| by
    filter_upwards [unif_ae] with u hu using h u hu
  have e' : unif.real (Icc a b) = volume.real (Icc a b ∩ Icc 0 1) := by
    rw [unif, restrict_Ioo_eq_restrict_Icc, measureReal_restrict_apply measurableSet_Icc]
  rw [e, e', inter_eq_left.2 (Icc_subset_Icc ha hb), Real.volume_real_Icc]

/-! ### Theorem 1 -/

/-- The mean of `(f x - f x')² v v'` for two independent copies, computed in two orders. -/
lemma pair {v : X → Z → ℝ} (hv : Rule v) (hf : Measurable f)
    (i : Integrable (fun p : X × Z ↦ f p.1 ^ 2 * v p.1 p.2) (μ.prod κ)) :
    let V z := (∫ x, f x ^ 2 * v x z ∂μ) * col μ v z - (∫ x, f x * v x z ∂μ) ^ 2
    Integrable (fun p : X × X ↦ (f p.1 - f p.2) ^ 2 * ∫ z, v p.1 z * v p.2 z ∂κ) (μ.prod μ) ∧
    Integrable V κ ∧ ∫ p, (f p.1 - f p.2) ^ 2 * ∫ z, v p.1 z * v p.2 z ∂κ ∂μ.prod μ
      = 2 * ∫ z, V z ∂κ := by
  intro V
  have j := ((measurePreserving_fst (μ := μ) (ν := μ)).prod (.id κ)).integrable_comp_of_integrable i
  have k := ((measurePreserving_snd (μ := μ) (ν := μ)).prod (.id κ)).integrable_comp_of_integrable i
  have m : Measurable fun q : (X × X) × Z ↦ (f q.1.1 - f q.1.2) ^ 2 := by fun_prop
  have H : Integrable (fun q : (X × X) × Z ↦ (f q.1.1 - f q.1.2) ^ 2 * (v q.1.1 q.2 * v q.1.2 q.2))
      ((μ.prod μ).prod κ) := by
    refine ((j.add k).const_mul 2).mono' (.mul m.aestronglyMeasurable hv.int3.aestronglyMeasurable)
      (.of_forall fun ⟨⟨x, y⟩, z⟩ ↦ ?_)
    have h1 := hv.nn x z; have h2 := hv.nn y z
    rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply, comp, Prod.map, id]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (f x)) h1) (sub_nonneg.2 (hv.le y z)),
      mul_nonneg (mul_nonneg (sq_nonneg (f y)) h2) (sub_nonneg.2 (hv.le x z)),
      mul_nonneg (sq_nonneg (f x + f y)) (mul_nonneg h1 h2)]
  have E : ∀ᵐ z ∂κ, ∫ p : X × X, (f p.1 - f p.2) ^ 2 * (v p.1 z * v p.2 z) ∂μ.prod μ = 2 * V z := by
    filter_upwards [i.prod_left_ae] with z i2
    have i0 := hv.swap.intl (ν := μ) z
    have i1 := mul_int hf i2 i0 (hv.nn · z)
    refine Eq.trans (by congr with p; ring) ((lin (i2.mul_prod i0) (i0.mul_prod i2)
      (i1.mul_prod i1) 1 1 (-2)).trans ?_)
    rw [integral_prod_mul (fun x ↦ f x ^ 2 * v x z) (v · z), integral_prod_mul (v · z) fun x ↦
      f x ^ 2 * v x z, integral_prod_mul (fun x ↦ f x * v x z) fun x ↦ f x * v x z]
    simp only [V, col]; ring
  refine ⟨by simpa only [integral_const_mul] using H.integral_prod_left,
    ((H.integral_prod_right.congr E).const_mul (1 / 2)).congr (.of_forall fun z ↦ by simp), ?_⟩
  rw [← integral_const_mul, ← integral_congr_ae E, ← integral_prod_symm _ H, integral_prod _ H]
  simp only [integral_const_mul]

/-- The slack in the proof of Theorem 1, when `f` is predicted by `k`. -/
def R (μ : Measure X) (w : X → Y → ℝ) (f : X → ℝ) (β : ℝ) (k : Y → ℝ) (y : Y) : ℝ :=
  (β - col μ w y) * (∫ x, (f x - k y) ^ 2 * w x y ∂μ) + (k y * col μ w y - ∫ x, f x * w x y ∂μ) ^ 2
def Q (ν : Measure Y) (w : X → Y → ℝ) (f : X → ℝ) (p : X × X) : ℝ :=
  (f p.1 - f p.2) ^ 2 * ((∫ y, w p.1 y * w p.2 y ∂ν) - row ν w p.1 * row ν w p.2)

lemma slack (hw : Rule w) (hα : 0 < α) (hf : Measurable f) (lf : MemLp f₁ 2 P) (lg : MemLp g₂ 2 P)
    (β s : ℝ) : ∃ m, ∀ t, let k y := s * g y + t
    Integrable (fun p : X × Y ↦ (f p.1 - k p.2) ^ 2 * w p.1 p.2) (μ.prod ν) ∧
    Integrable (R μ w f β k) ν ∧ Integrable (Q ν w f) (μ.prod μ) ∧
    ∫ p, (f p.1 - f p.2) ^ 2 * (row ν w p.1 * row ν w p.2) ∂μ.prod μ = 2 * α ^ 2 * Var[f₁; P] ∧
    α * (β * (Var[f₁; P] - 2 * s * cov[f₁, g₂; P] + s ^ 2 * Var[g₂; P] + (m - t) ^ 2)
      - α * Var[f₁; P]) = ∫ y, R μ w f β k y ∂ν + (∫ p, Q ν w f p ∂μ.prod μ) / 2 := by
  obtain ⟨hP, hI⟩ := hw.law hα
  have l := lf.sub (lg.const_mul s)
  refine ⟨∫ p, (f p.1 - s * g p.2) ∂P, fun t ↦ ?_⟩
  have i := (hI _).2 lf.integrable_sq
  have iF := mul_int (f := f₁) (by fun_prop) i hw.int fun p ↦ hw.nn _ _
  have e (p : X × Y) : f p.1 - (s * g p.2 + t) = f p.1 - s * g p.2 - t := by ring
  have j : Integrable (fun p : X × Y ↦ (f p.1 - (s * g p.2 + t)) ^ 2 * w p.1 p.2) (μ.prod ν) := by
    simp only [e]; exact (hI _).2 (l.sub (memLp_const t)).integrable_sq
  have v := variance_eq_sub (l.sub (memLp_const t))
  have vf := variance_eq_sub lf
  erw [variance_sub_const l.aestronglyMeasurable, var_line lf lg s, integral_sub
    (l.integrable one_le_two) (integrable_const t), integral_const, probReal_univ, one_smul] at v
  simp only [Pi.pow_apply, Pi.sub_apply, ← e, (hI _).1] at v vf
  obtain ⟨p1, p2, p3⟩ := pair hw hf i
  obtain ⟨q1, -, q3⟩ := pair (κ := .dirac ()) (hw.rows (ν := ν)) hf
    (by simpa only [integral_const_mul] using i.integral_prod_left.comp_fst (.dirac ()))
  simp only [integral_dirac, col] at q1 q3
  have u : _ = 2 * α ^ 2 * Var[f₁; P] := q3.trans (by
    simp only [vf, hw.mean_row, integral_prod _ i, integral_prod _ iF, integral_const_mul]
    field_simp)
  have r : ∀ᵐ y ∂ν, R μ w f β (s * g · + t) y = β * (∫ x, (f x - (s * g y + t)) ^ 2 * w x y ∂μ)
      - ((∫ x, f x ^ 2 * w x y ∂μ) * col μ w y - (∫ x, f x * w x y ∂μ) ^ 2) := by
    filter_upwards [i.prod_left_ae, iF.prod_left_ae] with y h1 h2
    have : ∫ x, (f x - (s * g y + t)) ^ 2 * w x y ∂μ = _ := Eq.trans (by congr with x; ring)
      (lin h1 h2 (hw.swap.intl y) 1 (-2 * (s * g y + t)) ((s * g y + t) ^ 2))
    simp only [R, this, col]; ring
  have q : Q ν w f = fun p ↦ (f p.1 - f p.2) ^ 2 * (∫ y, w p.1 y * w p.2 y ∂ν)
      - (f p.1 - f p.2) ^ 2 * (row ν w p.1 * row ν w p.2) := by ext p; exact mul_sub _ _ _
  have k := j.integral_prod_right.const_mul β
  refine ⟨j, (k.sub p2).congr (r.mono fun y h ↦ h.symm), q ▸ p1.sub q1, u, ?_⟩
  rw [integral_congr_ae r, integral_sub k p2, q, integral_sub p1 q1, p3, u, integral_const_mul,
    ← integral_prod_symm _ j, v, (hI _).1, sub_add_cancel]
  field_simp; ring

lemma Q_nonneg (ha : ∀ x x', row ν w x * row ν w x' ≤ ∫ y, w x y * w x' y ∂ν) (p : X × X) :
    0 ≤ Q ν w f p := mul_nonneg (sq_nonneg _) (sub_nonneg.2 (ha _ _))

lemma R_nonneg (hw : Rule w) {y : Y} (h : col μ w y ≤ β) : 0 ≤ R μ w f β g y :=
  add_nonneg (mul_nonneg (sub_nonneg.2 h) (integral_nonneg fun x ↦
    mul_nonneg (sq_nonneg _) (hw.nn x y))) (sq_nonneg _)

lemma bound (hw : Rule w) (ha : ∀ x x', row ν w x * row ν w x' ≤ ∫ y, w x y * w x' y ∂ν)
    (hα : 0 < α) (hβ : ∀ᵐ y ∂ν, col μ w y ≤ β) (hf : Measurable f) (lf : MemLp f₁ 2 P)
    (lg : MemLp g₂ 2 P) : 0 ≤ 1 - α / β ∧
      cov[f₁, g₂; P] ^ 2 ≤ (1 - α / β) * Var[f₁; P] * Var[g₂; P] := by
  have αβ : α ≤ β := hw.mean_col (μ := μ) (ν := ν) ▸
    (integral_mono_ae hw.int.integral_prod_right (integrable_const β) hβ).trans_eq (by simp)
  have β0 := hα.trans_le αβ
  refine ⟨sub_nonneg.2 ((div_le_one β0).2 αβ), sq_le_of_line fun s ↦ ?_⟩
  obtain ⟨m, h⟩ := slack hw hα hf lf lg β s
  have h := (h m).2.2.2.2 ▸ add_nonneg (integral_nonneg_of_ae (hβ.mono fun y ↦ R_nonneg hw))
    (div_nonneg (integral_nonneg (Q_nonneg ha)) zero_le_two)
  refine (div_nonneg (nonneg_of_mul_nonneg_right h hα) β0.le).trans_eq ?_; field_simp; ring

/-- A bound on the correlation with the best prediction bounds the variance it explains. -/
lemma explained {Ω : Type*} {m m₀ : MeasurableSpace Ω} {κ : Measure Ω} [IsProbabilityMeasure κ]
    {φ : Ω → ℝ} (hm : m ≤ m₀) (h : MemLp φ 2 κ) {c : ℝ} (c0 : 0 ≤ c)
    (k : cov[φ, κ[φ | m]; κ] ^ 2 ≤ c * Var[φ; κ] * Var[κ[φ | m]; κ]) :
    Var[κ[φ | m]; κ] ≤ c * Var[φ; κ] := by
  have e : MemLp (κ[φ | m]) 2 κ := h.condExp (by norm_num)
  have a := integral_condVar_add_variance_condExp hm h
  have b := variance_le_expectation_sq (h.sub e).aestronglyMeasurable
  have d := var_line h e 1; simp only [one_mul] at d
  rw [condVar, integral_condExp hm] at a
  change Var[fun x ↦ φ x - (κ[φ | m]) x; κ] ≤ _ at b
  have v := variance_nonneg (κ[φ | m]) κ; have F := mul_nonneg c0 (variance_nonneg φ κ)
  by_contra n; nlinarith

theorem theorem1 (hw : Rule w) (ha : ∀ x x', row ν w x * row ν w x' ≤ ∫ y, w x y * w x' y ∂ν)
    (hα : 0 < α) (hβ : ∀ᵐ y ∂ν, col μ w y ≤ β) (hf : Measurable f) (lf : MemLp f₁ 2 P)
    (lg : MemLp g₂ 2 P) :
    Var[P[f₁ | .comap Prod.snd inferInstance]; P] ≤ (1 - α / β) * Var[f₁; P] ∧
    Var[P[g₂ | .comap Prod.fst inferInstance]; P] ≤ (1 - α / β) * Var[g₂; P] ∧
    cov[f₁, g₂; P] ^ 2 ≤ (1 - α / β) * Var[f₁; P] * Var[g₂; P] := by
  have := (hw.law hα).1
  obtain ⟨c0, h⟩ := bound hw ha hα hβ hf lf lg
  refine ⟨explained measurable_snd.comap_le lf c0 ?_, explained measurable_fst.comap_le lg c0 ?_, h⟩
  · have l := lf.condExp (m := .comap Prod.snd inferInstance) (by norm_num)
    obtain ⟨k, -, e⟩ := (stronglyMeasurable_condExp (μ := P) (m := .comap Prod.snd inferInstance)
      (f := f₁)).measurable.exists_eq_measurable_comp
    rw [e] at l ⊢; exact (bound hw ha hα hβ hf lf l).2
  · have l := lg.condExp (m := .comap Prod.fst inferInstance) (by norm_num)
    obtain ⟨k, hk, e⟩ := (stronglyMeasurable_condExp (μ := P) (m := .comap Prod.fst inferInstance)
      (f := g₂)).measurable.exists_eq_measurable_comp
    rw [e] at l ⊢; rw [covariance_comm, mul_right_comm]; exact (bound hw ha hα hβ hk l lg).2

/-- Chebyshev's association inequality, which gives the hypothesis `ha` for monotone rules. -/
lemma Rule.assoc [LinearOrder Y] (hw : Rule w) (hm : ∀ x, Monotone (w x)) (x x' : X) :
    row ν w x * row ν w x' ≤ ∫ y, w x y * w x' y ∂ν := by
  have h1 := hw.intl (ν := ν) x; have h2 := hw.intl (ν := ν) x'; have h := hw.int2 (ν := ν) x x'
  have k : ∫ p : Y × Y, (w x p.1 - w x p.2) * (w x' p.1 - w x' p.2) ∂ν.prod ν = _ := Eq.trans
    (by congr with p; simp only [Pi.add_apply]; ring) (lin (h.comp_fst ν) (h.comp_snd ν)
      ((h1.mul_prod h2).add (h2.mul_prod h1)) 1 1 (-1))
  rw [integral_fun_fst (fun y ↦ w x y * w x' y), integral_fun_snd (fun y ↦ w x y * w x' y),
    integral_add' (h1.mul_prod h2) (h2.mul_prod h1), integral_prod_mul, integral_prod_mul] at k
  have := k ▸ integral_nonneg fun p : Y × Y ↦ (le_total p.1 p.2).elim
    (fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm x h)) (sub_nonpos.2 (hm x' h)))
    fun h ↦ mul_nonneg (sub_nonneg.2 (hm x h)) (sub_nonneg.2 (hm x' h))
  simp at this; linarith

/-! ### Theorem 2 -/

open Classical in
/-- The rule "`x ∈ G` or `y ∈ H`". -/
def orRule (G : Set X) (H : Set Y) (x : X) (y : Y) : ℝ := if x ∈ G ∨ y ∈ H then 1 else 0

lemma rule_or {G : Set X} {H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H) :
    Rule (orRule G H) where
  meas := .ite ((measurable_fst hG).union (measurable_snd hH)) measurable_const measurable_const
  nn x y := by unfold orRule; split_ifs <;> simp
  le x y := by unfold orRule; split_ifs <;> simp

lemma const_on {p : X → Prop} (h : ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, p x → p x' → ¬f x ≠ f x') :
    ∃ c, ∀ᵐ x ∂μ, p x → f x = c := by
  by_cases n : ∀ᵐ x ∂μ, ¬p x
  · exact ⟨0, n.mono fun x hx k ↦ absurd k hx⟩
  · obtain ⟨x, hx, k⟩ := (h.and_frequently n).exists
    exact ⟨f x, hx.mono fun x' h' k' ↦ (not_not.1 (h' k k')).symm⟩

lemma ae_one {v : X → ℝ} (i : Integrable v μ) (h : ∀ x, v x ≤ 1) (e : ∫ x, v x ∂μ = 1) :
    ∀ᵐ x ∂μ, v x = 1 :=
  ((integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.2 (h x)) ((integrable_const 1).sub i)).1
    (by rw [integral_sub (integrable_const 1) i, e]; simp)).mono fun x hx ↦ (sub_eq_zero.1 hx).symm

/-- Covariances of functions with two values. -/
lemma cov_ind {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) {φ ψ : X → ℝ}
    {c c' d d' : ℝ} (h : φ =ᵐ[μ] fun x ↦ c * A.indicator 1 x + d)
    (k : ψ =ᵐ[μ] fun x ↦ c' * B.indicator 1 x + d') :
    cov[φ, ψ; μ] = c * c' * (μ.real (A ∩ B) - μ.real A * μ.real B) := by
  have L {A : Set X} (h : MeasurableSet A) : MemLp (A.indicator (1 : X → ℝ)) 2 μ :=
    (memLp_const 1).indicator h.nullMeasurableSet
  have e : cov[φ, ψ; μ] =
      cov[fun x ↦ c * A.indicator 1 x + d, fun x ↦ c' * B.indicator 1 x + d'; μ] := by
    simp only [covariance, integral_congr_ae h, integral_congr_ae k]
    exact integral_congr_ae (by filter_upwards [h, k] with x h k; rw [h, k])
  rw [e, covariance_add_const_left (((L hA).integrable one_le_two).const_mul _),
    covariance_add_const_right (((L hB).integrable one_le_two).const_mul _),
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_eq_sub (L hA) (L hB), ← inter_indicator_one, integral_indicator_one hA,
    integral_indicator_one hB, integral_indicator_one (hA.inter hB)]
  ring

lemma row_or {G : Set X} {H : Set Y} (hH : MeasurableSet H) (x : X) :
    row ν (orRule G H) x = (1 - ν.real H) * G.indicator 1 x + ν.real H := by
  by_cases h : x ∈ G
  · simp [row, orRule, h]
  · have : orRule G H x = H.indicator 1 := by ext y; by_cases k : y ∈ H <;> simp [orRule, h, k]
    simp [row, this, integral_indicator_one hH, h]

lemma rate_or {G : Set X} {H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H) :
    rate μ ν (orRule G H) = (1 - ν.real H) * μ.real G + ν.real H := by
  have L : Integrable (G.indicator (1 : X → ℝ)) μ := (integrable_const 1).indicator hG
  rw [← (rule_or hG hH).mean_row, funext (row_or hH), integral_add (L.const_mul _)
    (integrable_const _), integral_const_mul, integral_indicator_one hG]
  simp

theorem theorem2 [LinearOrder Y] (hw : Rule w) (hm : ∀ x, Monotone (w x)) (hα : 0 < α) (hα1 : α < 1)
    (hf : Measurable f) (hg : Measurable g) (lf : MemLp f₁ 2 P) (lg : MemLp g₂ 2 P)
    (F0 : 0 < Var[f₁; P]) (G0 : 0 < Var[g₂; P]) :
    cov[f₁, g₂; P] ^ 2 = (1 - α) * Var[f₁; P] * Var[g₂; P] ↔ ∃ (G : Set X) (H : Set Y)
      (c₁ c₂ d₁ d₂ : ℝ), MeasurableSet G ∧ MeasurableSet H ∧ IsUpperSet H ∧
      (∀ᵐ p ∂μ.prod ν, w p.1 p.2 = orRule G H p.1 p.2) ∧
      (∀ᵐ x ∂μ, (x ∈ G → f x = c₁) ∧ (x ∉ G → f x = c₂)) ∧
      ∀ᵐ y ∂ν, (y ∈ H → g y = d₁) ∧ (y ∉ H → g y = d₂) := by
  set F := Var[f₁; P]; set V := Var[g₂; P]; set C := cov[f₁, g₂; P]
  have b1 (y) : col μ w y ≤ 1 := (hw.swap.rows (ν := μ)).le y ()
  constructor
  · intro h
    have C0 : C ≠ 0 := fun e ↦ by
      rw [e] at h; have := mul_pos (mul_pos (sub_pos.2 hα1) F0) G0; linarith
    obtain ⟨t, ht⟩ := slack hw hα hf lf lg 1 (C / V)
    obtain ⟨j, iR, iQ, hv, hs⟩ := ht t
    set k := fun y ↦ C / V * g y + t
    have R0 (y) : 0 ≤ R μ w f 1 k y := R_nonneg hw (b1 y)
    have Q0 := Q_nonneg (f := f) (hw.assoc hm (ν := ν))
    have z : ∫ y, R μ w f 1 k y ∂ν + (∫ p, Q ν w f p ∂μ.prod μ) / 2 = 0 := by
      have e1 : C / V * C = (1 - α) * F := by field_simp; linear_combination h
      have e2 : C / V * V = C := by field_simp
      rw [← hs]; linear_combination α * (C / V * e2 - e1)
    have I := integral_nonneg R0 (μ := ν); have J := integral_nonneg Q0 (μ := μ.prod μ)
    have zR := (integral_eq_zero_iff_of_nonneg R0 iR).1 (by linarith)
    have zQ := (integral_eq_zero_iff_of_nonneg Q0 iQ).1 (by linarith)
    -- `f` is not constant on the people who have a chance
    have nc (c : ℝ) : ¬∀ᵐ x ∂μ, row ν w x ≠ 0 → f x = c := fun e ↦ by
      refine (mul_pos (mul_pos two_pos (pow_pos hα 2)) F0).ne (hv ▸ integral_eq_zero_of_ae ?_).symm
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae e,
        Measure.quasiMeasurePreserving_snd.ae e] with p h1 h2
      by_cases a : row ν w p.1 = 0 <;> by_cases b : row ν w p.2 = 0 <;> simp [a, b, h1, h2]
    set G := {x | row ν w x = 1}; set H := {y | col μ w y = 1}
    have mH : MeasurableSet H := hw.swap.meas_row (measurableSet_singleton 1)
    have H1 {y} (hy : y ∈ H) : ∀ᵐ x ∂μ, w x y = 1 := ae_one (hw.swap.intl y) (hw.le · y) hy
    have G1 {x} (hx : x ∈ G) : ∀ᵐ y ∂ν, w x y = 1 := ae_one (hw.intl x) (hw.le x) hx
    let T x y := (y ∈ H → w x y = 1) ∧ (y ∉ H → w x y = 0 ∨ f x = k y)
    have B : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, T x y := by
      have a : MeasurableSet {p : X × Y | p.2 ∈ H} := measurable_snd mH
      refine (Measure.ae_ae_comm ((a.mem.imp (hw.meas (measurableSet_singleton 1)).mem).and
        (a.mem.not.imp ((hw.meas (measurableSet_singleton 0)).mem.or (measurableSet_eq_fun (hf.comp
          measurable_fst) (by fun_prop : Measurable fun p : X × Y ↦ k p.2)).mem))).setOf).2 ?_
      filter_upwards [zR, j.prod_left_ae] with y hy ij
      by_cases yH : y ∈ H
      · exact (H1 yH).mono fun x hx ↦ ⟨fun _ ↦ hx, fun n ↦ absurd yH n⟩
      · have p0 x : 0 ≤ (f x - k y) ^ 2 * w x y := mul_nonneg (sq_nonneg _) (hw.nn x y)
        have h0 := (mul_eq_zero.1 ((add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 (b1 y))
          (integral_nonneg p0)) (sq_nonneg _)).1 hy).1).resolve_left (sub_ne_zero.2 (Ne.symm yH))
        filter_upwards [(integral_eq_zero_iff_of_nonneg p0 ij).1 h0] with x hx
        exact ⟨fun n ↦ absurd n yH, fun _ ↦ (mul_eq_zero.1 hx).symm.imp_right fun e ↦
          sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e)⟩
    have rH {x} (h : w x =ᵐ[ν] H.indicator 1) : row ν w x = ν.real H :=
      (integral_congr_ae h).trans (integral_indicator_one mH)
    -- of two people with different `f`, one is admitted only on `H` and the other always
    have r {a b} (ha : ∀ᵐ y ∂ν, T a y) (hb : ∀ᵐ y ∂ν, T b y) (ne : f a ≠ f b)
        (S : {y | 0 < w a y} ⊆ {y | 0 < w b y})
        (q : ∫ y, w a y * w b y ∂ν = row ν w a * row ν w b) :
        w a =ᵐ[ν] H.indicator 1 ∧ (ν.real H = 0 ∨ b ∈ G) := by
      have e : ∀ᵐ y ∂ν, w a y = H.indicator 1 y ∧ w a y * w b y = w a y := by
        filter_upwards [ha, hb] with y h1 h2
        by_cases h : y ∈ H
        · simp [h, h1.1 h, h2.1 h]
        · have : w a y = 0 := by_contra fun n ↦ ne (((h1.2 h).resolve_left n).trans
            ((h2.2 h).resolve_left (S ((hw.nn a y).lt_of_ne' n)).ne').symm)
          simp [h, this]
      have e1 := rH (e.mono fun _ h ↦ h.1)
      rw [integral_congr_ae (e.mono fun _ h ↦ h.2), e1] at q
      exact ⟨e.mono fun _ h ↦ h.1, or_iff_not_imp_left.2 fun h ↦
        (mul_eq_left₀ h).1 (q.symm.trans e1)⟩
    have p : ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, f x ≠ f x' → (w x =ᵐ[ν] H.indicator 1 ∧ (ν.real H = 0 ∨ x' ∈ G)) ∨
        (w x' =ᵐ[ν] H.indicator 1 ∧ (ν.real H = 0 ∨ x ∈ G)) := by
      have up x : IsUpperSet {y | 0 < w x y} := fun _ _ l (h : 0 < _) ↦ h.trans_le (hm x l)
      filter_upwards [B, Measure.ae_ae_of_ae_prod zQ] with x hx hQ
      filter_upwards [B, hQ] with x' hx' hQ ne
      have q := sub_eq_zero.1 ((mul_eq_zero.1 hQ).resolve_left (pow_ne_zero 2 (sub_ne_zero.2 ne)))
      exact ((up x).total (up x')).imp (r hx hx' ne · q)
        (r hx' hx ne.symm · (by simpa only [mul_comm] using q))
    have H0 : ν.real H ≠ 0 := fun e ↦ by
      obtain ⟨c, hc⟩ := const_on (f := f) (p := (row ν w · ≠ 0)) (p.mono fun x hx ↦ hx.mono
        fun x' h a b n ↦ (h n).elim (fun k ↦ a (rH k.1 ▸ e)) fun k ↦ b (rH k.1 ▸ e))
      exact nc c hc
    have H2 : ν.real H ≠ 1 := fun e ↦ by
      have : ∀ᵐ y ∂ν, y ∈ H := (mem_ae_iff_prob_eq_one mH).2
        (by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using e)
      exact hα1.ne (hw.mean_col.symm.trans ((integral_congr_ae this).trans (by simp)))
    simp only [H0, false_or] at p
    obtain ⟨c₁, h₁⟩ := const_on (f := f) (p := (· ∈ G)) (p.mono fun x hx ↦ hx.mono fun x' h a b n ↦
      (h n).elim (fun k ↦ H2 (rH k.1 ▸ a)) fun k ↦ H2 (rH k.1 ▸ b))
    obtain ⟨c₂, h₂⟩ := const_on (f := f) (p := (· ∉ G)) (p.mono fun x hx ↦ hx.mono fun x' h a b n ↦
      (h n).elim (b ·.2) (a ·.2))
    obtain ⟨x, hx, xG⟩ := (B.and_frequently (q := (· ∈ G)) fun n ↦
      nc c₂ (by filter_upwards [n, h₂] with x a b _ using b a)).exists
    have mG : MeasurableSet G := hw.meas_row (measurableSet_singleton 1)
    clear_value G
    refine ⟨G, H, c₁, c₂, (∫ x, f x ∂μ - t) / (C / V), (f x - t) / (C / V),
      mG, mH, fun a b l h ↦ (b1 b).antisymm (h.symm.le.trans
        (integral_mono (hw.swap.intl a) (hw.swap.intl b) fun x ↦ hm x l)),
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hw.meas (rule_or mG mH).meas)).2
        (p.mono fun x hx ↦ ?_), h₁.and h₂, ?_⟩
    · by_cases h : x ∈ G
      · exact (G1 h).mono fun y hy ↦ by simp [orRule, h, hy]
      · have : w x =ᵐ[ν] H.indicator 1 := by_contra fun l ↦ nc (f x) (hx.mono fun x' h' _ ↦
          by_contra fun n ↦ (h' (Ne.symm n)).elim (l ·.1) (h ·.2))
        exact this.mono fun y hy ↦ by simp [orRule, h, hy, indicator]
    · filter_upwards [zR, hx, G1 xG] with y a b c
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [eq_div_iff (div_ne_zero C0 G0.ne')]
      · have e : ∫ x, f x * w x y ∂μ = ∫ x, f x ∂μ :=
          integral_congr_ae ((H1 h).mono fun x hx ↦ by simp [hx])
        have h' : col μ w y = 1 := h
        simp [R, h', e, sub_eq_zero, k] at a; linarith
      · have := (b.2 h).resolve_left (c ▸ one_ne_zero)
        simp only [k] at this; linarith
  · rintro ⟨G, H, c₁, c₂, d₁, d₂, mG, mH, -, e, hf', hg'⟩
    have := (hw.law hα).1
    have ac : P ≪ μ.prod ν := withDensity_absolutelyContinuous _ _
    have m {A : Set (X × Y)} (mA : MeasurableSet A) (s : ∀ p ∈ A, p.1 ∈ G ∨ p.2 ∈ H) :
        (P).real A = α⁻¹ * (μ.prod ν).real A := by
      rw [← integral_indicator_one mA, ← integral_indicator_one mA, ((hw.law hα).2 _).1,
        integral_congr_ae (e.mono fun p h ↦ ?_)]
      by_cases k : p ∈ A <;> simp [k, h, orRule, s p]
    have a : f₁ =ᵐ[P] fun p ↦ (c₁ - c₂) * (G ×ˢ univ).indicator 1 p + c₂ := ac.ae_le <|
      (Measure.quasiMeasurePreserving_fst.ae hf').mono fun p _ ↦ by by_cases p.1 ∈ G <;> simp [*]
    have b : g₂ =ᵐ[P] fun p ↦ (d₁ - d₂) * (univ ×ˢ H).indicator 1 p + d₂ := ac.ae_le <|
      (Measure.quasiMeasurePreserving_snd.ae hg').mono fun p _ ↦ by by_cases p.2 ∈ H <;> simp [*]
    have A := mG.prod (.univ : MeasurableSet (univ : Set Y))
    have B := (.univ : MeasurableSet (univ : Set X)).prod mH
    have r : α = _ := (integral_congr_ae e).trans (rate_or mG mH)
    simp only [C, F, V, ← covariance_self lf.aemeasurable, ← covariance_self lg.aemeasurable,
      cov_ind A A a a, cov_ind B B b b, cov_ind A B a b, inter_self, m A (by simp +contextual),
      m B (by simp +contextual), m (A.inter B) (by simp +contextual)]
    simp only [prod_inter_prod, univ_inter, inter_univ, measureReal_prod_prod, probReal_univ]
    rw [r] at hα ⊢; field_simp; ring

/-! ### Theorem 3 -/

lemma poly {x y z : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : let T a b c := a * b * c - min a b * c ^ 2 - (c - 1 / 2) * (a * b - min a b ^ 2)
    0 ≤ T x y z + T y z x + T z x y := by
  have k {u v t : ℝ} (hu : 0 ≤ u) (h : 0 ≤ v) (ht : t ≤ 1) : 0 ≤ u * v * (1 - t) :=
    mul_nonneg (mul_nonneg hu h) (sub_nonneg.2 ht)
  rcases le_total x y with a | a <;> rcases le_total y z with b | b <;>
    rcases le_total z x with c | c <;> simp only [a, b, c, min_eq_left, min_eq_right] <;>
    rw [← sub_nonneg] at a b c <;> nlinarith [mul_nonneg a b, mul_nonneg b c, mul_nonneg a c,
      k x0 a y1, k y0 a x1, k y0 b z1, k z0 b y1, k z0 c x1, k x0 c z1]

/-- The step behind Theorem 3, from three independent copies of `a(X)`. -/
lemma cube (hw : Rule w) (h : 1 / 2 ≤ α) :
    (∫ x, row ν w x ^ 2 ∂μ) * ∫ y, col μ w y ^ 2 ∂ν ≤ α ^ 3 := by
  set a := row ν w with ha
  have m : Measurable a := hw.meas_row; have a1 x : |a x| ≤ 1 := hw.rows.abs x ()
  have n x : 0 ≤ a x := hw.rows.nn x (); have l x : a x ≤ 1 := hw.rows.le x ()
  let d (p : X × X) := min (a p.1) (a p.2)
  have d1 p : |d p| ≤ 1 := (abs_of_nonneg (le_min (n _) (n _))).trans_le (min_le_of_left_le (l _))
  have ia : Integrable a μ := bdd m a1; have ii := ia.mul_prod ia
  have i2 : Integrable (a · ^ 2) μ := bdd (by fun_prop) fun x ↦ sq (a x) ▸ mul_le (a1 x) (a1 x)
  have id : Integrable d (μ.prod μ) := bdd (by fun_prop) d1
  have id2 : Integrable (d · ^ 2) (μ.prod μ) :=
    bdd (by fun_prop) fun p ↦ sq (d p) ▸ mul_le (d1 p) (d1 p)
  let T (q : (X × X) × X) := a q.1.1 * a q.1.2 * a q.2 - d q.1 * a q.2 ^ 2
    - (a q.2 - 1 / 2) * (a q.1.1 * a q.1.2 - d q.1 ^ 2)
  let ρ (q : (X × X) × X) : (X × X) × X := ((q.1.2, q.2), q.1.1)
  have hρ : MeasurePreserving ρ ((μ.prod μ).prod μ) ((μ.prod μ).prod μ) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μ μ μ)
  have e (U : (X × X) × X → ℝ) := hρ.integral_comp
    (MeasurableEquiv.prodAssoc.trans .prodComm).measurableEmbedding U
  have j3 := (ii.sub id2).mul_prod (ia.sub (integrable_const (1 / 2)))
  have E : ∫ q, T q ∂(μ.prod μ).prod μ = _ := Eq.trans
    (by congr with q; simp only [T, Pi.sub_apply]; ring)
    (lin (ii.mul_prod ia) (id.mul_prod i2) j3 1 (-1) (-1))
  have iT : Integrable T ((μ.prod μ).prod μ) := (((ii.mul_prod ia).sub (id.mul_prod i2)).sub
    j3).congr (.of_forall fun q ↦ by simp only [T, Pi.sub_apply]; ring)
  have r := hρ.integrable_comp_of_integrable iT
  have key : 0 ≤ ∫ q, (T + T ∘ ρ + (T ∘ ρ) ∘ ρ) q ∂(μ.prod μ).prod μ := integral_nonneg fun q ↦
    poly (n q.1.1) (l _) (n q.1.2) (l _) (n q.2) (l _)
  rw [integral_add' (iT.add r) (hρ.integrable_comp_of_integrable r), integral_add' iT r,
    show ∫ q, ((T ∘ ρ) ∘ ρ) q ∂_ = _ from e _, show ∫ q, (T ∘ ρ) q ∂_ = _ from e T, E,
    integral_prod_mul (fun p : X × X ↦ a p.1 * a p.2) a, integral_prod_mul d (a · ^ 2),
    integral_prod_mul ((fun p : X × X ↦ a p.1 * a p.2) - (d · ^ 2)) (a - fun _ ↦ 1 / 2),
    integral_sub' ii id2, integral_sub' ia (integrable_const _), integral_prod_mul a a, ha,
    hw.mean_row] at key
  have h1 : ∫ p, d p ^ 2 ∂μ.prod μ ≤ α * α := by
    rw [← hw.mean_row, ← integral_prod_mul]
    exact integral_mono id2 ii fun p ↦ (sq (d p)).trans_le
      (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (n _) (n _)) (n _))
  have h2 : ∫ y, col μ w y ^ 2 ∂ν ≤ ∫ p, d p ∂μ.prod μ := calc
    _ = ∫ y, ∫ p : X × X, w p.1 y * w p.2 y ∂μ.prod μ ∂ν := by
      congr with y; rw [sq]; exact (integral_prod_mul (w · y) (w · y)).symm
    _ = ∫ p : X × X, ∫ y, w p.1 y * w p.2 y ∂ν ∂μ.prod μ :=
      (integral_integral_swap (f := fun (p : X × X) y ↦ w p.1 y * w p.2 y) hw.int3).symm
    _ ≤ _ := integral_mono hw.int3.integral_prod_left id fun p ↦ le_min
      (integral_mono (hw.int2 ..) (hw.intl _) fun _ ↦ mul_le_of_le_one_right (hw.nn ..) (hw.le ..))
      (integral_mono (hw.int2 ..) (hw.intl _) fun _ ↦ mul_le_of_le_one_left (hw.nn ..) (hw.le ..))
  have h3 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)
  refine (mul_le_mul_of_nonneg_left h2 (integral_nonneg fun x ↦ sq_nonneg _)).trans ?_
  simp at key; linarith

lemma algebra {r A B V W p q : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) (hA : A ≤ (1 - r) * (r - 0))
    (hB : B ≤ (1 - r) * (r - 0)) (h : (A + r ^ 2) * (B + r ^ 2) ≤ r ^ 3) (V0 : 0 ≤ V) (W0 : 0 ≤ W)
    (hp : p ^ 2 ≤ V * A) (hq : q ^ 2 ≤ W * B) :
    (p * q) ^ 2 ≤ r * (r * (1 - r) * V - p ^ 2) * (r * (1 - r) * W - q ^ 2) := by
  have hV : 0 ≤ V * (r * (1 - r) - A) := mul_nonneg V0 (by linarith)
  have hW : 0 ≤ W * (r * (1 - r) - B) := mul_nonneg W0 (by linarith)
  have AB : 0 ≤ V * W * (r * (r * (1 - r) - A) * (r * (1 - r) - B) - A * B) :=
    mul_nonneg (mul_nonneg V0 W0) (by nlinarith [mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 h)])
  calc (p * q) ^ 2 = p ^ 2 * q ^ 2 := mul_pow ..
    _ ≤ (V * A) * (W * B) := mul_le_mul hp hq (sq_nonneg _) ((sq_nonneg _).trans hp)
    _ ≤ r * ((V * (r * (1 - r) - A)) * (W * (r * (1 - r) - B))) := by linarith
    _ ≤ r * ((r * (1 - r) * V - p ^ 2) * (r * (1 - r) * W - q ^ 2)) := by gcongr <;> linarith
    _ = _ := by ring

lemma half (hw : Rule w) (h : 1 / 2 ≤ α) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    (cov[f, row ν w; μ] * cov[g, col μ w; ν]) ^ 2
      ≤ α * (α * (1 - α) * Var[f; μ] - cov[f, row ν w; μ] ^ 2)
        * (α * (1 - α) * Var[g; ν] - cov[g, col μ w; ν] ^ 2) := by
  have a := variance_le_sub_mul_sub (μ := μ) (.of_forall fun x ↦ ⟨hw.rows.nn x (), hw.rows.le x ()⟩)
    (hw.meas_row (ν := ν)).aemeasurable
  have b := variance_le_sub_mul_sub (μ := ν) (.of_forall fun y ↦
    ⟨hw.swap.rows.nn y (), hw.swap.rows.le y ()⟩) (hw.swap.meas_row (ν := μ)).aemeasurable
  have va := variance_eq_sub (hw.l2 (ν := ν) (μ := μ))
  have vb := variance_eq_sub (hw.swap.l2 (ν := μ) (μ := ν))
  simp only [Pi.pow_apply, hw.mean_row, hw.mean_col] at a b va vb
  exact algebra (by linarith) (le_of_sub_nonneg (by nlinarith [variance_nonneg (row ν w) μ])) a b
    (by rw [va, vb]; simpa using cube hw h) (variance_nonneg _ _) (variance_nonneg _ _)
    (cs hf hw.l2) (cs hg hw.swap.l2)

/-- The rule that admits exactly the people whom `w` rejects. -/
lemma Rule.compl (hw : Rule w) : (Rule fun x y ↦ 1 - w x y) ∧
    rate μ ν (fun x y ↦ 1 - w x y) = 1 - α :=
  ⟨⟨measurable_const.sub hw.meas, fun x y ↦ sub_nonneg.2 (hw.le x y),
    fun x y ↦ sub_le_self _ (hw.nn x y)⟩, by simp [rate, integral_sub (integrable_const _) hw.int]⟩

/-- Theorem 3 in terms of `p` and `q`. -/
lemma pq_bound (hw : Rule w) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    let p := cov[f, row ν w; μ]; let q := cov[g, col μ w; ν]
    (p * q) ^ 2 ≤ max α (1 - α) * (α * (1 - α) * Var[f; μ] - p ^ 2)
      * (α * (1 - α) * Var[g; ν] - q ^ 2) := by
  intro p q
  rcases le_total (1 / 2) α with h | h
  · rw [max_eq_left (by linarith)]; exact half hw h hf hg
  · obtain ⟨hw', c⟩ := hw.compl (μ := μ) (ν := ν)
    have a : row ν (fun x y ↦ 1 - w x y) = fun x ↦ 1 - row ν w x := funext fun x ↦ by
      simp [row, integral_sub (integrable_const _) (hw.intl x)]
    have b : col μ (fun x y ↦ 1 - w x y) = fun y ↦ 1 - col μ w y := funext fun y ↦ by
      simp [col, integral_sub (integrable_const _) (hw.swap.intl y)]
    have := half hw' (by rw [c]; linarith) hf hg
    rw [a, b, c, covariance_const_sub_right (hw.l2.integrable one_le_two),
      covariance_const_sub_right (hw.swap.l2.integrable one_le_two)] at this
    rw [max_eq_right (by linarith)]
    convert this using 1 <;> ring

/-- `W(f, g)`: the covariance among the admitted and the one among the rejected, averaged. -/
def W (μ : Measure X) (ν : Measure Y) (w : X → Y → ℝ) (φ ψ : X × Y → ℝ) : ℝ :=
  rate μ ν w * cov[φ, ψ; law μ ν w]
    + (1 - rate μ ν w) * cov[φ, ψ; law μ ν fun x y ↦ 1 - w x y]

lemma W_compl (hw : Rule w) (φ ψ : X × Y → ℝ) : W μ ν (fun x y ↦ 1 - w x y) φ ψ = W μ ν w φ ψ := by
  simp only [W, hw.compl.2, sub_sub_cancel]; ring

lemma one_group (hw : Rule w) (hα : 0 < α) {φ ψ : X × Y → ℝ} (h : MemLp φ 2 (μ.prod ν))
    (k : MemLp ψ 2 (μ.prod ν)) : α * cov[φ, ψ; P] = ∫ p, φ p * ψ p * w p.1 p.2 ∂μ.prod ν
      - (∫ p, φ p * w p.1 p.2 ∂μ.prod ν) * (∫ p, ψ p * w p.1 p.2 ∂μ.prod ν) / α := by
  obtain ⟨hP, hI⟩ := hw.law hα
  have l {φ : X × Y → ℝ} (h : MemLp φ 2 (μ.prod ν)) : MemLp φ 2 P := by
    refine h.of_measure_le_smul (c := ENNReal.ofReal α⁻¹) ENNReal.ofReal_ne_top ?_
    rw [law, sel, ← withDensity_const]
    refine withDensity_mono (.of_forall fun p ↦ ENNReal.ofReal_le_ofReal ?_)
    exact (div_le_div_of_nonneg_right (hw.le _ _) hα.le).trans_eq (one_div _)
  rw [covariance_eq_sub (l h) (l k), (hI _).1, (hI φ).1, (hI ψ).1]
  simp only [Pi.mul_apply]; field_simp

lemma W_eq (hw : Rule w) (hα : 0 < α) (hα1 : α < 1) {φ ψ : X × Y → ℝ} (h : MemLp φ 2 (μ.prod ν))
    (k : MemLp ψ 2 (μ.prod ν)) : W μ ν w φ ψ = cov[φ, ψ; μ.prod ν] - cov[φ, w₂; μ.prod ν]
      * cov[ψ, w₂; μ.prod ν] / (α * (1 - α)) := by
  have lw : MemLp w₂ 2 (μ.prod ν) :=
    .of_bound hw.meas.aestronglyMeasurable 1 (.of_forall fun p ↦ hw.abs _ _)
  have hk : Integrable (fun p ↦ φ p * ψ p) (μ.prod ν) := h.integrable_mul k
  have hkw : Integrable (fun p ↦ φ p * ψ p * w p.1 p.2) (μ.prod ν) :=
    hk.mul_bdd (c := 1) hw.meas.aestronglyMeasurable (.of_forall fun p ↦ hw.abs _ _)
  obtain ⟨hc, r⟩ := hw.compl (μ := μ) (ν := ν)
  have g2 := one_group hc (by rw [r]; linarith) h k
  rw [r] at g2
  rw [W, one_group hw hα h k, g2, covariance_eq_sub h k, covariance_eq_sub h lw,
    covariance_eq_sub k lw, show ∫ p : X × Y, w p.1 p.2 ∂μ.prod ν = α from rfl]
  simp only [mul_sub (_ : ℝ) 1 (w _ _), mul_one, Pi.mul_apply]
  have i {φ : X × Y → ℝ} (h : MemLp φ 2 (μ.prod ν)) : ∫ p, (φ p - φ p * w p.1 p.2) ∂μ.prod ν = _ :=
    integral_sub (h.integrable one_le_two) (h.integrable_mul lw)
  rw [integral_sub hk hkw, i h, i k]
  have : 1 - α ≠ 0 := by linarith
  field_simp; ring

/-- Formula (9). -/
lemma group_cov (hw : Rule w) (hα : 0 < α) (hα1 : α < 1) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    let p := cov[f, row ν w; μ]; let q := cov[g, col μ w; ν]; let s := α * (1 - α)
    W μ ν w f₁ g₂ = -(p * q) / s ∧ W μ ν w f₁ f₁ = Var[f; μ] - p ^ 2 / s ∧
      W μ ν w g₂ g₂ = Var[g; ν] - q ^ 2 / s := by
  intro p q s
  have lF : MemLp f₁ 2 (μ.prod ν) := hf.comp_fst ν
  have lG : MemLp g₂ 2 (μ.prod ν) := hg.comp_snd μ
  have lw : MemLp w₂ 2 (μ.prod ν) :=
    .of_bound hw.meas.aestronglyMeasurable 1 (.of_forall fun p ↦ hw.abs _ _)
  have iF : ∫ p : X × Y, f p.1 ∂μ.prod ν = ∫ x, f x ∂μ := by simp [integral_fun_fst]
  have iG : ∫ p : X × Y, g p.2 ∂μ.prod ν = ∫ y, g y ∂ν := by simp [integral_fun_snd]
  have hp : cov[f₁, w₂; μ.prod ν] = p := by
    rw [covariance_eq_sub lF lw, integral_prod _ (lF.integrable_mul lw), iF]
    simp only [p, covariance_eq_sub hf hw.l2, hw.mean_row, Pi.mul_apply,
      integral_const_mul]; rfl
  have hq : cov[g₂, w₂; μ.prod ν] = q := by
    rw [covariance_eq_sub lG lw, integral_prod_symm _ (lG.integrable_mul lw), iG]
    simp only [q, covariance_eq_sub hg hw.swap.l2, hw.mean_col, Pi.mul_apply,
      integral_const_mul]; rfl
  have FG : cov[f₁, g₂; μ.prod ν] = 0 := by
    rw [covariance_eq_sub lF lG, iF, iG]; simp only [Pi.mul_apply]; rw [integral_prod_mul f g]; ring
  have FF : cov[f₁, f₁; μ.prod ν] = Var[f; μ] := by
    rw [covariance_eq_sub lF lF, iF, variance_eq_sub hf]; simp only [Pi.mul_apply, Pi.pow_apply]
    rw [integral_fun_fst (fun x ↦ f x * f x)]; simp [sq]
  have GG : cov[g₂, g₂; μ.prod ν] = Var[g; ν] := by
    rw [covariance_eq_sub lG lG, iG, variance_eq_sub hg]; simp only [Pi.mul_apply, Pi.pow_apply]
    rw [integral_fun_snd (fun x ↦ g x * g x)]; simp [sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [W_eq hw hα hα1 lF lG, hp, hq, FG]; ring
  · rw [W_eq hw hα hα1 lF lF, hp, FF]; ring
  · rw [W_eq hw hα hα1 lG lG, hq, GG]; ring

/-- Theorem 3. -/
theorem theorem3 (hw : Rule w) (hα : 0 < α) (hα1 : α < 1) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    W μ ν w f₁ g₂ ^ 2 ≤ max α (1 - α) * W μ ν w f₁ f₁ * W μ ν w g₂ g₂ := by
  obtain ⟨a, b, c⟩ := group_cov hw hα hα1 hf hg
  have s0 : 0 < α * (1 - α) := mul_pos hα (sub_pos.2 hα1)
  have h := mul_le_mul_of_nonneg_left (pq_bound hw hf hg) (inv_nonneg.2 (sq_nonneg (α * (1 - α))))
  rw [a, b, c]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> field_simp

/-- The rule "`x ∈ G` or `y ∈ H`" gives equality with the factor `1 - α`. -/
lemma or_equality {G : Set X} {H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hu : μ.real G ∈ Ioo 0 1) (hv : ν.real H ∈ Ioo 0 1) :
    let w := orRule G H; let F := fun p : X × Y ↦ G.indicator (1 : X → ℝ) p.1
    let K := fun p : X × Y ↦ H.indicator (1 : Y → ℝ) p.2
    0 < W μ ν w F F ∧ 0 < W μ ν w K K ∧
      W μ ν w F K ^ 2 = (1 - rate μ ν w) * W μ ν w F F * W μ ν w K K := by
  intro w F K
  have c : col μ (orRule G H) = row μ (orRule H G) := funext fun y ↦ congrArg (integral μ) <|
    funext fun x ↦ by by_cases x ∈ G <;> by_cases y ∈ H <;> simp [orRule, *]
  have i : G.indicator (1 : X → ℝ) =ᵐ[μ] fun z ↦ 1 * G.indicator 1 z + 0 :=
    .of_forall fun z ↦ by simp
  have j : H.indicator (1 : Y → ℝ) =ᵐ[ν] fun z ↦ 1 * H.indicator 1 z + 0 :=
    .of_forall fun z ↦ by simp
  have hf : AEMeasurable (G.indicator (1 : X → ℝ)) μ := (measurable_const.indicator hG).aemeasurable
  have hg : AEMeasurable (H.indicator (1 : Y → ℝ)) ν := (measurable_const.indicator hH).aemeasurable
  have e := group_cov (μ := μ) (ν := ν) (f := G.indicator 1) (g := H.indicator 1) (rule_or hG hH)
  simp only [c, ← covariance_self hf, ← covariance_self hg, cov_ind hG hG i i, cov_ind hH hH j j,
    inter_self, cov_ind hG hG i (.of_forall (row_or (ν := ν) hH)),
    cov_ind hH hH j (.of_forall (row_or (ν := μ) hG)), rate_or hG hH] at e
  obtain ⟨u0, u1⟩ := hu; obtain ⟨v0, v1⟩ := hv
  rw [show rate μ ν w = _ from rate_or hG hH]
  have a1 : 1 - ((1 - ν.real H) * μ.real G + ν.real H) = (1 - μ.real G) * (1 - ν.real H) := by ring
  rw [a1] at e ⊢
  rw [← sub_pos] at u1 v1
  have a0 : 0 < (1 - ν.real H) * μ.real G + ν.real H := by positivity
  obtain ⟨e1, e2, e3⟩ := e a0 (by nlinarith [mul_pos u1 v1])
    ((memLp_const 1).indicator hG.nullMeasurableSet)
    ((memLp_const 1).indicator hH.nullMeasurableSet)
  change W μ ν w F K = _ at e1; change W μ ν w F F = _ at e2; change W μ ν w K K = _ at e3
  generalize μ.real G = u at *; generalize ν.real H = v at *
  replace e2 : W μ ν w F F = u * (1 - u) * v / ((1 - v) * u + v) := by rw [e2]; field_simp; ring
  replace e3 : W μ ν w K K = v * (1 - v) * u / ((1 - v) * u + v) := by rw [e3]; field_simp; ring
  rw [e1, e2, e3]
  exact ⟨by positivity, by positivity, by field_simp⟩

/-- For every share `a` the bound of Theorem 3 is attained, by two uniform traits. -/
theorem theorem3_attained {a : ℝ} (a0 : 0 < a) (a1 : a < 1) : ∃ (w : ℝ → ℝ → ℝ) (f g : ℝ → ℝ),
    Rule w ∧ rate unif unif w = a ∧ MemLp f 2 unif ∧ MemLp g 2 unif ∧
      let F := fun p : ℝ × ℝ ↦ f p.1; let G := fun p : ℝ × ℝ ↦ g p.2
      0 < W unif unif w F F ∧ 0 < W unif unif w G G ∧
      W unif unif w F G ^ 2 = max a (1 - a) * W unif unif w F F * W unif unif w G G := by
  have key {b : ℝ} (b0 : 0 < b) (b1 : b < 1) : ∃ A : Set ℝ, MeasurableSet A ∧
      unif.real A ∈ Ioo 0 1 ∧ rate unif unif (orRule A A) = b := by
    have r2 := Real.sq_sqrt (sub_pos.2 b1).le
    have r0 := Real.sqrt_pos.2 (sub_pos.2 b1)
    have r1 : √(1 - b) < 1 := by nlinarith
    have e : unif.real (Ici √(1 - b)) = 1 - √(1 - b) := by
      rw [unif_real r0.le le_rfl fun u hu ↦ by simp [hu.2.le], max_eq_left (by linarith)]
    refine ⟨_, measurableSet_Ici, by rw [e]; exact ⟨by linarith, by linarith⟩, ?_⟩
    rw [rate_or measurableSet_Ici measurableSet_Ici, e]; linear_combination -r2
  have l {A : Set ℝ} (h : MeasurableSet A) : MemLp (A.indicator (1 : ℝ → ℝ)) 2 unif :=
    (memLp_const 1).indicator h.nullMeasurableSet
  rcases le_total a (1 / 2) with h | h
  · obtain ⟨A, mA, hA, e⟩ := key a0 a1
    refine ⟨_, _, _, rule_or mA mA, e, l mA, l mA, ?_⟩
    rw [max_eq_right (by linarith), ← e]; exact or_equality mA mA hA hA
  · obtain ⟨A, mA, hA, e⟩ := key (sub_pos.2 a1) (sub_lt_self 1 a0)
    have c := (rule_or mA mA).compl (μ := unif) (ν := unif)
    refine ⟨_, _, _, c.1, by rw [c.2, e, sub_sub_cancel], l mA, l mA, ?_⟩
    simp only [W_compl (rule_or mA mA)]
    rw [max_eq_left (by linarith)]
    have := or_equality mA mA hA hA; simp only [e, sub_sub_cancel] at this; exact this
/-! ### Lemma 6 -/

section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {m : Measure Ω} {n : Measure Ω'}
  [IsProbabilityMeasure m] [IsProbabilityMeasure n] {F G : Ω → ℝ} {F' : Ω' → ℝ} {c : ℝ}

/-- The step `1{s ≤ x}`. -/
def st (s x : ℝ) : ℝ := (Ici s).indicator 1 x

lemma st_meas {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x ↦ st (a x) (b x) :=
  Measurable.ite (measurableSet_le ha hb) measurable_const measurable_const

lemma st_sub (x y : ℝ) : Integrable (fun s ↦ st s x - st s y) ∧
    ∫ s, (st s x - st s y) = x - y ∧ ∫ s, ‖st s x - st s y‖ = |x - y| := by
  have main {x y : ℝ} (h : y ≤ x) : Integrable (fun s ↦ st s x - st s y) ∧
      ∫ s, (st s x - st s y) = x - y ∧ ∫ s, ‖st s x - st s y‖ = |x - y| := by
    have k : (fun s ↦ st s x - st s y) = (Ioc y x).indicator 1 := by
      ext s; by_cases a : s ≤ x <;> by_cases b : s ≤ y <;> simp [st, indicator, a, b]
      exact absurd (b.trans h) a
    have e : ∫ s, (Ioc y x).indicator (1 : ℝ → ℝ) s = x - y := by
      rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le h]
    refine ⟨k ▸ (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)),
      k ▸ e, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 h), ← e, ← k]; congr with s
    exact Real.norm_of_nonneg (congrFun k s ▸ indicator_nonneg (by simp) _)
  rcases le_total y x with h | h
  · exact main h
  · obtain ⟨a, b, c⟩ := main h
    refine ⟨a.neg.congr (.of_forall fun s ↦ neg_sub _ _), ?_, ?_⟩
    · rw [← neg_sub y x, ← b, ← integral_neg]; simp
    · rw [abs_sub_comm, ← c]; simp only [norm_sub_rev]

lemma two (lF : MemLp F 2 m) (lG : MemLp G 2 m) :
    ∫ p, (F p.1 - F p.2) * (G p.1 - G p.2) ∂m.prod m = 2 * cov[F, G; m] := by
  have h := lF.integrable_mul lG
  have h1 := lF.integrable one_le_two; have h2 := lG.integrable one_le_two
  refine (Eq.trans (by congr with p; simp only [Pi.mul_apply, Pi.add_apply]; ring)
    (lin (h.comp_fst m) (h.comp_snd m) ((h1.mul_prod h2).add (h2.mul_prod h1)) 1 1 (-1))).trans ?_
  rw [integral_fun_fst (F * G), integral_fun_snd (F * G), integral_add' (h1.mul_prod h2)
    (h2.mul_prod h1), integral_prod_mul, integral_prod_mul, covariance_eq_sub lF lG]
  simp; ring

/-- Hoeffding's formula. -/
lemma hoeffding (mF : Measurable F) (mG : Measurable G) (lF : MemLp F 2 m) (lG : MemLp G 2 m) :
    let D (z : ℝ × ℝ) := m.real {ω | z.1 ≤ F ω ∧ z.2 ≤ G ω}
      - m.real {ω | z.1 ≤ F ω} * m.real {ω | z.2 ≤ G ω}
    Integrable D (volume.prod volume) ∧ ∫ z, D z ∂volume.prod volume = cov[F, G; m] := by
  intro D
  let K (q : (Ω × Ω) × (ℝ × ℝ)) := (st q.2.1 (F q.1.1) - st q.2.1 (F q.1.2))
    * (st q.2.2 (G q.1.1) - st q.2.2 (G q.1.2))
  have mK : Measurable K := by
    have h1 : Measurable fun q : (Ω × Ω) × (ℝ × ℝ) ↦ st q.2.1 (F q.1.1) :=
      st_meas (by fun_prop) (by fun_prop)
    have h2 : Measurable fun q : (Ω × Ω) × (ℝ × ℝ) ↦ st q.2.1 (F q.1.2) :=
      st_meas (by fun_prop) (by fun_prop)
    have h3 : Measurable fun q : (Ω × Ω) × (ℝ × ℝ) ↦ st q.2.2 (G q.1.1) :=
      st_meas (by fun_prop) (by fun_prop)
    have h4 : Measurable fun q : (Ω × Ω) × (ℝ × ℝ) ↦ st q.2.2 (G q.1.2) :=
      st_meas (by fun_prop) (by fun_prop)
    exact (h1.sub h2).mul (h3.sub h4)
  have L {φ : Ω → ℝ} (h : MemLp φ 2 m) : MemLp (fun p : Ω × Ω ↦ φ p.1 - φ p.2) 2 (m.prod m) :=
    (h.comp_fst m).sub (h.comp_snd m)
  have iK : Integrable K ((m.prod m).prod (volume.prod volume)) := by
    refine (integrable_prod_iff mK.aestronglyMeasurable).2
      ⟨.of_forall fun p ↦ (st_sub (F p.1) (F p.2)).1.mul_prod (st_sub (G p.1) (G p.2)).1, ?_⟩
    refine ((L lF).integrable_mul (L lG)).norm.congr (.of_forall fun p ↦ ?_)
    simp only [K, norm_mul, Pi.mul_apply]
    rw [integral_prod_mul (fun s ↦ ‖st s (F p.1) - st s (F p.2)‖) fun t ↦
      ‖st t (G p.1) - st t (G p.2)‖, (st_sub _ _).2.2, (st_sub _ _).2.2]; rfl
  have e z : ∫ p, K (p, z) ∂m.prod m = 2 * D z := by
    have l {φ : Ω → ℝ} (h : Measurable φ) (s) : MemLp (fun ω ↦ st s (φ ω)) 2 m :=
      (memLp_const (1 : ℝ)).indicator (h (measurableSet_Ici (a := s))).nullMeasurableSet
    refine (two (l mF z.1) (l mG z.2)).trans ?_
    rw [cov_ind (c := 1) (d := 0) (c' := 1) (d' := 0) (mF (measurableSet_Ici (a := z.1)))
      (mG (measurableSet_Ici (a := z.2))) (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)]
    · simp only [one_mul]; rfl
    all_goals simp [st, indicator]
  have i := iK.integral_prod_right
  simp only [e] at i
  refine ⟨by simpa using i.const_mul (1 / 2), ?_⟩
  have := integral_prod_symm K iK
  rw [integral_prod _ iK] at this
  simp only [e, integral_const_mul] at this
  have k (p : Ω × Ω) : ∫ z, K (p, z) ∂volume.prod volume = (F p.1 - F p.2) * (G p.1 - G p.2) := by
    simp only [K]
    rw [integral_prod_mul (fun s ↦ st s (F p.1) - st s (F p.2)) fun t ↦
      st t (G p.1) - st t (G p.2), (st_sub _ _).2.1, (st_sub _ _).2.1]
  simp only [k, two lF lG] at this
  linarith

/-- A point `(u, w, w')` of the unit cube. The worst pair is `u` and `V c u w`. -/
def cub : Measure (ℝ × ℝ × ℝ) := unif.prod (unif.prod unif)
instance : IsProbabilityMeasure cub := by unfold cub; infer_instance

lemma cub_ae : ∀ᵐ q ∂cub, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Ioo (0 : ℝ) 1 := by
  have h2 := Measure.quasiMeasurePreserving_snd (μ := unif) (ν := unif.prod unif)
  exact (Measure.quasiMeasurePreserving_fst.ae unif_ae).and
    ((h2.ae (Measure.quasiMeasurePreserving_fst.ae unif_ae)).and
      (h2.ae (Measure.quasiMeasurePreserving_snd.ae unif_ae)))

/-- A nonincreasing function `x` on `(0, 1)` that has the law of `F` there. -/
lemma quantile (mF : Measurable F) : ∃ x : ℝ → ℝ, Measurable x ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s, s ≤ x u ↔ u ≤ m.real {ω | s ≤ F ω} := by
  set p := fun s ↦ m.real {ω | s ≤ F ω} with hp
  let ρ := m.map (-F)
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff mF.neg.aemeasurable).2 inferInstance
  have pc s : p s = cdf ρ (-s) := by
    rw [cdf_eq_real, map_measureReal_apply mF.neg measurableSet_Iic]
    simp [p, preimage, Iic]
  have key {u} (hu : u ∈ Ioo (0 : ℝ) 1) s : s ≤ -sInf {t | u ≤ cdf ρ t} ↔ u ≤ p s := by
    set S := {t | u ≤ cdf ρ t}
    have hne : S.Nonempty :=
      (((tendsto_cdf_atTop ρ).eventually (lt_mem_nhds hu.2)).exists).imp fun _ h ↦ h.le
    have hbd : BddBelow S := by
      obtain ⟨z, hz⟩ := ((tendsto_cdf_atBot ρ).eventually (gt_mem_nhds hu.1)).exists
      exact ⟨z, fun y hy ↦ le_of_not_gt fun l ↦ (hy.trans (monotone_cdf ρ l.le)).not_gt hz⟩
    rw [le_neg, pc]
    refine ⟨fun h ↦ ?_, fun h ↦ csInf_le hbd h⟩
    refine ge_of_tendsto (((cdf ρ).right_continuous (-s)).mono Ioi_subset_Ici_self)
      (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_)
    obtain ⟨r, hr, l⟩ := (csInf_lt_iff hbd hne).1 (h.trans_lt hy)
    exact le_trans hr (monotone_cdf ρ l.le)
  refine ⟨(Ioo 0 1).indicator fun u ↦ -sInf {t | u ≤ cdf ρ t}, measurable_of_Ici fun s ↦ ?_,
    fun u hu s ↦ by rw [indicator_of_mem hu]; exact key hu s⟩
  have : (Ioo (0 : ℝ) 1).indicator (fun u ↦ -sInf {t | u ≤ cdf ρ t}) ⁻¹' Ici s
      = Ioo 0 1 ∩ Iic (p s) ∪ (Ioo 0 1)ᶜ ∩ {_u | s ≤ 0} := by
    ext u; by_cases h : u ∈ Ioo (0 : ℝ) 1
    · simp only [mem_preimage, indicator_of_mem h, mem_Ici, key h]; simp [h]
    · simp [h, indicator]
  rw [this]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter (.const _))

/-- The second number of the worst pair, given the first one, `u`. -/
def V (c u w : ℝ) : ℝ := min (w / c) ((1 - u) / (1 - c * u))

/-- `V ≤ r` when the coin says so or when `u` is large. -/
lemma V_le (c0 : 0 < c) (c1 : c ≤ 1) {u w r : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    V c u w ≤ r ↔ w ≤ c * r ∨ 1 - r ≤ u * (1 - c * r) := by
  have : 0 < 1 - c * u := by nlinarith [hu.1, hu.2]
  rw [V, min_le_iff, div_le_iff₀ c0, div_le_iff₀ this, mul_comm c r]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma V_mem (c0 : 0 < c) (c1 : c ≤ 1) {u w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    V c u w ∈ Ioo (0 : ℝ) 1 := by
  have a : 0 < 1 - c * u := by nlinarith [hu.1, hu.2]
  refine ⟨lt_min (div_pos hw.1 c0) (div_pos (sub_pos.2 hu.2) a), ?_⟩
  rcases c1.eq_or_lt with h | h
  · exact (min_le_left _ _).trans_lt (by rw [h, div_one]; exact hw.2)
  · exact (min_le_right _ _).trans_lt ((div_lt_one a).2 (by nlinarith [hu.1]))

lemma V_meas (c : ℝ) : Measurable fun q : ℝ × ℝ ↦ V c q.1 q.2 := by unfold V; fun_prop

/-- Two coordinates that are independent given the first one. -/
lemma cond_real {A B : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cub.real {q | (q.1, q.2.1) ∈ A ∧ (q.1, q.2.2) ∈ B}
      = ∫ u, unif.real {w | (u, w) ∈ A} * unif.real {w | (u, w) ∈ B} ∂unif := by
  have m : MeasurableSet {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ A ∧ (q.1, q.2.2) ∈ B} :=
    .inter ((by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) hA)
      ((by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.2)) hB)
  have i : Integrable ({q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ A ∧ (q.1, q.2.2) ∈ B}.indicator
    (1 : ℝ × ℝ × ℝ → ℝ)) (unif.prod (unif.prod unif)) := (integrable_const 1).indicator m
  rw [← integral_indicator_one m, cub, integral_prod _ i]
  congr with u
  rw [← integral_indicator_one (s := {w | (u, w) ∈ A}) (measurable_prodMk_left hA),
    ← integral_indicator_one (s := {w | (u, w) ∈ B}) (measurable_prodMk_left hB),
    ← integral_prod_mul]
  congr with p
  by_cases a : (u, p.1) ∈ A <;> by_cases b : (u, p.2) ∈ B <;> simp [indicator, a, b]

/-- The chance that `V ≤ r`, given `u`. -/
lemma V_row (c0 : 0 < c) (c1 : c ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : unif.real {w | V c u w ≤ r}
      = c * r + (1 - c * r) * {u | 1 - r ≤ u * (1 - c * r)}.indicator 1 u := by
  have b : c * r ≤ 1 := by nlinarith [hr.1, hr.2]
  by_cases h : 1 - r ≤ u * (1 - c * r)
  · rw [unif_real le_rfl le_rfl fun w hw ↦ by simp [V_le c0 c1 hu, h, hw.1.le, hw.2.le]]
    rw [indicator_of_mem (by exact h)]; simp
  · rw [unif_real le_rfl b fun w hw ↦ by simp [V_le c0 c1 hu, h, hw.1.le]]
    rw [indicator_of_notMem (by exact h)]; simp [mul_nonneg c0.le hr.1]

lemma I_real (c0 : 0 < c) (c1 : c ≤ 1) {p r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - c * r) * unif.real ({u | 1 - r ≤ u * (1 - c * r)} ∩ Iic p)
      = max ((1 - c * r) * p - (1 - r)) 0 := by
  have b : c * r ≤ 1 := by nlinarith [hr.1, hr.2]
  rcases b.eq_or_lt with h | h
  · have : r = 1 := by nlinarith [hr.1, hr.2]
    rw [h, this]; simp
  · have k : 0 < 1 - c * r := sub_pos.2 h
    rw [unif_real (div_nonneg (sub_nonneg.2 hr.2) k.le) hp.2 fun u _ ↦ by
      simp [div_le_iff₀ k], mul_max_of_nonneg _ _ k.le, mul_sub, mul_div_cancel₀ _ k.ne', mul_zero]

/-- The worst pair has `P(U ≤ p, V ≤ r) = max (c p r) (p + r - 1)`. -/
lemma worst (c0 : 0 < c) (c1 : c ≤ 1) {p r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ u, (Iic p).indicator 1 u * unif.real {w | V c u w ≤ r} ∂unif
      = max (c * p * r) (p + r - 1) := by
  set I := {u | 1 - r ≤ u * (1 - c * r)}
  have mI : MeasurableSet I := measurableSet_le (by fun_prop) (by fun_prop)
  have i {A : Set ℝ} (h : MeasurableSet A) : Integrable (A.indicator (1 : ℝ → ℝ)) unif :=
    (integrable_const 1).indicator h
  have e : ∫ u, (Iic p).indicator 1 u * unif.real {w | V c u w ≤ r} ∂unif
      = ∫ u, (c * r * (Iic p).indicator 1 u + (1 - c * r) * (I ∩ Iic p).indicator 1 u) ∂unif := by
    refine integral_congr_ae ?_
    filter_upwards [unif_ae] with u hu
    rw [V_row c0 c1 hr hu, inter_indicator_one, Pi.mul_apply]; ring
  rw [e, integral_add ((i measurableSet_Iic).const_mul _)
    ((i (mI.inter measurableSet_Iic)).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Iic,
    integral_indicator_one (mI.inter measurableSet_Iic), I_real c0 c1 hp hr,
    unif_real le_rfl hp.2 fun u hu ↦ by simp [hu.1.le], sub_zero, max_eq_left hp.1, add_comm,
    ← max_add_add_right, max_comm]
  congr 1 <;> ring

/-- Two draws of `V` given `U` are independent with probability `c`, and equal otherwise. -/
lemma draws (c0 : 0 < c) (c1 : c ≤ 1) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ u, unif.real {w | V c u w ≤ a} * unif.real {w | V c u w ≤ b} ∂unif
      = c * (a * b) + (1 - c) * min a b := by
  wlog h : a ≤ b generalizing a b
  · simpa only [mul_comm, min_comm] using this hb ha (le_of_not_ge h)
  let I r := {u | 1 - r ≤ u * (1 - c * r)}
  have mI r : MeasurableSet (I r) := measurableSet_le (by fun_prop) (by fun_prop)
  have i r : Integrable ((I r).indicator (1 : ℝ → ℝ)) unif := (integrable_const 1).indicator (mI r)
  have R {r} (hr : r ∈ Icc (0 : ℝ) 1) : (1 - c * r) * unif.real (I r) = (1 - c) * r := by
    have := I_real c0 c1 ⟨zero_le_one, le_rfl⟩ hr
    rw [max_eq_left (by nlinarith [hr.1])] at this
    rw [← (by ring : (1 - c * r) * 1 - (1 - r) = (1 - c) * r), ← this]
    congr 1; refine measureReal_congr ?_
    filter_upwards [unif_ae] with u hu
    simp [I, hu.2.le]
  refine (Eq.trans (integral_congr_ae ?_) (lin (integrable_const 1) (i b) (i a) (c * a * (c * b))
      (c * a * (1 - c * b)) (1 - c * a))).trans ?_
  rotate_left
  · rw [integral_indicator_one (mI _), integral_indicator_one (mI _), min_eq_left h]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linear_combination c * a * R hb + R ha
  · filter_upwards [unif_ae] with u hu
    rw [V_row c0 c1 ha hu, V_row c0 c1 hb hu]
    by_cases k : 1 - a ≤ u * (1 - c * a)
    · have l : 1 - b ≤ u * (1 - c * b) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith [hu.1, hu.2] : 0 ≤ 1 - c * u)]
      rw [indicator_of_mem (by exact k), indicator_of_mem (by exact l)]
      simp only [Pi.one_apply]; ring
    · rw [indicator_of_notMem (by exact k)]; ring

/-- Square integrability only depends on the law. -/
lemma memLp_of_tail (mF : Measurable F) (mF' : Measurable F')
    (h : ∀ s, n.real {ω | s ≤ F' ω} = m.real {ω | s ≤ F ω}) (l : MemLp F 2 m) : MemLp F' 2 n := by
  have := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 ‹IsProbabilityMeasure m›
  have := (Measure.isProbabilityMeasure_map_iff mF'.aemeasurable).2 ‹IsProbabilityMeasure n›
  have e : n.map F' = m.map F := Measure.ext_of_Ici _ _ fun s ↦ by
    rw [Measure.map_apply mF' measurableSet_Ici, Measure.map_apply mF measurableSet_Ici]
    exact (measureReal_eq_measureReal_iff).1 (h s)
  have k := (memLp_map_measure_iff aestronglyMeasurable_id mF.aemeasurable).2 l
  rw [← e] at k
  exact (memLp_map_measure_iff aestronglyMeasurable_id mF'.aemeasurable).1 k

/-- Two draws that are independent and alike, given the first coordinate, are never negatively
correlated. -/
lemma cov_draws {ψ : ℝ × ℝ → ℝ} (mψ : Measurable ψ) :
    MemLp (fun q : ℝ × ℝ × ℝ ↦ ψ (q.1, q.2.1)) 2 cub →
    MemLp (fun q : ℝ × ℝ × ℝ ↦ ψ (q.1, q.2.2)) 2 cub →
    0 ≤ cov[fun q ↦ ψ (q.1, q.2.1), fun q ↦ ψ (q.1, q.2.2); cub] := by
  intro l1 l2
  have p1 : MeasurePreserving (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) cub (unif.prod unif) :=
    (MeasurePreserving.id unif).prod measurePreserving_fst
  have p2 : MeasurePreserving (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.2)) cub (unif.prod unif) :=
    (MeasurePreserving.id unif).prod measurePreserving_snd
  have e {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (p : MeasurePreserving φ cub (unif.prod unif)) :
      ∫ q, ψ (φ q) ∂cub = ∫ q, ψ q ∂unif.prod unif := by
    rw [← p.map_eq, integral_map p.measurable.aemeasurable mψ.aestronglyMeasurable]
  set t := ∫ q, ψ q ∂unif.prod unif
  have i : Integrable (fun q : ℝ × ℝ × ℝ ↦ (ψ (q.1, q.2.1) - t) * (ψ (q.1, q.2.2) - t)) cub :=
    (l1.sub (memLp_const t)).integrable_mul (l2.sub (memLp_const t))
  rw [covariance, e p1, e p2]; unfold cub at i ⊢; rw [integral_prod _ i]
  refine integral_nonneg fun u ↦ ?_
  change 0 ≤ ∫ w : ℝ × ℝ, (ψ (u, w.1) - t) * (ψ (u, w.2) - t) ∂unif.prod unif
  rw [integral_prod_mul (fun w ↦ ψ (u, w) - t) fun w ↦ ψ (u, w) - t]
  exact mul_self_nonneg _

lemma cub_worst (c0 : 0 < c) (c1 : c ≤ 1) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    cub.real {q | q.1 ≤ a ∧ V c q.1 q.2.1 ≤ b} = max (c * a * b) (a + b - 1) ∧
    cub.real {q | q.1 ≤ a ∧ V c q.1 q.2.2 ≤ b} = max (c * a * b) (a + b - 1) := by
  have mA : MeasurableSet {q : ℝ × ℝ | q.1 ≤ a} := measurableSet_le measurable_fst measurable_const
  have mB : MeasurableSet {q : ℝ × ℝ | V c q.1 q.2 ≤ b} :=
    measurableSet_le (V_meas c) measurable_const
  have one u : unif.real {_w : ℝ | u ≤ a} = (Iic a).indicator 1 u := by
    by_cases k : u ≤ a <;> simp [k]
  rw [← worst c0 c1 ha hb]; simp only [← one]
  have h1 := cond_real mA mB; have h2 := cond_real mB mA
  simp only [mem_ofPred_eq] at h1 h2
  exact ⟨by simpa only [mul_comm, and_comm] using h2, h1⟩

lemma cub_draws (c0 : 0 < c) (c1 : c ≤ 1) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    cub.real {q | V c q.1 q.2.1 ≤ a ∧ V c q.1 q.2.2 ≤ b} = c * (a * b) + (1 - c) * min a b := by
  have mB (b : ℝ) : MeasurableSet {q : ℝ × ℝ | V c q.1 q.2 ≤ b} :=
    measurableSet_le (V_meas c) measurable_const
  rw [← draws c0 c1 ha hb]; simpa only [mem_ofPred_eq] using cond_real (mB a) (mB b)

lemma V_meas' (c : ℝ) : Measurable (fun q : ℝ × ℝ × ℝ ↦ V c q.1 q.2.1) ∧
    Measurable fun q : ℝ × ℝ × ℝ ↦ V c q.1 q.2.2 := by
  constructor <;> unfold V <;> fun_prop

/-- The worst pair `X`, `Y` for two given laws, and a second draw `Y'` of `Y` given `X`. -/
lemma model (mF : Measurable F) (mG : Measurable G) (c0 : 0 < c) (c1 : c ≤ 1) :
    let p s := m.real {ω | s ≤ F ω}; let r t := m.real {ω | t ≤ G ω}
    let S := cub
    ∃ X Y Y' : ℝ × ℝ × ℝ → ℝ, (Measurable X ∧ Measurable Y ∧ Measurable Y') ∧
      (∀ s, S.real {q | s ≤ X q} = p s ∧ S.real {q | s ≤ Y q} = r s ∧ S.real {q | s ≤ Y' q} = r s) ∧
      (∀ s t, S.real {q | s ≤ X q ∧ t ≤ Y q} = max (c * p s * r t) (p s + r t - 1) ∧
        S.real {q | s ≤ X q ∧ t ≤ Y' q} = max (c * p s * r t) (p s + r t - 1) ∧
        S.real {q | s ≤ Y q ∧ t ≤ Y' q} = c * (r s * r t) + (1 - c) * min (r s) (r t)) ∧
      ∀ s, MemLp (fun q ↦ X q - s * Y q) 2 S → MemLp (fun q ↦ X q - s * Y' q) 2 S →
        0 ≤ cov[fun q ↦ X q - s * Y q, fun q ↦ X q - s * Y' q; S] := by
  intro p r S
  obtain ⟨x, mx, hx⟩ := quantile (m := m) mF
  obtain ⟨y, my, hy⟩ := quantile (m := m) mG
  have hp s : p s ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hr t : r t ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  let X (q : ℝ × ℝ × ℝ) := x q.1
  let Y (q : ℝ × ℝ × ℝ) := y (V c q.1 q.2.1)
  let Y' (q : ℝ × ℝ × ℝ) := y (V c q.1 q.2.2)
  have mV := V_meas c
  have mX : Measurable X := mx.comp measurable_fst
  have mY : Measurable Y := my.comp (V_meas' c).1
  have mY' : Measurable Y' := my.comp (V_meas' c).2
  have ae := cub_ae
  have J {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) := cub_worst c0 c1 ha hb
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have jXY s t : S.real {q | s ≤ X q ∧ t ≤ Y q} = max (c * p s * r t) (p s + r t - 1) ∧
      S.real {q | s ≤ X q ∧ t ≤ Y' q} = max (c * p s * r t) (p s + r t - 1) := by
    rw [← (J (hp s) (hr t)).1]; nth_rw 2 [(J (hp s) (hr t)).1]; rw [← (J (hp s) (hr t)).2]
    constructor <;> refine measureReal_congr ?_ <;> filter_upwards [ae] with q ⟨h1, h2, h3⟩
    · simpa only [mem_ofPred_eq] using (and_congr (hx _ h1 s) (hy _ (V_mem c0 c1 h1 h2) t))
    · simpa only [mem_ofPred_eq] using (and_congr (hx _ h1 s) (hy _ (V_mem c0 c1 h1 h3) t))
  have jYY s t : S.real {q | s ≤ Y q ∧ t ≤ Y' q} = c * (r s * r t) + (1 - c) * min (r s) (r t) := by
    rw [← cub_draws c0 c1 (hr s) (hr t)]
    refine measureReal_congr ?_
    filter_upwards [ae] with q ⟨h1, h2, h3⟩
    simpa only [mem_ofPred_eq] using
      and_congr (hy _ (V_mem c0 c1 h1 h2) s) (hy _ (V_mem c0 c1 h1 h3) t)
  have jX s : S.real {q | s ≤ X q} = p s := by
    have := (J (hp s) I1).1
    rw [mul_one, add_sub_cancel_right, max_eq_right (mul_le_of_le_one_left (hp s).1 c1)] at this
    rw [← this]; refine measureReal_congr ?_
    filter_upwards [ae] with q ⟨h1, h2, _⟩
    simpa only [mem_ofPred_eq] using
      (hx _ h1 s).trans (and_iff_left (V_mem c0 c1 h1 h2).2.le).symm
  have jY t : S.real {q | t ≤ Y q} = r t ∧ S.real {q | t ≤ Y' q} = r t := by
    have := J I1 (hr t)
    rw [mul_one, add_sub_cancel_left, max_eq_right (mul_le_of_le_one_left (hr t).1 c1)] at this
    refine ⟨this.1 ▸ measureReal_congr ?_, this.2 ▸ measureReal_congr ?_⟩ <;>
      filter_upwards [ae] with q ⟨h1, h2, h3⟩
    · simpa only [mem_ofPred_eq] using
        (hy _ (V_mem c0 c1 h1 h2) t).trans (and_iff_right h1.2.le).symm
    · simpa only [mem_ofPred_eq] using
        (hy _ (V_mem c0 c1 h1 h3) t).trans (and_iff_right h1.2.le).symm
  refine ⟨X, Y, Y', ⟨mX, mY, mY'⟩, fun s ↦ ⟨jX s, jY s⟩,
    fun s t ↦ ⟨(jXY s t).1, (jXY s t).2, jYY s t⟩,
    fun s ↦ cov_draws (ψ := fun q ↦ x q.1 - s * y (V c q.1 q.2)) ?_⟩
  exact (mx.comp measurable_fst).sub ((my.comp (V_meas c)).const_mul s)

/-- Lemma 6. The condition `h` compares the pair with two independent variables. -/
lemma cov_ge (mF : Measurable F) (mG : Measurable G) (lF : MemLp F 2 m) (lG : MemLp G 2 m)
    (c0 : 0 < c) (c1 : c ≤ 1) (h : ∀ s t, c * m.real {ω | s ≤ F ω} * m.real {ω | t ≤ G ω}
      ≤ m.real {ω | s ≤ F ω ∧ t ≤ G ω}) :
    -√((1 - c) * Var[F; m] * Var[G; m]) ≤ cov[F, G; m] := by
  obtain ⟨X, Y, Y', ⟨mX, mY, mY'⟩, L, J, D⟩ := model (m := m) mF mG c0 c1
  beta_reduce at L J
  have self {H : Ω → ℝ} (s t : ℝ) : m.real {ω | s ≤ H ω ∧ t ≤ H ω}
      = min (m.real {ω | s ≤ H ω}) (m.real {ω | t ≤ H ω}) := by
    wlog k : s ≤ t generalizing s t
    · rw [min_comm, ← this t s (le_of_not_ge k)]; simp only [and_comm]
    rw [min_eq_right (measureReal_mono fun ω h ↦ k.trans h)]
    congr with ω; exact and_iff_right_of_imp k.trans
  have lX : MemLp X 2 cub := memLp_of_tail mF mX (L · |>.1) lF
  have lY : MemLp Y 2 cub := memLp_of_tail mG mY (L · |>.2.1) lG
  have lY' : MemLp Y' 2 cub := memLp_of_tail mG mY' (L · |>.2.2) lG
  have cXY : cov[X, Y; cub] ≤ cov[F, G; m] := by
    rw [← (hoeffding mX mY lX lY).2, ← (hoeffding mF mG lF lG).2]
    refine integral_mono (hoeffding mX mY lX lY).1 (hoeffding mF mG lF lG).1 fun ⟨s, t⟩ ↦ ?_
    simp only [(J s t).1, (L _).1, (L _).2.1]
    refine sub_le_sub_right (max_le (h s t) ?_) _
    have := measureReal_union_add_inter (μ := m) (s := {ω | s ≤ F ω})
      (mG (measurableSet_Ici (a := t)))
    have l : m.real ({ω | s ≤ F ω} ∪ G ⁻¹' Ici t) ≤ 1 := measureReal_le_one
    change m.real {ω | s ≤ F ω} + m.real {ω | t ≤ G ω} - 1 ≤ m.real ({ω | s ≤ F ω} ∩ G ⁻¹' Ici t)
    change _ = m.real {ω | s ≤ F ω} + m.real {ω | t ≤ G ω} at this
    linarith
  have cXY' : cov[X, Y'; cub] = cov[X, Y; cub] := by
    rw [← (hoeffding mX mY lX lY).2, ← (hoeffding mX mY' lX lY').2]
    simp only [(J _ _).1, (J _ _).2.1, (L _).2.1, (L _).2.2]
  have cYY : cov[Y, Y'; cub] = (1 - c) * cov[G, G; m] := by
    rw [← (hoeffding mY mY' lY lY').2, ← (hoeffding mG mG lG lG).2, ← integral_const_mul]
    simp only [(J _ _).2.2, (L _).2.1, (L _).2.2, self]
    congr with z; ring
  have cXX : cov[X, X; cub] = cov[F, F; m] := by
    rw [← (hoeffding mX mX lX lX).2, ← (hoeffding mF mF lF lF).2]
    have k s t : cub.real {q | s ≤ X q ∧ t ≤ X q} = m.real {ω | s ≤ F ω ∧ t ≤ F ω} := by
      wlog l : s ≤ t generalizing s t
      · simpa only [and_comm] using this t s (le_of_not_ge l)
      have e {A : Type} {H : A → ℝ} : {a | s ≤ H a ∧ t ≤ H a} = {a | t ≤ H a} := by
        ext a; exact and_iff_right_of_imp l.trans
      rw [e, (L _).1, self, min_eq_right (measureReal_mono fun ω h ↦ l.trans h)]
    simp only [k, (L _).1]
  have key (s : ℝ) : 0 ≤ Var[F; m] - 2 * s * cov[X, Y; cub] + s ^ 2 * ((1 - c) * Var[G; m]) := by
    have := D s (lX.sub (lY.const_mul s)) (lX.sub (lY'.const_mul s))
    rw [covariance_fun_sub_left (Z := fun q ↦ X q - s * Y' q) lX (lY.const_mul s)
      (lX.sub (lY'.const_mul s)),
      covariance_fun_sub_right lX lX (lY'.const_mul s), covariance_fun_sub_right (lY.const_mul s)
      lX (lY'.const_mul s), covariance_const_mul_left, covariance_const_mul_left,
      covariance_const_mul_right, covariance_const_mul_right, cXX, cXY', cYY,
      covariance_comm Y X, covariance_self mF.aemeasurable, covariance_self mG.aemeasurable] at this
    linarith
  have := Real.abs_le_sqrt (sq_le_of_line key)
  rw [mul_comm (1 - c), mul_assoc]
  exact (abs_le.1 this).1.trans cXY

end

/-! ### Theorem 5 -/

/-- Associated traits: two nondecreasing functions of them are never negatively correlated. -/
def Assoc [Preorder Z] (κ : Measure Z) : Prop :=
  ∀ φ ψ : Z → ℝ, Measurable φ → Measurable ψ → Monotone φ → Monotone ψ →
    (∀ z, φ z ∈ Icc 0 1) → (∀ z, ψ z ∈ Icc 0 1) → (∫ z, φ z ∂κ) * ∫ z, ψ z ∂κ ≤ ∫ z, φ z * ψ z ∂κ

/-- One trait is associated. -/
lemma Assoc.one [LinearOrder Z] : Assoc κ := fun φ ψ mφ mψ hφ hψ rφ rψ ↦ by
  have hw : Rule fun (b : Bool) z ↦ cond b (φ z) (ψ z) :=
    ⟨measurable_from_prod_countable_right fun b ↦ by cases b <;> assumption,
      fun b z ↦ by cases b; exacts [(rψ z).1, (rφ z).1],
      fun b z ↦ by cases b; exacts [(rψ z).2, (rφ z).2]⟩
  exact hw.assoc (ν := κ) (fun b ↦ by cases b <;> assumption) true false

/-- Independent traits are associated (Harris's inequality). -/
lemma Assoc.prod [Preorder X] [Preorder Y] (hμ : Assoc μ) (hν : Assoc ν) : Assoc (μ.prod ν) := by
  intro φ ψ mφ mψ hφ hψ rφ rψ
  have R {φ : X × Y → ℝ} (m : Measurable φ) (r : ∀ z, φ z ∈ Icc 0 1) : Rule fun x y ↦ φ (x, y) :=
    ⟨m, fun x y ↦ (r _).1, fun x y ↦ (r _).2⟩
  have A := R mφ rφ; have B := R mψ rψ
  have C := R (mφ.mul mψ) fun z ↦ unitInterval.mul_mem (rφ z) (rψ z)
  have M {φ : X × Y → ℝ} (h : Monotone φ) (R : Rule fun x y ↦ φ (x, y)) :
      Monotone (row ν fun x y ↦ φ (x, y)) := fun a b l ↦
    integral_mono (R.intl a) (R.intl b) fun y ↦ h ⟨l, le_rfl⟩
  have key := hμ _ _ (A.meas_row (ν := ν)) (B.meas_row (ν := ν)) (M hφ A) (M hψ B)
    (fun x ↦ ⟨A.rows.nn x (), A.rows.le x ()⟩) fun x ↦ ⟨B.rows.nn x (), B.rows.le x ()⟩
  rw [integral_prod φ A.int, integral_prod ψ B.int, integral_prod (fun z ↦ φ z * ψ z) C.int]
  exact key.trans (integral_mono (A.l2.integrable_mul B.l2) C.int.integral_prod_left fun x ↦
    hν _ _ A.meas.of_uncurry_left B.meas.of_uncurry_left (fun a b l ↦ hφ ⟨le_rfl, l⟩)
      (fun a b l ↦ hψ ⟨le_rfl, l⟩) (fun y ↦ rφ _) fun y ↦ rψ _)

/-- Here `z` is the vector of all traits and `v z` is the chance of admission. -/
theorem theorem5 [Preorder Z] (hκ : Assoc κ) {v F G : Z → ℝ} (mv : Measurable v) (hv : Monotone v)
    (h0 : ∀ z, 0 ≤ v z) (hβ : ∀ z, v z ≤ β) (β1 : β ≤ 1) (hα : 0 < ∫ z, v z ∂κ)
    (mF : Measurable F) (mG : Measurable G) (hF : Monotone F) (hG : Monotone G)
    (lF : MemLp F 2 (sel κ v)) (lG : MemLp G 2 (sel κ v)) :
    -√((1 - (∫ z, v z ∂κ) / β) * Var[F; sel κ v] * Var[G; sel κ v]) ≤ cov[F, G; sel κ v] := by
  obtain ⟨hP, hI⟩ := sel_law mv h0 hα
  have b {φ : Z → ℝ} (m : Measurable φ) (h : ∀ z, φ z ∈ Icc 0 1) : Integrable φ κ :=
    bdd m fun z ↦ abs_le.2 ⟨by linarith [(h z).1], (h z).2⟩
  have iv := b mv fun z ↦ ⟨h0 z, (hβ z).trans β1⟩
  have αβ : ∫ z, v z ∂κ ≤ β := (integral_mono iv (integrable_const β) hβ).trans_eq (by simp)
  have β0 := hα.trans_le αβ
  refine cov_ge mF mG lF lG (div_pos hα β0) ((div_le_one β0).2 αβ) fun s t ↦ ?_
  have r {A : Set Z} (mA : MeasurableSet A) :
      (sel κ v).real A = (∫ z, v z ∂κ)⁻¹ * ∫ z, A.indicator v z ∂κ := by
    rw [← integral_indicator_one mA, (hI _).1]
    congr with z; by_cases h : z ∈ A <;> simp [h]
  have g {H : Z → ℝ} (mH : Measurable H) (hH : Monotone H) (s : ℝ) :
      let φ := {z | s ≤ H z}.indicator v
      Measurable φ ∧ Monotone φ ∧ ∀ z, φ z ∈ Icc 0 1 := by
    refine ⟨mv.indicator (mH measurableSet_Ici), fun x y l ↦ ?_, fun z ↦
      ⟨indicator_nonneg (fun z _ ↦ h0 z) z, indicator_le' (fun z _ ↦ (hβ z).trans β1) (by simp) z⟩⟩
    by_cases h : s ≤ H x
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h.trans (hH l))]; exact hv l
    · rw [indicator_of_notMem (by exact h)]; exact indicator_nonneg (fun z _ ↦ h0 z) y
  obtain ⟨m1, h1, r1⟩ := g mF hF s; obtain ⟨m2, h2, r2⟩ := g mG hG t
  have mA : MeasurableSet {z | s ≤ F z} := mF measurableSet_Ici
  have mB : MeasurableSet {z | t ≤ G z} := mG measurableSet_Ici
  have mC : MeasurableSet {z | s ≤ F z ∧ t ≤ G z} := by
    convert mA.inter mB using 1; ext z; simp
  have k := (hκ _ _ m1 m2 h1 h2 r1 r2).trans (integral_mono (g := fun z ↦
      β * {z | s ≤ F z ∧ t ≤ G z}.indicator v z)
    (b (m1.mul m2) fun z ↦ unitInterval.mul_mem (r1 z) (r2 z))
    ((iv.indicator mC).const_mul β) fun z ↦ by
      by_cases a : s ≤ F z <;> by_cases b : t ≤ G z <;> simp [a, b]
      exact mul_le_mul_of_nonneg_right (hβ z) (h0 z))
  rw [integral_const_mul] at k
  rw [r mA, r mB, r mC]
  have := mul_le_mul_of_nonneg_left k (inv_nonneg.2 (mul_pos hα β0).le)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · field_simp
  · field_simp
