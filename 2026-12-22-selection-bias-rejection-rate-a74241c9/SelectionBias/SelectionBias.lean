import Mathlib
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

/-! The rates `a(x)`, `b(y)` and `α`, and the law `P` of the admitted. -/
abbrev row (ν : Measure Y) (w : X → Y → ℝ) (x : X) : ℝ := ∫ y, w x y ∂ν
abbrev col (μ : Measure X) (w : X → Y → ℝ) (y : Y) : ℝ := ∫ x, w x y ∂μ
def rate (μ : Measure X) (ν : Measure Y) (w : X → Y → ℝ) : ℝ := ∫ p, w p.1 p.2 ∂μ.prod ν
def law (μ : Measure X) (ν : Measure Y) (w : X → Y → ℝ) : Measure (X × Y) :=
  (μ.prod ν).withDensity fun p ↦ (w p.1 p.2 / rate μ ν w).toNNReal
local notation "α" => rate μ ν w
local notation "P" => law μ ν w
local notation "f₁" => fun p : X × Y ↦ f (Prod.fst p)
local notation "g₂" => fun p : X × Y ↦ g (Prod.snd p)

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
      (Integrable h P → Integrable (fun p ↦ h p * w p.1 p.2) (μ.prod ν)) := by
  have m : Measurable fun p : X × Y ↦ (w p.1 p.2 / α).toNNReal :=
    (hw.meas.div_const _).real_toNNReal
  have n (h : X × Y → ℝ) p : (w p.1 p.2 / α).toNNReal • h p = α⁻¹ * (h p * w p.1 p.2) := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (hw.nn _ _) hα.le), smul_eq_mul]; ring
  have I (h : X × Y → ℝ) : ∫ p, h p ∂P = α⁻¹ * ∫ p, h p * w p.1 p.2 ∂μ.prod ν := by
    simp only [← integral_const_mul, ← n]; exact integral_withDensity_eq_integral_smul m h
  refine ⟨⟨(ENNReal.toReal_eq_one_iff _).1 ?_⟩, fun h ↦ ⟨I h, fun i ↦ ?_⟩⟩
  · have := (I 1).trans ((congrArg _ (by simp [rate])).trans (inv_mul_cancel₀ hα.ne'))
    simpa [measureReal_def] using this
  · have := (integrable_withDensity_iff_integrable_smul m).1 i
    simp only [n] at this; simpa [hα.ne'] using this.const_mul α
end Rule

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

theorem theorem3 (hw : Rule w) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    let p := cov[f, row ν w; μ]; let q := cov[g, col μ w; ν]
    (p * q) ^ 2 ≤ max α (1 - α) * (α * (1 - α) * Var[f; μ] - p ^ 2)
      * (α * (1 - α) * Var[g; ν] - q ^ 2) := by
  intro p q
  rcases le_total (1 / 2) α with h | h
  · rw [max_eq_left (by linarith)]; exact half hw h hf hg
  · have hw' : Rule fun x y ↦ 1 - w x y := ⟨measurable_const.sub hw.meas,
      fun x y ↦ sub_nonneg.2 (hw.le x y), fun x y ↦ sub_le_self _ (hw.nn x y)⟩
    have a : row ν (fun x y ↦ 1 - w x y) = fun x ↦ 1 - row ν w x := funext fun x ↦ by
      simp [row, integral_sub (integrable_const _) (hw.intl x)]
    have b : col μ (fun x y ↦ 1 - w x y) = fun y ↦ 1 - col μ w y := funext fun y ↦ by
      simp [col, integral_sub (integrable_const _) (hw.swap.intl y)]
    have c : rate μ ν (fun x y ↦ 1 - w x y) = 1 - α := by
      simp [rate, integral_sub (integrable_const _) hw.int]
    have := half hw' (by rw [c]; linarith) hf hg
    rw [a, b, c, covariance_const_sub_right (hw.l2.integrable one_le_two),
      covariance_const_sub_right (hw.swap.l2.integrable one_le_two)] at this
    rw [max_eq_right (by linarith)]
    convert this using 1 <;> ring

/-- For `α ≤ 1 / 2`, the rule "`x ∈ G` or `y ∈ H`" attains the bound. -/
theorem theorem3_sharp {G : Set X} {H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H) :
    let w := orRule G H; let f := G.indicator (1 : X → ℝ); let g := H.indicator (1 : Y → ℝ)
    let a := rate μ ν w; let p := cov[f, row ν w; μ]; let q := cov[g, col μ w; ν]
    (p * q) ^ 2 = (1 - a) * (a * (1 - a) * Var[f; μ] - p ^ 2)
      * (a * (1 - a) * Var[g; ν] - q ^ 2) := by
  intro w f g a p q
  have c : col μ w = row μ (orRule H G) := funext fun y ↦ congrArg (integral μ) <| funext fun x ↦ by
    by_cases x ∈ G <;> by_cases y ∈ H <;> simp [w, orRule, *]
  have i : f =ᵐ[μ] fun z ↦ 1 * G.indicator 1 z + 0 := .of_forall fun z ↦ by simp [f]
  have j : g =ᵐ[ν] fun z ↦ 1 * H.indicator 1 z + 0 := .of_forall fun z ↦ by simp [g]
  have hf : AEMeasurable f μ := (measurable_const.indicator hG).aemeasurable
  have hg : AEMeasurable g ν := (measurable_const.indicator hH).aemeasurable
  simp only [p, q, c, a, w, rate_or hG hH, ← covariance_self hf, ← covariance_self hg,
    cov_ind hG hG i i, cov_ind hH hH j j, inter_self, cov_ind hG hG i (.of_forall (row_or
      (ν := ν) hH)), cov_ind hH hH j (.of_forall (row_or (ν := μ) hG))]
  ring
