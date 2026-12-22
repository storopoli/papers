import SelectionBias.Sharp

/-!
# When the bound is attained

For a monotone rule, equality in `cov² ≤ (1 - α) Var Var` forces the rule to be
"`x ∈ G` or `y ∈ H`" and the two functions to record nothing but `G` and `H`.
-/

open MeasureTheory ProbabilityTheory Function Set Filter

namespace SelectionBias

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure 𝒳} {ν : Measure 𝒴} {w : 𝒳 → 𝒴 → ℝ}

/-- A function that is not a.e. equal to its mean is below it, and above it, with positive
probability. -/
lemma pos_of_not_const {u : 𝒴 → ℝ} [IsProbabilityMeasure ν] (hu : Integrable u ν)
    (h : ¬ ∀ᵐ y ∂ν, u y = ∫ y, u y ∂ν) :
    ν {y | u y < ∫ y, u y ∂ν} ≠ 0 ∧ ν {y | ∫ y, u y ∂ν < u y} ≠ 0 := by
  set c := ∫ y, u y ∂ν with hc
  have hi : Integrable (fun y ↦ u y - c) ν := hu.sub (integrable_const c)
  have h0 : ∫ y, (u y - c) ∂ν = 0 := by
    rw [integral_sub hu (integrable_const c)]; simp [← hc]
  constructor <;> intro hz <;> apply h
  · have hge : 0 ≤ᵐ[ν] fun y ↦ u y - c := by
      have : ∀ᵐ y ∂ν, ¬ u y < c := measure_eq_zero_iff_ae_notMem.1 hz
      filter_upwards [this] with y hy
      exact sub_nonneg.2 (not_lt.1 hy)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hge hi).1 h0] with y hy
    exact sub_eq_zero.1 hy
  · have hge : 0 ≤ᵐ[ν] fun y ↦ -(u y - c) := by
      have : ∀ᵐ y ∂ν, ¬ c < u y := measure_eq_zero_iff_ae_notMem.1 hz
      filter_upwards [this] with y hy
      simp only [Pi.zero_apply]; linarith [not_lt.1 hy]
    have h1 : ∫ y, -(u y - c) ∂ν = 0 := by rw [integral_neg, h0, neg_zero]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hge hi.neg).1 h1] with y hy
    simp only [Pi.zero_apply] at hy; linarith

/-- Equality in Chebyshev's inequality: two monotone functions of the same variable are
uncorrelated only if one of them is constant. -/
lemma const_of_uncorrelated [LinearOrder 𝒴] [IsProbabilityMeasure ν] {u v : 𝒴 → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hui : Integrable u ν) (hvi : Integrable v ν)
    (huv : Integrable (fun y ↦ u y * v y) ν)
    (h : ∫ y, u y * v y ∂ν = (∫ y, u y ∂ν) * ∫ y, v y ∂ν) :
    (∀ᵐ y ∂ν, u y = ∫ y, u y ∂ν) ∨ ∀ᵐ y ∂ν, v y = ∫ y, v y ∂ν := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨u1, u2⟩ := pos_of_not_const hui hcon.1
  obtain ⟨v1, v2⟩ := pos_of_not_const hvi hcon.2
  set c := ∫ y, u y ∂ν
  set d := ∫ y, v y ∂ν
  obtain ⟨ip, ep⟩ := integral_pair hui hvi huv
  rw [h, sub_self] at ep
  have hae := (integral_eq_zero_iff_of_nonneg (comonotone_nonneg hu hv) ip).1 ep
  have lo : ν ({y | u y < c} ∩ {y | v y < d}) ≠ 0 := by
    have lu : IsLowerSet {y | u y < c} := fun a b hab ha ↦ (hu hab).trans_lt ha
    have lv : IsLowerSet {y | v y < d} := fun a b hab ha ↦ (hv hab).trans_lt ha
    rcases lu.total lv with hs | hs
    · rwa [inter_eq_left.2 hs]
    · rwa [inter_eq_right.2 hs]
  have up : ν ({y | c < u y} ∩ {y | d < v y}) ≠ 0 := by
    have lu : IsUpperSet {y | c < u y} := fun a b hab ha ↦ lt_of_lt_of_le ha (hu hab)
    have lv : IsUpperSet {y | d < v y} := fun a b hab ha ↦ lt_of_lt_of_le ha (hv hab)
    rcases lu.total lv with hs | hs
    · rwa [inter_eq_left.2 hs]
    · rwa [inter_eq_right.2 hs]
  have hprod : (ν.prod ν) (({y | u y < c} ∩ {y | v y < d}) ×ˢ ({y | c < u y} ∩ {y | d < v y})) ≠ 0 := by
    rw [Measure.prod_prod]; exact mul_ne_zero lo up
  apply hprod
  refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.1 hae)
  simp only [mem_prod, mem_inter_iff, mem_ofPred_eq] at hp
  simp only [mem_ofPred_eq, Pi.zero_apply]
  exact (mul_pos_of_neg_of_neg (by linarith [hp.1.1, hp.2.1]) (by linarith [hp.1.2, hp.2.2])).ne'

/-- A property of independent pairs from `N` pins down a single value on `N`. -/
lemma const_on_of_pairs [SFinite μ] {F : 𝒳 → ℝ} {N : Set 𝒳}
    (h : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ N → z.2 ∈ N → F z.1 = F z.2) :
    ∃ c, ∀ᵐ x ∂μ, x ∈ N → F x = c := by
  by_cases hN : ∀ᵐ x ∂μ, x ∉ N
  · exact ⟨0, hN.mono fun x hx hx' ↦ absurd hx' hx⟩
  · have h1 := Measure.ae_ae_of_ae_prod h
    obtain ⟨x, hx, hxN⟩ := (h1.and_frequently (not_eventually.1 hN)).exists
    exact ⟨F x, hx.mono fun x' h' hx' ↦ (h' (not_not.1 hxN) hx').symm⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Equality case, centred form.** -/
theorem equality_core [LinearOrder 𝒴] (hw : Rule w) (hmono : ∀ x, Monotone (w x))
    (hα : 0 < rate μ ν w) (hα1 : rate μ ν w < 1) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 ^ 2 * w p.1 p.2) (μ.prod ν))
    (hG2 : Integrable (fun p : 𝒳 × 𝒴 ↦ G p.2 ^ 2 * w p.1 p.2) (μ.prod ν))
    (hF0 : ∫ p, F p.1 * w p.1 p.2 ∂(μ.prod ν) = 0)
    (hN : 0 < ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν))
    (hV : 0 < ∫ p, G p.2 ^ 2 * w p.1 p.2 ∂(μ.prod ν))
    (heq : (∫ p, F p.1 * G p.2 * w p.1 p.2 ∂(μ.prod ν)) ^ 2
      = (1 - rate μ ν w) * (∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν))
        * ∫ p, G p.2 ^ 2 * w p.1 p.2 ∂(μ.prod ν)) :
    ∃ (A : Set 𝒳) (H : Set 𝒴) (c₁ c₂ d₁ d₂ : ℝ), MeasurableSet A ∧ MeasurableSet H ∧
      IsUpperSet H ∧ (∀ᵐ p ∂(μ.prod ν), w p.1 p.2 = orRule A H p.1 p.2) ∧
      (∀ᵐ x ∂μ, F x = A.indicator 1 x * c₁ + Aᶜ.indicator 1 x * c₂) ∧
      ∀ᵐ y ∂ν, G y = H.indicator 1 y * d₁ + Hᶜ.indicator 1 y * d₂ := by
  have ha : Associated ν w := .of_monotone hw hmono
  set α := rate μ ν w with hαd
  set N := ∫ p, F p.1 ^ 2 * w p.1 p.2 ∂(μ.prod ν) with hNd
  set V := ∫ p, G p.2 ^ 2 * w p.1 p.2 ∂(μ.prod ν) with hVd
  set K := ∫ p, F p.1 * G p.2 * w p.1 p.2 ∂(μ.prod ν) with hKd
  let a : 𝒳 → ℝ := fun x ↦ ∫ y, w x y ∂ν
  let b : 𝒴 → ℝ := fun y ↦ ∫ x, w x y ∂μ
  let m : 𝒴 → ℝ := fun y ↦ ∫ x, F x * w x y ∂μ
  let n : 𝒴 → ℝ := fun y ↦ ∫ x, F x ^ 2 * w x y ∂μ
  have ha0 : ∀ x, 0 ≤ a x := fun x ↦ integral_nonneg (hw.nonneg x)
  have hb0 : ∀ y, 0 ≤ b y := fun y ↦ integral_nonneg fun x ↦ hw.nonneg x y
  have hb1 : ∀ y, b y ≤ 1 := fun y ↦ by
    simpa [b] using integral_mono (hw.integrable_right (μ := μ) y) (integrable_const 1)
      fun x ↦ hw.le_one x y
  have ham : Measurable a := (hw.meas.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  have hbm : Measurable b :=
    (hw.meas.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
  have iFw : Integrable (fun p : 𝒳 × 𝒴 ↦ F p.1 * w p.1 p.2) (μ.prod ν) :=
    integrable_mul_of_sq (hF.comp measurable_fst).aestronglyMeasurable
      hw.meas.aestronglyMeasurable (fun p ↦ hw.nonneg _ _) hw.integrable hF2
  have eα : ∫ x, a x ∂μ = α := (integral_prod _ hw.integrable).symm
  have eα' : ∫ y, b y ∂ν = α := (integral_prod_symm _ hw.integrable).symm
  -- Step 1: every inequality in the proof of the bound is an equality.
  have hK : K ≠ 0 := by
    intro h; rw [h] at heq
    have : 0 < (1 - α) * N * V := by have := sub_pos.2 hα1; positivity
    linarith [heq, zero_pow (two_ne_zero) (M₀ := ℝ)]
  set s := K / V with hs
  have hs0 : s ≠ 0 := div_ne_zero hK hV.ne'
  have hb1' : ∀ᵐ y ∂ν, ∫ x, w x y ∂μ ≤ 1 := .of_forall hb1
  obtain ⟨ir, er⟩ := residual_integral hw hF hG 1 hF2 hG2 s
  have r0 := residual_nonneg (G := G) hw hF hb1' hF2 s
  obtain ⟨ig, eg⟩ := pair_identity hw hF hF2 hF0
  set D := ∫ y, ((∫ x, F x ^ 2 * w x y ∂μ) * (∫ x, w x y ∂μ) - (∫ x, F x * w x y ∂μ) ^ 2) ∂ν
  rw [← hNd, ← hVd, ← hKd, div_one] at er
  rw [← hαd, ← hNd] at eg
  have hquad : s ^ 2 * V - 2 * s * K = -((1 - α) * N) := by
    rw [hs]; field_simp; linarith [heq]
  have g0 : 0 ≤ ∫ z, pairGap ν w F z ∂(μ.prod μ) := integral_nonneg (pairGap_nonneg ha)
  have r0' : 0 ≤ ∫ y, residual μ w F G 1 s y ∂ν := integral_nonneg_of_ae r0
  have hr : ∫ y, residual μ w F G 1 s y ∂ν = 0 := by linarith
  have hg : ∫ z, pairGap ν w F z ∂(μ.prod μ) = 0 := by linarith
  have hrae := (integral_eq_zero_iff_of_nonneg_ae r0 ir).1 hr
  have hgae := (integral_eq_zero_iff_of_nonneg (pairGap_nonneg ha) ig).1 hg
  -- Step 2: at a.e. `y`, `s G b = m`; and if `b ≠ 1`, `F` is constant on the admitted at `y`.
  have hy : ∀ᵐ y ∂ν, s * G y * b y = m y ∧ (b y ≠ 1 → ∀ᵐ x ∂μ, w x y = 0 ∨ F x = m y / b y) := by
    filter_upwards [hrae, sq_moment_le hw hF hF2, hF2.prod_left_ae, iFw.prod_left_ae]
      with y h1 h2 h3 h4
    change m y ^ 2 ≤ n y * b y at h2
    have h1' : s ^ 2 * (G y ^ 2 * b y) + (n y - (n y * b y - m y ^ 2) / 1)
        - 2 * s * (G y * m y) = 0 := h1
    have key : (s * G y * b y - m y) ^ 2 + (1 - b y) * (n y * b y - m y ^ 2) = 0 := by
      have := congrArg (· * b y) h1'
      simp only [zero_mul, div_one] at this
      linarith
    have p1 := sq_nonneg (s * G y * b y - m y)
    have p2 := mul_nonneg (sub_nonneg.2 (hb1 y)) (sub_nonneg.2 h2)
    have k1 : (s * G y * b y - m y) ^ 2 = 0 := by linarith
    have k2 : (1 - b y) * (n y * b y - m y ^ 2) = 0 := by linarith
    refine ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k1), fun hne ↦ ?_⟩
    have k3 : n y * b y = m y ^ 2 :=
      sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_left (sub_ne_zero.2 (Ne.symm hne)))
    rcases (hb0 y).eq_or_lt with hz | hpos
    · have := (integral_eq_zero_iff_of_nonneg (fun x ↦ hw.nonneg x y)
        (hw.integrable_right (μ := μ) y)).1 hz.symm
      filter_upwards [this] with x hx using Or.inl hx
    · set ρ := m y / b y with hρ
      have i5 : Integrable (fun x ↦ (F x - ρ) ^ 2 * w x y) μ := by
        have : (fun x ↦ (F x - ρ) ^ 2 * w x y)
            = fun x ↦ (F x ^ 2 * w x y - 2 * ρ * (F x * w x y)) + ρ ^ 2 * w x y := by ext x; ring
        rw [this]
        exact (h3.sub (h4.const_mul _)).add ((hw.integrable_right y).const_mul _)
      have e5 : ∫ x, (F x - ρ) ^ 2 * w x y ∂μ = 0 := by
        calc _ = ∫ x, ((F x ^ 2 * w x y - 2 * ρ * (F x * w x y)) + ρ ^ 2 * w x y) ∂μ := by
              congr 1; ext x; ring
          _ = (∫ x, (F x ^ 2 * w x y - 2 * ρ * (F x * w x y)) ∂μ) + ∫ x, ρ ^ 2 * w x y ∂μ :=
              integral_add (h3.sub (h4.const_mul _)) ((hw.integrable_right y).const_mul _)
          _ = (n y - ∫ x, 2 * ρ * (F x * w x y) ∂μ) + ∫ x, ρ ^ 2 * w x y ∂μ := by
              congr 1; exact integral_sub h3 (h4.const_mul _)
          _ = n y - 2 * ρ * m y + ρ ^ 2 * b y := by rw [integral_const_mul, integral_const_mul]
          _ = 0 := by
              have : n y = m y ^ 2 / b y := by field_simp; linarith
              rw [this, hρ]; field_simp; ring
      have := (integral_eq_zero_iff_of_nonneg
        (fun x ↦ mul_nonneg (sq_nonneg (F x - ρ)) (hw.nonneg x y)) i5).1 e5
      filter_upwards [this] with x hx
      rcases mul_eq_zero.1 hx with h | h
      · exact Or.inr (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
      · exact Or.inl h
  -- Step 3: sections that do not depend on `y`.
  let Z : Set 𝒳 := {x | ∫ y, (w x y - a x) ^ 2 ∂ν = 0}
  have hZm : MeasurableSet Z := by
    have : Measurable fun x ↦ ∫ y, (w x y - a x) ^ 2 ∂ν :=
      (StronglyMeasurable.integral_prod_right (ν := ν) (f := fun x y ↦ (w x y - a x) ^ 2)
        ((hw.meas.sub (ham.comp measurable_fst)).pow_const 2).stronglyMeasurable).measurable
    exact this (measurableSet_singleton 0)
  have hZ : ∀ x, x ∈ Z ↔ ∀ᵐ y ∂ν, w x y = a x := fun x ↦ by
    have i : Integrable (fun y ↦ (w x y - a x) ^ 2) ν := by
      have h2 : MemLp (w x) 2 ν :=
        .of_bound (hw.meas_left x).aestronglyMeasurable 1 (.of_forall (hw.abs_le_one x))
      exact (h2.sub (memLp_const (a x))).integrable_sq
    change ∫ y, (w x y - a x) ^ 2 ∂ν = 0 ↔ _
    rw [integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _) i]
    exact eventually_congr (.of_forall fun y ↦ by simp [sub_eq_zero])
  have hpairs : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Zᶜ → z.2 ∈ Zᶜ → F z.1 = F z.2 := by
    filter_upwards [hgae] with z hz h1 h2
    by_contra hne
    have hcov : ∫ y, w z.1 y * w z.2 y ∂ν = a z.1 * a z.2 :=
      sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (pow_ne_zero 2 (sub_ne_zero.2 hne)))
    rcases const_of_uncorrelated (hmono z.1) (hmono z.2) (hw.integrable_left _)
      (hw.integrable_left _) (hw.integrable_mul _ _) hcov with h | h
    · exact h1 ((hZ _).2 h)
    · exact h2 ((hZ _).2 h)
  obtain ⟨cN, hcN⟩ := const_on_of_pairs hpairs
  -- Step 4: `F` is not constant on the people who have a chance.
  have eM : ∫ x, F x * a x ∂μ = 0 := by
    rw [← hF0, integral_prod _ iFw]; congr 1; ext x; exact (integral_const_mul (F x) (w x)).symm
  have eN : ∫ x, F x ^ 2 * a x ∂μ = N := by
    rw [hNd, integral_prod _ hF2]; congr 1; ext x
    exact (integral_const_mul (F x ^ 2) (w x)).symm
  have hnc : ∀ c, ¬ ∀ᵐ x ∂μ, a x = 0 ∨ F x = c := fun c hc ↦ by
    have h1 : ∫ x, F x * a x ∂μ = c * α := by
      rw [← eα, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hc] with x hx
      rcases hx with h | h <;> simp [h]
    have hc0 : c = 0 := by
      rw [eM] at h1; exact (mul_eq_zero.1 h1.symm).resolve_right hα.ne'
    have h2 : ∫ x, F x ^ 2 * a x ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc] with x hx
      rcases hx with h | h <;> simp [h, hc0]
    exact hN.ne' (eN ▸ h2)
  have hB : ∃ᶠ y in ae ν, b y ≠ 1 := fun h ↦ by
    have : ∫ y, b y ∂ν = 1 := by
      rw [integral_congr_ae (h.mono fun y hy ↦ not_not.1 hy)]; simp
    exact hα1.ne (eα' ▸ this)
  have hZy : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, x ∈ Z → w x y = a x := by
    have hmeas : MeasurableSet {p : 𝒳 × 𝒴 | p.1 ∈ Z → w p.1 p.2 = a p.1} := by
      have : {p : 𝒳 × 𝒴 | p.1 ∈ Z → w p.1 p.2 = a p.1}
          = (Prod.fst ⁻¹' Z)ᶜ ∪ {p | uncurry w p = a p.1} := by
        ext p; simp [imp_iff_not_or, uncurry]
      rw [this]
      exact (measurable_fst hZm).compl.union
        (measurableSet_eq_fun hw.meas (ham.comp measurable_fst))
    refine (Measure.ae_ae_comm hmeas).1 (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Z
    · exact ((hZ x).1 hx).mono fun y hy _ ↦ hy
    · exact .of_forall fun y h ↦ absurd h hx
  obtain ⟨y₀, hne₀, ⟨-, h₀⟩, h₀'⟩ := (hB.and_eventually (hy.and hZy)).exists
  set ρ := m y₀ / b y₀
  have hcZ : ∀ᵐ x ∂μ, x ∈ Z → a x = 0 ∨ F x = ρ := by
    filter_upwards [h₀ hne₀, h₀'] with x hx hx' hxZ
    rwa [hx' hxZ] at hx
  have hcne : cN ≠ ρ := fun h ↦ hnc ρ <| by
    filter_upwards [hcN, hcZ] with x h1 h2
    by_cases hx : x ∈ Z
    · exact h2 hx
    · exact Or.inr ((h1 hx).trans h)
  have hZpos : ∃ᶠ x in ae μ, x ∈ Z ∧ a x ≠ 0 := fun h ↦ hnc cN <| by
    filter_upwards [h, hcN] with x h1 h2
    by_cases hx : x ∈ Z
    · exact Or.inl (not_not.1 fun h' ↦ h1 ⟨hx, h'⟩)
    · exact Or.inr (h2 hx)
  have hNpos : ∃ᶠ x in ae μ, x ∉ Z := fun h ↦ hnc ρ <| by
    filter_upwards [h, hcZ] with x h1 h2 using h2 (not_not.1 h1)
  -- Step 5: the columns of the rule.
  have hlow : ∀ᵐ y ∂ν, b y ≠ 1 →
      b y ≠ 0 ∧ m y / b y = ρ ∧ ∀ᵐ x ∂μ, x ∉ Z → w x y = 0 := by
    filter_upwards [hy, hZy] with y h1 h2 hne
    have h3 := h1.2 hne
    obtain ⟨x, ⟨hxZ, hxa⟩, e1, e2, e3⟩ := (hZpos.and_eventually (h2.and (h3.and hcZ))).exists
    have hwx : w x y ≠ 0 := by rw [e1 hxZ]; exact hxa
    have hρ : m y / b y = ρ := by
      rw [← e2.resolve_left hwx, (e3 hxZ).resolve_left hxa]
    refine ⟨fun hz ↦ ?_, hρ, ?_⟩
    · have h4 := (integral_eq_zero_iff_of_nonneg (fun x ↦ hw.nonneg x y)
        (hw.integrable_right (μ := μ) y)).1 hz
      obtain ⟨x', ⟨hxZ', hxa'⟩, e1', e4⟩ := (hZpos.and_eventually (h2.and h4)).exists
      exact hxa' ((e1' hxZ').symm.trans e4)
    · filter_upwards [h3, hcN] with x' e1 e2 hx
      exact e1.resolve_right fun h ↦ hcne (by rw [← e2 hx, h, hρ])
  have hhigh : ∀ y, b y = 1 → ∀ᵐ x ∂μ, w x y = 1 := fun y h ↦ by
    have h1 : ∫ x, (1 - w x y) ∂μ = 0 := by
      rw [integral_sub (integrable_const 1) (hw.integrable_right y)]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      exact sub_eq_zero.2 h.symm
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.2 (hw.le_one x y))
      ((integrable_const 1).sub (hw.integrable_right y))).1 h1] with x hx
    exact (sub_eq_zero.1 hx).symm
  have hHpos : ∃ᶠ y in ae ν, b y = 1 := fun h ↦ by
    have h1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, x ∉ Z → w x y = 0 := by
      filter_upwards [h, hlow] with y h1 h2 using (h2 h1).2.2
    have hmeas : MeasurableSet {p : 𝒳 × 𝒴 | p.1 ∉ Z → w p.1 p.2 = 0} := by
      have : {p : 𝒳 × 𝒴 | p.1 ∉ Z → w p.1 p.2 = 0} = (Prod.fst ⁻¹' Z) ∪ {p | uncurry w p = 0} := by
        ext p; simp [imp_iff_not_or, uncurry]
      rw [this]
      exact (measurable_fst hZm).union (hw.meas (measurableSet_singleton 0))
    obtain ⟨x, hx, hx'⟩ := (hNpos.and_eventually ((Measure.ae_ae_comm hmeas).2 h1)).exists
    have h0 : ∀ᵐ y ∂ν, w x y = 0 := hx'.mono fun y hy ↦ hy hx
    have hax : a x = 0 := integral_eq_zero_of_ae h0
    exact hx ((hZ x).2 (h0.mono fun y hy ↦ hy.trans hax.symm))
  have ha1 : ∀ᵐ x ∂μ, x ∈ Z → a x = 1 := by
    obtain ⟨y, h1, h3⟩ := (hHpos.and_eventually hZy).exists
    filter_upwards [hhigh y h1, h3] with x e1 e2 hx
    rw [← e2 hx, e1]
  -- Step 6: read off the answer.
  have hHm : MeasurableSet {y | b y = 1} := hbm (measurableSet_singleton 1)
  refine ⟨Z, {y | b y = 1}, ρ, cN, (∫ x, F x ∂μ) / s, ρ / s, hZm, hHm, ?_, ?_, ?_, ?_⟩
  · intro y y' hyy' h
    refine le_antisymm (hb1 y') ((le_of_eq (Eq.symm h)).trans ?_)
    exact integral_mono (hw.integrable_right y) (hw.integrable_right y') fun x ↦ hmono x hyy'
  · have h1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, w x y = orRule Z {y | b y = 1} x y := by
      filter_upwards [hlow, hZy] with y e2 e3
      by_cases hb : b y = 1
      · filter_upwards [hhigh y hb] with x hx
        rw [hx]; simp [orRule, hb]
      · filter_upwards [(e2 hb).2.2, e3, ha1] with x h1 h2 h3
        by_cases hx : x ∈ Z
        · rw [h2 hx, h3 hx]; simp [orRule, hx]
        · rw [h1 hx]; simp [orRule, hx, hb]
    have hmeas : MeasurableSet {p : 𝒳 × 𝒴 | w p.1 p.2 = orRule Z {y | b y = 1} p.1 p.2} :=
      measurableSet_eq_fun hw.meas (rule_orRule hZm hHm).meas
    exact (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 h1)
  · filter_upwards [hcN, hcZ, ha1] with x h1 h2 h3
    by_cases hx : x ∈ Z
    · have : F x = ρ := (h2 hx).resolve_left (by rw [h3 hx]; exact one_ne_zero)
      simp [hx, this]
    · simp [hx, h1 hx]
  · filter_upwards [hy, hlow] with y h1 h2
    by_cases hb : b y = 1
    · have hm : m y = ∫ x, F x ∂μ :=
        integral_congr_ae ((hhigh y hb).mono fun x hx ↦ by simp [hx])
      have := h1.1
      rw [hb, mul_one, hm] at this
      simp only [mem_ofPred_eq, hb, indicator_of_mem, Pi.one_apply, one_mul, mem_compl_iff,
        not_true_eq_false, not_false_eq_true, indicator_of_notMem, zero_mul, add_zero]
      field_simp; linarith
    · obtain ⟨hb0', hρ, -⟩ := h2 hb
      have h3 : s * G y = ρ := by rw [← hρ, ← h1.1]; field_simp
      simp only [mem_ofPred_eq, hb, indicator_of_mem, Pi.one_apply, one_mul, mem_compl_iff,
        not_false_eq_true, indicator_of_notMem, zero_mul, zero_add]
      field_simp; linarith

/-- Covariance does not see changes on a null set. -/
lemma cov_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The law of the admitted only depends on the rule up to null sets. -/
lemma admitted_congr {w' : 𝒳 → 𝒴 → ℝ} (h : ∀ᵐ p ∂(μ.prod ν), w p.1 p.2 = w' p.1 p.2) :
    rate μ ν w = rate μ ν w' ∧ admitted μ ν w = admitted μ ν w' := by
  have h1 : rate μ ν w = rate μ ν w' := integral_congr_ae h
  refine ⟨h1, ?_⟩
  rw [admitted, admitted, h1]
  congr 1
  exact withDensity_congr_ae (h.mono fun p hp ↦ by simp only [hp])

/-- **Theorem 2, equality case.** For a monotone rule and nonconstant `f X`, `g Y`, the bound is
attained if and only if the rule is "`x ∈ A` or `y ∈ H`" for an upper set `H`, `f` records only
whether `x ∈ A`, and `g` records only whether `y ∈ H` (all up to null sets). -/
theorem cov_sq_eq_iff [LinearOrder 𝒴] (hw : Rule w) (hmono : ∀ x, Monotone (w x))
    (hα : 0 < rate μ ν w) (hα1 : rate μ ν w < 1) {f : 𝒳 → ℝ} {g : 𝒴 → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp (fun p : 𝒳 × 𝒴 ↦ f p.1) 2 (admitted μ ν w))
    (hg2 : MemLp (fun p : 𝒳 × 𝒴 ↦ g p.2) 2 (admitted μ ν w))
    (hVf : 0 < Var[fun p ↦ f p.1; admitted μ ν w])
    (hVg : 0 < Var[fun p ↦ g p.2; admitted μ ν w]) :
    cov[fun p ↦ f p.1, fun p ↦ g p.2; admitted μ ν w] ^ 2
        = (1 - rate μ ν w) * Var[fun p ↦ f p.1; admitted μ ν w]
          * Var[fun p ↦ g p.2; admitted μ ν w] ↔
      ∃ (A : Set 𝒳) (H : Set 𝒴) (c₁ c₂ d₁ d₂ : ℝ), MeasurableSet A ∧ MeasurableSet H ∧
        IsUpperSet H ∧ (∀ᵐ p ∂(μ.prod ν), w p.1 p.2 = orRule A H p.1 p.2) ∧
        (∀ᵐ x ∂μ, f x = A.indicator 1 x * c₁ + Aᶜ.indicator 1 x * c₂) ∧
        ∀ᵐ y ∂ν, g y = H.indicator 1 y * d₁ + Hᶜ.indicator 1 y * d₂ := by
  have := isProbabilityMeasure_admitted (μ := μ) (ν := ν) hw hα
  constructor
  · intro heq
    obtain ⟨cf, hcf⟩ : ∃ c, ∫ p, f p.1 ∂(admitted μ ν w) = c := ⟨_, rfl⟩
    obtain ⟨cg, hcg⟩ : ∃ c, ∫ p, g p.2 ∂(admitted μ ν w) = c := ⟨_, rfl⟩
    have hF2 : Integrable (fun p : 𝒳 × 𝒴 ↦ (f p.1 - cf) ^ 2 * w p.1 p.2) (μ.prod ν) :=
      (integrable_admitted_iff hw hα).1 (hf2.sub (memLp_const cf)).integrable_sq
    have hG2 : Integrable (fun p : 𝒳 × 𝒴 ↦ (g p.2 - cg) ^ 2 * w p.1 p.2) (μ.prod ν) :=
      (integrable_admitted_iff hw hα).1 (hg2.sub (memLp_const cg)).integrable_sq
    have hF0 : ∫ p : 𝒳 × 𝒴, (f p.1 - cf) * w p.1 p.2 ∂(μ.prod ν) = 0 := by
      have h0 : ∫ p : 𝒳 × 𝒴, (f p.1 - cf) ∂(admitted μ ν w) = 0 := by
        rw [integral_sub (hf2.integrable (by norm_num)) (integrable_const _), hcf]; simp
      rw [integral_admitted hw] at h0
      exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hα.ne')
    have eC : cov[fun p ↦ f p.1, fun p ↦ g p.2; admitted μ ν w]
        = (rate μ ν w)⁻¹
          * ∫ p : 𝒳 × 𝒴, (f p.1 - cf) * (g p.2 - cg) * w p.1 p.2 ∂(μ.prod ν) := by
      rw [covariance, hcf, hcg]; exact integral_admitted hw fun p ↦ (f p.1 - cf) * (g p.2 - cg)
    have eF : Var[fun p ↦ f p.1; admitted μ ν w]
        = (rate μ ν w)⁻¹ * ∫ p : 𝒳 × 𝒴, (f p.1 - cf) ^ 2 * w p.1 p.2 ∂(μ.prod ν) := by
      rw [variance_eq_integral hf2.aemeasurable, hcf]
      exact integral_admitted hw fun p ↦ (f p.1 - cf) ^ 2
    have eG : Var[fun p ↦ g p.2; admitted μ ν w]
        = (rate μ ν w)⁻¹ * ∫ p : 𝒳 × 𝒴, (g p.2 - cg) ^ 2 * w p.1 p.2 ∂(μ.prod ν) := by
      rw [variance_eq_integral hg2.aemeasurable, hcg]
      exact integral_admitted hw fun p ↦ (g p.2 - cg) ^ 2
    rw [eF] at hVf
    rw [eG] at hVg
    rw [eC, eF, eG] at heq
    have hi : 0 < (rate μ ν w)⁻¹ := inv_pos.2 hα
    have heq' : (∫ p : 𝒳 × 𝒴, (f p.1 - cf) * (g p.2 - cg) * w p.1 p.2 ∂(μ.prod ν)) ^ 2
        = (1 - rate μ ν w) * (∫ p : 𝒳 × 𝒴, (f p.1 - cf) ^ 2 * w p.1 p.2 ∂(μ.prod ν))
          * ∫ p : 𝒳 × 𝒴, (g p.2 - cg) ^ 2 * w p.1 p.2 ∂(μ.prod ν) := by
      have h2 : ((rate μ ν w)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hi.ne'
      apply mul_left_cancel₀ h2
      linarith
    obtain ⟨A, H, c₁, c₂, d₁, d₂, hA, hH, hup, h1, h2, h3⟩ := equality_core hw hmono hα hα1
      (hf.sub_const cf) (hg.sub_const cg) hF2 hG2 hF0 (pos_of_mul_pos_right hVf hi.le)
      (pos_of_mul_pos_right hVg hi.le) heq'
    refine ⟨A, H, c₁ + cf, c₂ + cf, d₁ + cg, d₂ + cg, hA, hH, hup, h1, ?_, ?_⟩
    · filter_upwards [h2] with x hx
      by_cases h : x ∈ A <;> simp [h] at hx ⊢ <;> linarith
    · filter_upwards [h3] with y hy
      by_cases h : y ∈ H <;> simp [h] at hy ⊢ <;> linarith
  · rintro ⟨A, H, c₁, c₂, d₁, d₂, hA, hH, -, h1, h2, h3⟩
    obtain ⟨e1, e2⟩ := admitted_congr h1
    rw [e2] at this hf2 hg2 ⊢
    rw [e1] at hα ⊢
    have hac : admitted μ ν (orRule A H) ≪ μ.prod ν :=
      (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
    have f1 : (fun p : 𝒳 × 𝒴 ↦ f p.1) =ᵐ[admitted μ ν (orRule A H)]
        fun p ↦ c₂ + (c₁ - c₂) * A.indicator 1 p.1 := by
      refine hac.ae_le ((Measure.quasiMeasurePreserving_fst.ae h2).mono fun p hp ↦ ?_)
      simp only [hp]; by_cases h : p.1 ∈ A <;> simp [h]
    have g1 : (fun p : 𝒳 × 𝒴 ↦ g p.2) =ᵐ[admitted μ ν (orRule A H)]
        fun p ↦ d₂ + (d₁ - d₂) * H.indicator 1 p.2 := by
      refine hac.ae_le ((Measure.quasiMeasurePreserving_snd.ae h3).mono fun p hp ↦ ?_)
      simp only [hp]; by_cases h : p.2 ∈ H <;> simp [h]
    have iA : Integrable (fun p : 𝒳 × 𝒴 ↦ A.indicator (1 : 𝒳 → ℝ) p.1)
        (admitted μ ν (orRule A H)) :=
      .of_bound ((measurable_one.indicator hA).comp measurable_fst).aestronglyMeasurable 1
        (.of_forall fun p ↦ by by_cases h : p.1 ∈ A <;> simp [h])
    have iH : Integrable (fun p : 𝒳 × 𝒴 ↦ H.indicator (1 : 𝒴 → ℝ) p.2)
        (admitted μ ν (orRule A H)) :=
      .of_bound ((measurable_one.indicator hH).comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun p ↦ by by_cases h : p.2 ∈ H <;> simp [h])
    have k := congrArg (· ^ 2) (cov_orRule (μ := μ) (ν := ν) hA hH hα)
    rw [neg_mul, neg_sq, mul_pow, Real.sq_sqrt (sub_nonneg.2 (rule_orRule hA hH).rate_le_one),
      Real.sq_sqrt (mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _))] at k
    rw [cov_congr f1 g1, variance_congr f1, variance_congr g1,
      covariance_const_add_left (iA.const_mul _), covariance_const_add_right (iH.const_mul _),
      covariance_const_mul_left, covariance_const_mul_right,
      variance_const_add (iA.const_mul _).aestronglyMeasurable,
      variance_const_add (iH.const_mul _).aestronglyMeasurable,
      variance_const_mul, variance_const_mul]
    linear_combination (c₁ - c₂) ^ 2 * (d₁ - d₂) ^ 2 * k

end SelectionBias
