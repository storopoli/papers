import Mathlib

/-!
# Quantile functions and the bathtub principle

Every probability law on `ℝ` is the image of Lebesgue measure on `(0, 1)` under its quantile
function, and among all ways to admit a share `a` of a population the largest total of `g` is
obtained by admitting the top share `a`.
-/

open MeasureTheory ProbabilityTheory Set

namespace SelectionBias

/-- Lebesgue measure on `(0, 1)`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The quantile function of a law on `ℝ`. -/
noncomputable def quantile (ρ : Measure ℝ) (v : ℝ) : ℝ := sInf {x | v ≤ cdf ρ x}

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
lemma quantile_le_iff {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {x : ℝ} :
    quantile ρ v ≤ x ↔ v ≤ cdf ρ x := by
  set S := {x | v ≤ cdf ρ x}
  have hne : S.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop ρ).eventually (lt_mem_nhds hv.2)).exists
    exact ⟨x, hx.le⟩
  have hbd : BddBelow S := by
    obtain ⟨z, hz⟩ := ((tendsto_cdf_atBot ρ).eventually (gt_mem_nhds hv.1)).exists
    exact ⟨z, fun y hy ↦ le_of_not_gt fun hlt ↦
      absurd (hy.trans (monotone_cdf ρ hlt.le)) (not_le.2 hz)⟩
  constructor
  · intro h
    have hr : ∀ y, x < y → v ≤ cdf ρ y := fun y hy ↦ by
      obtain ⟨s, hs, hsy⟩ := (csInf_lt_iff hbd hne).1 (h.trans_lt hy)
      exact le_trans hs (monotone_cdf ρ hsy.le)
    have hc : Filter.Tendsto (cdf ρ) (nhdsWithin x (Ioi x)) (nhds (cdf ρ x)) :=
      ((cdf ρ).right_continuous x).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun y hy ↦ hr y hy)
  · exact fun h ↦ csInf_le hbd h

omit [IsProbabilityMeasure ρ] in
lemma monotoneOn_quantile : MonotoneOn (quantile ρ) (Ioo 0 1) := fun _ hu _ hv huv ↦
  (quantile_le_iff hu).2 (huv.trans ((quantile_le_iff hv).1 le_rfl))

omit [IsProbabilityMeasure ρ] in
lemma aemeasurable_quantile : AEMeasurable (quantile ρ) unif :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo monotoneOn_quantile

lemma map_quantile : unif.map (quantile ρ) = ρ := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hF0 := cdf_nonneg ρ x
  have hF1 := cdf_le_one ρ x
  rw [Measure.map_apply_of_aemeasurable aemeasurable_quantile measurableSet_Iic, ← ofReal_cdf ρ x]
  have h1 : unif (quantile ρ ⁻¹' Iic x) = unif (Iic (cdf ρ x)) := by
    refine measure_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact quantile_le_iff hv
  rw [h1, unif, Measure.restrict_apply measurableSet_Iic]
  have h2 : volume (Iic (cdf ρ x) ∩ Ioo 0 1) = volume (Ioc 0 (cdf ρ x)) := by
    refine le_antisymm (measure_mono ?_) ?_
    · rintro v ⟨hv, hv'⟩; exact ⟨hv'.1, hv⟩
    calc volume (Ioc 0 (cdf ρ x)) = volume (Ioo 0 (cdf ρ x)) := Ioo_ae_eq_Ioc.symm.measure_eq
      _ ≤ _ := measure_mono (by rintro v ⟨hv, hv'⟩; exact ⟨hv'.le, hv, hv'.trans_le hF1⟩)
  rw [h2, Real.volume_Ioc, sub_zero]

variable {𝒴 : Type*} [MeasurableSpace 𝒴] {ν : Measure 𝒴} [IsProbabilityMeasure ν]

/-- Integrals of functions of `g Y` are integrals over `(0, 1)`. -/
lemma integral_quantile {g : 𝒴 → ℝ} (hg : Measurable g) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ v, φ (quantile (ν.map g) v) ∂unif = ∫ y, φ (g y) ∂ν := by
  rw [← integral_map (aemeasurable_quantile (ρ := ν.map g)) hφ.aestronglyMeasurable, map_quantile,
    integral_map hg.aemeasurable hφ.aestronglyMeasurable]

lemma memLp_quantile {g : 𝒴 → ℝ} (hg : Measurable g) {p : ENNReal} (h : MemLp g p ν) :
    MemLp (quantile (ν.map g)) p unif := by
  have h1 : MemLp id p (ν.map g) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  rw [← map_quantile (ρ := ν.map g)] at h1
  exact (memLp_map_measure_iff aestronglyMeasurable_id aemeasurable_quantile).1 h1

/-- The top share `a` of the population: `v > 1 - a`. -/
lemma integral_top {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∫ v, (if 1 - a < v then (1 : ℝ) else 0) ∂unif = a := by
  have : (fun v : ℝ ↦ (if 1 - a < v then (1 : ℝ) else 0)) = (Ioi (1 - a)).indicator 1 := by
    ext v; simp [indicator]
  rw [this, integral_indicator_one measurableSet_Ioi, unif, measureReal_restrict_apply
    measurableSet_Ioi]
  have : Ioi (1 - a) ∩ Ioo 0 1 = Ioo (1 - a) 1 := by
    ext v; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith [h.1], h.2⟩⟩
  rw [this, Real.volume_real_Ioo_of_le (by linarith)]; ring

/-- **Bathtub principle.** -/
lemma bathtub {g u : 𝒴 → ℝ} (hg : Measurable g) (hgi : Integrable g ν) (hu : Measurable u)
    (h0 : ∀ y, 0 ≤ u y) (h1 : ∀ y, u y ≤ 1) :
    ∫ y, g y * u y ∂ν
      ≤ ∫ v, quantile (ν.map g) v * (if 1 - ∫ y, u y ∂ν < v then 1 else 0) ∂unif := by
  set a := ∫ y, u y ∂ν with ha
  set Q := quantile (ν.map g) with hQ
  have hui : Integrable u ν := .of_bound hu.aestronglyMeasurable 1 <| .of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact h1 y
  have ha0 : 0 ≤ a := integral_nonneg h0
  have ha1 : a ≤ 1 := by simpa using integral_mono hui (integrable_const 1) h1
  have hQi : Integrable Q unif :=
    memLp_one_iff_integrable.1 (memLp_quantile hg (memLp_one_iff_integrable.2 hgi))
  have hEQ : ∫ v, Q v ∂unif = ∫ y, g y ∂ν := integral_quantile hg measurable_id
  rcases ha0.eq_or_lt with h | hpos
  · -- nobody is admitted
    have hu0 : u =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg h0 hui).1 (ha ▸ h.symm)
    have e1 : ∫ y, g y * u y ∂ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu0] with y hy; simp [hy]
    have e2 : ∫ v, Q v * (if 1 - a < v then 1 else 0) ∂unif = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have : ¬ 1 - a < v := by rw [← h]; simpa using hv.2.le
      simp [this]
    rw [e1, e2]
  rcases ha1.eq_or_lt with h | hlt
  · -- everybody is admitted
    have hu1 : (fun y ↦ 1 - u y) =ᵐ[ν] 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.2 (h1 y))
        ((integrable_const 1).sub hui)).1 ?_
      rw [integral_sub (integrable_const 1) hui]; simp [← ha, h]
    have e1 : ∫ y, g y * u y ∂ν = ∫ y, g y ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hu1] with y hy
      have : u y = 1 := by simp only [Pi.zero_apply] at hy; linarith
      simp [this]
    have e2 : ∫ v, Q v * (if 1 - a < v then 1 else 0) ∂unif = ∫ v, Q v ∂unif := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have : 1 - a < v := by rw [h]; simpa using hv.1
      simp [this]
    rw [e1, e2, hEQ]
  · -- the threshold is the `(1 - a)`-quantile
    set c := Q (1 - a) with hc
    have hmem : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hgu : Integrable (fun y ↦ g y * u y) ν := by
      refine hgi.abs.mono' (hg.mul hu).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 y)]
      exact mul_le_of_le_one_right (abs_nonneg _) (h1 y)
    have mI : Measurable fun v : ℝ ↦ (if 1 - a < v then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    have iI : Integrable (fun v : ℝ ↦ (if 1 - a < v then (1 : ℝ) else 0)) unif :=
      .of_bound mI.aestronglyMeasurable 1 (.of_forall fun v ↦ by split_ifs <;> simp)
    have iQI : Integrable (fun v ↦ Q v * (if 1 - a < v then 1 else 0)) unif := by
      refine hQi.abs.mono' (hQi.aestronglyMeasurable.mul mI.aestronglyMeasurable)
        (.of_forall fun v ↦ ?_)
      split_ifs <;> simp
    have eI : ∫ v, (if 1 - a < v then (1 : ℝ) else 0) ∂unif = a := integral_top ha0 ha1
    have s1 : ∫ y, (g y * u y - c * u y) ∂ν ≤ ∫ y, max (g y - c) 0 ∂ν := by
      refine integral_mono (hgu.sub (hui.const_mul c))
        ((hgi.sub (integrable_const c)).pos_part) fun y ↦ ?_
      change g y * u y - c * u y ≤ max (g y - c) 0
      rw [← sub_mul]
      rcases le_total (g y - c) 0 with h | h
      · rw [max_eq_right h]; exact mul_nonpos_of_nonpos_of_nonneg h (h0 y)
      · rw [max_eq_left h]; exact mul_le_of_le_one_right h (h1 y)
    have s2 : ∫ y, max (g y - c) 0 ∂ν = ∫ v, max (Q v - c) 0 ∂unif :=
      (integral_quantile hg (φ := fun t ↦ max (t - c) 0) (by fun_prop)).symm
    have s3 : ∫ v, max (Q v - c) 0 ∂unif
        = ∫ v, (Q v * (if 1 - a < v then 1 else 0) - c * (if 1 - a < v then 1 else 0)) ∂unif := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      split_ifs with h
      · have : c ≤ Q v := monotoneOn_quantile hmem hv h.le
        rw [max_eq_left (by linarith)]; ring
      · have : Q v ≤ c := monotoneOn_quantile hv hmem (not_lt.1 h)
        rw [max_eq_right (by linarith)]; ring
    rw [integral_sub hgu (hui.const_mul c), integral_const_mul, ← ha] at s1
    rw [integral_sub iQI (iI.const_mul c), integral_const_mul, eI] at s3
    linarith

end SelectionBias
