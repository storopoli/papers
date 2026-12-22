import SelectionBias.Main

/-!
# Several traits at once

The theorems ask that any two sections `w x`, `w x'` be nonnegatively correlated. For one real
trait this is Chebyshev's association inequality. Here is the version for a vector of independent
traits (Harris's inequality), by induction on the number of traits.
-/

open MeasureTheory Set

namespace SelectionBias

variable {𝒳 𝒴 𝒴' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒴']

/-- Increasing functions with values in `[0, 1]` are nonnegatively correlated under `ν`. -/
def PosAssoc [Preorder 𝒴] (ν : Measure 𝒴) : Prop :=
  ∀ u v : 𝒴 → ℝ, Measurable u → Measurable v → Monotone u → Monotone v →
    (∀ y, u y ∈ Icc (0 : ℝ) 1) → (∀ y, v y ∈ Icc (0 : ℝ) 1) →
    (∫ y, u y ∂ν) * (∫ y, v y ∂ν) ≤ ∫ y, u y * v y ∂ν

/-- One trait with values in a linear order. -/
lemma PosAssoc.of_linearOrder [LinearOrder 𝒴] (ν : Measure 𝒴) [IsProbabilityMeasure ν] :
    PosAssoc ν := by
  intro u v hu hv mu mv u1 v1
  have key := Associated.of_monotone (𝒳 := Bool) (ν := ν) (w := fun b ↦ if b then u else v)
    { meas := measurable_from_prod_countable_right fun b ↦ by cases b <;> simpa
      nonneg := fun b y ↦ by cases b <;> simp [(u1 y).1, (v1 y).1]
      le_one := fun b y ↦ by cases b <;> simp [(u1 y).2, (v1 y).2] }
    (fun b ↦ by cases b <;> simpa)
  simpa using key true false

lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {u : Ω → ℝ} (hu : Measurable u) (h : ∀ y, u y ∈ Icc (0 : ℝ) 1) : Integrable u P :=
  .of_bound hu.aestronglyMeasurable 1 (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h y).1]; exact (h y).2)

lemma mul_le_one' {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ≤ 1 := by
  nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- Adding an independent trait. -/
lemma PosAssoc.prod [Preorder 𝒴] [Preorder 𝒴'] {ν : Measure 𝒴} {ν' : Measure 𝒴'}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (h : PosAssoc ν) (h' : PosAssoc ν') :
    PosAssoc (ν.prod ν') := by
  intro u v hu hv mu mv u1 v1
  have iu := integrable_of_mem_Icc (P := ν.prod ν') hu u1
  have iv := integrable_of_mem_Icc (P := ν.prod ν') hv v1
  have uv1 : ∀ p, u p * v p ∈ Icc (0 : ℝ) 1 := fun p ↦
    ⟨mul_nonneg (u1 p).1 (v1 p).1, mul_le_one' (u1 p) (v1 p)⟩
  have iuv : Integrable (fun p ↦ u p * v p) (ν.prod ν') := integrable_of_mem_Icc (hu.mul hv) uv1
  have sec : ∀ {g : 𝒴 × 𝒴' → ℝ}, Measurable g → Monotone g → (∀ p, g p ∈ Icc (0 : ℝ) 1) →
      Measurable (fun y ↦ ∫ z, g (y, z) ∂ν') ∧ Monotone (fun y ↦ ∫ z, g (y, z) ∂ν') ∧
        ∀ y, ∫ z, g (y, z) ∂ν' ∈ Icc (0 : ℝ) 1 := fun {g} hg mg g1 ↦ by
    have i : ∀ y, Integrable (fun z ↦ g (y, z)) ν' := fun y ↦
      integrable_of_mem_Icc (hg.comp measurable_prodMk_left) fun z ↦ g1 (y, z)
    refine ⟨hg.stronglyMeasurable.integral_prod_right'.measurable, fun a b hab ↦
      integral_mono (i a) (i b) fun z ↦ mg ⟨hab, le_rfl⟩, fun y ↦
      ⟨integral_nonneg fun z ↦ (g1 _).1, ?_⟩⟩
    simpa using integral_mono (i y) (integrable_const (1 : ℝ)) fun z ↦ (g1 (y, z)).2
  obtain ⟨a1, a2, a3⟩ := sec hu mu u1
  obtain ⟨b1, b2, b3⟩ := sec hv mv v1
  rw [integral_prod _ iu, integral_prod _ iv, integral_prod _ iuv]
  refine (h _ _ a1 b1 a2 b2 a3 b3).trans (integral_mono
    (integrable_of_mem_Icc (a1.mul b1) fun y ↦
      ⟨mul_nonneg (a3 y).1 (b3 y).1, mul_le_one' (a3 y) (b3 y)⟩)
    iuv.integral_prod_left fun y ↦ ?_)
  exact h' _ _ (hu.comp measurable_prodMk_left) (hv.comp measurable_prodMk_left)
    (fun a b hab ↦ mu ⟨le_rfl, hab⟩) (fun a b hab ↦ mv ⟨le_rfl, hab⟩)
    (fun z ↦ u1 (y, z)) fun z ↦ v1 (y, z)

/-- A monotone rule satisfies the hypothesis of Theorem 1 whenever `ν` is positively
associated. -/
lemma PosAssoc.associated [Preorder 𝒴] {ν : Measure 𝒴} (h : PosAssoc ν) {w : 𝒳 → 𝒴 → ℝ}
    (hw : Rule w) (hmono : ∀ x, Monotone (w x)) : Associated ν w := fun x x' ↦
  h _ _ (hw.meas_left x) (hw.meas_left x') (hmono x) (hmono x')
    (fun y ↦ ⟨hw.nonneg x y, hw.le_one x y⟩) fun y ↦ ⟨hw.nonneg x' y, hw.le_one x' y⟩

/-- Any finite number of independent real traits. -/
theorem posAssoc_pi : ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)],
    PosAssoc (Measure.pi ν)
  | 0, ν, _ => fun u v _ _ _ _ _ _ ↦ by
    have e : ∀ g : (Fin 0 → ℝ) → ℝ, ∫ y, g y ∂(Measure.pi ν) = g default := fun g ↦ by
      rw [integral_unique, probReal_univ, one_smul]; exact congrArg g (Subsingleton.elim _ _)
    rw [e, e, e]
  | n + 1, ν, _ => fun u v hu hv mu mv u1 v1 ↦ by
    have e := (measurePreserving_piFinSuccAbove ν 0).symm
    have ih := (PosAssoc.of_linearOrder (ν 0)).prod (posAssoc_pi n fun j ↦ ν (Fin.succAbove 0 j))
    have mono : Monotone (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm := by
      intro a b hab
      exact (Fin.insertNthOrderIso (fun _ : Fin (n + 1) ↦ ℝ) 0).monotone hab
    rw [← e.integral_comp', ← e.integral_comp', ← e.integral_comp']
    exact ih _ _ (hu.comp (MeasurableEquiv.measurable _)) (hv.comp (MeasurableEquiv.measurable _))
      (mu.comp mono) (mv.comp mono) (fun _ ↦ u1 _) fun _ ↦ v1 _

end SelectionBias
