import RandomBalls.Geometry

/-!
# Random balls

Let `X : ι → Ω → E` be exchangeable random points in a separable real normed space.
The balls on `X i X j` and `X k X l` are disjoint with probability at most `1/3` and nested with
probability at most `1/3`. On the line, for points that are almost surely distinct, both
probabilities, and that of a crossing, are exactly `1/3`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RandomBalls

/-- A law on `ι → E` is exchangeable if permuting the coordinates does not change it. -/
def ExchangeableLaw {ι E : Type*} [MeasurableSpace E] (μ : Measure (ι → E)) : Prop :=
  ∀ σ : Equiv.Perm ι, μ.map (fun x => x ∘ σ) = μ

/-- The random points `X i` are exchangeable under `P`. -/
def Exchangeable {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (X : ι → Ω → E)
    (P : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm ι, P.map (fun ω i => X (σ i) ω) = P.map (fun ω i => X i ω)

section General

variable {ι E : Type*} [MeasurableSpace E]

lemma measurable_comp_perm (σ : Equiv.Perm ι) : Measurable (fun x : ι → E => x ∘ σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

/-- The three pairings of four points, as permutations: `01|23`, `02|13`, `03|21`. -/
def pairing : Fin 3 → Equiv.Perm (Fin 4) := ![1, Equiv.swap 1 2, Equiv.swap 1 3]

variable {μ : Measure (Fin 4 → E)}

lemma ExchangeableLaw.measure_pairing (hμ : ExchangeableLaw μ) {A : Set (Fin 4 → E)}
    (hA : MeasurableSet A) (i : Fin 3) :
    μ ((fun x => x ∘ pairing i) ⁻¹' A) = μ A := by
  conv_rhs => rw [← hμ (pairing i)]
  rw [Measure.map_apply (measurable_comp_perm _) hA]

/-- An event that at most one pairing can satisfy has probability at most `1/3`. -/
lemma measure_le_third [IsProbabilityMeasure μ] (hμ : ExchangeableLaw μ) {A : Set (Fin 4 → E)}
    (hA : MeasurableSet A)
    (hd : ∀ x i j, i ≠ j → x ∘ pairing i ∈ A → x ∘ pairing j ∉ A) : μ A ≤ 1 / 3 := by
  have hsum : ∑ i, μ ((fun x => x ∘ pairing i) ⁻¹' A) ≤ 1 := by
    rw [← measure_biUnion_finset, ← measure_univ (μ := μ)]
    · exact measure_mono (subset_univ _)
    · intro i _ j _ hij
      exact Set.disjoint_left.2 fun x hx => hd x i j hij hx
    · exact fun i _ => measurable_comp_perm _ hA
  simp only [hμ.measure_pairing hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact_mod_cast hsum

/-- An event that almost surely exactly one pairing satisfies has probability `1/3`. -/
lemma measure_eq_third [IsProbabilityMeasure μ] (hμ : ExchangeableLaw μ) {A : Set (Fin 4 → E)}
    (hA : MeasurableSet A)
    (hd : ∀ x i j, i ≠ j → x ∘ pairing i ∈ A → x ∘ pairing j ∉ A)
    (hc : ∀ᵐ x ∂μ, ∃ i, x ∘ pairing i ∈ A) : μ A = 1 / 3 := by
  have hsum : ∑ i, μ ((fun x => x ∘ pairing i) ⁻¹' A) = 1 := by
    rw [← measure_biUnion_finset]
    · rw [prob_compl_eq_zero_iff (Finset.measurableSet_biUnion _
        fun i _ => measurable_comp_perm _ hA) |>.1]
      rw [← mem_ae_iff]
      filter_upwards [hc] with x hx
      simpa using hx
    · intro i _ j _ hij
      exact Set.disjoint_left.2 fun x hx => hd x i j hij hx
    · exact fun i _ => measurable_comp_perm _ hA
  simp only [hμ.measure_pairing hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [ENNReal.eq_div_iff (by simp) (by simp)]
  exact_mod_cast hsum

end General

section Balls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The balls on `x₀x₁` and `x₂x₃` are disjoint. -/
def apartSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (Fin 4 → E) :=
  {x | Apart (x 0) (x 1) (x 2) (x 3)}

/-- One of the balls on `x₀x₁` and `x₂x₃` lies inside the other. -/
def nestedSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (Fin 4 → E) :=
  {x | Nested (x 0) (x 1) (x 2) (x 3)}

/-- The balls on `x₀x₁` and `x₂x₃` cross. -/
def crossingSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (Fin 4 → E) :=
  {x | Crossing (x 0) (x 1) (x 2) (x 3)}

lemma apart_swap (a b c d : E) : Apart a d c b ↔ Apart a d b c := by
  rw [apart_iff, apart_iff, gap_perm, norm_sub_rev c b]

lemma nested_swap [Nontrivial E] (a b c d : E) : Nested a d c b ↔ Nested a d b c := by
  rw [nested_iff, nested_iff, gap_perm, norm_sub_rev c b]

lemma apart_pairing (x : Fin 4 → E) (i j : Fin 3) (hij : i ≠ j)
    (hi : x ∘ pairing i ∈ apartSet E) : x ∘ pairing j ∉ apartSet E := by
  obtain ⟨p, q, r⟩ := at_most_one_apart (x 0) (x 1) (x 2) (x 3)
  have e := apart_swap (x 0) (x 1) (x 2) (x 3)
  fin_cases i <;> fin_cases j <;>
    simp_all [pairing, apartSet, Equiv.swap_apply_def]

lemma nested_pairing [Nontrivial E] (x : Fin 4 → E) (i j : Fin 3) (hij : i ≠ j)
    (hi : x ∘ pairing i ∈ nestedSet E) : x ∘ pairing j ∉ nestedSet E := by
  obtain ⟨p, q, r⟩ := at_most_one_nested (x 0) (x 1) (x 2) (x 3)
  have e := nested_swap (x 0) (x 1) (x 2) (x 3)
  fin_cases i <;> fin_cases j <;>
    simp_all [pairing, nestedSet, Equiv.swap_apply_def]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma measurableSet_apartSet : MeasurableSet (apartSet E) := by
  simp only [apartSet, apart_iff, gap]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma measurableSet_nestedSet [Nontrivial E] : MeasurableSet (nestedSet E) := by
  simp only [nestedSet, nested_iff, gap]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma crossingSet_eq : crossingSet E = (apartSet E)ᶜ ∩ (nestedSet E)ᶜ := rfl

lemma measurableSet_crossingSet [Nontrivial E] : MeasurableSet (crossingSet E) :=
  measurableSet_apartSet.compl.inter measurableSet_nestedSet.compl

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma apart_not_nested [Nontrivial E] {a b c d : E} (h : Apart a b c d) : ¬ Nested a b c d := by
  rw [apart_iff] at h
  rw [nested_iff, not_lt]
  refine le_trans ?_ h.le
  rw [abs_le]
  constructor <;> linarith [norm_nonneg (a - b), norm_nonneg (c - d)]

variable {μ : Measure (Fin 4 → E)} [IsProbabilityMeasure μ]

theorem law_apart_le (hμ : ExchangeableLaw μ) : μ (apartSet E) ≤ 1 / 3 :=
  measure_le_third hμ measurableSet_apartSet apart_pairing

theorem law_nested_le [Nontrivial E] (hμ : ExchangeableLaw μ) : μ (nestedSet E) ≤ 1 / 3 :=
  measure_le_third hμ measurableSet_nestedSet nested_pairing

lemma law_crossing_add [Nontrivial E] :
    μ (crossingSet E) + (μ (apartSet E) + μ (nestedSet E)) = 1 := by
  have h : crossingSet E = (apartSet E ∪ nestedSet E)ᶜ := by rw [crossingSet_eq, compl_union]
  rw [← measure_union (Set.disjoint_left.2 fun x hx => apart_not_nested hx)
    measurableSet_nestedSet, h, add_comm]
  exact prob_add_prob_compl (measurableSet_apartSet.union measurableSet_nestedSet)

lemma third_add_third : (1 / 3 + 1 / 3 : ℝ≥0∞) = 2 / 3 := by
  rw [← ENNReal.add_div]; norm_num

lemma third_add_two_thirds : (1 / 3 + 2 / 3 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.add_div]; norm_num
  exact ENNReal.div_self (by simp) (by simp)

theorem law_crossing_ge [Nontrivial E] (hμ : ExchangeableLaw μ) :
    1 / 3 ≤ μ (crossingSet E) := by
  have h := law_crossing_add (μ := μ)
  have h2 : μ (apartSet E) + μ (nestedSet E) ≤ 2 / 3 := by
    rw [← third_add_third]; exact add_le_add (law_apart_le hμ) (law_nested_le hμ)
  have h3 : 1 / 3 + 2 / 3 ≤ μ (crossingSet E) + 2 / 3 := by
    rw [third_add_two_thirds, ← h]; gcongr
  exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top (by simp) (by simp))).1 h3

/-- If with positive probability no pairing is disjoint, the bound `1/3` is strict. -/
theorem law_apart_lt (hμ : ExchangeableLaw μ)
    (h : ¬ ∀ᵐ x ∂μ, ∃ i, x ∘ pairing i ∈ apartSet E) : μ (apartSet E) < 1 / 3 := by
  refine lt_of_le_of_ne (law_apart_le hμ) fun he => h ?_
  have hsum : ∑ i, μ ((fun x => x ∘ pairing i) ⁻¹' apartSet E) = 1 := by
    simp only [hμ.measure_pairing measurableSet_apartSet, he, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      MeasurableSet ((fun x : Fin 4 → E => x ∘ pairing i) ⁻¹' apartSet E) :=
    fun i _ => measurable_comp_perm _ measurableSet_apartSet
  have hdis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      fun i => (fun x : Fin 4 → E => x ∘ pairing i) ⁻¹' apartSet E :=
    fun i _ j _ hij => Set.disjoint_left.2 fun x hx => apart_pairing x i j hij hx
  rw [← measure_biUnion_finset hdis hm] at hsum
  have h0 := (prob_compl_eq_zero_iff (Finset.measurableSet_biUnion _ hm)).2 hsum
  rw [← mem_ae_iff] at h0
  filter_upwards [h0] with x hx
  simpa using hx

end Balls

section Line

variable {μ : Measure (Fin 4 → ℝ)} [IsProbabilityMeasure μ]

theorem law_line_apart (hμ : ExchangeableLaw μ) (hinj : ∀ᵐ x ∂μ, Function.Injective x) :
    μ (apartSet ℝ) = 1 / 3 := by
  refine measure_eq_third hμ measurableSet_apartSet apart_pairing ?_
  filter_upwards [hinj] with x hx
  have ne : ∀ i j, i ≠ j → x i ≠ x j := fun i j h => hx.ne h
  rcases line_apart (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide))
    (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide)) with h | h | h
  · exact ⟨0, by simpa [pairing, apartSet] using h⟩
  · exact ⟨1, by simpa [pairing, apartSet, Equiv.swap_apply_def] using h⟩
  · exact ⟨2, by simpa [pairing, apartSet, Equiv.swap_apply_def] using (apart_swap _ _ _ _).2 h⟩

theorem law_line_nested (hμ : ExchangeableLaw μ) (hinj : ∀ᵐ x ∂μ, Function.Injective x) :
    μ (nestedSet ℝ) = 1 / 3 := by
  refine measure_eq_third hμ measurableSet_nestedSet nested_pairing ?_
  filter_upwards [hinj] with x hx
  have ne : ∀ i j, i ≠ j → x i ≠ x j := fun i j h => hx.ne h
  rcases line_nested (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide))
    (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide)) with h | h | h
  · exact ⟨0, by simpa [pairing, nestedSet] using h⟩
  · exact ⟨1, by simpa [pairing, nestedSet, Equiv.swap_apply_def] using h⟩
  · exact ⟨2, by simpa [pairing, nestedSet, Equiv.swap_apply_def] using (nested_swap _ _ _ _).2 h⟩

theorem law_line_crossing (hμ : ExchangeableLaw μ) (hinj : ∀ᵐ x ∂μ, Function.Injective x) :
    μ (crossingSet ℝ) = 1 / 3 := by
  have h := law_crossing_add (μ := μ)
  rw [law_line_apart hμ hinj, law_line_nested hμ hinj, third_add_third,
    ← third_add_two_thirds] at h
  exact (ENNReal.add_left_inj (ENNReal.div_ne_top (by simp) (by simp))).1 h

end Line

end RandomBalls
