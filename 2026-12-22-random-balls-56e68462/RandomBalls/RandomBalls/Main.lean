import RandomBalls.Probability

/-!
# Main theorems, for random points

The statements of the paper for random variables `X i : Ω → E`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RandomBalls

section Transfer

variable {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  {X : ι → Ω → E}

/-- Four of the points of an exchangeable family have an exchangeable law. -/
lemma Exchangeable.law (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) (e : Fin 4 ↪ ι) :
    ExchangeableLaw (P.map fun ω i => X (e i) ω) := by
  classical
  intro σ
  have hm : Measurable fun x : ι → E => x ∘ e :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hall : ∀ τ : Equiv.Perm ι, Measurable fun ω i => X (τ i) ω :=
    fun τ => Measurable.of_eval fun i => hX _
  rw [Measure.map_map (measurable_comp_perm σ) (Measurable.of_eval fun i => hX _)]
  have h1 : ((fun x : Fin 4 → E => x ∘ σ) ∘ fun ω i => X (e i) ω) =
      (fun x : ι → E => x ∘ e) ∘ fun ω i => X (σ.viaEmbedding e i) ω := by
    funext ω i
    simp [Equiv.Perm.viaEmbedding_apply]
  have h2 : (fun ω i => X (e i) ω) = (fun x : ι → E => x ∘ e) ∘ fun ω i => X i ω := rfl
  rw [h1, h2, ← Measure.map_map hm (hall _), h (σ.viaEmbedding e),
    Measure.map_map hm (by simpa using hall 1)]

/-- Independent, identically distributed points are exchangeable. -/
lemma exchangeable_of_iid [Fintype ι] [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i j, P.map (X i) = P.map (X j)) : Exchangeable X P := by
  intro σ
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX (σ i)).aemeasurable).1
    (hind.precomp σ.injective)
  rw [h1, h2]
  congr 1
  funext i
  exact hid _ _

/-- Independent points whose laws have no point masses are almost surely distinct. -/
lemma ae_injective_of_iid [Countable ι] [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hat : ∀ i, NullSingletonClass (P.map (X i))) :
    ∀ᵐ ω ∂P, Function.Injective fun i => X i ω := by
  have h : ∀ i j, i ≠ j → ∀ᵐ ω ∂P, X i ω ≠ X j ω := by
    intro i j hij
    have hp := (indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable
      (hX j).aemeasurable).1 (hind.indepFun hij)
    have hd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h0 : (P.map fun ω => (X i ω, X j ω)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have := hat j
      rw [hp, Measure.measure_prod_null hd]
      filter_upwards with x
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [this]; exact measure_singleton x
    rw [Measure.map_apply ((hX i).prodMk (hX j)) hd] at h0
    rw [ae_iff]
    simpa using h0
  have h' : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → X i ω ≠ X j ω := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [h i j hij] with ω hω _ using hω
  filter_upwards [h'] with ω hω i j hij
  by_contra hne
  exact hω i j hne hij

end Transfer

section Main

variable {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {X : ι → Ω → E}

/-- **Theorem, part 1.** Among exchangeable points the balls on two disjoint pairs are disjoint
with probability at most `1/3`. -/
theorem prob_apart_le (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) (e : Fin 4 ↪ ι) :
    P {ω | Apart (X (e 0) ω) (X (e 1) ω) (X (e 2) ω) (X (e 3) ω)} ≤ 1 / 3 := by
  have hm : Measurable fun ω i => X (e i) ω := Measurable.of_eval fun i => hX _
  have := law_apart_le (h.law hX e)
  rwa [Measure.map_apply hm measurableSet_apartSet] at this

/-- **Theorem, part 2.** They are nested with probability at most `1/3`. -/
theorem prob_nested_le [Nontrivial E] (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P)
    (e : Fin 4 ↪ ι) :
    P {ω | Nested (X (e 0) ω) (X (e 1) ω) (X (e 2) ω) (X (e 3) ω)} ≤ 1 / 3 := by
  have hm : Measurable fun ω i => X (e i) ω := Measurable.of_eval fun i => hX _
  have := law_nested_le (h.law hX e)
  rwa [Measure.map_apply hm measurableSet_nestedSet] at this

/-- They cross with probability at least `1/3`. -/
theorem prob_crossing_ge [Nontrivial E] (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P)
    (e : Fin 4 ↪ ι) :
    1 / 3 ≤ P {ω | Crossing (X (e 0) ω) (X (e 1) ω) (X (e 2) ω) (X (e 3) ω)} := by
  have hm : Measurable fun ω i => X (e i) ω := Measurable.of_eval fun i => hX _
  have := law_crossing_ge (h.law hX e)
  rwa [Measure.map_apply hm measurableSet_crossingSet] at this

/-- In dimension at least two the spheres meet with probability at least `1/3`. -/
theorem prob_spheres_ge (hE : 1 < Module.rank ℝ E) (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) (e : Fin 4 ↪ ι) :
    1 / 3 ≤ P {ω | (dsphere (X (e 0) ω) (X (e 1) ω) ∩
      dsphere (X (e 2) ω) (X (e 3) ω)).Nonempty} := by
  have : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact lt_trans zero_lt_one hE
  simpa only [crossing_iff_spheres hE] using prob_crossing_ge hX h e

/-- **Theorem, part 3.** On the line, for exchangeable and almost surely distinct points, the
intervals are disjoint, nested and crossing with probability exactly `1/3` each. -/
theorem prob_line {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun i => X i ω) (e : Fin 4 ↪ ι) :
    P {ω | Apart (X (e 0) ω) (X (e 1) ω) (X (e 2) ω) (X (e 3) ω)} = 1 / 3 ∧
    P {ω | Nested (X (e 0) ω) (X (e 1) ω) (X (e 2) ω) (X (e 3) ω)} = 1 / 3 ∧
    P {ω | Crossing (X (e 0) ω) (X (e 1) ω) (X (e 2) ω) (X (e 3) ω)} = 1 / 3 := by
  have hm : Measurable fun ω i => X (e i) ω := Measurable.of_eval fun i => hX _
  have hS : MeasurableSet {x : Fin 4 → ℝ | Function.Injective x} := by
    have : {x : Fin 4 → ℝ | Function.Injective x} =
        ⋂ i, ⋂ j, {x | x i = x j → i = j} := by
      ext x; simp [Function.Injective]
    rw [this]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun (f := fun x : Fin 4 → ℝ => x i)
        (g := fun x => x j) (by fun_prop) (by fun_prop)).compl
  have hi : ∀ᵐ x ∂(P.map fun ω i => X (e i) ω), Function.Injective x := by
    rw [ae_map_iff hm.aemeasurable hS]
    filter_upwards [hinj] with ω hω using hω.comp e.injective
  have h1 := law_line_apart (h.law hX e) hi
  have h2 := law_line_nested (h.law hX e) hi
  have h3 := law_line_crossing (h.law hX e) hi
  rw [Measure.map_apply hm measurableSet_apartSet] at h1
  rw [Measure.map_apply hm measurableSet_nestedSet] at h2
  rw [Measure.map_apply hm measurableSet_crossingSet] at h3
  exact ⟨h1, h2, h3⟩

/-! ### The independent case, spelled out -/

/-- Four independent points with a common law, in any separable normed space. -/
theorem iid_apart_le {X : Fin 4 → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, P.map (X i) = P.map (X j)) :
    P {ω | Disjoint (dball (X 0 ω) (X 1 ω)) (dball (X 2 ω) (X 3 ω))} ≤ 1 / 3 :=
  prob_apart_le hX (exchangeable_of_iid hX hind hid) (Function.Embedding.refl _)

theorem iid_nested_le [Nontrivial E] {X : Fin 4 → Ω → E} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i j, P.map (X i) = P.map (X j)) :
    P {ω | dball (X 0 ω) (X 1 ω) ⊆ oball (X 2 ω) (X 3 ω) ∨
      dball (X 2 ω) (X 3 ω) ⊆ oball (X 0 ω) (X 1 ω)} ≤ 1 / 3 :=
  prob_nested_le hX (exchangeable_of_iid hX hind hid) (Function.Embedding.refl _)

theorem iid_line {X : Fin 4 → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, P.map (X i) = P.map (X j)) (hat : ∀ i, NullSingletonClass (P.map (X i))) :
    P {ω | Apart (X 0 ω) (X 1 ω) (X 2 ω) (X 3 ω)} = 1 / 3 ∧
    P {ω | Nested (X 0 ω) (X 1 ω) (X 2 ω) (X 3 ω)} = 1 / 3 ∧
    P {ω | Crossing (X 0 ω) (X 1 ω) (X 2 ω) (X 3 ω)} = 1 / 3 :=
  prob_line hX (exchangeable_of_iid hX hind hid) (ae_injective_of_iid hX hind hat)
    (Function.Embedding.refl _)

/-! ### Many balls -/

open Classical in
/-- The number of pairs `i < j` for which the balls on `X (i,0) X (i,1)` and
`X (j,0) X (j,1)` are disjoint. -/
noncomputable def numApart {n : ℕ} (x : Fin n × Fin 2 → E) : ℕ :=
  ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).filter fun p =>
    Apart (x (p.1, 0)) (x (p.1, 1)) (x (p.2, 0)) (x (p.2, 1))).card

lemma card_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = n.choose 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [← Finset.card_filter]
  have : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n => i < j).card = j := by
    intro j
    rw [show (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j by ext; simp]
    simp
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

/-- The four endpoints of the balls `i ≠ j`. -/
def fourOf {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Fin 4 ↪ Fin n × Fin 2 where
  toFun := ![(i, 0), (i, 1), (j, 0), (j, 1)]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]

omit [IsProbabilityMeasure P] in
lemma lintegral_numApart {n : ℕ} {X : Fin n × Fin 2 → Ω → E} (hX : ∀ i, Measurable (X i)) :
    ∫⁻ ω, (numApart (fun i => X i ω) : ℝ≥0∞) ∂P =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        P {ω | Apart (X (p.1, 0) ω) (X (p.1, 1) ω) (X (p.2, 0) ω) (X (p.2, 1) ω)} := by
  classical
  have hms : ∀ p : Fin n × Fin n, MeasurableSet
      {ω | Apart (X (p.1, 0) ω) (X (p.1, 1) ω) (X (p.2, 0) ω) (X (p.2, 1) ω)} := by
    intro p
    simp only [apart_iff, gap]
    have := hX (p.1, 0); have := hX (p.1, 1); have := hX (p.2, 0); have := hX (p.2, 1)
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have : ∀ ω, (numApart (fun i => X i ω) : ℝ≥0∞) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        indicator {ω | Apart (X (p.1, 0) ω) (X (p.1, 1) ω) (X (p.2, 0) ω) (X (p.2, 1) ω)}
          (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [numApart, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [indicator_apply]
  simp only [this]
  rw [lintegral_finsetSum _ fun p _ => measurable_const.indicator (hms p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lintegral_indicator_const (hms p), one_mul]

/-- **Corollary.** Among `n` random balls the expected number of disjoint pairs is at most
`n(n-1)/6`. -/
theorem expected_numApart_le {n : ℕ} {X : Fin n × Fin 2 → Ω → E} (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) :
    ∫⁻ ω, (numApart (fun i => X i ω) : ℝ≥0∞) ∂P ≤ n.choose 2 / 3 := by
  rw [lintegral_numApart hX]
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (1 / 3 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hij : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
        exact prob_apart_le hX h (fourOf hij)
    _ = _ := by
        rw [Finset.sum_const, card_pairs, nsmul_eq_mul, mul_one_div]

/-- On the line, for almost surely distinct points, the bound is an equality. -/
theorem expected_numApart_line {n : ℕ} {X : Fin n × Fin 2 → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun i => X i ω) :
    ∫⁻ ω, (numApart (fun i => X i ω) : ℝ≥0∞) ∂P = n.choose 2 / 3 := by
  rw [lintegral_numApart hX]
  calc _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (1 / 3 : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hij : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
        exact (prob_line hX h hinj (fourOf hij)).1
    _ = _ := by
        rw [Finset.sum_const, card_pairs, nsmul_eq_mul, mul_one_div]

end Main

end RandomBalls
