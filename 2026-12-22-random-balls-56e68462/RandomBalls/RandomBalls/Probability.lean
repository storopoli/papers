import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Probability.IdentDistribIndep
import RandomBalls.Geometry

/-!
# Random balls

For exchangeable random points the two balls are disjoint with probability at most `1/3` and
nested with probability at most `1/3`. On the line, if the points are almost surely distinct, they
are disjoint, nested and crossing with probability exactly `1/3` each.
-/

open MeasureTheory ProbabilityTheory Set

namespace RandomBalls

variable {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace E]

/-- Permuting the random points `X i` does not change their joint law. -/
def Exchangeable (X : ι → Ω → E) (P : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm ι, IdentDistrib (fun ω i => X (σ i) ω) (fun ω i => X i ω) P P

/-- Independent points with a common law are exchangeable. -/
lemma exchangeable_of_iid [Countable ι] {X : ι → Ω → E} (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) : Exchangeable X P :=
  fun σ => .pi (fun i => hid (σ i) i) (hind.precomp σ.injective) hind

/-- A subfamily of an exchangeable family is exchangeable. -/
lemma Exchangeable.comp {κ : Type*} {X : ι → Ω → E} (h : Exchangeable X P) (e : κ ↪ ι) :
    Exchangeable (fun k => X (e k)) P := by
  classical
  intro σ
  simpa [Function.comp_def, Equiv.Perm.viaEmbedding_apply] using
    (h (σ.viaEmbedding e)).comp (u := fun x k => x (e k)) (by fun_prop)

/-- Independent points whose laws have no point masses are almost surely distinct. -/
lemma ae_injective_of_iid [Countable ι] [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hat : ∀ i, NullSingletonClass (P.map (X i))) :
    ∀ᵐ ω ∂P, Function.Injective fun i => X i ω := by
  have h (i j) (hij : i ≠ j) : ∀ᵐ ω ∂P, X i ω ≠ X j ω := by
    refine ae_of_ae_map (p := fun q : ℝ × ℝ => q.1 ≠ q.2) ((hX i).prodMk (hX j)).aemeasurable ?_
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable (hX j).aemeasurable).1
      (hind.indepFun hij)]
    exact (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × ℝ => q.1 ≠ q.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (.of_forall fun a => (Measure.ae_ne _ a).mono fun _ => Ne.symm)
  simp only [← ae_all_iff] at h
  exact h.mono fun ω hω i j => not_imp_not.1 (hω i j)

/-- **The counting argument.** If at most one of the three pairings can have the property `A`, then
`A` has probability at most `1/3`, with equality iff almost surely one of the pairings has it. -/
lemma third [IsProbabilityMeasure P] {X : Fin 4 → Ω → E} (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) {A : (Fin 4 → E) → Prop} (hA : MeasurableSet {x | A x})
    (hd : ∀ y, {i | A (y ∘ pairing i)}.Subsingleton) :
    P.real {ω | A (X · ω)} ≤ 1 / 3 ∧
      (P.real {ω | A (X · ω)} = 1 / 3 ↔ ∀ᵐ ω ∂P, ∃ i, A ((X · ω) ∘ pairing i)) := by
  have hm (i) : MeasurableSet {ω | A ((X · ω) ∘ pairing i)} :=
    (show Measurable fun ω => (X · ω) ∘ pairing i by unfold Function.comp; fun_prop) hA
  have key : P.real {ω | ∃ i, A ((X · ω) ∘ pairing i)} = 3 * P.real {ω | A (X · ω)} := by
    have he (i) : P.real {ω | A ((X · ω) ∘ pairing i)} = P.real {ω | A (X · ω)} :=
      congrArg ENNReal.toReal ((h (pairing i)).measure_mem_eq hA)
    rw [ofPred_exists, measureReal_iUnion_fintype
      (fun i j hij => disjoint_left.2 fun ω hi hj => hij (hd (X · ω) hi hj)) hm]
    simp [he]
  have hone : P.real {ω | ∃ i, A ((X · ω) ∘ pairing i)} = 1 ↔
      ∀ᵐ ω ∂P, ∃ i, A ((X · ω) ∘ pairing i) := by
    rw [Measure.real, ENNReal.toReal_eq_one_iff, ← mem_ae_iff_prob_eq_one]
    · rfl
    · rw [ofPred_exists]; exact .iUnion hm
  rw [← hone, key]
  have := key ▸ measureReal_le_one (μ := P) (s := {ω | ∃ i, A ((X · ω) ∘ pairing i)})
  exact ⟨by linarith, by constructor <;> intro <;> linarith⟩

section Main

variable [IsProbabilityMeasure P] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {X : Fin 4 → Ω → F}

lemma measurableSet_apart : MeasurableSet {x : Fin 4 → F | Apart x} := by
  simp only [apart_iff, gap]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma measurableSet_nested [Nontrivial F] : MeasurableSet {x : Fin 4 → F | Nested x} := by
  simp only [nested_iff, gap]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- **Theorem, part (a).** The balls are disjoint with probability at most `1/3`. -/
theorem prob_apart_le (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) :
    P.real {ω | Apart (X · ω)} ≤ 1 / 3 :=
  (third hX h measurableSet_apart at_most_one_apart).1

/-- Equality holds iff almost surely one of the three pairings is disjoint. -/
theorem prob_apart_eq_iff (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) :
    P.real {ω | Apart (X · ω)} = 1 / 3 ↔ ∀ᵐ ω ∂P, ∃ i, Apart ((X · ω) ∘ pairing i) :=
  (third hX h measurableSet_apart at_most_one_apart).2

/-- **Theorem, part (b).** The balls are nested with probability at most `1/3`. -/
theorem prob_nested_le [Nontrivial F] (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) :
    P.real {ω | Nested (X · ω)} ≤ 1 / 3 :=
  (third hX h measurableSet_nested at_most_one_nested).1

/-- Equality holds iff almost surely one of the three pairings is nested. -/
theorem prob_nested_eq_iff [Nontrivial F] (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) :
    P.real {ω | Nested (X · ω)} = 1 / 3 ↔ ∀ᵐ ω ∂P, ∃ i, Nested ((X · ω) ∘ pairing i) :=
  (third hX h measurableSet_nested at_most_one_nested).2

lemma prob_crossing_eq [Nontrivial F] (hX : ∀ i, Measurable (X i)) :
    P.real {ω | Crossing (X · ω)} =
      1 - P.real {ω | Apart (X · ω)} - P.real {ω | Nested (X · ω)} := by
  have hm : Measurable fun ω => (X · ω) := by fun_prop
  have ha : MeasurableSet {ω | Apart (X · ω)} := hm measurableSet_apart
  have hn : MeasurableSet {ω | Nested (X · ω)} := hm measurableSet_nested
  have hd : Disjoint {ω | Apart (X · ω)} {ω | Nested (X · ω)} :=
    disjoint_left.2 fun ω => not_nested_of_apart (x := (X · ω))
  have hc : {ω | Crossing (X · ω)} = ({ω | Apart (X · ω)} ∪ {ω | Nested (X · ω)})ᶜ := by
    ext ω
    exact not_or.symm
  rw [hc, probReal_compl_eq_one_sub (ha.union hn), measureReal_union hd hn, sub_sub]

/-- The balls cross with probability at least `1/3`. -/
theorem prob_crossing_ge [Nontrivial F] (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) :
    1 / 3 ≤ P.real {ω | Crossing (X · ω)} := by
  linarith [prob_crossing_eq (P := P) hX, prob_apart_le hX h, prob_nested_le hX h]

/-- In dimension at least two the spheres meet with probability at least `1/3`. -/
theorem prob_spheres_ge (hF : 1 < Module.rank ℝ F) (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) :
    1 / 3 ≤ P.real {ω | (dsphere (X 0 ω) (X 1 ω) ∩ dsphere (X 2 ω) (X 3 ω)).Nonempty} := by
  have : Nontrivial F := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hF)
  simpa only [crossing_iff_spheres hF] using prob_crossing_ge hX h

/-- **Theorem, part (c).** On the line, for almost surely distinct points, the balls are disjoint,
nested and crossing with probability exactly `1/3` each. -/
theorem prob_line {X : Fin 4 → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (X · ω)) :
    P.real {ω | Apart (X · ω)} = 1 / 3 ∧ P.real {ω | Nested (X · ω)} = 1 / 3 ∧
      P.real {ω | Crossing (X · ω)} = 1 / 3 := by
  have ha := (prob_apart_eq_iff hX h).2 (hinj.mono fun ω hω => (line_pairings hω).1)
  have hn := (prob_nested_eq_iff hX h).2 (hinj.mono fun ω hω => (line_pairings hω).2)
  exact ⟨ha, hn, by linarith [prob_crossing_eq (P := P) hX]⟩

/-- Parts (a) and (b) for four independent points with a common law, with the definitions of
`Apart` and `Nested` written out. -/
theorem iid_le [Nontrivial F] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) :
    P.real {ω | Disjoint (dball (X 0 ω) (X 1 ω)) (dball (X 2 ω) (X 3 ω))} ≤ 1 / 3 ∧
      P.real {ω | dball (X 0 ω) (X 1 ω) ⊆ oball (X 2 ω) (X 3 ω) ∨
        dball (X 2 ω) (X 3 ω) ⊆ oball (X 0 ω) (X 1 ω)} ≤ 1 / 3 :=
  have h := exchangeable_of_iid hind hid
  ⟨prob_apart_le hX h, prob_nested_le hX h⟩

/-- Part (c) for four independent points with a common law without point masses. -/
theorem iid_line {X : Fin 4 → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i j, IdentDistrib (X i) (X j) P P) (hat : ∀ i, NullSingletonClass (P.map (X i))) :
    P.real {ω | Apart (X · ω)} = 1 / 3 ∧ P.real {ω | Nested (X · ω)} = 1 / 3 ∧
      P.real {ω | Crossing (X · ω)} = 1 / 3 :=
  prob_line hX (exchangeable_of_iid hind hid) (ae_injective_of_iid hX hind hat)

/-! ### Many balls -/

/-- The four endpoints of the balls `i ≠ j`, where ball `i` has the endpoints `(i, 0)`, `(i, 1)`. -/
def fourOf {n : ℕ} (p : Fin n × Fin n) : Fin 4 → Fin n × Fin 2 :=
  ![(p.1, 0), (p.1, 1), (p.2, 0), (p.2, 1)]

open Classical in
/-- The number of pairs `i < j` of disjoint balls. -/
noncomputable def numApart {n : ℕ} (x : Fin n × Fin 2 → F) : ℕ :=
  Finset.card {p : Fin n × Fin n | p.1 < p.2 ∧ Apart (x ∘ fourOf p)}

/-- The expected number of disjoint pairs is the sum of the probabilities. -/
lemma integral_numApart {n : ℕ} {X : Fin n × Fin 2 → Ω → F} (hX : ∀ i, Measurable (X i)) :
    ∫ ω, (numApart (X · ω) : ℝ) ∂P =
      ∑ p : Fin n × Fin n with p.1 < p.2, P.real {ω | Apart ((X · ω) ∘ fourOf p)} := by
  classical
  have hm (p : Fin n × Fin n) : MeasurableSet {ω | Apart ((X · ω) ∘ fourOf p)} :=
    (show Measurable fun ω => (X · ω) ∘ fourOf p by unfold Function.comp; fun_prop)
      measurableSet_apart
  simp_rw [← integral_indicator_one (hm _)]
  rw [← integral_finsetSum _ fun p _ => show Integrable (indicator _ 1) P from
    (integrable_const (1 : ℝ)).indicator (hm p)]
  congr with ω
  simp [numApart, indicator_apply, Finset.filter_filter]

lemma fourOf_injective {n : ℕ} {p : Fin n × Fin n} (hp : p.1 ≠ p.2) : (fourOf p).Injective := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [fourOf, hp, hp.symm]

/-- **Corollary.** Among `n` random balls the expected number of disjoint pairs is at most
a third of the number of pairs. -/
theorem expected_numApart_le {n : ℕ} {X : Fin n × Fin 2 → Ω → F} (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) : ∫ ω, (numApart (X · ω) : ℝ) ∂P ≤ n.choose 2 / 3 := by
  rw [integral_numApart hX]
  refine (Finset.sum_le_card_nsmul _ _ (1 / 3) fun p hp => ?_).trans_eq ?_
  · exact prob_apart_le (fun k => hX _)
      (h.comp ⟨fourOf p, fourOf_injective (Finset.mem_filter.1 hp).2.ne⟩)
  · simp [Fintype.card_product_filter_lt, div_eq_mul_inv]

/-- On the line, for almost surely distinct points, it is exactly a third. -/
theorem expected_numApart_line {n : ℕ} {X : Fin n × Fin 2 → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) (hinj : ∀ᵐ ω ∂P, Function.Injective (X · ω)) :
    ∫ ω, (numApart (X · ω) : ℝ) ∂P = n.choose 2 / 3 := by
  rw [integral_numApart hX, Finset.sum_eq_card_nsmul (b := 1 / 3) fun p hp => ?_]
  · simp [Fintype.card_product_filter_lt, div_eq_mul_inv]
  · have hp := fourOf_injective (Finset.mem_filter.1 hp).2.ne
    exact (prob_line (fun k => hX _) (h.comp ⟨fourOf p, hp⟩)
      (hinj.mono fun ω hω => hω.comp hp)).1

end Main

end RandomBalls
