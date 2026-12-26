import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum.RealSqrt
import RandomBalls.Probability

/-!
# One ball that meets all the others

Put the six points `(2,4), (2,3), (0,1), (4,0), (0,0), (3,0)` of the Euclidean plane in a random
order. The resulting points are exchangeable, and one of the three discs meets the two others with
probability `8/15`. This is less than `2/3`, the value for intervals, which is a theorem of Justicz,
Scheinerman and Winkler that we do not prove here.
-/

open MeasureTheory ProbabilityTheory Set

namespace RandomBalls

/-- One of the three balls on `x₀x₁`, `x₂x₃`, `x₄x₅` meets the two others. Here `D` says when the
balls on `x₀x₁` and `x₂x₃` are disjoint. -/
def OneMeetsAll {α : Type*} (D : (Fin 4 → α) → Prop) (x : Fin 6 → α) : Prop :=
  let a := D ![x 0, x 1, x 2, x 3]
  let b := D ![x 0, x 1, x 4, x 5]
  let c := D ![x 2, x 3, x 4, x 5]
  (¬ a ∧ ¬ b) ∨ (¬ a ∧ ¬ c) ∨ (¬ b ∧ ¬ c)

instance {α : Type*} (D : (Fin 4 → α) → Prop) [DecidablePred D] : DecidablePred (OneMeetsAll D) :=
  fun x => by unfold OneMeetsAll; infer_instance

/-- An integer point of the Euclidean plane. -/
noncomputable def pt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- Squared length of an integer vector. -/
def sq (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

/-- `√p + √q < √m` in integer arithmetic, where `p, q, m` are the squares of the two lengths and
the gap. -/
def ApartZ (x : Fin 4 → ℤ × ℤ) : Prop :=
  let p := sq (x 0 - x 1)
  let q := sq (x 2 - x 3)
  let m := sq (x 0 + x 1 - (x 2 + x 3))
  0 < m - p - q ∧ 4 * p * q < (m - p - q) ^ 2

instance : DecidablePred ApartZ := fun x => by unfold ApartZ; infer_instance

lemma sqrt_add_sqrt_lt {p q m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    √p + √q < √m ↔ 0 < m - p - q ∧ 4 * p * q < (m - p - q) ^ 2 := by
  have h : 2 * (√p * √q) = √(4 * p * q) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hp]; norm_num
  rw [Real.lt_sqrt (by positivity), add_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, mul_assoc, h,
    show p + √(4 * p * q) + q < m ↔ √(4 * p * q) < m - p - q by constructor <;> intro <;> linarith]
  refine ⟨fun h => ?_, fun h => (Real.sqrt_lt' h.1).2 h.2⟩
  have h0 := (Real.sqrt_nonneg _).trans_lt h
  exact ⟨h0, (Real.sqrt_lt' h0).1 h⟩

lemma norm_pt (v : ℤ × ℤ) : ‖pt v‖ = √(sq v) := by
  simp [EuclideanSpace.norm_eq, pt, sq]

theorem apart_pt_iff (x : Fin 4 → ℤ × ℤ) : Apart (fun i => pt (x i)) ↔ ApartZ x := by
  have hs (v) : (0 : ℝ) ≤ sq v := by unfold sq; positivity
  have ha (u v) : pt u + pt v = pt (u + v) := by ext i; fin_cases i <;> simp [pt]
  have hd (u v) : pt u - pt v = pt (u - v) := by ext i; fin_cases i <;> simp [pt]
  simp only [apart_iff, gap, ha, hd, norm_pt, sqrt_add_sqrt_lt (hs _) (hs _), ApartZ]
  norm_cast

/-- The six points. -/
def six : Fin 6 → ℤ × ℤ := ![(2, 4), (2, 3), (0, 1), (4, 0), (0, 0), (3, 0)]

open Classical in
/-- Of the `6! = 720` orderings of the six points, `384` have a disc that meets the two others. -/
theorem six_points : Finset.card {σ : Equiv.Perm (Fin 6) |
    OneMeetsAll Apart fun i => pt (six (σ i))} = 384 := by
  have h (x : Fin 6 → ℤ × ℤ) : OneMeetsAll Apart (fun i => pt (x i)) ↔ OneMeetsAll ApartZ x := by
    have v (a b c d) : ![pt a, pt b, pt c, pt d] = fun i => pt (![a, b, c, d] i) := by
      funext i; fin_cases i <;> rfl
    simp only [OneMeetsAll, v, apart_pt_iff]
  simp only [h]
  convert (by decide +kernel : Finset.card {σ : Equiv.Perm (Fin 6) |
    OneMeetsAll ApartZ fun i => six (σ i)} = 384)

instance : MeasurableSpace (Equiv.Perm (Fin 6)) := ⊤
instance : MeasurableSingletonClass (Equiv.Perm (Fin 6)) := ⟨fun _ => trivial⟩

/-- In a uniformly random order, some disc meets the two others with probability `8/15`. -/
theorem six_points_prob : (uniformOn (univ : Set (Equiv.Perm (Fin 6)))).real
    {σ | OneMeetsAll Apart fun i => pt (six (σ i))} = 8 / 15 := by
  classical
  have h : {σ : Equiv.Perm (Fin 6) | OneMeetsAll Apart fun i => pt (six (σ i))}.toFinset.card =
      384 := by
    rw [← six_points]; congr 1; ext; simp
  rw [measureReal_def, uniformOn_univ, Measure.count_apply (toFinite _).measurableSet,
    encard_eq_coe_toFinset_card, h]
  simp [Fintype.card_perm, Nat.factorial]
  norm_num

/-- The six points in a uniformly random order are exchangeable. -/
theorem six_points_exchangeable :
    Exchangeable (fun i (σ : Equiv.Perm (Fin 6)) => pt (six (σ i))) (uniformOn univ) := by
  intro τ
  have hm (f : Equiv.Perm (Fin 6) → Fin 6 → EuclideanSpace ℝ (Fin 2)) : Measurable f :=
    measurable_from_top
  refine ⟨(hm _).aemeasurable, (hm _).aemeasurable, ?_⟩
  have hinv : (uniformOn univ).map (fun σ : Equiv.Perm (Fin 6) => σ * τ) = uniformOn univ := by
    ext s hs
    rw [Measure.map_apply measurable_from_top hs, uniformOn_univ, uniformOn_univ]
    congr 1
    rw [Measure.count_apply (toFinite _).measurableSet, Measure.count_apply hs]
    exact congrArg _ (encard_preimage_of_bijective (Equiv.mulRight τ).bijective s)
  conv_rhs => rw [← hinv, Measure.map_map (hm _) measurable_from_top]
  rfl

end RandomBalls
