import RandomBalls.Geometry

/-!
# One ball that meets all the others

For three random intervals, some interval meets the two others with probability `2/3`. In the
Euclidean plane this fails: for the six points `(2,4), (2,3), (0,1), (4,0), (0,0), (3,0)`, only
`384` of the `720` orderings, a proportion of `8/15 < 2/3`, give three discs one of which meets
the two others.
-/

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

end RandomBalls
