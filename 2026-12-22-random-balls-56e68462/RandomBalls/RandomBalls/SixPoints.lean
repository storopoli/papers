import RandomBalls.Geometry

/-!
# One ball that meets all the others

For three random intervals, some interval meets the two others with probability `2/3`. In the
Euclidean plane this fails: for the six points `(2,4), (2,3), (0,1), (4,0), (0,0), (3,0)`, only
`384` of the `720` orderings, a proportion of `8/15 < 2/3`, give three discs one of which meets
the two others.
-/

namespace RandomBalls

/-- One of the three balls on `x₀x₁`, `x₂x₃`, `x₄x₅` meets the two others. -/
def OneMeetsAll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Fin 6 → E) : Prop :=
  (¬ Apart (x 0) (x 1) (x 2) (x 3) ∧ ¬ Apart (x 0) (x 1) (x 4) (x 5)) ∨
  (¬ Apart (x 0) (x 1) (x 2) (x 3) ∧ ¬ Apart (x 2) (x 3) (x 4) (x 5)) ∨
  (¬ Apart (x 0) (x 1) (x 4) (x 5) ∧ ¬ Apart (x 2) (x 3) (x 4) (x 5))

/-- An integer point of the Euclidean plane. -/
noncomputable def pt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- Squared length of an integer vector. -/
def sq (x y : ℤ) : ℤ := x * x + y * y

/-- `√p + √q < √m` in integer arithmetic, where `p, q, m` are the squares of `|a-b|`, `|c-d|`
and `|a+b-c-d|`. -/
def ApartZ (a b c d : ℤ × ℤ) : Prop :=
  0 < sq (a.1 + b.1 - (c.1 + d.1)) (a.2 + b.2 - (c.2 + d.2)) -
      sq (a.1 - b.1) (a.2 - b.2) - sq (c.1 - d.1) (c.2 - d.2) ∧
  4 * sq (a.1 - b.1) (a.2 - b.2) * sq (c.1 - d.1) (c.2 - d.2) <
    (sq (a.1 + b.1 - (c.1 + d.1)) (a.2 + b.2 - (c.2 + d.2)) -
      sq (a.1 - b.1) (a.2 - b.2) - sq (c.1 - d.1) (c.2 - d.2)) *
    (sq (a.1 + b.1 - (c.1 + d.1)) (a.2 + b.2 - (c.2 + d.2)) -
      sq (a.1 - b.1) (a.2 - b.2) - sq (c.1 - d.1) (c.2 - d.2))

instance (a b c d : ℤ × ℤ) : Decidable (ApartZ a b c d) := by unfold ApartZ; infer_instance

lemma sqrt_add_sqrt_lt {p q m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    √p + √q < √m ↔ 0 < m - p - q ∧ 4 * p * q < (m - p - q) * (m - p - q) := by
  have h1 := Real.sq_sqrt hp
  have h2 := Real.sq_sqrt hq
  have h3 : 0 ≤ √p * √q := by positivity
  have h4 : (√p * √q) ^ 2 = p * q := by rw [mul_pow, h1, h2]
  rw [Real.lt_sqrt (by positivity)]
  have h5 : (√p + √q) ^ 2 = p + q + 2 * (√p * √q) := by rw [add_sq, h1, h2]; ring
  rw [h5]
  constructor
  · intro h
    refine ⟨by linarith, by nlinarith⟩
  · rintro ⟨h, h'⟩
    by_contra hc
    nlinarith

lemma norm_pt_sub (a b : ℤ × ℤ) :
    ‖pt a - pt b‖ = √((sq (a.1 - b.1) (a.2 - b.2) : ℤ) : ℝ) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp [pt, sq]
  ring

lemma gap_pt (a b c d : ℤ × ℤ) : gap (pt a) (pt b) (pt c) (pt d) =
    √((sq (a.1 + b.1 - (c.1 + d.1)) (a.2 + b.2 - (c.2 + d.2)) : ℤ) : ℝ) := by
  rw [gap, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp [pt, sq]
  ring

lemma sq_nonneg' (x y : ℤ) : (0 : ℝ) ≤ (sq x y : ℤ) := by
  exact_mod_cast add_nonneg (mul_self_nonneg x) (mul_self_nonneg y)

theorem apart_pt_iff (a b c d : ℤ × ℤ) :
    Apart (pt a) (pt b) (pt c) (pt d) ↔ ApartZ a b c d := by
  rw [apart_iff, norm_pt_sub, norm_pt_sub, gap_pt,
    sqrt_add_sqrt_lt (sq_nonneg' _ _) (sq_nonneg' _ _), ApartZ]
  norm_cast

/-- The six points. -/
def six : Fin 6 → ℤ × ℤ := ![(2, 4), (2, 3), (0, 1), (4, 0), (0, 0), (3, 0)]

/-- `OneMeetsAll` for integer points, in integer arithmetic. -/
def OneMeetsAllZ (x : Fin 6 → ℤ × ℤ) : Prop :=
  (¬ ApartZ (x 0) (x 1) (x 2) (x 3) ∧ ¬ ApartZ (x 0) (x 1) (x 4) (x 5)) ∨
  (¬ ApartZ (x 0) (x 1) (x 2) (x 3) ∧ ¬ ApartZ (x 2) (x 3) (x 4) (x 5)) ∨
  (¬ ApartZ (x 0) (x 1) (x 4) (x 5) ∧ ¬ ApartZ (x 2) (x 3) (x 4) (x 5))

instance (x : Fin 6 → ℤ × ℤ) : Decidable (OneMeetsAllZ x) := by
  unfold OneMeetsAllZ; infer_instance

lemma countZ : (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) =>
    OneMeetsAllZ fun i => six (σ i)).card = 384 := by
  decide +kernel

open Classical in
/-- Of the `6! = 720` orderings of the six points, `384` have a disc that meets the two others. -/
theorem six_points : (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) =>
    OneMeetsAll fun i => pt (six (σ i))).card = 384 := by
  convert countZ using 3 with σ
  simp only [OneMeetsAll, OneMeetsAllZ, apart_pt_iff]

end RandomBalls
