import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Positivity

/-!
# Four points and three pairings

`dball a b` is the closed ball with diameter `ab` in a real normed space. Four points
`x : Fin 4 → E` give the two balls on `x 0, x 1` and on `x 2, x 3`. We characterise when these are
disjoint, nested or crossing, and compare the three ways to pair up the four points.
-/

open Metric Set

namespace RandomBalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed ball with centre `(a + b) / 2` and radius `‖a - b‖ / 2`. -/
noncomputable def dball (a b : E) : Set E := closedBall (midpoint ℝ a b) (‖a - b‖ / 2)

/-- The open ball with the same centre and radius. -/
noncomputable def oball (a b : E) : Set E := ball (midpoint ℝ a b) (‖a - b‖ / 2)

/-- The sphere with the same centre and radius. -/
noncomputable def dsphere (a b : E) : Set E := sphere (midpoint ℝ a b) (‖a - b‖ / 2)

lemma interior_dball [Nontrivial E] (a b : E) : interior (dball a b) = oball a b :=
  interior_closedBall' _ _

lemma frontier_dball [Nontrivial E] (a b : E) : frontier (dball a b) = dsphere a b :=
  frontier_closedBall' _ _

/-- The two balls have no common point. -/
def Apart (x : Fin 4 → E) : Prop := Disjoint (dball (x 0) (x 1)) (dball (x 2) (x 3))

/-- One of the two closed balls lies in the open ball given by the other. -/
def Nested (x : Fin 4 → E) : Prop :=
  dball (x 0) (x 1) ⊆ oball (x 2) (x 3) ∨ dball (x 2) (x 3) ⊆ oball (x 0) (x 1)

/-- The two balls are neither disjoint nor nested. -/
def Crossing (x : Fin 4 → E) : Prop := ¬ Apart x ∧ ¬ Nested x

/-- Twice the distance between the two centres. -/
def gap (x : Fin 4 → E) : ℝ := ‖x 0 + x 1 - (x 2 + x 3)‖

lemma dist_centres (x : Fin 4 → E) :
    dist (midpoint ℝ (x 0) (x 1)) (midpoint ℝ (x 2) (x 3)) = gap x / 2 := by
  rw [dist_eq_norm, gap, midpoint_eq_smul_add, midpoint_eq_smul_add, ← smul_sub, norm_smul]
  norm_num [div_eq_inv_mul]

/-- Criterion for disjoint balls. -/
theorem apart_iff (x : Fin 4 → E) : Apart x ↔ ‖x 0 - x 1‖ + ‖x 2 - x 3‖ < gap x := by
  rw [Apart, dball, dball, disjoint_closedBall_closedBall_iff (by positivity) (by positivity),
    dist_centres]
  grind

/-- A unit vector that points from `y` to `x`. -/
lemma exists_unit [Nontrivial E] (x y : E) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ t : ℝ, dist (x + t • u) y = |dist x y + t| := by
  obtain ⟨u, hu, h⟩ : ∃ u : E, ‖u‖ = 1 ∧ x - y = ‖x - y‖ • u := by
    by_cases h : x - y = 0
    · simpa [h] using exists_norm_eq E zero_le_one
    · exact ⟨‖x - y‖⁻¹ • (x - y), by simp [norm_smul, h], by simp [smul_smul, h]⟩
  refine ⟨u, hu, fun t => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm, h, ← add_smul]
  simp [norm_smul, hu]

theorem closedBall_subset_ball_iff' [Nontrivial E] {x y : E} {r s : ℝ} (hr : 0 ≤ r) :
    closedBall x r ⊆ ball y s ↔ dist x y + r < s := by
  refine ⟨fun h => ?_, fun h => closedBall_subset_ball' (by linarith)⟩
  obtain ⟨u, hu, hd⟩ := exists_unit x y
  have := h (show x + r • u ∈ closedBall x r by simp [norm_smul, hu, abs_of_nonneg hr])
  rwa [mem_ball, hd, abs_of_nonneg (by positivity)] at this

/-- Criterion for nested balls. -/
theorem nested_iff [Nontrivial E] (x : Fin 4 → E) :
    Nested x ↔ gap x < |‖x 0 - x 1‖ - ‖x 2 - x 3‖| := by
  rw [Nested, dball, dball, oball, oball, closedBall_subset_ball_iff' (by positivity),
    closedBall_subset_ball_iff' (by positivity), dist_comm (midpoint ℝ (x 2) _), dist_centres,
    lt_abs]
  grind

lemma not_nested_of_apart [Nontrivial E] {x : Fin 4 → E} (h : Apart x) : ¬ Nested x := by
  rw [apart_iff] at h
  rw [nested_iff]
  grind [norm_nonneg]

/-- Criterion for crossing balls. -/
theorem crossing_iff [Nontrivial E] (x : Fin 4 → E) : Crossing x ↔
    |‖x 0 - x 1‖ - ‖x 2 - x 3‖| ≤ gap x ∧ gap x ≤ ‖x 0 - x 1‖ + ‖x 2 - x 3‖ := by
  rw [Crossing, apart_iff, nested_iff, not_lt, not_lt, and_comm]

/-- In dimension at least two, balls cross exactly when their spheres meet. -/
theorem crossing_iff_spheres (hE : 1 < Module.rank ℝ E) (x : Fin 4 → E) :
    Crossing x ↔ (dsphere (x 0) (x 1) ∩ dsphere (x 2) (x 3)).Nonempty := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hE)
  have hr : 0 ≤ ‖x 0 - x 1‖ / 2 := by positivity
  have hg := dist_centres x
  rw [crossing_iff, abs_le, dsphere, dsphere]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨u, hu, hd⟩ := exists_unit (midpoint ℝ (x 0) (x 1)) (midpoint ℝ (x 2) (x 3))
    have mem (t : ℝ) (ht : |t| = ‖x 0 - x 1‖ / 2) :
        midpoint ℝ (x 0) (x 1) + t • u ∈ sphere (midpoint ℝ (x 0) (x 1)) (‖x 0 - x 1‖ / 2) := by
      simp [norm_smul, hu, ht]
    refine (isPreconnected_sphere hE _ _).intermediate_value
      (mem (-(‖x 0 - x 1‖ / 2)) (by rw [abs_neg, abs_of_nonneg hr])) (mem _ (abs_of_nonneg hr))
      (f := fun z => dist z (midpoint ℝ (x 2) (x 3))) (by fun_prop) ⟨?_, ?_⟩
    · rw [hd, hg, abs_le]; constructor <;> linarith
    · rw [hd, hg]; exact le_trans (by linarith) (le_abs_self _)
  · rintro ⟨z, hz, hz'⟩
    rw [mem_sphere] at hz hz'
    have := dist_triangle_left (midpoint ℝ (x 0) (x 1)) (midpoint ℝ (x 2) (x 3)) z
    have := dist_triangle z (midpoint ℝ (x 0) (x 1)) (midpoint ℝ (x 2) (x 3))
    have := dist_triangle_right z (midpoint ℝ (x 0) (x 1)) (midpoint ℝ (x 2) (x 3))
    grind

/-! ### The four-point lemma -/

/-- The three pairings of four points, as permutations: `01|23`, `02|13`, `03|21`. -/
def pairing : Fin 3 → Equiv.Perm (Fin 4) := ![1, Equiv.swap 1 2, Equiv.swap 1 3]

omit [NormedSpace ℝ E] in
/-- The gap of a pairing lies between the difference and the sum of the two lengths of any other
pairing. -/
lemma gap_mem_Icc (y : Fin 4 → E) {i j : Fin 3} (h : i ≠ j) :
    let x := y ∘ pairing i
    gap (y ∘ pairing j) ∈ Icc |‖x 0 - x 1‖ - ‖x 2 - x 3‖| (‖x 0 - x 1‖ + ‖x 2 - x 3‖) := by
  intro x
  have : gap (y ∘ pairing j) = ‖(x 0 - x 1) + (x 2 - x 3)‖ ∨
      gap (y ∘ pairing j) = ‖(x 0 - x 1) - (x 2 - x 3)‖ := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | left; simp [x, gap, pairing, Equiv.swap_apply_def]; congr 1; abel1
      | right; simp [x, gap, pairing, Equiv.swap_apply_def]; congr 1; abel1
  rcases this with h | h <;> rw [h]
  · refine ⟨?_, norm_add_le _ _⟩
    rw [← norm_neg (x 2 - x 3), ← sub_neg_eq_add]
    exact abs_norm_sub_norm_le _ _
  · exact ⟨abs_norm_sub_norm_le _ _, norm_sub_le _ _⟩

/-- A disjoint pairing has the strictly largest gap of the three. -/
theorem gap_lt_of_apart {y : Fin 4 → E} {i j : Fin 3} (h : i ≠ j) (hi : Apart (y ∘ pairing i)) :
    gap (y ∘ pairing j) < gap (y ∘ pairing i) :=
  (gap_mem_Icc y h).2.trans_lt ((apart_iff _).1 hi)

/-- A nested pairing has the strictly smallest gap of the three. -/
theorem lt_gap_of_nested [Nontrivial E] {y : Fin 4 → E} {i j : Fin 3} (h : i ≠ j)
    (hi : Nested (y ∘ pairing i)) : gap (y ∘ pairing i) < gap (y ∘ pairing j) :=
  ((nested_iff _).1 hi).trans_le (gap_mem_Icc y h).1

/-- A disjoint pairing is strictly shorter than the two others (Bereg et al.). -/
theorem length_lt_of_apart {y : Fin 4 → E} {i j : Fin 3} (h : i ≠ j)
    (hi : Apart (y ∘ pairing i)) :
    ‖y (pairing i 0) - y (pairing i 1)‖ + ‖y (pairing i 2) - y (pairing i 3)‖ <
      ‖y (pairing j 0) - y (pairing j 1)‖ + ‖y (pairing j 2) - y (pairing j 3)‖ :=
  ((apart_iff _).1 hi).trans_le (gap_mem_Icc y h.symm).2

/-- **Four-point lemma, disjoint case.** At most one of the three pairings is disjoint. -/
theorem at_most_one_apart (y : Fin 4 → E) : {i | Apart (y ∘ pairing i)}.Subsingleton :=
  fun _ hi _ hj => by_contra fun h =>
    lt_asymm (gap_lt_of_apart h hi) (gap_lt_of_apart (Ne.symm h) hj)

/-- **Four-point lemma, nested case.** At most one of the three pairings is nested. -/
theorem at_most_one_nested [Nontrivial E] (y : Fin 4 → E) :
    {i | Nested (y ∘ pairing i)}.Subsingleton :=
  fun _ hi _ hj => by_contra fun h =>
    lt_asymm (lt_gap_of_nested h hi) (lt_gap_of_nested (Ne.symm h) hj)

/-- At least one of the three pairings crosses. -/
theorem exists_crossing [Nontrivial E] (y : Fin 4 → E) : ∃ i, Crossing (y ∘ pairing i) := by
  by_contra! h
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 3 => Apart (y ∘ pairing i)) (by simp)
  by_cases ha : Apart (y ∘ pairing i)
  · exact hij (at_most_one_apart y ha (he.mp ha))
  · have hn (k) (hk : ¬ Apart (y ∘ pairing k)) := by_contra fun hn => h k ⟨hk, hn⟩
    exact hij (at_most_one_nested y (hn i ha) (hn j (he ▸ ha)))

/-- For real numbers the sum and the difference of the lengths are the two other gaps. -/
lemma abs_add_sub (a b c d : ℝ) :
    |a - b| + |c - d| = max |a + c - (b + d)| |a + d - (c + b)| ∧
      |(|a - b| - |c - d|)| = min |a + c - (b + d)| |a + d - (c + b)| := by
  constructor <;> cases abs_cases (a - b) <;> cases abs_cases (c - d) <;> grind

/-- On the line, four distinct points have a disjoint and a nested pairing. -/
theorem line_pairings {y : Fin 4 → ℝ} (hy : y.Injective) :
    (∃ i, Apart (y ∘ pairing i)) ∧ ∃ i, Nested (y ∘ pairing i) := by
  have h {i j} (hij : i ≠ j) : y i ≠ y j := hy.ne hij
  have h1 : |y 0 + y 1 - (y 2 + y 3)| ≠ |y 0 + y 2 - (y 1 + y 3)| := by
    grind [abs_eq_abs, h (i := 0) (j := 3) (by decide), h (i := 1) (j := 2) (by decide)]
  have h2 : |y 0 + y 1 - (y 2 + y 3)| ≠ |y 0 + y 3 - (y 2 + y 1)| := by
    grind [abs_eq_abs, h (i := 0) (j := 2) (by decide), h (i := 1) (j := 3) (by decide)]
  have h3 : |y 0 + y 2 - (y 1 + y 3)| ≠ |y 0 + y 3 - (y 2 + y 1)| := by
    grind [abs_eq_abs, h (i := 0) (j := 1) (by decide), h (i := 2) (j := 3) (by decide)]
  simp only [apart_iff, nested_iff, Fin.exists_fin_succ, gap, Real.norm_eq_abs, abs_add_sub]
  simp [pairing, Equiv.swap_apply_def, add_comm (y 1) (y 2), add_comm (y 3) (y 1)]
  rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2 <;>
    rcases h3.lt_or_gt with h3 | h3 <;>
    first | (exfalso; linarith) | simp [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt]

end RandomBalls
