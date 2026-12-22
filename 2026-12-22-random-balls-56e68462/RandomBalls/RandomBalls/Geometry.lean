import Mathlib

/-!
# Four points and three pairings

`dball a b` is the closed ball with diameter `ab` in a real normed space. This file contains the
criteria for two such balls to be disjoint, nested or crossing, and the four-point lemmas:
among the three ways to pair four points at most one gives disjoint balls and at most one gives
nested balls.
-/

open Metric Set

namespace RandomBalls

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed ball with centre `(a + b) / 2` and radius `‖a - b‖ / 2`. -/
noncomputable def dball (a b : E) : Set E := closedBall (midpoint ℝ a b) (‖a - b‖ / 2)

/-- The open ball with the same centre and radius as `dball a b`. -/
noncomputable def oball (a b : E) : Set E := ball (midpoint ℝ a b) (‖a - b‖ / 2)

/-- The sphere with the same centre and radius as `dball a b`. -/
noncomputable def dsphere (a b : E) : Set E := sphere (midpoint ℝ a b) (‖a - b‖ / 2)

/-- The balls on `ab` and `cd` have no common point. -/
def Apart (a b c d : E) : Prop := Disjoint (dball a b) (dball c d)

/-- One of the balls on `ab` and `cd` lies in the open ball given by the other. -/
def Nested (a b c d : E) : Prop := dball a b ⊆ oball c d ∨ dball c d ⊆ oball a b

/-- The balls on `ab` and `cd` are neither disjoint nor nested. -/
def Crossing (a b c d : E) : Prop := ¬ Apart a b c d ∧ ¬ Nested a b c d

/-- Twice the distance between the midpoints of `ab` and `cd`. -/
def gap (a b c d : E) : ℝ := ‖a + b - (c + d)‖

lemma dball_comm (a b : E) : dball a b = dball b a := by
  simp only [dball, midpoint_comm (R := ℝ) a b, norm_sub_rev a b]

lemma left_mem_dball (a b : E) : a ∈ dball a b := by
  rw [dball, mem_closedBall, dist_left_midpoint, dist_eq_norm, Real.norm_ofNat]
  linarith

lemma dist_midpoints (a b c d : E) :
    dist (midpoint ℝ a b) (midpoint ℝ c d) = gap a b c d / 2 := by
  rw [dist_eq_norm, gap, midpoint_eq_smul_add, midpoint_eq_smul_add, ← smul_sub, norm_smul]
  norm_num
  ring

/-- Criterion for disjoint balls. -/
theorem apart_iff (a b c d : E) : Apart a b c d ↔ ‖a - b‖ + ‖c - d‖ < gap a b c d := by
  rw [Apart, dball, dball, disjoint_closedBall_closedBall_iff (by positivity) (by positivity),
    dist_midpoints]
  constructor <;> intro h <;> linarith

/-- A closed ball lies in an open ball iff `dist x y + r < s`. -/
theorem closedBall_subset_ball_iff' [Nontrivial E] {x y : E} {r s : ℝ} (hr : 0 ≤ r) :
    closedBall x r ⊆ ball y s ↔ dist x y + r < s := by
  constructor
  · intro h
    obtain ⟨u, hu, hxu⟩ : ∃ u : E, ‖u‖ = 1 ∧ x - y = ‖x - y‖ • u := by
      by_cases hxy : x - y = 0
      · obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one)
        exact ⟨u, hu, by simp [hxy]⟩
      · refine ⟨‖x - y‖⁻¹ • (x - y), ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hxy)]
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hxy), one_smul]
    have hz : x + r • u ∈ closedBall x r := by
      simp [norm_smul, hu, abs_of_nonneg hr]
    have := h hz
    rw [mem_ball, dist_eq_norm] at this
    have e : x + r • u - y = (‖x - y‖ + r) • u := by
      rw [add_smul, ← hxu]; abel
    rw [e, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at this
    rwa [dist_eq_norm]
  · intro h z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith [dist_triangle z x y]

/-- Criterion for nested balls. -/
theorem nested_iff [Nontrivial E] (a b c d : E) :
    Nested a b c d ↔ gap a b c d < |‖a - b‖ - ‖c - d‖| := by
  rw [Nested, dball, dball, oball, oball, closedBall_subset_ball_iff' (by positivity),
    closedBall_subset_ball_iff' (by positivity), dist_comm (midpoint ℝ c d), dist_midpoints,
    lt_abs]
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

/-- Criterion for crossing balls. -/
theorem crossing_iff [Nontrivial E] (a b c d : E) :
    Crossing a b c d ↔
      |‖a - b‖ - ‖c - d‖| ≤ gap a b c d ∧ gap a b c d ≤ ‖a - b‖ + ‖c - d‖ := by
  rw [Crossing, apart_iff, nested_iff, not_lt, not_lt, and_comm]

/-- In dimension at least two, balls cross exactly when their spheres meet. -/
theorem crossing_iff_spheres (hE : 1 < Module.rank ℝ E) (a b c d : E) :
    Crossing a b c d ↔ (dsphere a b ∩ dsphere c d).Nonempty := by
  have : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact lt_trans zero_lt_one hE
  rw [crossing_iff]
  set x := midpoint ℝ a b with hx
  set y := midpoint ℝ c d with hy
  have hg : gap a b c d = 2 * dist x y := by rw [dist_midpoints]; ring
  set r := ‖a - b‖ / 2 with hr
  set s := ‖c - d‖ / 2 with hs
  have hr0 : 0 ≤ r := by positivity
  have hab : ‖a - b‖ = 2 * r := by rw [hr]; ring
  have hcd : ‖c - d‖ = 2 * s := by rw [hs]; ring
  rw [hg, hab, hcd, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨u, hu, hxu⟩ : ∃ u : E, ‖u‖ = 1 ∧ x - y = ‖x - y‖ • u := by
      by_cases hxy : x - y = 0
      · obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one)
        exact ⟨u, hu, by simp [hxy]⟩
      · refine ⟨‖x - y‖⁻¹ • (x - y), ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hxy)]
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hxy), one_smul]
    have far : dist (x + r • u) y = dist x y + r := by
      have e : x + r • u - y = (‖x - y‖ + r) • u := by
        rw [add_smul, ← hxu]; abel
      rw [dist_eq_norm, e, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity),
        dist_eq_norm]
    have near : dist (x - r • u) y = |dist x y - r| := by
      have e : x - r • u - y = (‖x - y‖ - r) • u := by
        rw [sub_smul, ← hxu]; abel
      rw [dist_eq_norm, e, norm_smul, hu, mul_one, Real.norm_eq_abs, dist_eq_norm]
    have m1 : x - r • u ∈ sphere x r := by
      simp [norm_smul, hu, abs_of_nonneg hr0]
    have m2 : x + r • u ∈ sphere x r := by
      simp [norm_smul, hu, abs_of_nonneg hr0]
    have key := (isPreconnected_sphere hE x r).intermediate_value m1 m2
      (f := fun z => dist z y) (by fun_prop)
    have hsm : s ∈ Icc (dist (x - r • u) y) (dist (x + r • u) y) := by
      rw [near, far]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    obtain ⟨z, hz, hzs⟩ := key hsm
    exact ⟨z, hz, hzs⟩
  · rintro ⟨z, hz1, hz2⟩
    have h1 : dist z x = r := hz1
    have h2 : dist z y = s := hz2
    have t1 := dist_triangle x z y
    have t2 := dist_triangle z x y
    have t3 := dist_triangle z y x
    rw [dist_comm x z] at t1
    rw [dist_comm y x] at t3
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-! ### The four-point lemmas -/

omit [NormedSpace ℝ E] in
lemma gap_swap₁ (a b c d : E) : gap a c b d ≤ ‖a - b‖ + ‖c - d‖ := by
  have : a + c - (b + d) = (a - b) + (c - d) := by abel
  rw [gap, this]; exact norm_add_le _ _

omit [NormedSpace ℝ E] in
lemma le_gap_swap₁ (a b c d : E) : |‖a - b‖ - ‖c - d‖| ≤ gap a c b d := by
  have : a + c - (b + d) = (a - b) - (d - c) := by abel
  rw [gap, this, norm_sub_rev c d]; exact abs_norm_sub_norm_le _ _

omit [NormedSpace ℝ E] in
lemma gap_swap₂ (a b c d : E) : gap a d b c ≤ ‖a - b‖ + ‖c - d‖ := by
  have := gap_swap₁ a b d c
  rwa [norm_sub_rev d c] at this

omit [NormedSpace ℝ E] in
lemma le_gap_swap₂ (a b c d : E) : |‖a - b‖ - ‖c - d‖| ≤ gap a d b c := by
  have := le_gap_swap₁ a b d c
  rwa [norm_sub_rev d c] at this

omit [NormedSpace ℝ E] in
lemma gap_perm (a b c d : E) : gap a b c d = gap a b d c := by rw [gap, gap, add_comm c d]

/-- A disjoint pairing has the strictly largest gap of the three. -/
theorem gap_lt_of_apart {a b c d : E} (h : Apart a b c d) :
    gap a c b d < gap a b c d ∧ gap a d b c < gap a b c d := by
  rw [apart_iff] at h
  exact ⟨(gap_swap₁ a b c d).trans_lt h, (gap_swap₂ a b c d).trans_lt h⟩

/-- A nested pairing has the strictly smallest gap of the three. -/
theorem lt_gap_of_nested [Nontrivial E] {a b c d : E} (h : Nested a b c d) :
    gap a b c d < gap a c b d ∧ gap a b c d < gap a d b c := by
  rw [nested_iff] at h
  exact ⟨h.trans_le (le_gap_swap₁ a b c d), h.trans_le (le_gap_swap₂ a b c d)⟩

/-- A disjoint pairing is strictly shorter than the two others
(the argument of Bereg et al., Proposition 1). -/
theorem length_lt_of_apart {a b c d : E} (h : Apart a b c d) :
    ‖a - b‖ + ‖c - d‖ < ‖a - c‖ + ‖b - d‖ ∧ ‖a - b‖ + ‖c - d‖ < ‖a - d‖ + ‖b - c‖ := by
  rw [apart_iff] at h
  exact ⟨h.trans_le (gap_swap₁ a c b d), h.trans_le ((gap_perm a b c d).le.trans
    (gap_swap₁ a d b c))⟩

/-- **Four-point lemma, disjoint case.** At most one of the three pairings is disjoint. -/
theorem at_most_one_apart (a b c d : E) :
    ¬ (Apart a b c d ∧ Apart a c b d) ∧ ¬ (Apart a b c d ∧ Apart a d b c) ∧
      ¬ (Apart a c b d ∧ Apart a d b c) := by
  refine ⟨fun ⟨h, k⟩ => ?_, fun ⟨h, k⟩ => ?_, fun ⟨h, k⟩ => ?_⟩
  · exact lt_asymm (gap_lt_of_apart h).1 (gap_lt_of_apart k).1
  · have := (gap_lt_of_apart k).1
    exact lt_asymm (gap_lt_of_apart h).2 (by rwa [gap_perm a b d c, ] at this)
  · have h1 := (gap_lt_of_apart h).2
    have h2 := (gap_lt_of_apart k).2
    rw [gap_perm a d c b] at h1
    rw [gap_perm a c d b] at h2
    exact lt_asymm h1 h2

/-- **Four-point lemma, nested case.** At most one of the three pairings is nested. -/
theorem at_most_one_nested [Nontrivial E] (a b c d : E) :
    ¬ (Nested a b c d ∧ Nested a c b d) ∧ ¬ (Nested a b c d ∧ Nested a d b c) ∧
      ¬ (Nested a c b d ∧ Nested a d b c) := by
  refine ⟨fun ⟨h, k⟩ => ?_, fun ⟨h, k⟩ => ?_, fun ⟨h, k⟩ => ?_⟩
  · exact lt_asymm (lt_gap_of_nested h).1 (lt_gap_of_nested k).1
  · have := (lt_gap_of_nested k).1
    exact lt_asymm (lt_gap_of_nested h).2 (by rwa [gap_perm a b d c] at this)
  · have h1 := (lt_gap_of_nested h).2
    have h2 := (lt_gap_of_nested k).2
    rw [gap_perm a d c b] at h1
    rw [gap_perm a c d b] at h2
    exact lt_asymm h1 h2

/-- At least one of the three pairings crosses. -/
theorem exists_crossing [Nontrivial E] (a b c d : E) :
    Crossing a b c d ∨ Crossing a c b d ∨ Crossing a d b c := by
  obtain ⟨p, q, r⟩ := at_most_one_apart a b c d
  obtain ⟨p', q', r'⟩ := at_most_one_nested a b c d
  unfold Crossing
  tauto

end Normed

/-! ### The real line -/

/-- Disjoint intervals in terms of the order of the endpoints. -/
lemma line_apart_iff (a b c d : ℝ) : Apart a b c d ↔
    (a < c ∧ a < d ∧ b < c ∧ b < d) ∨ (c < a ∧ d < a ∧ c < b ∧ d < b) := by
  simp only [apart_iff, gap, Real.norm_eq_abs]
  constructor
  · intro h
    rcases abs_cases (a + b - (c + d)) with h1 | h1
    · right
      have := le_abs_self (a - b); have := neg_abs_le (a - b)
      have := le_abs_self (c - d); have := neg_abs_le (c - d)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · left
      have := le_abs_self (a - b); have := neg_abs_le (a - b)
      have := le_abs_self (c - d); have := neg_abs_le (c - d)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · rw [abs_of_neg (a := a + b - (c + d)) (by linarith)]
      rcases abs_cases (a - b) with h | h <;> rcases abs_cases (c - d) with k | k <;> linarith
    · rw [abs_of_pos (a := a + b - (c + d)) (by linarith)]
      rcases abs_cases (a - b) with h | h <;> rcases abs_cases (c - d) with k | k <;> linarith

/-- If `a` and `b` lie strictly between `c` and `d`, the pairing is nested. -/
lemma line_nested_of_between {a b c d : ℝ} (h1 : c < a) (h2 : a < d) (h3 : c < b) (h4 : b < d) :
    Nested a b c d := by
  rw [nested_iff, gap, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, lt_abs]
  right
  rw [abs_of_neg (a := c - d) (by linarith)]
  rcases abs_cases (a - b) with h | h <;> rcases abs_cases (a + b - (c + d)) with k | k <;>
    linarith

lemma nested_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c d : E}
    (h : Nested a b c d) : Nested c d a b := Or.symm h

lemma nested_flip {a b c d : ℝ} (h : Nested a b c d) : Nested a b d c := by
  rw [nested_iff] at h ⊢
  rwa [gap_perm, norm_sub_rev d c]

/-- On the line, four distinct points have a disjoint pairing. -/
theorem line_apart {a b c d : ℝ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Apart a b c d ∨ Apart a c b d ∨ Apart a d b c := by
  simp only [line_apart_iff]
  grind

/-- On the line, four distinct points have a nested pairing. -/
theorem line_nested {a b c d : ℝ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Nested a b c d ∨ Nested a c b d ∨ Nested a d b c := by
  have key : ∀ p q r s : ℝ, (r < p ∧ p < s ∧ r < q ∧ q < s) ∨ (s < p ∧ p < r ∧ s < q ∧ q < r) ∨
      (p < r ∧ r < q ∧ p < s ∧ s < q) ∨ (q < r ∧ r < p ∧ q < s ∧ s < p) → Nested p q r s := by
    rintro p q r s (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact line_nested_of_between h1 h2 h3 h4
    · exact nested_flip (line_nested_of_between h1 h2 h3 h4)
    · exact nested_symm (line_nested_of_between h1 h2 h3 h4)
    · exact nested_symm (nested_flip (line_nested_of_between h1 h2 h3 h4))
  have : ∀ p q r s : ℝ, ¬ Nested p q r s → ¬ _ := fun p q r s h k => h (key p q r s k)
  by_contra hcon
  push Not at hcon
  have h1 := this _ _ _ _ hcon.1
  have h2 := this _ _ _ _ hcon.2.1
  have h3 := this _ _ _ _ hcon.2.2
  grind

end RandomBalls
