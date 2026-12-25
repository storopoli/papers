import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# The coin-tossing game: definitions and general lemmas

A sequence of `n` tosses is a `List Bool` of length `n`; `true` is a head (step `+1`) and
`false` a tail (step `-1`).  This file defines the four statistics of the paper and proves,
for every `n` and every sequence:

* that `Tmax` and `Tmin` really are the first times of the maximum and the minimum;
* the Peak lemma (Lemma 3 of the paper);
* the symmetry lemma (Lemma 2 of the paper) in counting form.
-/

namespace ArcsineCycle

/-- The heights `S_0, S_1, …, S_n` of the walk. -/
def heights (w : List Bool) : List Int :=
  w.scanl (fun s b => s + if b then 1 else -1) 0

/-- The heights `S_1, …, S_n` after each toss. -/
def after (w : List Bool) : List Int := (heights w).tail

/-- The maximum of `S_0, …, S_n`. -/
def maxH (w : List Bool) : Int := (heights w).foldl max 0

/-- The minimum of `S_0, …, S_n`. -/
def minH (w : List Bool) : Int := (heights w).foldl min 0

/-- Alice: the number of `1 ≤ k ≤ n` with `S_k > 0`. -/
def Ppos (w : List Bool) : Nat := (after w).countP (fun s => decide (0 < s))

/-- Carol: the number of `1 ≤ k ≤ n` with `S_k < 0`. -/
def Pneg (w : List Bool) : Nat := (after w).countP (fun s => decide (s < 0))

/-- Bob: the first `0 ≤ k ≤ n` at which `S_k` equals the maximum. -/
def Tmax (w : List Bool) : Nat := (heights w).idxOf (maxH w)

/-- Dave: the first `0 ≤ k ≤ n` at which `S_k` equals the minimum. -/
def Tmin (w : List Bool) : Nat := (heights w).idxOf (minH w)

/-! ## The definitions mean what they should -/

@[simp] theorem length_heights (w : List Bool) : (heights w).length = w.length + 1 := by
  simp [heights]

@[simp] theorem length_after (w : List Bool) : (after w).length = w.length := by
  simp [after]

theorem heights_eq_cons (w : List Bool) : heights w = 0 :: after w := by
  cases w <;> simp [heights, after, List.scanl]

theorem zero_mem_heights (w : List Bool) : (0 : Int) ∈ heights w := by
  rw [heights_eq_cons]; simp

private theorem le_foldl_max (l : List Int) (a : Int) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => exact le_trans (le_max_left a x) (ih (max a x))

private theorem mem_le_foldl_max (l : List Int) (a : Int) : ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max ys (max a x))
    · exact ih (max a y) x hx

private theorem foldl_max_mem (l : List Int) (a : Int) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    rcases ih (max a y) with h | h
    · rw [List.foldl_cons]
      rcases max_choice a y with h' | h'
      · left; rw [h, h']
      · right; rw [h, h']; exact List.mem_cons_self
    · right; rw [List.foldl_cons]; exact List.mem_cons_of_mem _ h

private theorem foldl_min_le (l : List Int) (a : Int) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => exact le_trans (ih (min a x)) (min_le_left a x)

private theorem foldl_min_le_mem (l : List Int) (a : Int) : ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (foldl_min_le ys (min a x)) (min_le_right a x)
    · exact ih (min a y) x hx

private theorem foldl_min_mem (l : List Int) (a : Int) :
    l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    rcases ih (min a y) with h | h
    · rw [List.foldl_cons]
      rcases min_choice a y with h' | h'
      · left; rw [h, h']
      · right; rw [h, h']; exact List.mem_cons_self
    · right; rw [List.foldl_cons]; exact List.mem_cons_of_mem _ h

private theorem ne_of_lt_idxOf (l : List Int) (a : Int) :
    ∀ k s, k < l.idxOf a → l[k]? = some s → s ≠ a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro k s hk hs
    rw [List.idxOf_cons] at hk
    split at hk
    · omega
    · rename_i hx
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
        subst hs; simpa using hx
      | succ k =>
        simp only [List.getElem?_cons_succ] at hs
        exact ih k s (by omega) hs

/-- Every height is at most `maxH`. -/
theorem le_maxH (w : List Bool) : ∀ s ∈ heights w, s ≤ maxH w :=
  mem_le_foldl_max _ _

/-- Every height is at least `minH`. -/
theorem minH_le (w : List Bool) : ∀ s ∈ heights w, minH w ≤ s :=
  foldl_min_le_mem _ _

theorem maxH_mem (w : List Bool) : maxH w ∈ heights w := by
  rcases foldl_max_mem (heights w) 0 with h | h
  · unfold maxH; rw [h]; exact zero_mem_heights w
  · exact h

theorem minH_mem (w : List Bool) : minH w ∈ heights w := by
  rcases foldl_min_mem (heights w) 0 with h | h
  · unfold minH; rw [h]; exact zero_mem_heights w
  · exact h

/-- The walk is at its maximum at time `Tmax`. -/
theorem heights_Tmax (w : List Bool) : (heights w)[Tmax w]? = some (maxH w) :=
  List.getElem?_idxOf (maxH_mem w)

/-- The walk is strictly below its maximum before time `Tmax`. -/
theorem lt_maxH_of_lt_Tmax (w : List Bool) (k : Nat) (s : Int) (hk : k < Tmax w)
    (hs : (heights w)[k]? = some s) : s < maxH w :=
  lt_of_le_of_ne (le_maxH w s (List.mem_of_getElem? hs)) (ne_of_lt_idxOf _ _ k s hk hs)

/-- The walk is at its minimum at time `Tmin`. -/
theorem heights_Tmin (w : List Bool) : (heights w)[Tmin w]? = some (minH w) :=
  List.getElem?_idxOf (minH_mem w)

/-- The walk is strictly above its minimum before time `Tmin`. -/
theorem minH_lt_of_lt_Tmin (w : List Bool) (k : Nat) (s : Int) (hk : k < Tmin w)
    (hs : (heights w)[k]? = some s) : minH w < s :=
  lt_of_le_of_ne (minH_le w s (List.mem_of_getElem? hs))
    (Ne.symm (ne_of_lt_idxOf _ _ k s hk hs))

theorem Tmax_le (w : List Bool) : Tmax w ≤ w.length := by
  have h := List.idxOf_lt_length_iff.mpr (maxH_mem w)
  rw [length_heights] at h
  unfold Tmax; omega

theorem Tmin_le (w : List Bool) : Tmin w ≤ w.length := by
  have h := List.idxOf_lt_length_iff.mpr (minH_mem w)
  rw [length_heights] at h
  unfold Tmin; omega

theorem Ppos_le (w : List Bool) : Ppos w ≤ w.length := by
  simpa [Ppos] using (List.countP_le_length (l := after w) (p := fun s => decide (0 < s)))

theorem Pneg_le (w : List Bool) : Pneg w ≤ w.length := by
  simpa [Pneg] using (List.countP_le_length (l := after w) (p := fun s => decide (s < 0)))

/-! ## The Peak lemma (Lemma 3) -/

/-- Lemma 3, first identity, written without subtraction:
`P⁺ + #{1 ≤ k ≤ T : S_k ≤ 0} = T + #{T < k ≤ n : S_k > 0}` with `T = T⁺`. -/
theorem peak_alice_bob (w : List Bool) :
    Ppos w + ((after w).take (Tmax w)).countP (fun s => decide (s ≤ 0))
      = Tmax w + ((after w).drop (Tmax w)).countP (fun s => decide (0 < s)) := by
  have hT : ((after w).take (Tmax w)).length = Tmax w := by
    simp [List.length_take, Tmax_le w]
  have h1 : Ppos w = ((after w).take (Tmax w)).countP (fun s => decide (0 < s))
      + ((after w).drop (Tmax w)).countP (fun s => decide (0 < s)) := by
    rw [← List.countP_append, List.take_append_drop]; rfl
  have h2 := List.length_eq_countP_add_countP (fun s : Int => decide (0 < s))
    (l := (after w).take (Tmax w))
  have h3 : ((after w).take (Tmax w)).countP (fun a => decide ¬(decide (0 < a) = true))
      = ((after w).take (Tmax w)).countP (fun s => decide (s ≤ 0)) :=
    List.countP_congr (fun x _ => by simp)
  omega

/-- Lemma 3, second identity, written without subtraction:
`T + #{T < k ≤ n : S_k < 0} = P⁻ + #{1 ≤ k ≤ T : S_k ≥ 0}` with `T = T⁺`. -/
theorem peak_bob_carol (w : List Bool) :
    Tmax w + ((after w).drop (Tmax w)).countP (fun s => decide (s < 0))
      = Pneg w + ((after w).take (Tmax w)).countP (fun s => decide (0 ≤ s)) := by
  have hT : ((after w).take (Tmax w)).length = Tmax w := by
    simp [List.length_take, Tmax_le w]
  have h1 : Pneg w = ((after w).take (Tmax w)).countP (fun s => decide (s < 0))
      + ((after w).drop (Tmax w)).countP (fun s => decide (s < 0)) := by
    rw [← List.countP_append, List.take_append_drop]; rfl
  have h2 := List.length_eq_countP_add_countP (fun s : Int => decide (s < 0))
    (l := (after w).take (Tmax w))
  have h3 : ((after w).take (Tmax w)).countP (fun a => decide ¬(decide (a < 0) = true))
      = ((after w).take (Tmax w)).countP (fun s => decide (0 ≤ s)) :=
    List.countP_congr (fun x _ => by simp)
  omega

/-! ## All sequences of `n` tosses -/

/-- The list of all `2^n` sequences of `n` tosses. -/
def allPaths : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allPaths n).map (true :: ·) ++ (allPaths n).map (false :: ·)

theorem mem_allPaths (n : Nat) (w : List Bool) : w ∈ allPaths n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allPaths]
  | succ n ih =>
    cases w with
    | nil => simp [allPaths]
    | cons b bs => cases b <;> simp [allPaths, ih]

theorem length_allPaths (n : Nat) : (allPaths n).length = 2 ^ n := by
  induction n with
  | zero => simp [allPaths]
  | succ n ih => simp [allPaths, ih]; omega

theorem nodup_allPaths (n : Nat) : (allPaths n).Nodup := by
  induction n with
  | zero => simp [allPaths]
  | succ n ih =>
    refine List.Nodup.append (ih.map ?_) (ih.map ?_) ?_
    · intro a b h; simpa using h
    · intro a b h; simpa using h
    · intro w h1 h2
      simp only [List.mem_map] at h1 h2
      obtain ⟨a, _, rfl⟩ := h1
      obtain ⟨b, _, hb⟩ := h2
      simp at hb

/-- The number of sequences of `n` tosses satisfying `p`. -/
def count (n : Nat) (p : List Bool → Bool) : Nat := (allPaths n).countP p

/-! ## The symmetry lemma (Lemma 2) -/

/-- Exchange heads and tails. -/
def flip (w : List Bool) : List Bool := w.map (!·)

private theorem scanl_flip (w : List Bool) (a : Int) :
    (w.map (!·)).scanl (fun s b => s + if b then 1 else -1) (-a)
      = (w.scanl (fun s b => s + if b then 1 else -1) a).map (-·) := by
  induction w generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.scanl_cons]
    have h : (-a + if (!b) = true then (1 : Int) else -1) = -(a + if b = true then 1 else -1) := by
      cases b <;> simp <;> ring
    rw [h, ih]

theorem heights_flip (w : List Bool) : heights (flip w) = (heights w).map (-·) := by
  have := scanl_flip w 0
  simpa [heights, flip] using this

theorem after_flip (w : List Bool) : after (flip w) = (after w).map (-·) := by
  simp [after, heights_flip]

private theorem foldl_max_neg (l : List Int) (a : Int) :
    (l.map (-·)).foldl max (-a) = -(l.foldl min a) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [max_neg_neg, ih]

private theorem foldl_min_neg (l : List Int) (a : Int) :
    (l.map (-·)).foldl min (-a) = -(l.foldl max a) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [min_neg_neg, ih]

private theorem idxOf_neg (l : List Int) (a : Int) : (l.map (-·)).idxOf (-a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons, ih]
    simp

theorem maxH_flip (w : List Bool) : maxH (flip w) = -minH w := by
  have := foldl_max_neg (heights w) 0
  simpa [maxH, minH, heights_flip] using this

theorem minH_flip (w : List Bool) : minH (flip w) = -maxH w := by
  have := foldl_min_neg (heights w) 0
  simpa [maxH, minH, heights_flip] using this

theorem Ppos_flip (w : List Bool) : Ppos (flip w) = Pneg w := by
  simp only [Ppos, Pneg, after_flip, List.countP_map]
  exact List.countP_congr (fun x _ => by simp)

theorem Pneg_flip (w : List Bool) : Pneg (flip w) = Ppos w := by
  simp only [Ppos, Pneg, after_flip, List.countP_map]
  exact List.countP_congr (fun x _ => by simp)

theorem Tmax_flip (w : List Bool) : Tmax (flip w) = Tmin w := by
  simp only [Tmax, Tmin, heights_flip, maxH_flip, idxOf_neg]

theorem Tmin_flip (w : List Bool) : Tmin (flip w) = Tmax w := by
  simp only [Tmax, Tmin, heights_flip, minH_flip, idxOf_neg]

/-- Flipping all coins does not change how many sequences satisfy a property. -/
theorem count_flip (n : Nat) (p : List Bool → Bool) :
    count n (fun w => p (flip w)) = count n p := by
  unfold count
  induction n generalizing p with
  | zero => simp [allPaths, flip]
  | succ n ih =>
    simp only [allPaths, List.countP_append, List.countP_map]
    have h1 := ih (fun w => p (false :: w))
    have h2 := ih (fun w => p (true :: w))
    have e1 : ((fun w => p (flip w)) ∘ fun x => true :: x) = fun w => p (false :: flip w) := by
      funext w; simp [flip]
    have e2 : ((fun w => p (flip w)) ∘ fun x => false :: x) = fun w => p (true :: flip w) := by
      funext w; simp [flip]
    have e3 : (p ∘ fun x => true :: x) = fun w => p (true :: w) := rfl
    have e4 : (p ∘ fun x => false :: x) = fun w => p (false :: w) := rfl
    rw [e1, e2, e3, e4, h1, h2]; omega

/-- Lemma 2: Alice beats Bob on exactly as many sequences as Carol beats Dave. -/
theorem alice_bob_eq_carol_dave (n : Nat) :
    count n (fun w => decide (Tmax w < Ppos w)) = count n (fun w => decide (Tmin w < Pneg w)) := by
  rw [← count_flip n (fun w => decide (Tmax w < Ppos w))]
  simp only [Tmax_flip, Ppos_flip]

/-- Lemma 2: Bob beats Alice on exactly as many sequences as Dave beats Carol. -/
theorem bob_alice_eq_dave_carol (n : Nat) :
    count n (fun w => decide (Ppos w < Tmax w)) = count n (fun w => decide (Pneg w < Tmin w)) := by
  rw [← count_flip n (fun w => decide (Ppos w < Tmax w))]
  simp only [Tmax_flip, Ppos_flip]

/-- Lemma 2: Bob beats Carol on exactly as many sequences as Dave beats Alice. -/
theorem bob_carol_eq_dave_alice (n : Nat) :
    count n (fun w => decide (Pneg w < Tmax w)) = count n (fun w => decide (Ppos w < Tmin w)) := by
  rw [← count_flip n (fun w => decide (Pneg w < Tmax w))]
  simp only [Tmax_flip, Pneg_flip]

/-- Lemma 2: Carol beats Bob on exactly as many sequences as Alice beats Dave. -/
theorem carol_bob_eq_alice_dave (n : Nat) :
    count n (fun w => decide (Tmax w < Pneg w)) = count n (fun w => decide (Tmin w < Ppos w)) := by
  rw [← count_flip n (fun w => decide (Tmax w < Pneg w))]
  simp only [Tmax_flip, Pneg_flip]

/-- Lemma 2: the diagonal game between Alice and Carol is fair. -/
theorem alice_carol_fair (n : Nat) :
    count n (fun w => decide (Pneg w < Ppos w)) = count n (fun w => decide (Ppos w < Pneg w)) := by
  rw [← count_flip n (fun w => decide (Pneg w < Ppos w))]
  simp only [Pneg_flip, Ppos_flip]

/-- Lemma 2: the diagonal game between Bob and Dave is fair. -/
theorem bob_dave_fair (n : Nat) :
    count n (fun w => decide (Tmin w < Tmax w)) = count n (fun w => decide (Tmax w < Tmin w)) := by
  rw [← count_flip n (fun w => decide (Tmin w < Tmax w))]
  simp only [Tmin_flip, Tmax_flip]

/-- The mirror half of Proposition 1: `P⁺` and `P⁻` have the same distribution. -/
theorem Ppos_dist_eq_Pneg (n k : Nat) :
    count n (fun w => decide (Ppos w = k)) = count n (fun w => decide (Pneg w = k)) := by
  rw [← count_flip n (fun w => decide (Ppos w = k))]
  simp only [Ppos_flip]

/-- The mirror half of Proposition 1: `T⁺` and `T⁻` have the same distribution. -/
theorem Tmax_dist_eq_Tmin (n k : Nat) :
    count n (fun w => decide (Tmax w = k)) = count n (fun w => decide (Tmin w = k)) := by
  rw [← count_flip n (fun w => decide (Tmax w = k))]
  simp only [Tmax_flip]

end ArcsineCycle
