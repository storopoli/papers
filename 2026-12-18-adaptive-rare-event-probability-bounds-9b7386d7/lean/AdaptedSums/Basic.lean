import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Machine-checked instances of "Sharp tail bounds for adapted sums in terms of their compensators"

This file checks two things from the paper, for adaptive strategies with binary
observations written as finite decision trees.

* **Lower tail, one event allowed** (Theorems "Boundary crossing" and "Constant boundary"
  at `m = 1`). For every strategy and every real `a`,
  `P(S_n ≤ 1, A_n ≥ a) ≤ e^{-(a-1)} + (a-1) e^{-a} = H_1(a - 1)`.
  At `a = 2` the bound `e⁻¹ + e⁻²` is the exact supremum (`sharp_one_event`), and it is
  strictly below Freedman's `2 e⁻¹` (`lt_freedman`).

* **The conjecture of Derman, Lieberman and Ross** is false for three heads in four flips
  with budget `5/2` (`dlr_not_optimal`): their policy wins with probability `2695/4096`,
  and starting with `7/10` wins with probability `3299/5000`.

What is *not* formalized: general filtrations and auxiliary randomness, observations in
`[0, 1]`, cutoffs `m ≥ 2`, and every other result of the paper.
-/

namespace AdaptedSums

open Real Filter Topology

/-- An adaptive strategy for binary observations, as a finite decision tree. At a node the
next indicator has conditional probability `p`; the strategy continues with `onOne` after a
success and with `onZero` after a failure. -/
inductive Strat (α : Type) where
  | stop : Strat α
  | step (p : α) (onOne onZero : Strat α) : Strat α

/-! ## Lower tail with one event allowed -/

/-- Every conditional probability lies in `[0, 1]`. -/
def Valid : Strat ℝ → Prop
  | .stop => True
  | .step p t₁ t₀ => 0 ≤ p ∧ p ≤ 1 ∧ Valid t₁ ∧ Valid t₀

/-- `lowerTail m a t s A` is the probability that a run of `t`, started with count `s` and
compensator `A`, ends with count at most `m` and compensator at least `a`. -/
noncomputable def lowerTail (m : ℕ) (a : ℝ) : Strat ℝ → ℕ → ℝ → ℝ
  | .stop, s, A => if s ≤ m ∧ a ≤ A then 1 else 0
  | .step p t₁ t₀, s, A =>
      p * lowerTail m a t₁ (s + 1) (A + p) + (1 - p) * lowerTail m a t₀ s (A + p)

/-- The paper's `H_m(x) = ∑_{k ≤ m} x/(x+k) · π_k(x+k)` with `π_k(t) = e^{-t} t^k / k!`. -/
noncomputable def H (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), x / (x + k) * (exp (-(x + k)) * (x + k) ^ k / k.factorial)

/-- `V0 x = H_1(x)`: the chance that a unit-rate Poisson process has no arrival by time `x`
or at most one arrival by time `x + 1`. -/
noncomputable def V0 (x : ℝ) : ℝ := exp (-x) + x * exp (-(x + 1))

lemma H_one {x : ℝ} (hx : 0 < x) : H 1 x = V0 x := by
  have h1 : x + 1 ≠ 0 := by positivity
  simp [H, V0, Finset.sum_range_succ, hx.ne']
  field_simp

/-- The supermartingale bound: the value from count `s` and compensator `A`. -/
noncomputable def bound (a : ℝ) (s : ℕ) (A : ℝ) : ℝ :=
  if s = 0 then (if a - 1 ≤ A then 1 else V0 (a - 1 - A))
  else if s = 1 then (if a ≤ A then 1 else exp (-(a - A)))
  else 0

lemma exp_neg_one_le_half : exp (-1) ≤ 1 / 2 := by
  have := exp_neg_one_lt_d9
  norm_num at this ⊢
  linarith

lemma V0_eq (y : ℝ) : V0 y = exp (-y) * (1 + exp (-1) * y) := by
  unfold V0
  rw [neg_add, exp_add]
  ring

lemma V0_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ V0 y := by
  unfold V0
  positivity

lemma V0_le_one {y : ℝ} (hy : 0 ≤ y) : V0 y ≤ 1 := by
  have h1 : 1 + exp (-1) * y ≤ exp y := by
    nlinarith [add_one_le_exp y, exp_neg_one_le_half, exp_pos (-1)]
  have h2 : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
  rw [V0_eq]
  calc exp (-y) * (1 + exp (-1) * y) ≤ exp (-y) * exp y :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = 1 := h2

/-- A differentiable function with nonpositive derivative on `(0, b)` satisfies `f b ≤ f 0`. -/
lemma le_of_deriv_nonpos (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ t, 0 < t → t < b → f' t ≤ 0) : f b ≤ f 0 := by
  have hanti : AntitoneOn f (Set.Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
    · exact fun t _ => (hf t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf t).deriv]
      exact h t ht.1 ht.2
  exact hanti (Set.left_mem_Icc.2 hb) (Set.right_mem_Icc.2 hb) hb

/-- Convexity of `V0` at zero: `V0` lies above its tangent line there. -/
lemma tangent_le_V0 {y : ℝ} (hy : 0 ≤ y) : 1 - y * (1 - exp (-1)) ≤ V0 y := by
  set ε := exp (-1) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε2 : ε ≤ 1 / 2 := exp_neg_one_le_half
  have key : exp y * (1 - y * (1 - ε)) - ε * y ≤ exp 0 * (1 - 0 * (1 - ε)) - ε * 0 := by
    refine le_of_deriv_nonpos (fun t => exp t * (1 - t * (1 - ε)) - ε * t)
      (fun t => exp t * (1 - t * (1 - ε)) + exp t * (-(1 - ε)) - ε) (fun t => ?_) hy
      (fun t ht _ => ?_)
    · have h := ((Real.hasDerivAt_exp t).fun_mul
        (((hasDerivAt_id t).mul_const (1 - ε)).const_sub 1)).fun_sub
        ((hasDerivAt_id t).const_mul ε)
      convert h using 1 <;> simp
    · have hE : 0 < exp t := exp_pos t
      have hE1 : exp t * (1 - t) ≤ 1 := by
        have h1 := add_one_le_exp (-t)
        have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
        nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
      nlinarith [mul_nonneg hε0.le (sub_nonneg.2 hE1),
        mul_nonneg (mul_nonneg hE.le ht.le) (sub_nonneg.2 hε2)]
  have h2 : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
  rw [V0_eq]
  simp only [exp_zero] at key
  have h3 : exp (-y) * (exp y * (1 - y * (1 - ε))) ≤ exp (-y) * (1 + ε * y) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  calc 1 - y * (1 - ε) = exp (-y) * exp y * (1 - y * (1 - ε)) := by rw [h2]; ring
    _ = exp (-y) * (exp y * (1 - y * (1 - ε))) := by ring
    _ ≤ exp (-y) * (1 + ε * y) := h3

/-- The chord of the exponential on `[-1, 0]`. -/
lemma exp_neg_le_chord {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    exp (-u) ≤ 1 - u * (1 - exp (-1)) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) (sub_nonneg.2 h1) h0
    (by ring : 1 - u + u = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, exp_zero] at h
  linarith

/-- One-step inequality below the threshold: a step of size `p ≤ x` does not increase the value. -/
lemma step_below {x p : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x) :
    p * exp (-(x + 1 - p)) + (1 - p) * V0 (x - p) ≤ V0 x := by
  set ε := exp (-1) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε2 : ε ≤ 1 / 2 := exp_neg_one_le_half
  have key : exp p * ((1 - p) * (1 + ε * x) + ε * p ^ 2)
      ≤ exp 0 * ((1 - 0) * (1 + ε * x) + ε * 0 ^ 2) := by
    refine le_of_deriv_nonpos (fun t => exp t * ((1 - t) * (1 + ε * x) + ε * t ^ 2))
      (fun t => exp t * ((1 - t) * (1 + ε * x) + ε * t ^ 2)
        + exp t * (-(1 + ε * x) + ε * (2 * t))) (fun t => ?_) hp0 (fun t ht htp => ?_)
    · have h := (Real.hasDerivAt_exp t).fun_mul
        ((((hasDerivAt_id t).const_sub 1).mul_const (1 + ε * x)).fun_add
          (((hasDerivAt_id t).pow 2).const_mul ε))
      convert h using 1 <;> simp
    · have hE : 0 < exp t := exp_pos t
      have hk : 0 ≤ ε * (x - t) + (1 - 2 * ε) := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg hE.le ht.le) hk]
  have e1 : exp (-(x + 1 - p)) = exp (-x) * ε * exp p := by
    rw [hε, ← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp (-(x - p)) = exp (-x) * exp p := by
    rw [← exp_add]; congr 1; ring
  simp only [exp_zero] at key
  rw [V0_eq, V0_eq, e1, e2]
  have h3 := mul_le_mul_of_nonneg_left key (exp_pos (-x)).le
  calc p * (exp (-x) * ε * exp p) + (1 - p) * (exp (-x) * exp p * (1 + ε * (x - p)))
      = exp (-x) * (exp p * ((1 - p) * (1 + ε * x) + ε * p ^ 2)) := by ring
    _ ≤ exp (-x) * (1 * ((1 - 0) * (1 + ε * x) + ε * 0 ^ 2)) := h3
    _ = exp (-x) * (1 + ε * x) := by ring

/-- One-step inequality at a hit: a step of size `p ≥ x` reaches the threshold on a failure. -/
lemma step_hit {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hp1 : p ≤ 1) :
    p * exp (-(x + 1 - p)) + (1 - p) ≤ V0 x := by
  have hc := exp_neg_le_chord (u := x + 1 - p) (by linarith) (by linarith)
  have hε1 : exp (-1) ≤ 1 := by linarith [exp_neg_one_le_half]
  have ht := tangent_le_V0 hx
  have h1 : p * exp (-(x + 1 - p)) ≤ p * (1 - (x + 1 - p) * (1 - exp (-1))) :=
    mul_le_mul_of_nonneg_left hc (by linarith)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hxp) (sub_nonneg.2 hp1)) (sub_nonneg.2 hε1)]

lemma bound_nonneg (a : ℝ) (s : ℕ) (A : ℝ) : 0 ≤ bound a s A := by
  unfold bound
  split_ifs with h0 hA h1 hA'
  · exact zero_le_one
  · exact V0_nonneg (by linarith)
  · exact zero_le_one
  · exact (exp_pos _).le
  · exact le_rfl

lemma bound_le_one (a : ℝ) (s : ℕ) (A : ℝ) : bound a s A ≤ 1 := by
  unfold bound
  split_ifs with h0 hA h1 hA'
  · exact le_rfl
  · exact V0_le_one (by linarith)
  · exact le_rfl
  · exact exp_le_one_iff.2 (by linarith)
  · exact zero_le_one

/-- The supermartingale property of `bound` (the paper's one-step lemma at `m = 1`). -/
lemma bound_step (a : ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℕ) (A : ℝ) :
    p * bound a (s + 1) (A + p) + (1 - p) * bound a s (A + p) ≤ bound a s A := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 h1
  have u1 := mul_le_mul_of_nonneg_left (bound_le_one a (s + 1) (A + p)) h0
  have u0 := mul_le_mul_of_nonneg_left (bound_le_one a s (A + p)) hq
  rcases s with _ | _ | s
  · -- count 0
    by_cases hA : a - 1 ≤ A
    · have hR : bound a 0 A = 1 := by simp [bound, hA]
      rw [hR]; linarith
    · have hR : bound a 0 A = V0 (a - 1 - A) := by simp [bound, hA]
      have hna : ¬ a ≤ A + p := by linarith
      have hS : bound a (0 + 1) (A + p) = exp (-(a - 1 - A + 1 - p)) := by
        simp only [bound, zero_add, one_ne_zero, ite_false, ite_true, hna]
        congr 1; ring
      rw [hR, hS]
      by_cases hp : a - 1 ≤ A + p
      · have hZ : bound a 0 (A + p) = 1 := by simp [bound, hp]
        rw [hZ, mul_one]
        exact step_hit (by linarith) (by linarith) h1
      · have hZ : bound a 0 (A + p) = V0 (a - 1 - A - p) := by
          simp only [bound, ite_true, hp, ite_false]
          congr 1; ring
        rw [hZ]
        exact step_below h0 (by linarith)
  · -- count 1
    have hS : bound a (0 + 1 + 1) (A + p) = 0 := by simp [bound]
    rw [hS, mul_zero, zero_add]
    by_cases hA : a ≤ A
    · have hR : bound a (0 + 1) A = 1 := by simp [bound, hA]
      rw [hR]; linarith
    · have hR : bound a (0 + 1) A = exp (-(a - A)) := by simp [bound, hA]
      rw [hR]
      by_cases hp : a ≤ A + p
      · have hZ : bound a (0 + 1) (A + p) = 1 := by simp [bound, hp]
        rw [hZ, mul_one]
        linarith [add_one_le_exp (-(a - A))]
      · have hZ : bound a (0 + 1) (A + p) = exp (-(a - A)) * exp p := by
          simp only [bound, zero_add, one_ne_zero, ite_false, ite_true, hp]
          rw [← exp_add]; congr 1; ring
        rw [hZ]
        have hE : (1 - p) * exp p ≤ 1 := by
          have h2 : exp (-p) * exp p = 1 := by rw [← exp_add]; simp
          nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-p)) (exp_pos p).le]
        nlinarith [mul_le_mul_of_nonneg_left hE (exp_pos (-(a - A))).le]
  · -- count at least 2
    have e1 : bound a (s + 1 + 1 + 1) (A + p) = 0 := by simp [bound]
    have e2 : ∀ B, bound a (s + 1 + 1) B = 0 := fun B => by simp [bound]
    rw [e1, e2, e2]; simp

/-- **Upper bound.** From any count and compensator, no strategy does better than `bound`. -/
theorem lowerTail_le_bound (a : ℝ) (t : Strat ℝ) (ht : Valid t) (s : ℕ) (A : ℝ) :
    lowerTail 1 a t s A ≤ bound a s A := by
  induction t generalizing s A with
  | stop =>
    simp only [lowerTail]
    split_ifs with h
    · obtain ⟨hs, hA⟩ := h
      interval_cases s
      · have : a - 1 ≤ A := by linarith
        simp [bound, this]
      · simp [bound, hA]
    · exact bound_nonneg a s A
  | step p t₁ t₀ ih₁ ih₀ =>
    obtain ⟨h0, h1, v1, v0⟩ := ht
    have i1 := mul_le_mul_of_nonneg_left (ih₁ v1 (s + 1) (A + p)) h0
    have i0 := mul_le_mul_of_nonneg_left (ih₀ v0 s (A + p)) (sub_nonneg.2 h1)
    simp only [lowerTail]
    linarith [bound_step a h0 h1 s A]

/-- **One event allowed.** For every adaptive binary strategy and every `a > 1`,
`P(S_n ≤ 1, A_n ≥ a) ≤ H_1(a - 1) = e^{-(a-1)} + (a-1) e^{-a}`. -/
theorem lowerTail_one_le {a : ℝ} (ha : 1 < a) (t : Strat ℝ) (ht : Valid t) :
    lowerTail 1 a t 0 0 ≤ H 1 (a - 1) := by
  have h := lowerTail_le_bound a t ht 0 0
  have hb : bound a 0 0 = V0 (a - 1) := by
    have : ¬ a - 1 ≤ 0 := by linarith
    simp [bound, this]
  rw [hb] at h
  rwa [H_one (by linarith)]

/-! ### Sharpness at `a = 2` -/

/-- `i` trials of probability `h`, used after the first success; a second success loses. -/
noncomputable def tailStrat (h : ℝ) : ℕ → Strat ℝ
  | 0 => .stop
  | i + 1 => .step h .stop (tailStrat h i)

/-- The grid strategy with `j` trials left in the first block of `r + 1` trials of
probability `h`. With none left, take one certain success. After a success, play out the
block and `r + 1` further trials. -/
noncomputable def gridStrat (h : ℝ) (r : ℕ) : ℕ → Strat ℝ
  | 0 => .step 1 .stop .stop
  | j + 1 => .step h (tailStrat h (r + 1 + j)) (gridStrat h r j)

lemma tailStrat_valid {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (i : ℕ) : Valid (tailStrat h i) := by
  induction i with
  | zero => simp [tailStrat, Valid]
  | succ i ih => exact ⟨h0, h1, trivial, ih⟩

lemma gridStrat_valid {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (r j : ℕ) :
    Valid (gridStrat h r j) := by
  induction j with
  | zero => simp [gridStrat, Valid]
  | succ j ih => exact ⟨h0, h1, tailStrat_valid h0 h1 _, ih⟩

lemma tailStrat_val (h : ℝ) (i : ℕ) (A : ℝ) (hA : 2 ≤ A + i * h) :
    lowerTail 1 2 (tailStrat h i) 1 A = (1 - h) ^ i := by
  induction i generalizing A with
  | zero =>
    have hA' : (2 : ℝ) ≤ A := by simpa using hA
    simp [tailStrat, lowerTail, hA']
  | succ i ih =>
    have hc : ((i + 1 : ℕ) : ℝ) * h = i * h + h := by push_cast; ring
    have := ih (A + h) (by rw [hc] at hA; linarith)
    simp only [tailStrat, lowerTail, this]
    simp
    ring

lemma gridStrat_val (h : ℝ) (r j : ℕ) (A : ℝ) (hq : ((r : ℝ) + 1) * h = 1)
    (hA : A + j * h = 1) :
    lowerTail 1 2 (gridStrat h r j) 0 A = (1 - h) ^ j + j * h * (1 - h) ^ (r + j) := by
  induction j generalizing A with
  | zero =>
    have hA' : A = 1 := by simpa using hA
    subst hA'
    simp [gridStrat, lowerTail]
    norm_num
  | succ j ih =>
    have hc : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [hc] at hA
    have t := tailStrat_val h (r + 1 + j) (A + h) (by
      have : ((r + 1 + j : ℕ) : ℝ) * h = (r + 1) * h + j * h := by push_cast; ring
      rw [this]; linarith)
    have g := ih (A + h) (by linarith)
    simp only [gridStrat, lowerTail, t, g]
    push_cast
    ring

/-- The value of the grid strategy with `q = r + 1`: `(1 - 1/q)^q + (1 - 1/q)^(2q - 1)`. -/
noncomputable def gridValue (r : ℕ) : ℝ :=
  (1 - 1 / ((r : ℝ) + 1)) ^ (r + 1) + (1 - 1 / ((r : ℝ) + 1)) ^ (2 * r + 1)

lemma grid_attains (r : ℕ) : ∃ t, Valid t ∧ lowerTail 1 2 t 0 0 = gridValue r := by
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hq : ((r : ℝ) + 1) * (1 / ((r : ℝ) + 1)) = 1 := by field_simp
  refine ⟨gridStrat (1 / ((r : ℝ) + 1)) r (r + 1), gridStrat_valid (by positivity) ?_ _ _, ?_⟩
  · rw [div_le_one hr]; linarith [Nat.cast_nonneg (α := ℝ) r]
  · rw [gridStrat_val _ r (r + 1) 0 hq (by push_cast; linarith)]
    unfold gridValue
    have : r + (r + 1) = 2 * r + 1 := by ring
    rw [this]
    push_cast
    rw [hq, one_mul]

lemma gridValue_tendsto : Tendsto gridValue atTop (𝓝 (exp (-1) + exp (-2))) := by
  have h1 : Tendsto (fun r : ℕ => (1 - 1 / ((r : ℝ) + 1)) ^ (r + 1)) atTop (𝓝 (exp (-1))) := by
    have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun r => ?_
    simp only [Function.comp]
    congr 1
    push_cast
    ring
  have h2 : Tendsto (fun r : ℕ => 1 - 1 / ((r : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have h3 : Tendsto (fun r : ℕ => (1 - 1 / ((r : ℝ) + 1)) ^ (2 * r + 1)) atTop
      (𝓝 (exp (-1) ^ 2 / 1)) := by
    have key : ∀ (y : ℝ) (r : ℕ), (y ^ (r + 1)) ^ 2 / y = y ^ (2 * r + 1) := by
      intro y r
      by_cases hy : y = 0
      · subst hy; simp
      · field_simp
        ring
    refine ((h1.pow 2).div h2 one_ne_zero).congr fun r => ?_
    exact key (1 - 1 / ((r : ℝ) + 1)) r
  have h4 : exp (-1) ^ 2 / 1 = exp (-2) := by
    rw [div_one, sq, ← exp_add]; norm_num
  rw [h4] at h3
  exact h1.add h3

/-- **Sharp value.** Over adaptive binary strategies, the supremum of
`P(S_n ≤ 1, A_n ≥ 2)` is exactly `e⁻¹ + e⁻²`. -/
theorem sharp_one_event :
    IsLUB {v : ℝ | ∃ t, Valid t ∧ lowerTail 1 2 t 0 0 = v} (exp (-1) + exp (-2)) := by
  constructor
  · rintro v ⟨t, ht, rfl⟩
    have h := lowerTail_le_bound 2 t ht 0 0
    have hb : bound 2 0 0 = exp (-1) + exp (-2) := by
      simp [bound, V0]; norm_num
    rwa [hb] at h
  · intro b hb
    exact le_of_tendsto' gridValue_tendsto fun r => hb (grid_attains r)

/-- The sharp value is strictly below Freedman's bound `exp(m - a + m log(a/m))` at
`m = 1`, `a = 2`, which is `2 e⁻¹`. -/
theorem lt_freedman : exp (-1) + exp (-2) < exp (1 - 2 + 1 * log (2 / 1)) := by
  have h : exp ((1 : ℝ) - 2 + 1 * log (2 / 1)) = exp (-1) * 2 := by
    rw [show (1 : ℝ) - 2 + 1 * log (2 / 1) = -1 + log 2 by norm_num, exp_add,
      exp_log (by norm_num)]
  rw [h]
  linarith [exp_lt_exp.2 (show (-2 : ℝ) < -1 by norm_num)]

/-! ## Upper tail: the conjecture of Derman, Lieberman and Ross -/

/-- Probability that a run of `t` has at least `r` successes. -/
def upperTail : Strat ℚ → ℕ → ℚ
  | .stop, r => if r = 0 then 1 else 0
  | .step p t₁ t₀, r => p * upperTail t₁ (r - 1) + (1 - p) * upperTail t₀ r

/-- `Admissible t n a`: the tree has at most `n` steps on every path, every probability is in
`[0, 1]`, and every path spends at most `a`. -/
def Admissible : Strat ℚ → ℕ → ℚ → Prop
  | .stop, _, a => 0 ≤ a
  | .step _ _ _, 0, _ => False
  | .step p t₁ t₀, n + 1, a => 0 ≤ p ∧ p ≤ 1 ∧ Admissible t₁ n (a - p) ∧ Admissible t₀ n (a - p)

/-- The policy of Derman, Lieberman and Ross: with `n` flips left, budget `a` and `r` heads
still needed, use `a / n` if `a ≤ n (r - 1) / (n - 1)` and `a - (r - 1)` otherwise. -/
def dlrProb (n : ℕ) (a : ℚ) (r : ℕ) : ℚ :=
  if a * (n - 1) ≤ n * (r - 1) then a / n else a - (r - 1)

/-- The decision tree of the policy; it stops once no more heads are needed. -/
def dlr : ℕ → ℚ → ℕ → Strat ℚ
  | 0, _, _ => .stop
  | _ + 1, _, 0 => .stop
  | n + 1, a, r + 1 =>
      .step (dlrProb (n + 1) a (r + 1))
        (dlr n (a - dlrProb (n + 1) a (r + 1)) r)
        (dlr n (a - dlrProb (n + 1) a (r + 1)) (r + 1))

/-- Start with probability `7/10`, then follow the policy. -/
def alt : Strat ℚ := .step (7 / 10) (dlr 3 (9 / 5) 2) (dlr 3 (9 / 5) 3)

theorem dlr_value : upperTail (dlr 4 (5 / 2) 3) 3 = 2695 / 4096 := by
  norm_num [dlr, dlrProb, upperTail]

theorem alt_value : upperTail alt 3 = 3299 / 5000 := by
  norm_num [alt, dlr, dlrProb, upperTail]

theorem dlr_admissible : Admissible (dlr 4 (5 / 2) 3) 4 (5 / 2) := by
  norm_num [dlr, dlrProb, Admissible]

theorem alt_admissible : Admissible alt 4 (5 / 2) := by
  norm_num [alt, dlr, dlrProb, Admissible]

/-- **The conjectured policy is not optimal.** For three heads in four flips with budget
`5/2`, an admissible strategy beats it. -/
theorem dlr_not_optimal :
    ∃ t, Admissible t 4 (5 / 2) ∧ upperTail (dlr 4 (5 / 2) 3) 3 < upperTail t 3 :=
  ⟨alt, alt_admissible, by rw [dlr_value, alt_value]; norm_num⟩

end AdaptedSums
