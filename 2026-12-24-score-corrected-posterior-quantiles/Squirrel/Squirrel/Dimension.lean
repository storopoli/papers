import Mathlib.MeasureTheory.Integral.Pi
import Squirrel.Examples
/-!
An instance of `theorem1` itself, on `ℝ^d` for every `d` and coordinate `j`, with all five kinds of direction term of the method for every `k ≠ j`.
(`Examples.instantiated` is an instance of `cdf_identity_field` on `ℝ × ℝ`.)
-/
open MeasureTheory Set Filter Topology Real
namespace Squirrel.Examples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- standard normal density on `ℝ^d` -/
noncomputable def P (x : ι → ℝ) : ℝ := ∏ i, gauss.ρ (x i)

omit [DecidableEq ι] in
lemma P_int : Integrable (P : (ι → ℝ) → ℝ) :=
  Integrable.fintype_prod (f := fun _ : ι => gauss.ρ) fun _ => gauss.integrable

omit [DecidableEq ι] in
lemma P_one : ∫ x : ι → ℝ, P x = 1 := by
  simp only [P]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : ι => gauss.ρ)]
  simp [gauss.total]

lemma P_line (k : ι) (x : ι → ℝ) : HasLineDerivAt ℝ P (-x k * P x) x (Pi.single k 1) := by
  unfold HasLineDerivAt
  have e : (fun t : ℝ => P (x + t • Pi.single k (1 : ℝ)))
      = fun t => gauss.ρ (x k + t * 1) * ∏ i ∈ Finset.univ.erase k, gauss.ρ (x i) := by
    funext t
    rw [P, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e]
  refine ((line_gen gauss (x k) 1).mul_const _).congr_deriv ?_
  rw [gr, P, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]; ring

lemma mono_int' (q : ℝ) (j k : ι) (a b : ℕ) :
    Integrable fun x : ι → ℝ => R.stein q (x j) * (x j ^ a * x k ^ b) * P x := by
  set n : ι → ℕ := fun i => (if i = j then a else 0) + (if i = k then b else 0) with hn
  have h : Integrable fun x : ι → ℝ => ∏ i, (x i ^ n i * gauss.ρ (x i)) :=
    Integrable.fintype_prod (f := fun i y => y ^ n i * gauss.ρ y) fun i => pow_int (n i)
  have hb := h.bdd_mul (c := 2 * (√(2 * π) / 4)) (f := fun x : ι → ℝ => R.stein q (x j))
    ((R.continuous_stein q).comp (continuous_apply j)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (R.stein_pos q _).le, Reference.stein_affine]
      exact mul_le_mul_of_nonneg_left (stein_gauss_le _ _) two_pos.le)
  refine hb.congr (ae_of_all _ fun x => ?_)
  have e : ∏ i, x i ^ n i = x j ^ a * x k ^ b := by
    simp only [hn, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [Finset.prod_mul_distrib, e, P]; ring

/-- the direction field: `u_j = 1`, and for `k ≠ j` a combination of the five terms
`1, x_k, x_j, x_j x_k, x_j² - 1` of the method, with any coefficients -/
noncomputable def U (j : ι) (β : ι → Fin 5 → ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  if k = j then 1 else β k 0 + β k 1 * x k + β k 2 * x j + β k 3 * (x j * x k) + β k 4 * (x j ^ 2 - 1)

/-- the derivative of `U · k` along `e_k` -/
noncomputable def dU (j : ι) (β : ι → Fin 5 → ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  if k = j then 0 else β k 1 + β k 3 * x j

omit [Fintype ι] in
lemma U_line (j : ι) (β : ι → Fin 5 → ℝ) (k : ι) (x : ι → ℝ) :
    HasLineDerivAt ℝ (fun x => U j β x k) (dU j β x k) x (Pi.single k 1) := by
  unfold HasLineDerivAt U dU
  by_cases h : k = j
  · simp only [h, ite_true]; exact hasDerivAt_const _ _
  · simp only [h, ite_false]
    have ek : ∀ t : ℝ, (x + t • (Pi.single k 1 : ι → ℝ)) k = x k + t := fun t => by simp
    have ej : ∀ t : ℝ, (x + t • (Pi.single k 1 : ι → ℝ)) j = x j := fun t => by
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    simp only [ek, ej]
    have hid : HasDerivAt (fun t : ℝ => x k + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add _
    refine (((((hid.const_mul (β k 1)).const_add (β k 0)).add_const (β k 2 * x j)).add
      ((hid.const_mul (x j)).const_mul (β k 3))).add_const (β k 4 * (x j ^ 2 - 1))).congr_deriv ?_
    ring

/-- All hypotheses of `theorem1` hold together, in every dimension: standard normal posterior,
N(1, 4) reference, and all direction terms of the method with any coefficients. -/
theorem instantiated_theorem1 (j : ι) (q : ℝ) (β : ι → Fin 5 → ℝ) :
    ∫ x in {x : ι → ℝ | x j ≤ q}, P x
      = R.F q - ∫ x, R.stein q (x j)
          * ((∑ k, U j β x k * -x k) + (∑ k, dU j β x k) - R.r (x j)) * P x := by
  have M := fun k a b => mono_int' (ι := ι) q j k a b
  refine theorem1 j R q (fun x => by simp [U]) P_line (U_line j β) P_int P_one ?_ ?_ ?_ ?_ ?_
  · exact (M j 0 0).congr (ae_of_all _ fun x => by ring)
  · refine (((M j 1 0).const_mul (-3 / 4)).add ((M j 0 0).const_mul (-1 / 4))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Rr]; ring
  · intro k
    by_cases h : k = j
    · refine (M j 0 0).congr (ae_of_all _ fun x => ?_)
      simp only [U, h, ite_true]; ring
    · refine (((((M k 0 0).const_mul (β k 0 - β k 4)).add ((M k 0 1).const_mul (β k 1))).add
        ((M k 1 0).const_mul (β k 2))).add (((M k 1 1).const_mul (β k 3)).add
          ((M k 2 0).const_mul (β k 4)))).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, U, h, ite_false]; ring
  · intro k
    by_cases h : k = j
    · refine (integrable_zero _ _ _).congr (ae_of_all _ fun x => ?_)
      simp [dU, h]
    · refine (((M k 0 0).const_mul (β k 1)).add ((M k 1 0).const_mul (β k 3))).congr
        (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, dU, h, ite_false]; ring
  · intro k
    by_cases h : k = j
    · refine ((M j 1 0).const_mul (-1)).congr (ae_of_all _ fun x => ?_)
      simp only [U, h, ite_true]; ring
    · refine (((((M k 0 1).const_mul (β k 4 - β k 0)).add ((M k 0 2).const_mul (-β k 1))).add
        ((M k 1 1).const_mul (-β k 2))).add (((M k 1 2).const_mul (-β k 3)).add
          ((M k 2 1).const_mul (-β k 4)))).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, U, h, ite_false]; ring

end Squirrel.Examples
