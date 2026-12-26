import Squirrel.Paper

/-!
# The hypotheses can be met, and are needed

`instantiated` applies Theorem 1 to a standard normal posterior with a reference that is wrong on
purpose and with every kind of direction that the method uses. `integrability_needed` shows that
Theorem 1 fails if only the expectation in its right-hand side is assumed to exist.
-/

open MeasureTheory Set Filter Topology Real

namespace Squirrel.Examples
/-- standard normal density on ℝ × ℝ -/
noncomputable def p (z : ℝ × ℝ) : ℝ := gauss.ρ z.1 * gauss.ρ z.2

lemma line_gen (A : Reference) (y w : ℝ) :
    HasDerivAt (fun t : ℝ => A.ρ (y + t * w)) (A.r y * A.ρ y * w) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => y + t * w) w 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add y
    rwa [one_mul] at this
  have h1 : HasDerivAt A.ρ (A.r y * A.ρ y) (y + 0 * w) := by
    rw [zero_mul, add_zero]; exact A.hasDeriv y
  exact HasDerivAt.comp (0 : ℝ) (h := fun t : ℝ => y + t * w) h1 h0

lemma prod_line (A B : Reference) (z : ℝ × ℝ) (w₁ w₂ : ℝ) :
    HasLineDerivAt ℝ (fun z : ℝ × ℝ => A.ρ z.1 * B.ρ z.2)
      ((w₁ * A.r z.1 + w₂ * B.r z.2) * (A.ρ z.1 * B.ρ z.2)) z (w₁, w₂) := by
  unfold HasLineDerivAt
  have h := (line_gen A z.1 w₁).mul (line_gen B z.2 w₂)
  rw [zero_mul, zero_mul, add_zero, add_zero] at h
  exact h.congr_deriv (by ring)

lemma gr (x : ℝ) : gauss.r x = -x := rfl

lemma p_line (z : ℝ × ℝ) (w : ℝ) : HasLineDerivAt ℝ p ((-z.1 - w * z.2) * p z) z ((1 : ℝ), w) := by
  have h := prod_line gauss gauss z 1 w
  rw [gr, gr, show (1 : ℝ) * -z.1 + w * -z.2 = -z.1 - w * z.2 by ring] at h
  exact h

lemma p_line2 (z : ℝ × ℝ) : HasLineDerivAt ℝ p (-z.2 * p z) z ((0 : ℝ), (1 : ℝ)) := by
  have h := prod_line gauss gauss z 0 1
  rw [gr, gr, show (0 : ℝ) * -z.1 + 1 * -z.2 = -z.2 by ring] at h
  exact h

lemma pow_int (n : ℕ) : Integrable fun x : ℝ => x ^ n * gauss.ρ x := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := n)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
  refine (h.div_const (√(2 * π))).congr (ae_of_all _ fun x => ?_)
  simp only [gauss, rpow_natCast]
  rw [show -(1 / 2) * x ^ 2 = -x ^ 2 / 2 by ring]; ring

lemma p_int : Integrable p (volume.prod volume) :=
  (gauss.integrable.mul_prod gauss.integrable)

lemma p_one : ∫ z, p z ∂((volume : Measure ℝ).prod volume) = 1 := by
  simp only [p]
  rw [integral_prod_mul (fun x => gauss.ρ x) fun x => gauss.ρ x, gauss.total, one_mul]

/-- the reference used: normal with mean 1 and standard deviation 2, so NOT the posterior -/
noncomputable abbrev R : Reference := gauss.affine 1 2 two_pos

lemma mono_int (q : ℝ) (a b : ℕ) :
    Integrable (fun z : ℝ × ℝ => R.stein q z.1 * (z.1 ^ a * z.2 ^ b) * p z)
      (volume.prod volume) := by
  have h : Integrable (fun z : ℝ × ℝ => (z.1 ^ a * gauss.ρ z.1) * (z.2 ^ b * gauss.ρ z.2))
    (volume.prod volume) := (pow_int a).mul_prod (pow_int b)
  have hb := h.bdd_mul (c := 2 * (√(2 * π) / 4)) (f := fun z : ℝ × ℝ => R.stein q z.1)
    ((R.continuous_stein q).comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (R.stein_pos q z.1).le, Reference.stein_affine]
      exact mul_le_mul_of_nonneg_left (stein_gauss_le _ _) two_pos.le)
  refine hb.congr (ae_of_all _ fun z => ?_)
  simp only [p]; ring

/-- the five families of fields used by the method (est.jl), on the standardised scale -/
noncomputable def g : Fin 5 → ℝ × ℝ → ℝ :=
  ![fun _ => 1, fun z => z.2, fun z => z.1, fun z => z.1 * z.2, fun z => z.1 ^ 2 - 1]
noncomputable def dg : Fin 5 → ℝ × ℝ → ℝ :=
  ![fun _ => 0, fun _ => 1, fun _ => 0, fun z => z.1, fun _ => 0]

lemma g_line (k : Fin 5) (z : ℝ × ℝ) : HasLineDerivAt ℝ (g k) (dg k z) z ((0 : ℝ), (1 : ℝ)) := by
  have hid : HasDerivAt (fun t : ℝ => (z + t • ((0 : ℝ), (1 : ℝ))).2) 1 0 := by
    have : (fun t : ℝ => (z + t • ((0 : ℝ), (1 : ℝ))).2) = fun t => z.2 + t := by
      funext t; simp
    rw [this]; exact (hasDerivAt_id' (0 : ℝ)).const_add z.2
  have h1 : ∀ t : ℝ, (z + t • ((0 : ℝ), (1 : ℝ))).1 = z.1 := fun t => by simp
  unfold HasLineDerivAt
  fin_cases k
  · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · exact hid
  · change HasDerivAt (fun t : ℝ => (z + t • ((0 : ℝ), (1 : ℝ))).1) 0 0
    simp only [h1]; exact hasDerivAt_const _ _
  · change HasDerivAt (fun t : ℝ => (z + t • ((0 : ℝ), (1 : ℝ))).1
      * (z + t • ((0 : ℝ), (1 : ℝ))).2) z.1 0
    simp only [h1]; exact (hid.const_mul z.1).congr_deriv (mul_one _)
  · change HasDerivAt (fun t : ℝ => (z + t • ((0 : ℝ), (1 : ℝ))).1 ^ 2 - 1) 0 0
    simp only [h1]; exact hasDerivAt_const _ _

/-- coefficients of a polynomial `c₀₀ + ...` in the two coordinates: any finite combination is
integrable against `f_q p` -/
lemma comb_int (q : ℝ) (G : ℝ × ℝ → ℝ) (c : Fin 3 → Fin 3 → ℝ)
    (h : ∀ z, G z = ∑ i, ∑ j, c i j * (z.1 ^ (i : ℕ) * z.2 ^ (j : ℕ))) :
    Integrable (fun z : ℝ × ℝ => R.stein q z.1 * G z * p z) (volume.prod volume) := by
  have H : Integrable (fun z : ℝ × ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
      c i j * (R.stein q z.1 * (z.1 ^ (i : ℕ) * z.2 ^ (j : ℕ)) * p z)) (volume.prod volume) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (mono_int q i j).const_mul _
  refine H.congr (ae_of_all _ fun z => ?_)
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Rr (x : ℝ) : R.r x = -(x - 1) / 4 := by
  change -((x - 1) / 2) / 2 = _; ring

/-- All hypotheses of `cdf_identity_field` hold together: direction `(1, 0.7)`, all five
field families with coefficients `β`, standard normal posterior, N(1, 4) reference. -/
theorem instantiated (q : ℝ) (β : Fin 5 → ℝ) :
    ∫ z in {z : ℝ × ℝ | z.1 ≤ q}, p z ∂((volume : Measure ℝ).prod volume)
      = R.F q - ∫ z, R.stein q z.1
        * (((-z.1 - 0.7 * z.2) + ∑ k, (β k * g k z * (-z.2) + β k * dg k z)) - R.r z.1) * p z
          ∂((volume : Measure ℝ).prod volume) := by
  refine cdf_identity_field (volume : Measure ℝ) Finset.univ R q (0.7 : ℝ) (fun _ => (1 : ℝ))
    (sv := fun _ z => -z.2) (g := fun k z => β k * g k z) (dg := fun k z => β k * dg k z)
    (s := fun z => -z.1 - 0.7 * z.2)
    (fun z => p_line z 0.7) (fun _ z => p_line2 z)
    (fun k z => (g_line k z).const_mul (β k)) p_int p_one ?_ ?_ ?_ ?_ ?_
  · refine (comb_int q (fun _ => 1) ![![1,0,0],![0,0,0],![0,0,0]] fun z => ?_).congr
      (ae_of_all _ fun z => ?_)
    · simp [Fin.sum_univ_three]
    · simp only [mul_one]
  · refine comb_int q (fun z => -z.1 - 0.7 * z.2 - R.r z.1)
      ![![-1/4,-0.7,0],![-3/4,0,0],![0,0,0]] fun z => ?_
    simp [Fin.sum_univ_three, Rr]; ring
  · intro k
    refine comb_int q (fun z => β k * g k z) (![![![β 0,0,0],![0,0,0],![0,0,0]],
      ![![0,β 1,0],![0,0,0],![0,0,0]], ![![0,0,0],![β 2,0,0],![0,0,0]],
      ![![0,0,0],![0,β 3,0],![0,0,0]], ![![-β 4,0,0],![0,0,0],![β 4,0,0]]] k) fun z => ?_
    fin_cases k <;> simp [Fin.sum_univ_three, g] <;> ring
  · intro k
    refine comb_int q (fun z => β k * dg k z) (![![![0,0,0],![0,0,0],![0,0,0]],
      ![![β 1,0,0],![0,0,0],![0,0,0]], ![![0,0,0],![0,0,0],![0,0,0]],
      ![![0,0,0],![β 3,0,0],![0,0,0]], ![![0,0,0],![0,0,0],![0,0,0]]] k) fun z => ?_
    fin_cases k <;> simp [Fin.sum_univ_three, dg]
  · intro k
    refine (comb_int q (fun z => β k * g k z * -z.2) (![![![0,-β 0,0],![0,0,0],![0,0,0]],
      ![![0,0,-β 1],![0,0,0],![0,0,0]], ![![0,0,0],![0,-β 2,0],![0,0,0]],
      ![![0,0,0],![0,0,-β 3],![0,0,0]], ![![0,β 4,0],![0,0,0],![0,-β 4,0]]] k) fun z => ?_).congr
      (ae_of_all _ fun z => ?_)
    · fin_cases k <;> simp [Fin.sum_univ_three, g] <;> ring
    · ring

/-- standard normal posterior, standard normal reference: the exact answer -/
theorem normal_exact (q : ℝ) :
    ∫ z in {z : ℝ × ℝ | z.1 ≤ q}, p z ∂((volume : Measure ℝ).prod volume) = gauss.F q := by
  have hb : Integrable (fun z : ℝ × ℝ => gauss.stein q z.1 * p z) (volume.prod volume) :=
    p_int.bdd_mul (c := √(2 * π) / 4)
      ((gauss.continuous_stein q).comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (gauss.stein_pos q z.1).le]; exact stein_gauss_le _ _)
  have h := cdf_identity (volume : Measure ℝ) gauss q (0 : ℝ) (p := p) (s := fun z => -z.1)
    (fun z => by simpa using p_line z 0) p_int p_one hb (by simp [gauss])
  rw [h]; simp [gauss]

/-- Theorem 1 is false if one only assumes that the random variable inside its expectation is
integrable, and not each term. Field `u = (1, Φ(y)/φ(y))`, smooth, `u₁ = 1`,
posterior and reference standard normal; the integrand is `f_q(x₁)`, which is bounded. -/
theorem integrability_needed (q : ℝ) :
    let v : ℝ × ℝ → ℝ := fun z => gauss.F z.2 / gauss.ρ z.2
    let dv : ℝ × ℝ → ℝ := fun z => 1 + z.2 * (gauss.F z.2 / gauss.ρ z.2)
    (∀ z, HasLineDerivAt ℝ p (-z.1 * p z) z ((1 : ℝ), (0 : ℝ))) ∧
    (∀ z, HasLineDerivAt ℝ p (-z.2 * p z) z ((0 : ℝ), (1 : ℝ))) ∧
    (∀ z, HasLineDerivAt ℝ v (dv z) z ((0 : ℝ), (1 : ℝ))) ∧
    Integrable (fun z => gauss.stein q z.1 * ((1 * -z.1 + v z * -z.2) + dv z - gauss.r z.1) * p z)
      ((volume : Measure ℝ).prod volume) ∧
    ∫ z in {z : ℝ × ℝ | z.1 ≤ q}, p z ∂((volume : Measure ℝ).prod volume)
      ≠ gauss.F q - ∫ z, gauss.stein q z.1
          * ((1 * -z.1 + v z * -z.2) + dv z - gauss.r z.1) * p z
            ∂((volume : Measure ℝ).prod volume) := by
  intro v dv
  have hb : Integrable (fun z : ℝ × ℝ => gauss.stein q z.1 * p z) (volume.prod volume) :=
    p_int.bdd_mul (c := √(2 * π) / 4)
      ((gauss.continuous_stein q).comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (gauss.stein_pos q z.1).le]; exact stein_gauss_le _ _)
  have e : (fun z : ℝ × ℝ => gauss.stein q z.1
      * ((1 * -z.1 + v z * -z.2) + dv z - gauss.r z.1) * p z)
      = fun z => gauss.stein q z.1 * p z := by
    funext z; simp only [v, dv]; simp only [gauss]; ring
  refine ⟨fun z => by simpa using p_line z 0, p_line2, fun z => ?_, by rw [e]; exact hb, ?_⟩
  · have h := (gauss.hasDerivAt_F z.2).div (gauss.hasDeriv z.2) (gauss.pos z.2).ne'
    have h0 : HasDerivAt (fun y => gauss.F y / gauss.ρ y) (dv z) (z.2 + 0) := by
      rw [add_zero]
      refine h.congr_deriv ?_
      have := (gauss.pos z.2).ne'
      have hr : gauss.r z.2 = -z.2 := rfl
      simp only [dv, hr]
      field_simp
      ring
    have h2 := h0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add z.2)
    unfold HasLineDerivAt
    refine (h2.congr_deriv (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [v]
  · rw [e, normal_exact]
    have : 0 < ∫ z, gauss.stein q z.1 * p z ∂((volume : Measure ℝ).prod volume) := by
      have hpos : ∀ z : ℝ × ℝ, 0 < gauss.stein q z.1 * p z := fun z =>
        mul_pos (gauss.stein_pos _ _) (mul_pos (gauss.pos _) (gauss.pos _))
      rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hb]
      have : Function.support (fun z : ℝ × ℝ => gauss.stein q z.1 * p z) = univ := by
        ext z; exact iff_of_true (Function.mem_support.2 (hpos z).ne') trivial
      rw [this, Measure.measure_univ_pos]
      exact NeZero.ne _
    intro h; linarith

end Squirrel.Examples
