import Mathlib.Probability.Distributions.Gaussian.Real
open MeasureTheory ProbabilityTheory Set
noncomputable section

/-! ### Setting

A point `p` is a pair of studies: `p.1` is the estimate of the original and `p.2` that of the
replication. The bar of the original is `a` and that of the replication is `b`. -/

/-- The original is significant, in either direction. -/
def sig (a : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∨ p.1 ≤ -a}
/-- Both are significant, in the same direction. -/
def success (a b : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ b ≤ p.2 ∨ p.1 ≤ -a ∧ p.2 ≤ -b}
/-- The original is significant, and the replication is smaller in the direction of the original. -/
def smaller (a : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.2 < p.1 ∨ p.1 ≤ -a ∧ p.1 < p.2}
/-- The original is significant, and the replication is larger in the direction of the original. -/
def larger (a : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 < p.2 ∨ p.1 ≤ -a ∧ p.2 < p.1}

variable {a b : ℝ} {P : Measure (ℝ × ℝ)}

lemma meas_sig : MeasurableSet (sig a) :=
  (measurableSet_le measurable_const measurable_fst).union
    (measurableSet_le measurable_fst measurable_const)
lemma meas_success : MeasurableSet (success a b) :=
  ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)).union
  ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const))
lemma meas_smaller : MeasurableSet (smaller a) :=
  ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_snd measurable_fst)).union
  ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_fst measurable_snd))
lemma meas_larger : MeasurableSet (larger a) :=
  ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)).union
  ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_snd measurable_fst))
lemma meas_ties : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
  measurableSet_eq_fun measurable_fst measurable_snd

/-- `Fair a P`: among the pairs that are both significant in the same direction, swapping the original
and the replication changes nothing. -/
def Fair (a : ℝ) (P : Measure (ℝ × ℝ)) : Prop :=
  (P.restrict (success a a)).map Prod.swap = P.restrict (success a a)

/-- **Theorem 1, first part.** Half of the successful replications are smaller. -/
theorem half [IsFiniteMeasure P] (ha : 0 < a) (h : Fair a P) (t : P {p | p.1 = p.2} = 0) :
    P.real (success a a ∩ smaller a) = P.real (success a a) / 2 := by
  have e : P.real (success a a ∩ smaller a) = P.real (success a a ∩ larger a) := by
    have k := congrArg (fun m ↦ m (larger a)) h
    simp only [Measure.map_apply measurable_swap meas_larger,
      Measure.restrict_apply (measurable_swap meas_larger), Measure.restrict_apply meas_larger] at k
    have s : Prod.swap ⁻¹' larger a ∩ success a a = success a a ∩ smaller a := by
      ext ⟨x, y⟩
      simp only [larger, success, smaller, mem_inter_iff, mem_preimage, mem_ofPred_eq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
    rw [s, inter_comm (larger a)] at k
    exact congrArg ENNReal.toReal k
  have u : P.real (success a a) = P.real (success a a ∩ smaller a) + P.real (success a a ∩ larger a) := by
    rw [← measureReal_union _ (meas_success.inter meas_larger)]
    · refine measureReal_congr ?_
      have z : ∀ᵐ p ∂P, p.1 ≠ p.2 := by simpa [ae_iff] using t
      filter_upwards [z] with p hp
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
      rcases h with h | h <;> rcases lt_or_gt_of_ne hp with q | q
      · exact .inr ⟨.inl h, .inl ⟨h.1, q⟩⟩
      · exact .inl ⟨.inl h, .inl ⟨h.1, q⟩⟩
      · exact .inl ⟨.inr h, .inr ⟨h.1, q⟩⟩
      · exact .inr ⟨.inr h, .inr ⟨h.1, q⟩⟩
    · refine disjoint_left.2 ?_
      rintro ⟨x, y⟩ ⟨-, h | h⟩ ⟨-, k | k⟩ <;> simp only at h k <;> linarith [h.1, h.2, k.1, k.2]
  linarith

/-- **Theorem 1.** Among the pairs with a significant original, the share with a smaller replication
is one minus half the share with a successful replication. -/
theorem theorem1 [IsFiniteMeasure P] (ha : 0 < a) (h : Fair a P) (t : P {p | p.1 = p.2} = 0)
    (s : P.real (sig a) ≠ 0) :
    P.real (smaller a) / P.real (sig a) = 1 - P.real (success a a) / P.real (sig a) / 2 := by
  have e : P.real (sig a) = P.real (smaller a) + P.real (success a a) / 2 := by
    have k := half ha h t
    have d := measureReal_sdiff_add_inter (μ := P) (s := smaller a) (t := success a a) meas_success
    have f : sig a \ success a a = smaller a \ success a a := by
      ext ⟨x, y⟩
      simp only [sig, success, smaller, mem_sdiff, mem_ofPred_eq, not_or, not_and, not_le]
      constructor
      · rintro ⟨h | h, k, l⟩
        · exact ⟨.inl ⟨h, by linarith [k h]⟩, k, l⟩
        · exact ⟨.inr ⟨h, by linarith [l h]⟩, k, l⟩
      · rintro ⟨h | h, k⟩
        · exact ⟨.inl h.1, k⟩
        · exact ⟨.inr h.1, k⟩
    have g := measureReal_sdiff_add_inter (μ := P) (s := sig a) (t := success a a) meas_success
    have i : sig a ∩ success a a = success a a :=
      inter_eq_right.2 fun p hp ↦ hp.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.1
    rw [f, i] at g
    rw [inter_comm, k] at d
    linarith
  field_simp
  linarith

/-- **Proposition 2 (i).** Interchangeable pairs stay fair when the chance `w` that the original is published and the chance
`v` that the replication is reported are constant above the bar, on each side. -/
theorem fair_of_flat {w v : ℝ → ENNReal} (mw : Measurable w) (mv : Measurable v)
    (h : P.map Prod.swap = P) {c d : ENNReal}
    (hw : ∀ x, a ≤ x → w x = c) (hv : ∀ x, a ≤ x → v x = d) {c' d' : ENNReal}
    (hw' : ∀ x, x ≤ -a → w x = c') (hv' : ∀ x, x ≤ -a → v x = d') :
    Fair a (P.withDensity fun p ↦ w p.1 * v p.2) := by
  have m : Measurable fun p : ℝ × ℝ ↦ w p.1 * v p.2 := by fun_prop
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_swap hs, Measure.restrict_apply (measurable_swap hs),
    Measure.restrict_apply hs, withDensity_apply _ ((measurable_swap hs).inter meas_success),
    withDensity_apply _ (hs.inter meas_success)]
  conv_rhs => rw [← h]
  rw [setLIntegral_map (hs.inter meas_success) m measurable_swap]
  have e : Prod.swap ⁻¹' (s ∩ success a a) = Prod.swap ⁻¹' s ∩ success a a := by
    ext ⟨x, y⟩; simp [success, and_comm]
  rw [e]
  refine setLIntegral_congr_fun ((measurable_swap hs).inter meas_success) ?_
  rintro ⟨x, y⟩ ⟨-, k | k⟩
  · simp [hw _ k.1, hw _ k.2, hv _ k.1, hv _ k.2]
  · simp [hw' _ k.1, hw' _ k.2, hv' _ k.1, hv' _ k.2]

/-- **Proposition 2 (ii).** If larger originals are easier to publish, also above the bar, at least half of the successful
replications are smaller. `w x` is the chance that an original with estimate `x` is published. -/
theorem half_le {w : ℝ → ℝ} (ha : 0 < a) (mw : Measurable w) (w0 : ∀ x, 0 ≤ w x) (w1 : ∀ x, w x ≤ 1)
    [IsFiniteMeasure P] (h : P.map Prod.swap = P)
    (up : ∀ x y, a ≤ x → x ≤ y → w x ≤ w y) (dn : ∀ x y, y ≤ x → x ≤ -a → w x ≤ w y) :
    ∫ p in success a a ∩ larger a, w p.1 ∂P ≤ ∫ p in success a a ∩ smaller a, w p.1 ∂P := by
  have i : ∀ g : ℝ × ℝ → ℝ, Measurable g → ∀ s, IntegrableOn (fun p ↦ w (g p)) s P := fun g mg s ↦
    (Integrable.of_bound (mw.comp mg).aestronglyMeasurable 1 (.of_forall fun p ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (w0 _)]; exact w1 _)).integrableOn
  have e : ∫ p in success a a ∩ larger a, w p.1 ∂P = ∫ p in success a a ∩ smaller a, w p.2 ∂P := by
    conv_lhs => rw [← h]
    rw [setIntegral_map (meas_success.inter meas_larger)
      (f := fun p : ℝ × ℝ ↦ w p.1) (mw.comp measurable_fst).aestronglyMeasurable
      measurable_swap.aemeasurable]
    have s : Prod.swap ⁻¹' (success a a ∩ larger a) = success a a ∩ smaller a := by
      ext ⟨x, y⟩
      simp only [larger, success, smaller, mem_inter_iff, mem_preimage, mem_ofPred_eq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
    rw [s]; rfl
  rw [e]
  refine setIntegral_mono_on (i _ measurable_snd _) (i _ measurable_fst _)
    (meas_success.inter meas_smaller) ?_
  rintro ⟨x, y⟩ ⟨k | k, l | l⟩ <;> simp only at k l ⊢
  · exact up _ _ k.2 l.2.le
  · linarith [k.1, l.1]
  · linarith [k.1, l.1]
  · exact dn _ _ l.2.le k.2

/-! ### Unequal precision -/

/-- The standard normal law. -/
abbrev γ : Measure ℝ := gaussianReal 0 1
/-- The chance that a standard normal variable is at least `t`. -/
def Q (t : ℝ) : ℝ := γ.real (Ici t)
/-- The chance that `U ≥ h` and `V > k U`, for independent standard normal `U` and `V`. -/
def L (h k : ℝ) : ℝ := (γ.prod γ).real {p | h ≤ p.1 ∧ k * p.1 < p.2}

lemma Q_nn (t : ℝ) : 0 ≤ Q t := measureReal_nonneg
lemma Q_anti {s t : ℝ} (h : s ≤ t) : Q t ≤ Q s := measureReal_mono (Ici_subset_Ici.2 h)

lemma meas_L (h k : ℝ) : MeasurableSet {p : ℝ × ℝ | h ≤ p.1 ∧ k * p.1 < p.2} :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd)

lemma line_null (k : ℝ) : (γ.prod γ) {p : ℝ × ℝ | p.2 = k * p.1} = 0 := by
  have m : MeasurableSet {p : ℝ × ℝ | p.2 = k * p.1} :=
    measurableSet_eq_fun measurable_snd (by fun_prop)
  rw [Measure.prod_apply m]
  have : ∀ x : ℝ, γ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = k * p.1}) = 0 := fun x ↦ by
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = k * p.1} = {k * x} := by ext; simp
    rw [this]; have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero; exact measure_singleton _
  simp only [this, lintegral_zero]

lemma neg_pres : MeasurePreserving (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) (γ.prod γ) (γ.prod γ) := by
  have h : MeasurePreserving (fun x : ℝ ↦ -x) γ γ := ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  exact h.prod h

/-- With equal precision, the replication is the larger one in half of the double successes. -/
lemma L_one (h : ℝ) : L h 1 = Q h ^ 2 / 2 := by
  have sw : (γ.prod γ).map Prod.swap = γ.prod γ := Measure.prod_swap
  have m := meas_L h 1
  have e : L h 1 = (γ.prod γ).real {p : ℝ × ℝ | h ≤ p.2 ∧ p.2 < p.1} := by
    unfold L; conv_lhs => rw [← sw]
    rw [measureReal_def, Measure.map_apply measurable_swap m, ← measureReal_def]; simp
  have m' : MeasurableSet {p : ℝ × ℝ | h ≤ p.2 ∧ p.2 < p.1} :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have u : (γ.prod γ).real (Ici h ×ˢ Ici h) = L h 1 + (γ.prod γ).real {p : ℝ × ℝ | h ≤ p.2 ∧ p.2 < p.1} := by
    unfold L
    rw [← measureReal_union _ m']
    · refine measureReal_congr ?_
      have z : ∀ᵐ p ∂γ.prod γ, p.2 ≠ 1 * p.1 := by simpa [ae_iff] using line_null 1
      filter_upwards [z] with p hp
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · rcases lt_or_gt_of_ne hp with q | q
        · exact .inr ⟨k.2, by linarith⟩
        · exact .inl ⟨k.1, q⟩
      · rcases k with k | k
        · exact ⟨k.1, by have := k.1; have := k.2; simp only [mem_Ici]; linarith⟩
        · exact ⟨by have := k.1; have := k.2; simp only [mem_Ici]; linarith, k.1⟩
    · refine disjoint_left.2 fun p k l ↦ ?_
      have := k.2; have := l.2; linarith
  rw [measureReal_prod_prod, ← e] at u
  unfold Q; linarith

/-- The more precise the replication, the less often it is the larger one. -/
lemma L_anti (h : ℝ) {k l : ℝ} (kl : k ≤ l) : L h l ≤ L h k := by
  set A := {p : ℝ × ℝ | h ≤ p.1 ∧ k * p.1 < p.2}
  set B := {p : ℝ × ℝ | h ≤ p.1 ∧ l * p.1 < p.2}
  have mA := meas_L h k
  have mB := meas_L h l
  have a := measureReal_sdiff_add_inter (μ := γ.prod γ) (s := A) (t := B) mB
  have b := measureReal_sdiff_add_inter (μ := γ.prod γ) (s := B) (t := A) mA
  rw [inter_comm] at b
  suffices (γ.prod γ).real (B \ A) ≤ (γ.prod γ).real (A \ B) by unfold L; linarith
  rw [measureReal_def, measureReal_def, ← neg_pres.measure_preimage (mB.diff mA).nullMeasurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have z : ∀ᵐ p ∂γ.prod γ, p.2 ≠ k * p.1 := by simpa [ae_iff] using line_null k
  filter_upwards [z] with p hp hq
  obtain ⟨⟨q, r⟩, s⟩ := hq
  simp only at q r
  have s' : -p.2 ≤ k * -p.1 := not_lt.1 fun t ↦ s ⟨q, t⟩
  have pos : 0 < p.1 := by
    by_contra c
    nlinarith [mul_le_mul_of_nonneg_right kl (by linarith : 0 ≤ -p.1)]
  refine ⟨⟨by linarith, lt_of_le_of_ne (by linarith) (Ne.symm hp)⟩, fun t ↦ ?_⟩
  have := t.2
  linarith

/-- An interval of a given length has more mass near zero: shifting `(u, v]` by `-c` instead of `c`. -/
lemma shift {u v c : ℝ} (hu : 0 ≤ u) (uv : u ≤ v) (hc : 0 ≤ c) :
    Q (c + u) - Q (c + v) ≤ Q (u - c) - Q (v - c) := by
  have d : ∀ s t : ℝ, s ≤ t → Q s - Q t = γ.real (Ico s t) := fun s t st ↦ by
    unfold Q
    rw [← Ico_union_Ici_eq_Ici st, measureReal_union _ measurableSet_Ici]
    · ring
    · exact disjoint_left.2 fun x h k ↦ absurd h.2 (not_lt.2 k)
  rw [d _ _ (by linarith), d _ _ (by linarith)]
  have t : ∀ e : ℝ, γ.real (Ico (u + e) (v + e)) = ∫ x in Ico u v, gaussianPDFReal (-e) 1 x := fun e ↦ by
    have : (gaussianReal (-e) 1).map (· + e) = γ := by rw [gaussianReal_map_add_const]; simp
    rw [← this, measureReal_def, Measure.map_apply (measurable_add_const e) measurableSet_Ico]
    have p : (· + e) ⁻¹' Ico (u + e) (v + e) = Ico u v := by ext; simp
    rw [p, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ico fun x _ ↦ gaussianPDFReal_nonneg _ _ _
  rw [add_comm c u, add_comm c v, sub_eq_add_neg u, sub_eq_add_neg v, t, t]
  refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ico fun x hx ↦ ?_
  unfold gaussianPDFReal
  have hx0 : 0 ≤ x := hu.trans hx.1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  simp only [neg_neg, NNReal.coe_one]
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  nlinarith [mul_nonneg hx0 hc]

lemma Q_neg (x : ℝ) : Q (-x) = 1 - Q x := by
  have h : MeasurePreserving (fun x : ℝ ↦ -x) γ γ :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have e : γ.real (Iic x) = Q (-x) := by
    unfold Q
    rw [measureReal_def, measureReal_def, ← h.measure_preimage measurableSet_Ici.nullMeasurableSet]
    congr 2; ext; simp
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have c := measureReal_compl (μ := γ) (measurableSet_Ici (a := x))
  rw [compl_Ici, measureReal_congr (Iio_ae_eq_Iic (μ := γ)), e] at c
  rw [c]; simp [Q]

/-- `A (p - A) + A' (p' - A') ≥ 0` when the replication is more precise. -/
lemma core {β β' u u' : ℝ} (h0 : 0 ≤ β') (hβ : β' ≤ β) (hu : 0 ≤ u) (uu : u ≤ u') :
    Q (β - u) ^ 2 + Q (β + u) ^ 2 ≤ Q (β - u) * Q (β' - u') + Q (β + u) * Q (β' + u') := by
  have s := shift hu uu h0
  rw [← neg_sub β' u, ← neg_sub β' u', Q_neg, Q_neg] at s
  have a := Q_anti (show β' - u ≤ β - u by linarith)
  have b := Q_anti (show β' + u ≤ β + u by linarith)
  have c := Q_anti (show β' - u' ≤ β' - u by linarith)
  have d := Q_anti (show β - u ≤ β + u by linarith)
  nlinarith [mul_nonneg (Q_nn (β + u)) (sub_nonneg.2 b), mul_nonneg (Q_nn (β - u)) (sub_nonneg.2 a),
    mul_nonneg (Q_nn (β + u)) (sub_nonneg.2 s), mul_nonneg (sub_nonneg.2 d) (sub_nonneg.2 c)]

/-- The reverse, when the replication is less precise. -/
lemma core' {β β' u u' : ℝ} (h0 : 0 ≤ β) (hβ : β ≤ β') (hu : 0 ≤ u') (uu : u' ≤ u) :
    Q (β - u) * Q (β' - u') + Q (β + u) * Q (β' + u') ≤ Q (β - u) ^ 2 + Q (β + u) ^ 2 := by
  have s := shift hu uu h0
  rw [← neg_sub β u, ← neg_sub β u', Q_neg, Q_neg] at s
  have a := Q_anti (show β - u' ≤ β' - u' by linarith)
  have b := Q_anti (show β + u' ≤ β' + u' by linarith)
  have c := Q_anti (show β - u ≤ β - u' by linarith)
  have d := Q_anti (show β - u ≤ β + u by linarith)
  nlinarith [mul_nonneg (Q_nn (β + u)) (sub_nonneg.2 b), mul_nonneg (Q_nn (β - u)) (sub_nonneg.2 a),
    mul_nonneg (Q_nn (β + u)) (sub_nonneg.2 s), mul_nonneg (sub_nonneg.2 d) (sub_nonneg.2 c)]

/-- The law of a pair: independent normal estimates of the same `m`, with standard errors `σ` and `τ`. -/
def pair (m σ τ : ℝ) : Measure (ℝ × ℝ) :=
  (γ.prod γ).map fun p ↦ (m + σ * p.1, m + τ * p.2)

variable {m σ τ : ℝ}

lemma pair_real {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (pair m σ τ).real s = (γ.prod γ).real {p | (m + σ * p.1, m + τ * p.2) ∈ s} := by
  rw [pair, measureReal_def, Measure.map_apply (by fun_prop) hs]; rfl

lemma flip_meas {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    MeasurableSet {p : ℝ × ℝ | (-p.1, -p.2) ∈ s} := neg_pres.measurable hs

lemma flip_real {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (γ.prod γ).real {p | (-p.1, -p.2) ∈ s} = (γ.prod γ).real s := by
  rw [measureReal_def, measureReal_def, ← neg_pres.measure_preimage hs.nullMeasurableSet]; rfl

lemma real_sig (ha : 0 < a) (hσ : 0 < σ) :
    (pair m σ τ).real (sig a) = Q ((a - m) / σ) + Q ((a + m) / σ) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | (a - m) / σ ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | (a + m) / σ ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have q (t : ℝ) : (γ.prod γ).real {p : ℝ × ℝ | t ≤ p.1} = Q t := by
    have : {p : ℝ × ℝ | t ≤ p.1} = Ici t ×ˢ univ := by ext; simp
    rw [this, measureReal_prod_prod]; simp [Q]
  rw [pair_real meas_sig, ← q, ← q ((a + m) / σ), ← flip_real h2,
    ← measureReal_union _ (flip_meas h2)]
  · congr 1; ext p
    simp only [sig, mem_union, mem_ofPred_eq, div_le_iff₀ hσ]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  · refine disjoint_left.2 fun p h k ↦ ?_
    simp only [mem_ofPred_eq, div_le_iff₀ hσ] at h k; linarith

lemma real_success (ha : 0 < a) (hσ : 0 < σ) (hτ : 0 < τ) :
    (pair m σ τ).real (success a b) =
      Q ((a - m) / σ) * Q ((b - m) / τ) + Q ((a + m) / σ) * Q ((b + m) / τ) := by
  have h (s t : ℝ) : MeasurableSet (Ici s ×ˢ Ici t : Set (ℝ × ℝ)) := measurableSet_Ici.prod measurableSet_Ici
  have q (s t : ℝ) : (γ.prod γ).real (Ici s ×ˢ Ici t) = Q s * Q t := measureReal_prod_prod _ _
  rw [pair_real meas_success, ← q, ← q ((a + m) / σ), ← flip_real (h ((a + m) / σ) _),
    ← measureReal_union _ (flip_meas (h _ _))]
  · congr 1; ext p
    simp only [success, mem_union, mem_ofPred_eq, mem_prod, mem_Ici, div_le_iff₀ hσ, div_le_iff₀ hτ]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> constructor <;> linarith [h.1, h.2]
  · refine disjoint_left.2 fun p h k ↦ ?_
    simp only [mem_ofPred_eq, mem_prod, mem_Ici, div_le_iff₀ hσ] at h k; linarith [h.1, k.1]

lemma real_smaller (ha : 0 < a) (hσ : 0 < σ) (hτ : 0 < τ) :
    (pair m σ τ).real (smaller a) =
      (pair m σ τ).real (sig a) - (L ((a - m) / σ) (σ / τ) + L ((a + m) / σ) (σ / τ)) := by
  have h (s : ℝ) := meas_L s (σ / τ)
  have k (x y : ℝ) : σ / τ * x < y ↔ σ * x < τ * y := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hτ, mul_comm y]
  unfold L
  rw [← flip_real (h ((a + m) / σ)), ← measureReal_union _ (flip_meas (h _)),
    eq_sub_iff_add_eq, pair_real meas_smaller, pair_real meas_sig, ← measureReal_union _ ((h _).union
      (flip_meas (h _)))]
  · refine measureReal_congr ?_
    have z : ∀ᵐ p ∂γ.prod γ, p.2 ≠ σ / τ * p.1 := by simpa [ae_iff] using line_null (σ / τ)
    filter_upwards [z] with p hp
    have hp' : τ * p.2 ≠ σ * p.1 := fun e ↦ hp (by field_simp; linarith)
    change (_ ∨ _) ↔ _
    simp only [sig, smaller, mem_union, mem_ofPred_eq, k, div_le_iff₀ hσ]
    constructor
    · rintro ((h | h) | (h | h))
      · exact .inl h.1
      · exact .inr h.1
      · exact .inl (by linarith [h.1])
      · exact .inr (by linarith [h.1])
    · rintro (h | h) <;> rcases lt_or_gt_of_ne hp' with q | q
      · exact .inl (.inl ⟨h, by linarith⟩)
      · exact .inr (.inl ⟨by linarith, q⟩)
      · exact .inr (.inr ⟨by linarith, by linarith⟩)
      · exact .inl (.inr ⟨h, by linarith⟩)
  · refine disjoint_left.2 fun p h l ↦ ?_
    simp only [smaller, mem_union, mem_ofPred_eq, k, div_le_iff₀ hσ] at h l
    rcases h with h | h <;> rcases l with l | l <;> linarith [h.1, h.2, l.1, l.2]
  · refine disjoint_left.2 fun p h l ↦ ?_
    simp only [mem_ofPred_eq, div_le_iff₀ hσ] at h l; linarith [h.1, l.1]

/-- **Theorem 3 (i).** With a replication that is at least as precise, and a bar that is no higher in its
own standard errors, the share of smaller replications is at least one minus half the share of successes. -/
theorem theorem3_more (ha : 0 < a) (hb : 0 ≤ b) (hτ : 0 < τ) (h : τ ≤ σ) (bar : b / τ ≤ a / σ) :
    (pair m σ τ).real (sig a) - (pair m σ τ).real (success a b) / 2 ≤ (pair m σ τ).real (smaller a) := by
  have hσ := hτ.trans_le h
  rw [real_smaller ha hσ hτ, real_success ha hσ hτ]
  have one : 1 ≤ σ / τ := (one_le_div hτ).2 h
  have l := L_anti ((a - m) / σ) one; have l' := L_anti ((a + m) / σ) one
  rw [L_one] at l l'
  have c := core (div_nonneg hb hτ.le) bar (div_nonneg (abs_nonneg m) hσ.le)
    (div_le_div_of_nonneg_left (abs_nonneg m) hτ h)
  simp only [← sub_div, ← add_div] at c
  rcases abs_cases m with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at c
  · linarith
  · simp only [sub_neg_eq_add, ← sub_eq_add_neg] at c; linarith

/-- **Theorem 3 (ii).** With a less precise replication the inequality is reversed. -/
theorem theorem3_less (ha : 0 < a) (hσ : 0 < σ) (h : σ ≤ τ) (bar : a / σ ≤ b / τ) :
    (pair m σ τ).real (smaller a) ≤ (pair m σ τ).real (sig a) - (pair m σ τ).real (success a b) / 2 := by
  have hτ := hσ.trans_le h
  rw [real_smaller ha hσ hτ, real_success ha hσ hτ]
  have one : σ / τ ≤ 1 := (div_le_one hτ).2 h
  have l := L_anti ((a - m) / σ) one; have l' := L_anti ((a + m) / σ) one
  rw [L_one] at l l'
  have c := core' (div_nonneg ha.le hσ.le) bar (div_nonneg (abs_nonneg m) hτ.le)
    (div_le_div_of_nonneg_left (abs_nonneg m) hσ h)
  simp only [← sub_div, ← add_div] at c
  rcases abs_cases m with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at c
  · linarith
  · simp only [sub_neg_eq_add, ← sub_eq_add_neg] at c; linarith

/-! ### A more precise replication, made as noisy as the original -/

lemma add_noise (hσ : 0 ≤ τ) (h : τ ≤ σ) :
    (γ.prod γ).map (fun q ↦ τ * q.1 + √(σ ^ 2 - τ ^ 2) * q.2) = γ.map (σ * ·) := by
  have s0 : 0 ≤ σ ^ 2 - τ ^ 2 := by nlinarith
  have e : (fun q : ℝ × ℝ ↦ τ * q.1 + √(σ ^ 2 - τ ^ 2) * q.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (τ * ·) (√(σ ^ 2 - τ ^ 2) * ·) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ← Measure.conv]
  simp only [gaussianReal_map_const_mul]
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext; simp [Real.sq_sqrt s0]

/-- **Proposition 5.** Adding independent normal noise to the more precise replication gives a pair with equal precision. -/
theorem pair_noise (hτ : 0 ≤ τ) (h : τ ≤ σ) :
    ((pair m σ τ).prod γ).map (fun q ↦ (q.1.1, q.1.2 + √(σ ^ 2 - τ ^ 2) * q.2)) = pair m σ σ := by
  set s := √(σ ^ 2 - τ ^ 2)
  have l : (pair m σ τ).prod γ = ((γ.prod γ).prod γ).map
      (Prod.map (fun p : ℝ × ℝ ↦ (m + σ * p.1, m + τ * p.2)) id) := by
    rw [pair, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id]
  have r : pair m σ σ = (γ.prod (γ.prod γ)).map
      (fun q ↦ (m + σ * q.1, m + (τ * q.2.1 + s * q.2.2))) := by
    have : (fun q : ℝ × ℝ × ℝ ↦ (m + σ * q.1, m + (τ * q.2.1 + s * q.2.2))) =
      (fun p : ℝ × ℝ ↦ (m + σ * p.1, m + p.2)) ∘ Prod.map id (fun q ↦ τ * q.1 + s * q.2) := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), add_noise hτ h,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [l, r, Measure.map_map (by fun_prop) (by fun_prop), ← Measure.prodAssoc_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext ⟨⟨x, y⟩, z⟩ <;> simp [add_assoc, MeasurableEquiv.prodAssoc]

/-- A pair with equal precision is interchangeable. -/
theorem pair_swap : (pair m σ σ).map Prod.swap = pair m σ σ := by
  rw [pair, Measure.map_map measurable_swap (by fun_prop)]
  conv_rhs => rw [← Measure.prod_swap (μ := γ) (ν := γ)]
  rw [Measure.map_map (by fun_prop) measurable_swap]; rfl

/-- Interchangeable pairs are fair at every bar. -/
theorem fair_of_swap (h : P.map Prod.swap = P) : Fair a P := by
  have := fair_of_flat (a := a) (P := P) (w := 1) (v := 1) (by fun_prop) (by fun_prop) h
    (c := 1) (d := 1) (by simp) (by simp) (c' := 1) (d' := 1) (by simp) (by simp)
  simpa using this

/-- Two estimates with the same precision are almost never equal. -/
theorem pair_ties (hσ : 0 < σ) : pair m σ σ {p | p.1 = p.2} = 0 := by
  rw [pair, Measure.map_apply (by fun_prop) meas_ties]
  refine measure_mono_null (fun p hp ↦ ?_) (line_null 1)
  have : σ * p.1 = σ * p.2 := by simpa using hp
  have := mul_left_cancel₀ hσ.ne' this
  simp [this]

/-- **Proposition 5, formula (4).** With the noise added, half of the successful replications are smaller,
for every bar and every true effect. -/
theorem noise_half (ha : 0 < a) (hτ : 0 < τ) (h : τ ≤ σ) :
    let P := ((pair m σ τ).prod γ).map fun q ↦ (q.1.1, q.1.2 + √(σ ^ 2 - τ ^ 2) * q.2)
    P.real (success a a ∩ smaller a) = P.real (success a a) / 2 := by
  intro P
  have e : P = pair m σ σ := pair_noise hτ.le h
  rw [e]
  have : IsFiniteMeasure (pair m σ σ) := by unfold pair; infer_instance
  exact half ha (fair_of_swap pair_swap) (pair_ties (hτ.trans_le h))
