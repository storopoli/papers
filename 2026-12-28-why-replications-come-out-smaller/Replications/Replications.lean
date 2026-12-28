import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Measure.Prokhorov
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

lemma sig_eq (a : ℝ) : sig a = {p | a ≤ |p.1|} := by
  ext p; simp [sig, le_abs, le_neg]

lemma success_eq (ha : 0 < a) : success a b = {p | a ≤ |p.1| ∧ b ≤ Real.sign p.1 * p.2} := by
  ext ⟨x, y⟩
  simp only [success, mem_ofPred_eq]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    constructor
    · rintro (k | k)
      · linarith [k.1]
      · constructor <;> linarith [k.1, k.2]
    · rintro k; right; constructor <;> linarith [k.1, k.2]
  · subst h; simp; constructor
    · rintro (k | k) <;> linarith [k.1]
    · intro k; linarith
  · rw [Real.sign_of_pos h, abs_of_pos h]
    constructor
    · rintro (k | k)
      · constructor <;> linarith [k.1, k.2]
      · linarith [k.1]
    · rintro k; left; constructor <;> linarith [k.1, k.2]

lemma smaller_eq (ha : 0 < a) : smaller a = {p | a ≤ |p.1| ∧ Real.sign p.1 * p.2 < |p.1|} := by
  ext ⟨x, y⟩
  simp only [smaller, mem_ofPred_eq]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    constructor
    · rintro (k | k)
      · linarith [k.1]
      · constructor <;> linarith [k.1, k.2]
    · rintro k; right; constructor <;> linarith [k.1, k.2]
  · subst h; simp; constructor <;> intro k <;> linarith
  · rw [Real.sign_of_pos h, abs_of_pos h]
    constructor
    · rintro (k | k)
      · constructor <;> linarith [k.1, k.2]
      · linarith [k.1]
    · rintro k; left; constructor <;> linarith [k.1, k.2]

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

/-- Interchangeable pairs stay fair when the chance `w` that the original is published and the chance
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

/-- Interchangeable pairs are fair at every bar. -/
theorem fair_of_swap (h : P.map Prod.swap = P) : Fair a P := by
  have := fair_of_flat (a := a) (P := P) (w := 1) (v := 1) (by fun_prop) (by fun_prop) h
    (c := 1) (d := 1) (by simp) (by simp) (c' := 1) (d' := 1) (by simp) (by simp)
  simpa using this

/-! ### Theorem 1 for random variables -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X Y : Ω → ℝ}

/-- The share `S` of smaller replications. -/
def S (Pr : Measure Ω) (X Y : Ω → ℝ) (a : ℝ) : ℝ :=
  (Pr[|{ω | a ≤ |X ω|}]).real {ω | Real.sign (X ω) * Y ω < |X ω|}
/-- The share `R` of successful replications. -/
def R (Pr : Measure Ω) (X Y : Ω → ℝ) (a b : ℝ) : ℝ :=
  (Pr[|{ω | a ≤ |X ω|}]).real {ω | b ≤ Real.sign (X ω) * Y ω}

lemma cond_real {s t : Set Ω} (hs : MeasurableSet s) :
    (Pr[|s]).real t = Pr.real (s ∩ t) / Pr.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, div_eq_inv_mul]

variable [IsProbabilityMeasure Pr] (hX : Measurable X) (hY : Measurable Y)
include hX hY

omit [IsProbabilityMeasure Pr] in
lemma S_eq (ha : 0 < a) :
    S Pr X Y a = (Pr.map fun ω ↦ (X ω, Y ω)).real (smaller a) / (Pr.map fun ω ↦ (X ω, Y ω)).real (sig a) := by
  have ms : MeasurableSet {ω | a ≤ |X ω|} := measurableSet_le measurable_const (continuous_abs.measurable.comp hX)
  rw [S, cond_real ms, measureReal_def (μ := Pr.map _),
    measureReal_def (μ := Pr.map _), Measure.map_apply (hX.prodMk hY) meas_smaller,
    Measure.map_apply (hX.prodMk hY) meas_sig, smaller_eq ha, sig_eq]
  rfl

omit [IsProbabilityMeasure Pr] in
lemma R_eq (ha : 0 < a) :
    R Pr X Y a b = (Pr.map fun ω ↦ (X ω, Y ω)).real (success a b) / (Pr.map fun ω ↦ (X ω, Y ω)).real (sig a) := by
  have ms : MeasurableSet {ω | a ≤ |X ω|} := measurableSet_le measurable_const (continuous_abs.measurable.comp hX)
  rw [R, cond_real ms, measureReal_def (μ := Pr.map _),
    measureReal_def (μ := Pr.map _), Measure.map_apply (hX.prodMk hY) meas_success,
    Measure.map_apply (hX.prodMk hY) meas_sig, success_eq ha, sig_eq]
  rfl

/-- **Theorem 1**, as printed. -/
theorem theorem1_printed (h : Pr.map (fun ω ↦ (X ω, Y ω)) = Pr.map (fun ω ↦ (Y ω, X ω)))
    (t : Pr {ω | X ω = Y ω} = 0) (ha : 0 < a) (s : Pr {ω | a ≤ |X ω|} ≠ 0) :
    S Pr X Y a = 1 - R Pr X Y a a / 2 := by
  have m := hX.prodMk hY
  have sw : (Pr.map (fun ω ↦ (X ω, Y ω))).map Prod.swap = Pr.map (fun ω ↦ (X ω, Y ω)) := by
    rw [Measure.map_map measurable_swap m]; exact h.symm
  have : IsFiniteMeasure (Pr.map (fun ω ↦ (X ω, Y ω))) := inferInstance
  rw [S_eq hX hY ha, R_eq hX hY ha]
  refine theorem1 ha (fair_of_swap sw) ?_ ?_
  · rw [Measure.map_apply m meas_ties]; exact t
  · rw [measureReal_def, Measure.map_apply m meas_sig, sig_eq]
    exact ENNReal.toReal_ne_zero.2 ⟨s, measure_ne_top _ _⟩
end

/-- True effects that vary: `ν` is the joint law of the two true effects, `κ θ` the law of an estimate
whose true effect is `θ`. If `ν` is interchangeable, so are the estimates. -/
theorem varying {Θ : Type*} [MeasurableSpace Θ] (ν : Measure (Θ × Θ)) [SFinite ν]
    (κ : Kernel Θ ℝ) [IsSFiniteKernel κ] (h : ν.map Prod.swap = ν) :
    ((κ ∥ₖ κ) ∘ₘ ν).map Prod.swap = (κ ∥ₖ κ) ∘ₘ ν := by
  rw [← Measure.swap_comp, Measure.comp_assoc, Kernel.swap_parallelComp, ← Measure.comp_assoc,
    Measure.swap_comp, h]

/-! ### Publication -/

section
variable [IsFiniteMeasure P] {w v : ℝ → ENNReal}

/-- The law of the published pairs. -/
abbrev pub (P : Measure (ℝ × ℝ)) (w v : ℝ → ENNReal) : Measure (ℝ × ℝ) :=
  P.withDensity fun p ↦ w p.1 * v p.2

lemma pub_finite (w1 : ∀ x, w x ≤ 1) (v1 : ∀ x, v x ≤ 1) : IsFiniteMeasure (pub P w v) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top P univ) ?_)
  calc ∫⁻ p, w p.1 * v p.2 ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun p ↦ mul_le_one (w1 _) (v1 _)
    _ = P univ := by simp

/-- **Proposition 2 (i).** Half of the successful replications that are reported are smaller. `w` is the chance that an
original is published and `v` that a replication is reported. -/
theorem prop2_i (ha : 0 < a) (mw : Measurable w) (mv : Measurable v) (w1 : ∀ x, w x ≤ 1)
    (v1 : ∀ x, v x ≤ 1) (h : P.map Prod.swap = P) (t : P {p | p.1 = p.2} = 0) {c d c' d' : ENNReal}
    (hw : ∀ x, a ≤ x → w x = c) (hv : ∀ x, a ≤ x → v x = d)
    (hw' : ∀ x, x ≤ -a → w x = c') (hv' : ∀ x, x ≤ -a → v x = d') :
    (pub P w v).real (success a a ∩ smaller a) = (pub P w v).real (success a a) / 2 :=
  have := pub_finite (P := P) w1 v1
  half ha (fair_of_flat mw mv h hw hv hw' hv') (withDensity_absolutelyContinuous _ _ t)

/-- **Proposition 2 (ii).** If larger originals are easier to publish, also above the bar, at least half are smaller. -/
theorem prop2_ii (ha : 0 < a) (mw : Measurable w) (mv : Measurable v) (w1 : ∀ x, w x ≤ 1)
    (v1 : ∀ x, v x ≤ 1) (h : P.map Prod.swap = P) (t : P {p | p.1 = p.2} = 0) {d d' : ENNReal}
    (up : ∀ x y, a ≤ x → x ≤ y → w x ≤ w y) (dn : ∀ x y, y ≤ x → x ≤ -a → w x ≤ w y)
    (hv : ∀ x, a ≤ x → v x = d) (hv' : ∀ x, x ≤ -a → v x = d') :
    (pub P w v).real (success a a) / 2 ≤ (pub P w v).real (success a a ∩ smaller a) := by
  have := pub_finite (P := P) w1 v1
  have mL := (meas_success (a := a) (b := a)).inter (meas_larger (a := a))
  have mS := (meas_success (a := a) (b := a)).inter (meas_smaller (a := a))
  have mwv : Measurable fun p : ℝ × ℝ ↦ w p.1 * v p.2 := by fun_prop
  have key : pub P w v (success a a ∩ larger a) ≤ pub P w v (success a a ∩ smaller a) := by
    rw [withDensity_apply _ mL, withDensity_apply _ mS]
    conv_lhs => rw [← h]
    rw [setLIntegral_map mL mwv measurable_swap]
    have s : Prod.swap ⁻¹' (success a a ∩ larger a) = success a a ∩ smaller a := by
      ext ⟨x, y⟩
      simp only [larger, success, smaller, mem_inter_iff, mem_preimage, mem_ofPred_eq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
    rw [s]
    refine setLIntegral_mono' mS ?_
    rintro ⟨x, y⟩ ⟨k | k, l | l⟩ <;> simp only [Prod.swap_prod_mk] at k l ⊢
    · rw [hv _ k.1, hv _ k.2]; exact mul_le_mul_left (up _ _ k.2 l.2.le) _
    · linarith [k.1, l.1]
    · linarith [k.1, l.1]
    · rw [hv' _ k.1, hv' _ k.2]; exact mul_le_mul_left (dn _ _ l.2.le k.2) _
  have t' : pub P w v {p | p.1 = p.2} = 0 := withDensity_absolutelyContinuous _ _ t
  have cover : (pub P w v).real (success a a) ≤
      (pub P w v).real (success a a ∩ smaller a) + (pub P w v).real (success a a ∩ larger a) := by
    refine le_trans ?_ (measureReal_union_le _ _)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have z : ∀ᵐ p ∂pub P w v, p.1 ≠ p.2 := by simpa [ae_iff] using t'
    filter_upwards [z] with p hp hs
    rcases hs with h | h <;> rcases lt_or_gt_of_ne hp with q | q
    · exact .inr ⟨.inl h, .inl ⟨h.1, q⟩⟩
    · exact .inl ⟨.inl h, .inl ⟨h.1, q⟩⟩
    · exact .inl ⟨.inr h, .inr ⟨h.1, q⟩⟩
    · exact .inr ⟨.inr h, .inr ⟨h.1, q⟩⟩
  have := ENNReal.toReal_mono (measure_ne_top _ _) key
  simp only [← measureReal_def] at this
  linarith

/-- **Proposition 2 (iii).** If larger replications are easier to report, also above the bar, at most half are smaller. -/
theorem prop2_iii (ha : 0 < a) (mw : Measurable w) (mv : Measurable v) (w1 : ∀ x, w x ≤ 1)
    (v1 : ∀ x, v x ≤ 1) (h : P.map Prod.swap = P) (t : P {p | p.1 = p.2} = 0) {c c' : ENNReal}
    (hw : ∀ x, a ≤ x → w x = c) (hw' : ∀ x, x ≤ -a → w x = c')
    (up : ∀ x y, a ≤ x → x ≤ y → v x ≤ v y) (dn : ∀ x y, y ≤ x → x ≤ -a → v x ≤ v y) :
    (pub P w v).real (success a a ∩ smaller a) ≤ (pub P w v).real (success a a) / 2 := by
  have := pub_finite (P := P) w1 v1
  have flip {A B : Set (ℝ × ℝ)} (mA : MeasurableSet A) (mB : MeasurableSet B) (e : Prod.swap ⁻¹' A = B) :
      (pub P v w).real A = (pub P w v).real B := by
    rw [measureReal_def, measureReal_def, withDensity_apply _ mA, withDensity_apply _ mB]
    conv_lhs => rw [← h]
    rw [setLIntegral_map mA (by fun_prop) measurable_swap, e]
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]
  have mT := meas_success (a := a) (b := a)
  have k := prop2_ii (P := P) ha mv mw v1 w1 h t up dn hw hw'
  rw [flip mT mT (by ext ⟨x, y⟩; simp [success, and_comm]),
    flip (mT.inter (meas_smaller (a := a))) (mT.inter (meas_larger (a := a))) (by
      ext ⟨x, y⟩
      simp only [larger, success, smaller, mem_inter_iff, mem_preimage, mem_ofPred_eq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
      · rintro ⟨h | h, k | k⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩)] at k
  have split : (pub P w v).real (success a a ∩ smaller a) + (pub P w v).real (success a a ∩ larger a) ≤
      (pub P w v).real (success a a) := by
    rw [← measureReal_union (disjoint_left.2 fun p h k ↦ ?_) (mT.inter (meas_larger (a := a)))]
    · exact measureReal_mono (union_subset inter_subset_left inter_subset_left)
    · rcases h.2 with h | h <;> rcases k.2 with k | k <;> linarith [h.1, h.2, k.1, k.2]
  linarith
end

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

/-- An interval of a given length has more mass near zero: shifting `[u, v)` by `-c` instead of `c`. -/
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

/-- `p² + q² ≤ A R`, in the notation of the paper, when the replication is more precise. -/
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

/-- A square as a nonnegative real number, for the variance. -/
abbrev var (σ : ℝ) : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩

lemma affine (m σ : ℝ) : γ.map (fun x ↦ m + σ * x) = gaussianReal m (var σ) := by
  have : (fun x ↦ m + σ * x) = (m + ·) ∘ (σ * ·) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp; rfl

theorem pair_eq (m σ τ : ℝ) :
    pair m σ τ = (gaussianReal m (var σ)).prod (gaussianReal m (var τ)) := by
  rw [← affine, ← affine, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]; rfl

lemma Q_pos (t : ℝ) : 0 < Q t := by
  have : γ (Ici t) ≠ 0 := fun h ↦ by
    have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    simp at this
  exact ENNReal.toReal_pos this (measure_ne_top _ _)

/-- The original is significant with positive probability, so `S` and `R` are not junk values. -/
theorem sig_pos (ha : 0 < a) (hσ : 0 < σ) : 0 < (pair m σ τ).real (sig a) := by
  rw [real_sig ha hσ]; linarith [Q_pos ((a - m) / σ), Q_pos ((a + m) / σ)]

/-- **Theorem 3**, as printed. -/
theorem theorem3_printed {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X Y : Ω → ℝ} [IsProbabilityMeasure Pr]
    (hX : Measurable X) (hY : Measurable Y) (nX : Pr.map X = gaussianReal m (var σ))
    (nY : Pr.map Y = gaussianReal m (var τ)) (ind : IndepFun X Y Pr)
    (ha : 0 < a) (hb : 0 ≤ b) (hσ : 0 < σ) (hτ : 0 < τ) :
    (τ ≤ σ → b / τ ≤ a / σ → 1 - R Pr X Y a b / 2 ≤ S Pr X Y a) ∧
    (σ ≤ τ → a / σ ≤ b / τ → S Pr X Y a ≤ 1 - R Pr X Y a b / 2) := by
  have law : Pr.map (fun ω ↦ (X ω, Y ω)) = pair m σ τ := by
    rw [pair_eq, ← nX, ← nY]; exact ind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  rw [S_eq hX hY ha, R_eq hX hY ha, law]
  have p := sig_pos (m := m) (τ := τ) ha hσ
  have e (r : ℝ) : 1 - r / (pair m σ τ).real (sig a) / 2 =
      ((pair m σ τ).real (sig a) - r / 2) / (pair m σ τ).real (sig a) := by field_simp
  rw [e]
  exact ⟨fun h k ↦ div_le_div_of_nonneg_right (theorem3_more ha hb hτ h k) p.le,
    fun h k ↦ div_le_div_of_nonneg_right (theorem3_less ha hσ h k) p.le⟩

/-! ### The range -/

section

variable {ι Θ : Type*} [Fintype ι] [TopologicalSpace Θ] [T2Space Θ] [CompactSpace Θ] [Nonempty Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- The values of `(R, S)` that a field can have. `ν i` is the law of the true effect of pair `i`. -/
def values (w : ι → ℝ) (r s : ι → Θ → ℝ) : Set (ℝ × ℝ) :=
  Set.range fun ν : ι → ProbabilityMeasure Θ ↦
    (∑ i, w i * ∫ θ, r i θ ∂(ν i : Measure Θ), ∑ i, w i * ∫ θ, s i θ ∂(ν i : Measure Θ))

omit [T2Space Θ] [Nonempty Θ] in
lemma integrable {f : Θ → ℝ} (h : Continuous f) (ν : ProbabilityMeasure Θ) : Integrable f (ν : Measure Θ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [Nonempty Θ] in
lemma isCompact_values (w : ι → ℝ) {r s : ι → Θ → ℝ} (hr : ∀ i, Continuous (r i))
    (hs : ∀ i, Continuous (s i)) : IsCompact (values w r s) := by
  refine isCompact_range ?_
  have c {f : Θ → ℝ} (h : Continuous f) : Continuous fun ν : ProbabilityMeasure Θ ↦ ∫ θ, f θ ∂(ν : Measure Θ) :=
    ProbabilityMeasure.continuous_integral (BoundedContinuousFunction.mkOfCompact ⟨f, h⟩)
  exact (continuous_finsetSum _ fun i _ ↦ ((c (hr i)).comp (continuous_apply i)).const_mul _).prodMk
    (continuous_finsetSum _ fun i _ ↦ ((c (hs i)).comp (continuous_apply i)).const_mul _)

omit [T2Space Θ] [Nonempty Θ] in
lemma convex_values (w : ι → ℝ) {r s : ι → Θ → ℝ} (hr : ∀ i, Continuous (r i))
    (hs : ∀ i, Continuous (s i)) : Convex ℝ (values w r s) := by
  rintro _ ⟨ν, rfl⟩ _ ⟨ν', rfl⟩ x y hx hy xy
  let κ (i : ι) : Measure Θ := ENNReal.ofReal x • (ν i : Measure Θ) + ENNReal.ofReal y • (ν' i : Measure Θ)
  have hκ (i : ι) : IsProbabilityMeasure (κ i) := ⟨by
    simp [κ, ← ENNReal.ofReal_add hx hy, xy]⟩
  have int {f : Θ → ℝ} (h : Continuous f) (i : ι) :
      ∫ θ, f θ ∂κ i = x * ∫ θ, f θ ∂(ν i : Measure Θ) + y * ∫ θ, f θ ∂(ν' i : Measure Θ) := by
    rw [integral_add_measure ((integrable h _).smul_measure (by simp)) ((integrable h _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy]; rfl
  refine ⟨fun i ↦ ⟨κ i, hκ i⟩, ?_⟩
  have fin (f : ι → Θ → ℝ) (h : ∀ i, Continuous (f i)) : ∑ i, w i * ∫ θ, f i θ ∂κ i =
      x * ∑ i, w i * ∫ θ, f i θ ∂(ν i : Measure Θ) + y * ∑ i, w i * ∫ θ, f i θ ∂(ν' i : Measure Θ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [int (h i)]; ring
  exact Prod.ext (fin r hr) (fin s hs)

/-- **Proposition 4.** If the share `R` is possible, there is a largest share `S`, and it is
`inf_λ ∑ w i * max_θ (s i θ + λ (r i θ - R))`. In the paper `Θ` is `[0, ∞]`. That the curves of the paper are continuous
there is not proved here. -/
theorem range {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) {r s : ι → Θ → ℝ}
    (hr : ∀ i, Continuous (r i)) (hs : ∀ i, Continuous (s i)) {R S : ℝ} (h : (R, S) ∈ values w r s) :
    IsGreatest {S | (R, S) ∈ values w r s} (⨅ l : ℝ, ∑ i, w i * ⨆ θ, (s i θ + l * (r i θ - R))) := by
  set G : ℝ → ℝ := fun l ↦ ∑ i, w i * ⨆ θ, (s i θ + l * (r i θ - R))
  have cont (l : ℝ) (i : ι) : Continuous fun θ ↦ s i θ + l * (r i θ - R) := by
    have := hr i; have := hs i; fun_prop
  have K := isCompact_values w hr hs
  -- the slice at `R` is compact, so it has a greatest element `F`
  have KS : IsCompact {S | (R, S) ∈ values w r s} := by
    have : {S | (R, S) ∈ values w r s} = Prod.snd '' (values w r s ∩ {p | p.1 = R}) := by
      ext t; constructor
      · exact fun ht ↦ ⟨(R, t), ⟨ht, rfl⟩, rfl⟩
      · rintro ⟨⟨_, _⟩, ⟨ht, rfl⟩, rfl⟩; exact ht
    rw [this]
    exact (K.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨F, hF⟩ := KS.exists_isGreatest ⟨S, h⟩
  -- no choice of `l` gives less than `F`
  have weak (l : ℝ) : F ≤ G l := by
    obtain ⟨ν, hν⟩ := hF.1
    have e1 := congrArg Prod.fst hν; have e2 := congrArg Prod.snd hν
    simp only at e1 e2
    have : F = ∑ i, w i * ∫ θ, (s i θ + l * (r i θ - R)) ∂(ν i : Measure Θ) := by
      have (i : ι) : ∫ θ, (s i θ + l * (r i θ - R)) ∂(ν i : Measure Θ) =
          ∫ θ, s i θ ∂(ν i : Measure Θ) + l * (∫ θ, r i θ ∂(ν i : Measure Θ) - R) := by
        rw [integral_add (integrable (hs i) _) (integrable (by have := hr i; fun_prop) _), integral_const_mul,
          integral_sub (integrable (hr i) _) (integrable continuous_const _)]
        simp
      simp only [this, mul_add, Finset.sum_add_distrib, e2]
      have : ∑ i, w i * (l * (∫ θ, r i θ ∂(ν i : Measure Θ) - R)) =
          l * (∑ i, w i * ∫ θ, r i θ ∂(ν i : Measure Θ) - (∑ i, w i) * R) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, e1, w1]; ring
    rw [this]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (w0 i)
    have bdd := (isCompact_range (cont l i)).bddAbove
    calc ∫ θ, (s i θ + l * (r i θ - R)) ∂(ν i : Measure Θ)
        ≤ ∫ _, (⨆ θ, (s i θ + l * (r i θ - R))) ∂(ν i : Measure Θ) :=
          integral_mono (integrable (cont l i) _) (integrable continuous_const _) fun θ ↦ le_ciSup bdd θ
      _ = _ := by simp
  -- a line that separates `(R, F + ε)` from the values gives an `l` with less than `F + ε`
  have strong (ε : ℝ) (hε : 0 < ε) : ∃ l, G l ≤ F + ε := by
    have out : (R, F + ε) ∉ values w r s := fun k ↦ by linarith [hF.2 k]
    obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_closed_point (convex_values w hr hs) K.isClosed out
    have lin (x y : ℝ) : f (x, y) = x * f (1, 0) + y * f (0, 1) := by
      have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul]; rfl
    set α := f (1, 0); set β := f (0, 1)
    have hβ : 0 < β := by
      have k := below _ hF.1
      rw [lin] at k above
      by_contra c
      nlinarith
    refine ⟨α / β, ?_⟩
    choose θ hθ using fun i ↦ (isCompact_univ (X := Θ)).exists_isMaxOn univ_nonempty (cont (α / β) i).continuousOn
    have sup (i : ι) : ⨆ t, (s i t + α / β * (r i t - R)) = s i (θ i) + α / β * (r i (θ i) - R) :=
      le_antisymm (ciSup_le fun t ↦ (hθ i).2 (mem_univ t)) (le_ciSup (isCompact_range (cont (α / β) i)).bddAbove _)
    have k := below _ ⟨fun i ↦ ⟨Measure.dirac (θ i), inferInstance⟩, rfl⟩
    simp only [ProbabilityMeasure.coe_mk, integral_dirac] at k
    rw [lin] at k above
    have e : G (α / β) = ∑ i, w i * s i (θ i) + α / β * (∑ i, w i * r i (θ i) - R) := by
      simp only [G, sup, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [mul_sub, Finset.mul_sum]
      calc _ = ∑ i, (α / β * (w i * r i (θ i)) - w i * (α / β * R)) := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w1, one_mul]
    rw [e]
    have := k.trans above
    rw [← sub_nonneg]
    have : 0 ≤ (R * α + (F + ε) * β - ((∑ i, w i * r i (θ i)) * α + (∑ i, w i * s i (θ i)) * β)) / β :=
      div_nonneg (by linarith) hβ.le
    convert this using 1
    field_simp; ring
  have : ⨅ l, G l = F := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf weak)
    obtain ⟨l, hl⟩ := strong ε hε
    exact (ciInf_le ⟨F, by rintro _ ⟨l, rfl⟩; exact weak l⟩ l).trans hl
  rw [this]; exact hF
end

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

/-- **Proposition 5**, formula (4) as printed. -/
theorem formula4_printed (ha : 0 < a) (hτ : 0 < τ) (h : τ ≤ σ) :
    let P := ((pair m σ τ).prod γ).map fun q ↦ (q.1.1, q.1.2 + √(σ ^ 2 - τ ^ 2) * q.2)
    P.real {p | a ≤ |p.1| ∧ a ≤ Real.sign p.1 * p.2 ∧ Real.sign p.1 * p.2 < |p.1|} =
      P.real {p | a ≤ |p.1| ∧ |p.1| ≤ Real.sign p.1 * p.2} := by
  intro P
  have k : P.real (success a a ∩ smaller a) = P.real (success a a) / 2 := noise_half ha hτ h
  have : IsFiniteMeasure P := by have : SFinite (pair m σ τ) := by { unfold pair; infer_instance }
                                 have : IsFiniteMeasure (pair m σ τ) := by { unfold pair; infer_instance }
                                 infer_instance
  have d := measureReal_sdiff_add_inter (μ := P) (s := success a a) (t := smaller a) meas_smaller
  have e1 : {p : ℝ × ℝ | a ≤ |p.1| ∧ a ≤ Real.sign p.1 * p.2 ∧ Real.sign p.1 * p.2 < |p.1|} = success a a ∩ smaller a := by
    rw [success_eq ha, smaller_eq ha]; ext p; simp only [mem_ofPred_eq, mem_inter_iff]; tauto
  have e2 : {p : ℝ × ℝ | a ≤ |p.1| ∧ |p.1| ≤ Real.sign p.1 * p.2} = success a a \ smaller a := by
    rw [success_eq ha, smaller_eq ha]; ext p; simp only [mem_ofPred_eq, mem_sdiff, not_and, not_lt]
    exact ⟨fun h ↦ ⟨⟨h.1, h.1.trans h.2⟩, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1.1, h.2 h.1.1⟩⟩
  rw [e1, e2]; linarith

/-- The chance `g` that the noise makes the replication of the pair `p` a smaller success, with `Q = 1 - Φ`. -/
def g (a s : ℝ) (p : ℝ × ℝ) : ℝ :=
  Q ((a - Real.sign p.1 * p.2) / s) - Q ((|p.1| - Real.sign p.1 * p.2) / s)
/-- The chance `l` that the noise makes it a larger success. -/
def l (s : ℝ) (p : ℝ × ℝ) : ℝ := Q ((|p.1| - Real.sign p.1 * p.2) / s)

lemma Q_flip (t : ℝ) : γ.real {z | t ≤ -z} = Q t := by
  have h : MeasurePreserving (fun x : ℝ ↦ -x) γ γ :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  unfold Q; rw [measureReal_def, measureReal_def, ← h.measure_preimage measurableSet_Ici.nullMeasurableSet]; rfl

lemma cond_l {s : ℝ} (hs : 0 < s) (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ sig a) :
    γ.real {z | (p.1, p.2 + s * z) ∈ success a a \ smaller a} = l s p := by
  unfold l
  rcases hp with h | h
  · rw [Real.sign_of_pos (by linarith), abs_of_pos (by linarith)]
    unfold Q; congr 1; ext z
    simp only [success, smaller, mem_sdiff, mem_ofPred_eq, mem_Ici, div_le_iff₀ hs]
    constructor
    · rintro ⟨-, k⟩; by_contra c; exact k (.inl ⟨h, by linarith⟩)
    · exact fun k ↦ ⟨.inl ⟨h, by linarith⟩, by rintro (c | c) <;> linarith [c.1, c.2]⟩
  · rw [Real.sign_of_neg (by linarith), abs_of_neg (by linarith), ← Q_flip]
    congr 1; ext z
    simp only [success, smaller, mem_sdiff, mem_ofPred_eq, div_le_iff₀ hs]
    constructor
    · rintro ⟨-, k⟩; by_contra c; exact k (.inr ⟨h, by linarith⟩)
    · exact fun k ↦ ⟨.inr ⟨h, by linarith⟩, by rintro (c | c) <;> linarith [c.1, c.2]⟩

lemma cond_success {s : ℝ} (hs : 0 < s) (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ sig a) :
    γ.real {z | (p.1, p.2 + s * z) ∈ success a a} = g a s p + l s p := by
  unfold g l; rw [sub_add_cancel]
  rcases hp with h | h
  · rw [Real.sign_of_pos (by linarith)]
    unfold Q; congr 1; ext z
    simp only [success, mem_ofPred_eq, mem_Ici, div_le_iff₀ hs]
    constructor
    · rintro (c | c) <;> linarith [c.1, c.2]
    · exact fun k ↦ .inl ⟨h, by linarith⟩
  · rw [Real.sign_of_neg (by linarith), ← Q_flip]
    congr 1; ext z
    simp only [success, mem_ofPred_eq, div_le_iff₀ hs]
    constructor
    · rintro (c | c) <;> linarith [c.1, c.2]
    · exact fun k ↦ .inr ⟨h, by linarith⟩

/-- If only selection by the bar is at work, `g - l` has mean zero, whatever the true effect is. -/
theorem mean_zero (ha : 0 < a) (hτ : 0 < τ) (h : τ < σ) :
    ∫ p in sig a, (g a (√(σ ^ 2 - τ ^ 2)) p - l (√(σ ^ 2 - τ ^ 2)) p) ∂pair m σ τ = 0 := by
  set s := √(σ ^ 2 - τ ^ 2) with hs'
  have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have : IsProbabilityMeasure (pair m σ τ) := by
    unfold pair; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have mf : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 + s * q.2) := by fun_prop
  -- Fubini, for an event `E` inside `sig a`
  have fub {E : Set (ℝ × ℝ)} (mE : MeasurableSet E) (sub : E ⊆ sig a) :
      IntegrableOn (fun p ↦ γ.real {z | (p.1, p.2 + s * z) ∈ E}) (sig a) (pair m σ τ) ∧
      ∫ p in sig a, γ.real {z | (p.1, p.2 + s * z) ∈ E} ∂pair m σ τ =
        (((pair m σ τ).prod γ).map fun q ↦ (q.1.1, q.1.2 + s * q.2)).real E := by
    have mE' := mf mE
    have int : Integrable (fun p ↦ γ.real {z | (p.1, p.2 + s * z) ∈ E}) (pair m σ τ) :=
      Integrable.of_bound (measurable_measure_prodMk_left mE').ennreal_toReal.aestronglyMeasurable 1
        (.of_forall fun p ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    refine ⟨int.integrableOn, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, measureReal_def, Measure.map_apply mf mE,
      Measure.prod_apply mE', ← integral_toReal (measurable_measure_prodMk_left mE').aemeasurable
        (.of_forall fun p ↦ measure_lt_top _ _)]
    · rfl
    · intro p hp
      have : {z : ℝ | (p.1, p.2 + s * z) ∈ E} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro k; have := sub k; exact hp this
      rw [this]; simp
  have m1 := meas_success (a := a) (b := a)
  have m2 := m1.diff (meas_smaller (a := a))
  have s1 : success a a ⊆ sig a := fun p hp ↦ hp.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.1
  obtain ⟨i1, e1⟩ := fub m1 s1
  obtain ⟨i2, e2⟩ := fub m2 (sdiff_subset.trans s1)
  have k := noise_half (m := m) ha hτ h.le
  simp only [← hs'] at k
  set P' := ((pair m σ τ).prod γ).map fun q ↦ (q.1.1, q.1.2 + s * q.2)
  have : IsFiniteMeasure P' := inferInstance
  have d := measureReal_sdiff_add_inter (μ := P') (s := success a a) (t := smaller a) meas_smaller
  calc ∫ p in sig a, (g a s p - l s p) ∂pair m σ τ
      = ∫ p in sig a, (γ.real {z | (p.1, p.2 + s * z) ∈ success a a}
          - 2 * γ.real {z | (p.1, p.2 + s * z) ∈ success a a \ smaller a}) ∂pair m σ τ := by
        refine setIntegral_congr_fun meas_sig fun p hp ↦ ?_
        simp only [cond_l hs ha hp, cond_success hs ha hp]; ring
    _ = P'.real (success a a) - 2 * P'.real (success a a \ smaller a) := by
        rw [integral_sub i1 (i2.const_mul 2), integral_const_mul, e1, e2]
    _ = 0 := by linarith

/-! ### The mean -/

lemma var_ne {σ : ℝ} (h : 0 < σ) : var σ ≠ 0 := fun e ↦ by
  have : σ ^ 2 = 0 := congrArg NNReal.toReal e
  exact h.ne' (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The density `h` of the normal law satisfies `(x - m) h x = -σ² h' x`. -/
lemma deriv_density {m σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun x ↦ -(σ ^ 2 * gaussianPDFReal m (var σ) x)) (gaussianPDFReal m (var σ) x * (x - m)) x := by
  unfold gaussianPDFReal
  have e : HasDerivAt (fun x : ℝ ↦ -(x - m) ^ 2 / (2 * σ ^ 2)) (-(2 * (x - m)) / (2 * σ ^ 2)) x := by
    have := (((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2 * σ ^ 2)
    simpa using this
  refine ((e.exp.const_mul (√(2 * Real.pi * σ ^ 2))⁻¹).const_mul (σ ^ 2)).neg.congr_deriv ?_
  change _ = (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2)) * (x - m)
  field_simp

open Filter in
lemma density_zero {m σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x ↦ -(σ ^ 2 * gaussianPDFReal m (var σ) x)) atTop (nhds 0) := by
  have t : Tendsto (fun x : ℝ ↦ -(x - m) ^ 2 / (2 * σ ^ 2)) atTop atBot := by
    have := ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right atTop (-m) tendsto_id)).atTop_div_const
      (show 0 < 2 * σ ^ 2 by positivity)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun x ↦ ?_
    simp [sub_eq_add_neg]; ring
  have := (((Real.tendsto_exp_atBot.comp t).const_mul (√(2 * Real.pi * σ ^ 2))⁻¹).const_mul (σ ^ 2)).neg
  rw [mul_zero, mul_zero, neg_zero] at this
  exact this

/-- `∫_a^∞ (x - m) h x dx = σ² h a`. -/
lemma tail_mean {m σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Ici a, (x - m) ∂gaussianReal m (var σ) = σ ^ 2 * gaussianPDFReal m (var σ) a := by
  have i : Integrable (fun x ↦ x - m) (gaussianReal m (var σ)) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.sub (integrable_const m)
  rw [← integral_indicator measurableSet_Ici, integral_gaussianReal_eq_integral_smul (var_ne hσ)]
  have j : Integrable (fun x ↦ gaussianPDFReal m (var σ) x * (x - m)) := by
    rw [gaussianReal_of_var_ne_zero _ (var_ne hσ), gaussianPDF_def, integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun x ↦ ENNReal.ofReal_lt_top)] at i
    refine i.congr (.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m (var σ) x)]
  have k := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ ↦ deriv_density (m := m) hσ x) j.integrableOn (density_zero hσ)
  rw [zero_sub, neg_neg] at k
  rw [← k, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1; ext x; by_cases h : x ∈ Ici a <;> simp [h]

/-- **Proposition 6 (i).** `v x` is the probability of an event given the original `x`. It is `p` above the bar and `q` below
the opposite bar. -/
theorem mean_event {a m σ p q : ℝ} {v : ℝ → ℝ} (ha : 0 < a) (hσ : 0 < σ) (hp : ∀ x, a ≤ x → v x = p) (hq : ∀ x ≤ -a, v x = q) :
    ∫ x in {x | a ≤ |x|}, v x * (|x| - Real.sign x * m) ∂gaussianReal m (var σ) =
      σ ^ 2 * (p * gaussianPDFReal m (var σ) a + q * gaussianPDFReal m (var σ) (-a)) := by
  have i (m : ℝ) : Integrable (fun x ↦ x - m) (gaussianReal m (var σ)) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.sub (integrable_const m)
  have u : {x : ℝ | a ≤ |x|} = Ici a ∪ Iic (-a) := by ext x; simp [le_abs, le_neg]
  have pos : ∀ x ∈ Ici a, v x * (|x| - Real.sign x * m) = p * (x - m) := fun x hx ↦ by
    have h : 0 < x := ha.trans_le hx
    rw [hp x hx, Real.sign_of_pos h, abs_of_pos h, one_mul]
  have neg : ∀ x ∈ Iic (-a), v x * (|x| - Real.sign x * m) = -q * (x - m) := fun x hx ↦ by
    have h : x < 0 := by have : x ≤ -a := hx; linarith
    rw [hq x hx, Real.sign_of_neg h, abs_of_neg h]; ring
  rw [u, setIntegral_union (disjoint_left.2 fun x h k ↦ by
      have : a ≤ x := h; have : x ≤ -a := k; linarith) measurableSet_Iic
      (((i m).const_mul p).integrableOn.congr_fun (fun x hx ↦ (pos x hx).symm) measurableSet_Ici)
      (((i m).const_mul (-q)).integrableOn.congr_fun (fun x hx ↦ (neg x hx).symm) measurableSet_Iic),
    setIntegral_congr_fun measurableSet_Ici pos, setIntegral_congr_fun measurableSet_Iic neg,
    integral_const_mul, integral_const_mul, tail_mean hσ]
  have r : gaussianReal m (var σ) = (gaussianReal (-m) (var σ)).map (- ·) := by rw [gaussianReal_map_neg, neg_neg]
  have low : ∫ x in Iic (-a), (x - m) ∂gaussianReal m (var σ) = -(σ ^ 2 * gaussianPDFReal m (var σ) (-a)) := by
    rw [r, setIntegral_map measurableSet_Iic (by fun_prop) (by fun_prop)]
    have s : (fun x : ℝ ↦ -x) ⁻¹' Iic (-a) = Ici a := by ext; simp
    rw [s, show (fun x : ℝ ↦ -x - m) = fun x ↦ -(x - -m) by ext; ring, integral_neg, tail_mean hσ]
    simp only [gaussianPDFReal]; ring_nf
  rw [low]; ring

/-- **Proposition 6 (ii).** The mean excess of the originals over their replications is `σ²` times the density of the originals
at the two bars. `κ x` is the law of the replication when the original is `x`, so its precision may depend on `x`. -/
theorem mean {a m σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (int : ∀ x, Integrable (fun y ↦ y) (κ x)) (same : ∀ x, ∫ y, y ∂κ x = m) :
    ∫ x in {x | a ≤ |x|}, ∫ y, (|x| - Real.sign x * y) ∂κ x ∂gaussianReal m (var σ) =
      σ ^ 2 * (gaussianPDFReal m (var σ) a + gaussianPDFReal m (var σ) (-a)) := by
  have inner (x : ℝ) : ∫ y, (|x| - Real.sign x * y) ∂κ x = 1 * (|x| - Real.sign x * m) := by
    rw [integral_sub (integrable_const _) ((int x).const_mul _), integral_const_mul, same]
    simp
  simp only [inner]
  simpa using mean_event (v := fun _ ↦ 1) (p := 1) (q := 1) (m := m) ha hσ (fun _ _ ↦ rfl) fun _ _ ↦ rfl
