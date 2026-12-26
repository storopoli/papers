import Mathlib.MeasureTheory.Measure.Haar.Unique
import Squirrel.Fit

/-!
# Any linear functional

`Identity.lean` works on `ℝ × E`, with the quantity of interest as first coordinate. Here the
space is any finite-dimensional real space `V` and the quantity of interest is `ℓ x` for a linear
functional `ℓ`. A direction `u` with `ℓ u = 1` splits `V` into `ℝ u` and the kernel of `ℓ`, and
Haar measure is unique up to a constant, so the identity carries over.
-/

open MeasureTheory Set Filter Topology Real

namespace Squirrel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [ν.IsAddHaarMeasure]

/-- Constant direction, any linear functional `ℓ` with `ℓ u = 1`: the change of variables. -/
theorem cdf_identity_linear (ℓ : V →L[ℝ] ℝ) (u : V) (hu : ℓ u = 1) (R : Reference) (q : ℝ)
    {p s : V → ℝ} (hs : ∀ x, HasLineDerivAt ℝ p (s x * p x) x u)
    (hp : Integrable p ν) (h1 : ∫ x, p x ∂ν = 1)
    (hf : Integrable (fun x => R.stein q (ℓ x) * p x) ν)
    (hfs : Integrable (fun x => R.stein q (ℓ x) * (s x - R.r (ℓ x)) * p x) ν) :
    ∫ x in {x | ℓ x ≤ q}, p x ∂ν
      = R.F q - ∫ x, R.stein q (ℓ x) * (s x - R.r (ℓ x)) * p x ∂ν := by
  classical
  let f₂ : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hr : Function.RightInverse f₂ ℓ := fun t => by simp [f₂, hu]
  let e : V ≃L[ℝ] ℝ × ℓ.ker := ContinuousLinearEquiv.equivOfRightInverse ℓ f₂ hr
  have he1 : ∀ z, ℓ (e.symm z) = z.1 := fun z => by
    have := ContinuousLinearEquiv.fst_equivOfRightInverse ℓ f₂ hr (e.symm z)
    rw [← this]; exact congrArg Prod.fst (e.apply_symm_apply z)
  have heu : e u = ((1 : ℝ), (0 : ℓ.ker)) := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simpa [e] using hu
    · simp [e, f₂, hu]
  let μ : Measure ℓ.ker := Measure.addHaar
  let M : Measure (ℝ × ℓ.ker) := (volume : Measure ℝ).prod μ
  let c : NNReal := Measure.addHaarScalarFactor (ν.map e) M
  have hc : ν.map e = c • M := Measure.isAddLeftInvariant_eq_smul _ _
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h0
    have : c = 0 := by exact_mod_cast h0
    have h2 : ν.map e = 0 := by rw [hc, this, zero_smul]
    have h3 : ν = 0 := (Measure.map_eq_zero_iff hme.measurable.aemeasurable).1 h2
    rw [h3] at h1; simp at h1
  have tr : ∀ g : V → ℝ, ∫ x, g x ∂ν = ∫ z, (c : ℝ) * g (e.symm z) ∂M := fun g => by
    have : ∫ z, g (e.symm z) ∂(ν.map e) = ∫ x, g x ∂ν := by
      rw [hme.integral_map]; simp
    rw [← this, hc, integral_smul_nnreal_measure, integral_const_mul]; rfl
  have ti : ∀ g : V → ℝ, Integrable g ν → Integrable (fun z => (c : ℝ) * g (e.symm z)) M := by
    intro g hg
    have h2 : Integrable (fun z => g (e.symm z)) (ν.map e) := by
      rw [hme.integrable_map_iff]; simpa [Function.comp_def] using hg
    rw [hc] at h2
    have hcn : c ≠ 0 := by exact_mod_cast hc0
    have h3 : Integrable (fun z => g (e.symm z)) M := by
      have := (integrable_smul_measure (c := (c : ENNReal)) (by exact_mod_cast hcn) (by simp)
        (f := fun z => g (e.symm z)) (μ := M)).1 (by simpa using h2)
      exact this
    exact h3.const_mul _
  have key := cdf_identity μ R q (0 : ℓ.ker) (p := fun z => (c : ℝ) * p (e.symm z))
    (s := fun z => s (e.symm z)) ?_ (ti p hp) (by rw [← tr p]; exact h1) ?_ ?_
  · have hS : MeasurableSet {x : V | ℓ x ≤ q} := measurableSet_le ℓ.continuous.measurable measurable_const
    have hS' : MeasurableSet {z : ℝ × ℓ.ker | z.1 ≤ q} := measurableSet_le measurable_fst measurable_const
    rw [← integral_indicator hS, tr, tr]
    rw [← integral_indicator hS'] at key
    have a1 : (fun z => (c : ℝ) * {x : V | ℓ x ≤ q}.indicator p (e.symm z))
        = {z : ℝ × ℓ.ker | z.1 ≤ q}.indicator fun z => (c : ℝ) * p (e.symm z) := by
      funext z
      by_cases hz : z.1 ≤ q
      · rw [indicator_of_mem (show z ∈ {z : ℝ × ℓ.ker | z.1 ≤ q} from hz),
          indicator_of_mem (show e.symm z ∈ {x : V | ℓ x ≤ q} by simpa [he1] using hz)]
      · rw [indicator_of_notMem (show z ∉ {z : ℝ × ℓ.ker | z.1 ≤ q} from hz),
          indicator_of_notMem (show e.symm z ∉ {x : V | ℓ x ≤ q} by simpa [he1] using hz), mul_zero]
    rw [a1, key]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [he1]; ring
  · intro z
    have h := (hs (e.symm z)).const_mul (c : ℝ)
    unfold HasLineDerivAt at h ⊢
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have : e.symm (z + t • ((1 : ℝ), (0 : ℓ.ker))) = e.symm z + t • u := by
      rw [← heu, map_add, map_smul, e.symm_apply_apply]
    simp only [this]
  · refine (ti _ hf).congr (ae_of_all _ fun z => ?_)
    simp only [he1]; ring
  · refine (ti _ hfs).congr (ae_of_all _ fun z => ?_)
    simp only [he1]; ring

/-- A direction that does not move `ℓ x`. -/
theorem extra_linear (ℓ : V →L[ℝ] ℝ) (φ : ℝ → ℝ) (v : V) (hv : ℓ v = 0) {p sv g dg : V → ℝ}
    (hs : ∀ x, HasLineDerivAt ℝ p (sv x * p x) x v)
    (hg : ∀ x, HasLineDerivAt ℝ g (dg x) x v)
    (i0 : Integrable (fun x => φ (ℓ x) * g x * p x) ν)
    (i1 : Integrable (fun x => φ (ℓ x) * dg x * p x) ν)
    (i2 : Integrable (fun x => φ (ℓ x) * g x * (sv x * p x)) ν) :
    ∫ x, φ (ℓ x) * (dg x + g x * sv x) * p x ∂ν = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := ν) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun x : V => φ (ℓ x) * g x) (f' := fun x => φ (ℓ x) * dg x) (g := p)
    (g' := fun x => sv x * p x) (v := v) (by simpa using i1) (by simpa using i2)
    (by simpa using i0) (fun x _ => ?_) (fun x _ => hs x)
  · simp only [ContinuousLinearMap.mul_apply'] at h
    have e : (fun x : V => φ (ℓ x) * (dg x + g x * sv x) * p x)
        = fun x => φ (ℓ x) * dg x * p x + φ (ℓ x) * g x * (sv x * p x) := by funext x; ring
    rw [e, integral_add i1 i2, h]; ring
  · have := hg x
    unfold HasLineDerivAt at this ⊢
    refine (this.const_mul (φ (ℓ x))).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [hv]

/-- Equation (4), constant direction, any linear functional: no change of variables is needed. -/
theorem score_identity_linear (ℓ : V →L[ℝ] ℝ) (u : V) (hu : ℓ u = 1) {φ φ' : ℝ → ℝ} {p s : V → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hs : ∀ x, HasLineDerivAt ℝ p (s x * p x) x u)
    (i0 : Integrable (fun x => φ (ℓ x) * p x) ν) (i1 : Integrable (fun x => φ' (ℓ x) * p x) ν)
    (i2 : Integrable (fun x => φ (ℓ x) * (s x * p x)) ν) :
    ∫ x, φ (ℓ x) * (s x * p x) ∂ν = -∫ x, φ' (ℓ x) * p x ∂ν := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := ν) (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun x : V => φ (ℓ x))
    (f' := fun x => φ' (ℓ x)) (g := p) (g' := fun x => s x * p x) (v := u) (by simpa using i1)
    (by simpa using i2) (by simpa using i0) (fun x _ => ?_) (fun x _ => hs x)
  · simpa only [ContinuousLinearMap.mul_apply'] using h
  · unfold HasLineDerivAt
    have h1 : HasDerivAt (fun t : ℝ => ℓ x + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add _
    have h2 : HasDerivAt φ (φ' (ℓ x)) (ℓ x + 0) := by simpa using hφ (ℓ x)
    refine ((h2.comp (0 : ℝ) h1).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [hu]

end Squirrel
