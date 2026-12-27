import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Squirrel.Examples
/-!
The remark after equation (4), that the average of `T` given `x_j` is the score of the marginal density.
-/
open MeasureTheory Set Filter Topology Real
open scoped ContDiff
namespace Squirrel

lemma ae_eq_of_test {f f' : ℝ → ℝ} (hf : LocallyIntegrable f) (hf' : LocallyIntegrable f')
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ t, g t * f t = ∫ t, g t * f' t) :
    ∀ᵐ t, f t = f' t :=
  ae_eq_of_integral_contDiff_smul_eq hf hf' h

lemma parts_of_test {g m m' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (hmd : ∀ t, HasDerivAt m (m' t) t) (hm' : LocallyIntegrable m') :
    ∫ t, g t * m' t = -∫ t, deriv g t * m t := by
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t => (hg.differentiable (by simp) t).hasDerivAt
  have hg'c : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun t => (hmd t).continuousAt
  have i1 : Integrable fun t => g t * m' t := by
    have h := hm'.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
    exact h
  have s2 : HasCompactSupport fun t => deriv g t * m t := hgs.deriv.mul_right
  have s3 : HasCompactSupport fun t => g t * m t := hgs.mul_right
  have c2 : Continuous fun t => deriv g t * m t := hg'c.mul hmc
  have c3 : Continuous fun t => g t * m t := hg.continuous.mul hmc
  have i2 : Integrable fun t => deriv g t * m t := c2.integrable_of_hasCompactSupport s2
  have i3 : Integrable fun t => g t * m t := c3.integrable_of_hasCompactSupport s3
  have i4 : Integrable fun t => deriv g t * m t + g t * m' t := i2.add i1
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => g t * m t)
    (f' := fun t => deriv g t * m t + g t * m' t) (fun t => (hgd t).mul (hmd t)) i4 i3
  rw [integral_add i2 i1] at h
  exact eq_neg_of_add_eq_zero_right h

variable {ι : Type*} [Fintype ι]

/-- A bounded continuous function of `x_j` times an integrable function is integrable. -/
lemma integrable_test_mul (j : ι) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    {G : (ι → ℝ) → ℝ} (hG : Integrable G) : Integrable fun x => φ (x j) * G x := by
  obtain ⟨C, hC⟩ := hφs.exists_bound_of_continuous hφ
  exact hG.bdd_mul (c := C) (hφ.comp (continuous_apply j)).aestronglyMeasurable
    (ae_of_all _ fun x => hC _)

variable [DecidableEq ι]

/-- Let `m` be the density of `x_j` (`hm`), differentiable with a locally integrable derivative
`m'`, and let `h` be the regression function `h t = E[T | x_j = t]` (`hh`), where
`T = u·s + div u`. Then `h m = m'` almost everywhere, so `h = (log m)'` wherever `m` is not zero. -/
theorem marginal_score (j : ι) {p : (ι → ℝ) → ℝ} {u s du : (ι → ℝ) → ι → ℝ}
    (hu : ∀ x, u x j = 1)
    (hs : ∀ k x, HasLineDerivAt ℝ p (s x k * p x) x (Pi.single k 1))
    (hdu : ∀ k x, HasLineDerivAt ℝ (fun x => u x k) (du x k) x (Pi.single k 1))
    (hp : Integrable p) (j0 : ∀ k, Integrable fun x => u x k * p x)
    (j1 : ∀ k, Integrable fun x => du x k * p x)
    (j2 : ∀ k, Integrable fun x => u x k * (s x k * p x)) {m m' h : ℝ → ℝ}
    (hm : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ (x j) * p x = ∫ t, φ t * m t)
    (hmd : ∀ t, HasDerivAt m (m' t) t) (hm' : LocallyIntegrable m')
    (hh : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ (x j) * ((∑ k, u x k * s x k) + ∑ k, du x k) * p x = ∫ t, φ t * (h t * m t))
    (hhm : LocallyIntegrable fun t => h t * m t) :
    ∀ᵐ t, h t * m t = m' t := by
  refine ae_eq_of_test hhm hm' fun g hg hgs => ?_
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t => (hg.differentiable (by simp) t).hasDerivAt
  have hg'c : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have a0 : ∀ k, Integrable fun x => g (x j) * u x k * p x := fun k =>
    (integrable_test_mul j hg.continuous hgs (j0 k)).congr (ae_of_all _ fun x => (mul_assoc _ _ _).symm)
  have a1 : ∀ k, Integrable fun x => g (x j) * du x k * p x := fun k =>
    (integrable_test_mul j hg.continuous hgs (j1 k)).congr (ae_of_all _ fun x => (mul_assoc _ _ _).symm)
  have a2 : ∀ k, Integrable fun x => g (x j) * u x k * (s x k * p x) := fun k =>
    (integrable_test_mul j hg.continuous hgs (j2 k)).congr (ae_of_all _ fun x => (mul_assoc _ _ _).symm)
  have e4 := equation4 j hgd hu hs hdu (integrable_test_mul j hg'c hgs.deriv hp) a0 a1 a2
  rw [← hh g hg.continuous hgs, e4, hm _ hg'c hgs.deriv, parts_of_test hg hgs hmd hm']

end Squirrel
