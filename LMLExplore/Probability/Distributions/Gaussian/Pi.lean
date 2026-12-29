/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Products of real Gaussian laws

A vector with independent real Gaussian coordinates has the law
`Measure.pi fun i ↦ gaussianReal (m i) (v i)`. This file gives the laws of its images by affine
maps and changes of sign of the coordinates, of the linear combinations of the coordinates, and of
the vector after one step of a random walk along a coordinate.

## Main statements

* `ProbabilityTheory.map_add_mul_pi_gaussianReal`: the law of `(a i + c i * x i)_i`.
* `ProbabilityTheory.map_sqrt_mul_pi_gaussianReal`: for independent standard Gaussian variables
  `x i`, the variables `√(v i) * x i` are independent and centered, with variances `v i`.
* `ProbabilityTheory.measurePreserving_mul_pi_gaussianReal`: changing the signs of some coordinates
  of a vector of independent centered Gaussian variables preserves its law.
* `ProbabilityTheory.hasLaw_sum_mul_pi_gaussianReal`: the law of `∑ i, c i * x i`.
* `ProbabilityTheory.map_add_single_pi_gaussianReal`: **one step of a Gaussian random walk along a
  coordinate**. Adding an independent variable of law `𝒩(m', w)` to the coordinate `a` of a vector
  with independent coordinates of laws `𝒩(m i, v i)` adds `m'` to the mean `m a` and `w` to the
  variance `v a`.
* `ProbabilityTheory.lintegral_pi_gaussianReal_add_single`: the same step for the integral of a
  measurable function `f : (ι → ℝ) → ℝ≥0∞`, for centered variables written `√(v i) * x i` with
  independent standard Gaussian variables `x i`.

## Implementation notes

This file is adapted from `EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/Pi.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- If the variables `x i` are independent with laws `𝒩(m i, v i)`, then the variables
`a i + c i * x i` are independent with laws `𝒩(a i + c i * m i, c i ^ 2 * v i)`. -/
theorem map_add_mul_pi_gaussianReal (m : ι → ℝ) (v : ι → ℝ≥0) (a c : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (m i) (v i)).map (fun x i ↦ a i + c i * x i) =
      Measure.pi fun i ↦ gaussianReal (a i + c i * m i) (.mk (c i ^ 2) (sq_nonneg _) * v i) := by
  simp_rw [← TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  have (i : ι) : SigmaFinite ((gaussianReal (m i) (v i)).map fun x ↦ a i + c i * x) := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    infer_instance
  exact Measure.pi_map_pi (f := fun i x ↦ a i + c i * x) fun i ↦ by fun_prop

/-- If the variables `x i` are independent standard Gaussian variables, then the variables
`√(v i) * x i` are independent centered Gaussian variables with variances `v i`. -/
theorem map_sqrt_mul_pi_gaussianReal (v : ι → ℝ≥0) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x i ↦ √(v i) * x i) =
      Measure.pi fun i ↦ gaussianReal 0 (v i) := by
  have h := map_add_mul_pi_gaussianReal (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) fun i ↦ √(v i)
  simp only [zero_add, mul_zero, mul_one] at h
  rw [h]
  congr with i : 1
  congr 1
  ext
  simp

/-- Changing the signs of some coordinates of a vector of independent centered Gaussian variables
preserves its law. -/
lemma measurePreserving_mul_pi_gaussianReal (v : ι → ℝ≥0) {η : ι → ℝ} (hη : ∀ i, |η i| = 1) :
    MeasurePreserving (fun (x : ι → ℝ) i ↦ η i * x i) (Measure.pi fun i ↦ gaussianReal 0 (v i))
      (Measure.pi fun i ↦ gaussianReal 0 (v i)) := by
  have hind : iIndepFun (fun i (x : ι → ℝ) ↦ x i) (Measure.pi fun i ↦ gaussianReal 0 (v i)) :=
    iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  exact ⟨by fun_prop, (hind.hasLaw_pi_mul_gaussianReal_of_abs_eq_one
    (fun i ↦ (measurePreserving_eval (fun i ↦ gaussianReal 0 (v i)) i).hasLaw) hη).map_eq⟩

/-- If the variables `x i` are independent with laws `𝒩(m i, v i)`, then `∑ i, c i * x i` has the
law `𝒩(∑ i, c i * m i, ∑ i, c i ^ 2 * v i)`. -/
theorem hasLaw_sum_mul_pi_gaussianReal (m : ι → ℝ) (v : ι → ℝ≥0) (c : ι → ℝ) :
    HasLaw (fun x : ι → ℝ ↦ ∑ i, c i * x i)
      (gaussianReal (∑ i, c i * m i) (∑ i, .mk (c i ^ 2) (sq_nonneg _) * v i))
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)) := by
  have hind : iIndepFun (fun i (x : ι → ℝ) ↦ c i * x i)
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)) :=
    (iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).comp (fun i x ↦ c i * x)
      fun i ↦ by fun_prop
  exact hind.hasLaw_sum_gaussianReal (fun i ↦ gaussianReal_const_mul
    (measurePreserving_eval (fun i ↦ gaussianReal (m i) (v i)) i).hasLaw (c i)) Finset.univ

omit [Fintype ι] in
/-- Adding `y` to the coordinate `a` of `x` replaces this coordinate by `x a + y`. -/
private lemma add_single_eq_update [DecidableEq ι] (x : ι → ℝ) (a : ι) (y : ℝ) :
    x + Pi.single a y = Function.update x a (x a + y) := by
  ext i
  rcases eq_or_ne i a with rfl | hi <;> simp [*]

/-- **One step of a Gaussian random walk along a coordinate.** If the variables `x i` are
independent with laws `𝒩(m i, v i)`, then adding to the coordinate `a` of `x` an independent
variable of law `𝒩(m', w)` gives a vector with independent Gaussian coordinates, with the same
means and variances except at `a`, where they are `m a + m'` and `v a + w`. -/
theorem map_add_single_pi_gaussianReal [DecidableEq ι] (m : ι → ℝ) (v : ι → ℝ≥0) (a : ι) (m' : ℝ)
    (w : ℝ≥0) :
    ((Measure.pi fun i ↦ gaussianReal (m i) (v i)).prod (gaussianReal m' w)).map
        (fun q ↦ q.1 + Pi.single a q.2) =
      Measure.pi fun i ↦ gaussianReal (Function.update m a (m a + m') i)
        (Function.update v a (v a + w) i) := by
  have h_sum : ((gaussianReal (m a) (v a)).prod (gaussianReal m' w)).map (fun p ↦ p.1 + p.2) =
      gaussianReal (m a + m') (v a + w) := by
    simpa [Measure.conv] using
      gaussianReal_conv_gaussianReal (m₁ := m a) (m₂ := m') (v₁ := v a) (v₂ := w)
  simp_rw [add_single_eq_update]
  rw [Measure.map_update_prod_pi (fun i ↦ gaussianReal (m i) (v i)) a (gaussianReal m' w)
    (g := fun p ↦ p.1 + p.2) (by fun_prop), h_sum]
  congr with i : 1
  exact (Function.apply_update₂ (fun _ ↦ gaussianReal) m v a _ _ i).symm

/-- **One step of a Gaussian random walk along a coordinate**, for the integral of a measurable
function. Let the `x i` be independent standard Gaussian variables. Adding an independent centered
Gaussian variable of variance `w` to the coordinate `a` of the vector `(√(v i) * x i)_i` gives the
law of this vector for the variances `v` in which `v a` is replaced by `v a + w`. -/
theorem lintegral_pi_gaussianReal_add_single [DecidableEq ι] (v : ι → ℝ≥0) (a : ι) (w : ℝ≥0)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f ((fun i ↦ √(v i) * x i) + Pi.single a y) ∂gaussianReal 0 w
        ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      ∫⁻ x, f (fun i ↦ √(Function.update v a (v a + w) i) * x i)
        ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
  have h_std (u : ι → ℝ≥0) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ x, F (fun i ↦ √(u i) * x i) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
        ∫⁻ x, F x ∂Measure.pi fun i ↦ gaussianReal 0 (u i) := by
    rw [← map_sqrt_mul_pi_gaussianReal u, lintegral_map hF (by fun_prop)]
  have hm : Measurable fun q : (ι → ℝ) × ℝ ↦ q.1 + Pi.single a q.2 := by
    simp_rw [add_single_eq_update]
    exact Measurable.update_prodMk a (g := fun p ↦ p.1 + p.2) (by fun_prop)
  have hG : Measurable fun x : ι → ℝ ↦ ∫⁻ y, f (x + Pi.single a y) ∂gaussianReal 0 w :=
    (hf.comp hm).lintegral_prod_right'
  have h_step := map_add_single_pi_gaussianReal 0 v a 0 w
  simp only [Pi.zero_apply, add_zero, Function.update_zero] at h_step
  rw [h_std _ hf, h_std v hG, ← h_step, lintegral_map hf hm]
  exact (lintegral_prod _ (hf.comp hm).aemeasurable).symm

end ProbabilityTheory
