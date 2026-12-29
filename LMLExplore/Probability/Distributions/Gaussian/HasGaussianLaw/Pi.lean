/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Random vectors with independent real Gaussian coordinates

A random vector `Z` with finitely many independent real Gaussian coordinates has the law
`Measure.pi fun i ↦ gaussianReal (m i) (v i)`. This file proves that `Z`, as a vector of the
Euclidean space `EuclideanSpace ℝ ι`, is a Gaussian vector, and computes its mean and the variances
of its inner products.

## Main statements

* `ProbabilityTheory.HasLaw.hasGaussianLaw_toLp_pi_gaussianReal`: `toLp 2 Z` is a Gaussian vector.
* `ProbabilityTheory.HasLaw.integral_toLp_pi_gaussianReal`: its mean is `m`.
* `ProbabilityTheory.HasLaw.variance_inner_toLp_pi_gaussianReal`: the variance of its inner product
  with `u` is `∑ i, u i ^ 2 * v i`.
-/

public section

open MeasureTheory WithLp

open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m : ι → ℝ}
  {v : ι → ℝ≥0} {Z : Ω → ι → ℝ}

/-- A random vector with finitely many independent real Gaussian coordinates is a Gaussian vector
of the Euclidean space. -/
lemma HasLaw.hasGaussianLaw_toLp_pi_gaussianReal
    (hZ : HasLaw Z (Measure.pi fun i ↦ gaussianReal (m i) (v i)) P) :
    HasGaussianLaw (fun ω ↦ toLp 2 (Z ω)) P :=
  HasGaussianLaw.toLp_pi 2 ⟨hZ.aemeasurable, by rw [hZ.map_eq]; infer_instance⟩

/-- The mean, in the Euclidean space, of a random vector with finitely many independent real
Gaussian coordinates of means `m i` is `m`. -/
lemma HasLaw.integral_toLp_pi_gaussianReal
    (hZ : HasLaw Z (Measure.pi fun i ↦ gaussianReal (m i) (v i)) P) :
    ∫ ω, toLp 2 (Z ω) ∂P = toLp 2 m := by
  ext i
  have hi : HasLaw (fun ω ↦ Z ω i) (gaussianReal (m i) (v i)) P :=
    (measurePreserving_eval _ i).fun_comp_hasLaw hZ
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
    hZ.hasGaussianLaw_toLp_pi_gaussianReal.integrable
  simp only [PiLp.proj_apply] at h
  rw [← h, hi.integral_eq, integral_id_gaussianReal]

/-- The variance of the inner product of `u` and of a random vector with finitely many independent
real Gaussian coordinates of variances `v i` is `∑ i, u i ^ 2 * v i`. -/
lemma HasLaw.variance_inner_toLp_pi_gaussianReal
    (hZ : HasLaw Z (Measure.pi fun i ↦ gaussianReal (m i) (v i)) P) (u : EuclideanSpace ℝ ι) :
    Var[fun ω ↦ ⟪u, toLp 2 (Z ω)⟫; P] = ∑ i, u i ^ 2 * v i := by
  have h (x : ι → ℝ) : ⟪u, toLp 2 x⟫ = (∑ i, fun x : ι → ℝ ↦ u i * x i) x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h]
  rw [← Function.comp_def, ← variance_map (by fun_prop) hZ.aemeasurable, hZ.map_eq,
    variance_sum_pi fun i ↦ ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [variance_const_mul, variance_fun_id_gaussianReal]
  · exact MemLp.const_mul IsGaussian.memLp_two_id _

end ProbabilityTheory
