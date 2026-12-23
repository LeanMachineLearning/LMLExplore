/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

/-!
# Standard Gaussian vectors from independent real Gaussian variables

Complements to Mathlib's `ProbabilityTheory.stdGaussian`, the standard Gaussian law on a
finite-dimensional inner product space.

## Main statements

* `ProbabilityTheory.iIndepFun.hasLaw_toLp_standardize_stdGaussian`: for a finite family of
  independent variables `X i` of laws `𝒩(μ i, v i)` with `v i ≠ 0`, the vector of the standardized
  variables `(X i - μ i) / √(v i)` has the standard Gaussian law on `EuclideanSpace ℝ ι`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.iIndepFun

/-- For a finite family of independent variables `X i` of laws `𝒩(μ i, v i)` with `v i ≠ 0`, the
vector of the standardized variables `(X i - μ i) / √(v i)` is a standard Gaussian vector. -/
theorem hasLaw_toLp_standardize_stdGaussian {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0} (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (hv : ∀ i, v i ≠ 0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ (X i ω - μ i) / √(v i))
      (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hZ (i : ι) : HasLaw (fun ω ↦ (X i ω - μ i) / √(v i)) (gaussianReal 0 1) P := by
    have h := gaussianReal_div_const (gaussianReal_sub_const (hlaw i) (μ i)) √(v i)
    rwa [sub_self, zero_div, show v i / NNReal.mk (√(v i) ^ 2) (sq_nonneg _) = 1 from ?_] at h
    ext
    simp [hv i]
  have h_indep : iIndepFun (fun i ω ↦ (X i ω - μ i) / √(v i)) P :=
    hX.comp (fun i x ↦ (x - μ i) / √(v i)) fun _ ↦ by fun_prop
  rw [← map_pi_eq_stdGaussian]
  exact (HasLaw.mk (by fun_prop) rfl).fun_comp (h_indep.hasLaw_pi hZ)

end ProbabilityTheory.iIndepFun
