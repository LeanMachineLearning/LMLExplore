/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Projection
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Orthogonal projections of a standard Gaussian vector

The orthogonal projections of a standard Gaussian vector on a subspace `K` and on its orthogonal
complement `Kᗮ` are independent. This is the case of two complementary subspaces of
`TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian`, which is about indexed
families of pairwise orthogonal subspaces.

## Main statements

* `TauCeti.Probability.indepFun_orthogonalProjectionOnto_orthogonal_stdGaussian`: the projections
  on `K` and on `Kᗮ` are independent.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The orthogonal projections of a standard Gaussian vector on a subspace and on its orthogonal
complement are independent. -/
theorem indepFun_orthogonalProjectionOnto_orthogonal_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℝ E) :
    IndepFun (fun x ↦ K.orthogonalProjectionOnto x) (fun x ↦ Kᗮ.orthogonalProjectionOnto x)
      (stdGaussian E) := by
  have hG := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
    (K.orthogonalProjectionOnto.prod Kᗮ.orthogonalProjectionOnto)
  refine HasGaussianLaw.indepFun_of_covariance_inner hG fun x y ↦ ?_
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  exact K.isOrtho_orthogonal_right.inner_eq x.property y.property

end TauCeti.Probability
