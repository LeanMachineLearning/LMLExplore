/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
import LMLExplore.Probability.Moments.Covariance.Basic

/-!
# The matrix of the covariances of finitely many random variables

For finitely many square integrable random variables `X i` under a finite measure `μ`, the quadratic
form of the matrix `cov[X i, X j; μ]` at a vector `a` is the variance of `∑ i, a i * X i`. So the
matrix is positive semidefinite.

For a random letter of law `Q` on a space with measurable singletons, let `X x` be the indicator of
the letter `x`: these are the counts of one draw, and a multinomial law with one trial is their law.
The matrix of their covariances is `diag(q) - q qᵀ`, with `q x = Q {x}`, for every probability
measure `Q`, with atoms or not.

## Main statements

* `ProbabilityTheory.dotProduct_covariance_mulVec`: the quadratic form of the matrix of the
  covariances is the variance of the linear combinations.
* `ProbabilityTheory.posSemidef_covariance`: the matrix of the covariances is positive semidefinite.
* `ProbabilityTheory.covariance_indicator_singleton_eq_diagonal_sub_vecMulVec`: the covariances of
  the indicators of the letters.

## Implementation notes

`TauCeti.covMatrix` is the covariance matrix of a measure on `EuclideanSpace ℝ ι`, and
`TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure` gives it for the
multinomial laws on a finite type, with any number of trials. Here the variables live on any space.

This file is adapted from
`EValuesResearch/ForLMLExplore/Probability/CentralLimitTheorem/Multivariate.lean` and
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/MultinomialCov.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The quadratic form of the matrix of the covariances of finitely many square integrable random
variables is the variance of their linear combinations. -/
lemma dotProduct_covariance_mulVec [IsFiniteMeasure μ] [Fintype ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (a : ι → ℝ) :
    a ⬝ᵥ (Matrix.of fun i j ↦ cov[X i, X j; μ]) *ᵥ a = Var[fun ω ↦ ∑ i, a i * X i ω; μ] := by
  rw [← covariance_self (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).aemeasurable.const_mul _),
    covariance_fun_sum_fun_sum (fun i ↦ (hX i).const_mul _) (fun i ↦ (hX i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, dotProduct, Matrix.mulVec,
    Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The matrix of the covariances of finitely many square integrable random variables is positive
semidefinite. -/
lemma posSemidef_covariance [IsFiniteMeasure μ] [Finite ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) : (Matrix.of fun i j ↦ cov[X i, X j; μ]).PosSemidef := by
  have := Fintype.ofFinite ι
  refine .of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ ?_) fun a ↦ ?_
  · simp [covariance_comm]
  · rw [star_trivial, dotProduct_covariance_mulVec hX]
    exact variance_nonneg _ _

/-- **The covariances of the indicators of the letters** of a random letter of law `μ` are the
entries of the matrix `diag(q) - q qᵀ`, with `q x = μ {x}`. This is the covariance matrix of the
multinomial law with one trial. -/
lemma covariance_indicator_singleton_eq_diagonal_sub_vecMulVec [DecidableEq Ω]
    [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] :
    (Matrix.of fun x y ↦ cov[({x} : Set Ω).indicator 1, ({y} : Set Ω).indicator 1; μ]) =
      Matrix.diagonal (fun x ↦ μ.real {x}) -
        Matrix.vecMulVec (fun x ↦ μ.real {x}) (fun x ↦ μ.real {x}) := by
  ext x y
  rw [Matrix.of_apply, covariance_indicator_one_indicator_one (measurableSet_singleton x)
    (measurableSet_singleton y), Matrix.sub_apply, Matrix.vecMulVec_apply]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simp [hxy]

end ProbabilityTheory
