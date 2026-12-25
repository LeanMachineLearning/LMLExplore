/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Norm of the terms of the exponential series along a linear map

For a continuous linear map `u : E →L[𝕂] 𝔸` with values in a normed algebra, `exp ∘ u` has at `0`
the power series `(NormedSpace.expSeries 𝕂 𝔸).compContinuousLinearMap u`. The norm of its term of
degree `n` is at most `‖u‖ ^ n / n!`.

## Main statements

* `NormedSpace.norm_expSeries_compContinuousLinearMap_le`: this bound, when `‖(1 : 𝔸)‖ = 1`.

## Implementation notes

The proof is adapted from the file `MeanMap.lean`, in the folder
`EValuesResearch/ForLMLExplore/Probability/Distributions/ExponentialFamily/VectorStatistic/` of
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace NormedSpace

variable {𝕂 𝔸 E : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra 𝕂 𝔸]
  [NormedAddCommGroup E] [NormedSpace 𝕂 E]

/-- The norm of the term of degree `n` of the power series of `exp ∘ u` at `0`, for a continuous
linear map `u`, is at most `‖u‖ ^ n / n!`. -/
theorem norm_expSeries_compContinuousLinearMap_le (u : E →L[𝕂] 𝔸) (n : ℕ) :
    ‖(expSeries 𝕂 𝔸).compContinuousLinearMap u n‖ ≤ ‖u‖ ^ n / n.factorial := by
  refine (FormalMultilinearSeries.norm_compContinuousLinearMap_le _ u n).trans_eq ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm]
  simp [div_eq_inv_mul]

end NormedSpace
