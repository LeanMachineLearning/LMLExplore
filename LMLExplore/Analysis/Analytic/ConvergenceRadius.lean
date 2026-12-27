/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Analytic.ConvergenceRadius

/-!
# Composition of a formal multilinear series with a varying linear map

Mathlib's `FormalMultilinearSeries.norm_compContinuousLinearMap_le` bounds the norm of the terms of
`p.compContinuousLinearMap u`, for a formal multilinear series `p` and a continuous linear map `u`.
Here we show that these terms depend continuously on `u`.

## Main statements

* `FormalMultilinearSeries.continuous_compContinuousLinearMap`: the term of degree `n` of
  `p.compContinuousLinearMap u` is continuous in `u`.

## Implementation notes

The proof is adapted from the file `MeanMap.lean`, in the folder
`EValuesResearch/ForLMLExplore/Probability/Distributions/ExponentialFamily/VectorStatistic/` of
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace FormalMultilinearSeries

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The term of degree `n` of the composition of a formal multilinear series with a continuous
linear map `u` is a continuous function of `u`. -/
@[fun_prop]
theorem continuous_compContinuousLinearMap (p : FormalMultilinearSeries 𝕜 F G) (n : ℕ) :
    Continuous fun u : E →L[𝕜] F ↦ p.compContinuousLinearMap u n :=
  (ContinuousMultilinearMap.compContinuousLinearMapLRight (E := fun _ : Fin n ↦ E) (p n)).cont.comp
    (continuous_pi fun _ ↦ continuous_id)

end FormalMultilinearSeries
