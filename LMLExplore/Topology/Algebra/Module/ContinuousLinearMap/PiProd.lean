/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Continuous linear maps on the product of a module and its scalars

A continuous linear map `L` on `M × R` is determined by its restriction to `M` and its value at
`(0, 1)`. For a continuous linear functional on `E × ℝ`, as obtained by separating an epigraph from
a point, these are the linear functional on `E` and the vertical coefficient.

## Main statements

* `ContinuousLinearMap.comp_inl_add_smul_apply_zero_one`: `L v` is the sum of the value at `v.1` of
  the restriction of `L` to `M` and of `v.2 • L (0, 1)`.
-/

public section

namespace ContinuousLinearMap

variable {R M M₂ : Type*} [Semiring R] [TopologicalSpace R] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]

/-- The value of a continuous linear map `L` on `M × R` at `v` is the sum of the value at `v.1` of
its restriction to `M` and of `v.2 • L (0, 1)`. -/
lemma comp_inl_add_smul_apply_zero_one (L : M × R →L[R] M₂) (v : M × R) :
    L.comp (.inl R M R) v.1 + v.2 • L (0, 1) = L v := by
  simp [← map_smul, ← map_add]

end ContinuousLinearMap
