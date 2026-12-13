/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The one-point compactification of a finite-dimensional real vector space is metrizable

Mathlib's `onePointEquivSphereOfFinrankEq` identifies the one-point compactification of a
finite-dimensional real topological vector space with the unit sphere of a Euclidean space of one
more dimension, a metric space. So this compactification is metrizable.

## Main statements

* `OnePoint.metrizableSpace`: the one-point compactification of a finite-dimensional Hausdorff
  real topological vector space is metrizable.
-/

public section

namespace OnePoint

/-- The one-point compactification of a finite-dimensional Hausdorff real topological vector
space is metrizable. -/
instance metrizableSpace {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] :
    TopologicalSpace.MetrizableSpace (OnePoint V) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin (Module.finrank ℝ V + 1))
    (Fintype.card_fin _).symm).isEmbedding.metrizableSpace

end OnePoint
