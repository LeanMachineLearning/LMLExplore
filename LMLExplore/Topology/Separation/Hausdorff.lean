/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# The closure of the range of a convergent family

Mathlib's `Filter.Tendsto.isCompact_insert_range_of_cofinite` says that the range of a family
which converges along the cofinite filter is compact once the limit is added to it. In a Hausdorff
space this compact set is closed, so that it is the closure of the range when the index type is
infinite.

## Main statements

* `Filter.Tendsto.closure_range_of_cofinite`: in a Hausdorff space, if a family indexed by an
  infinite type converges to `x` along the cofinite filter, the closure of its range is its range
  with `x` added.
-/

public section

open Set
open scoped Topology

namespace Filter

/-- In a Hausdorff space, if a family indexed by an infinite type converges to `x` along the
cofinite filter, the closure of its range is its range with `x` added. -/
theorem Tendsto.closure_range_of_cofinite {ι X : Type*} [Infinite ι] [TopologicalSpace X]
    [T2Space X] {u : ι → X} {x : X} (h : Tendsto u cofinite (𝓝 x)) :
    closure (range u) = insert x (range u) :=
  subset_antisymm
    (closure_minimal (subset_insert _ _) h.isCompact_insert_range_of_cofinite.isClosed)
    (insert_subset (mem_closure_of_tendsto h (.of_forall mem_range_self)) subset_closure)

end Filter
