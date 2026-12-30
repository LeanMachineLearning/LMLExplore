/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Compactness.Compact

/-!
# Compact spaces and compact sets

The closure of a set of a compact space is closed, hence compact, so that it is a compact space for
the subspace topology. This lets the compactness of a parameter space that is a closure, such as
the closure of a set of extended reals, be found by instance search.

A property of `i` and `y` that holds eventually along a filter in `i` and locally uniformly in `y`
at every point of a compact set holds eventually in `i` for all the points of this set.

## Main statements

* `LMLExplore.compactSpace_closure`: the closure of a set in a compact space is a compact space.
* `IsCompact.eventually_forall_mem_of_forall_eventually_prod`: the uniformity on a compact set
  above. Mathlib's `IsCompact.eventually_forall_of_forall_eventually` is the case of a filter of
  neighbourhoods.
-/

public section

namespace LMLExplore

/-- The closure of a set in a compact space is a compact space. -/
instance compactSpace_closure {X : Type*} [TopologicalSpace X] [CompactSpace X] (s : Set X) :
    CompactSpace (closure s) :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

end LMLExplore

open Filter Topology in
/-- If each point `y` of a compact set `K` has a neighbourhood on which `P i` holds eventually along
the filter `l`, uniformly, then eventually along `l`, `P i` holds at every point of `K`. -/
theorem IsCompact.eventually_forall_mem_of_forall_eventually_prod {ι Y : Type*}
    [TopologicalSpace Y] {l : Filter ι} {K : Set Y} (hK : IsCompact K) {P : ι → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q : ι × Y in l ×ˢ 𝓝 y, P q.1 q.2) : ∀ᶠ i in l, ∀ y ∈ K, P i y :=
  (Eventually.curry (hK.mem_prod_nhdsSet_of_forall h)).mono fun _ hi ↦ hi.self_of_nhdsSet
