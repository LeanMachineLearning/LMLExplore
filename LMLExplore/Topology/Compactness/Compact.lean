/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Compactness.Compact

/-!
# The closure of a set in a compact space is a compact space

The closure of a set of a compact space is closed, hence compact, so that it is a compact space for
the subspace topology. This lets the compactness of a parameter space that is a closure, such as
the closure of a set of extended reals, be found by instance search.

## Main statements

* `LMLExplore.compactSpace_closure`: the closure of a set in a compact space is a compact space.
-/

public section

namespace LMLExplore

/-- The closure of a set in a compact space is a compact space. -/
instance compactSpace_closure {X : Type*} [TopologicalSpace X] [CompactSpace X] (s : Set X) :
    CompactSpace (closure s) :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

end LMLExplore
