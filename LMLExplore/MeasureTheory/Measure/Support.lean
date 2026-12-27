/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support

/-!
# The support of a measure on a Lindelöf space

Mathlib proves that a nonzero measure on a hereditarily Lindelöf space has a nonempty support. This
holds in every Lindelöf space, hence in every compact space, although the complement of the support
can then have positive measure.

## Main statements

* `MeasureTheory.Measure.nonempty_support_of_lindelofSpace`: the support of a nonzero measure on a
  Lindelöf space is nonempty.
-/

public section

namespace MeasureTheory.Measure

/-- The support of a nonzero measure on a Lindelöf space, for example on a compact space, is
nonempty. No link between the topology and the σ-algebra is assumed. -/
lemma nonempty_support_of_lindelofSpace {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    {mX : MeasurableSpace X} {μ : Measure X} (hμ : μ ≠ 0) : μ.support.Nonempty := by
  by_contra! h
  have h_mem : μ.support ∈ ae μ :=
    support_mem_ae_of_isLindelof (by simpa [h] using isLindelof_univ)
  simp [h, hμ] at h_mem

end MeasureTheory.Measure
