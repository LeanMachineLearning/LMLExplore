/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support

/-!
# The support of a measure on a Lindelöf space

On a hereditarily Lindelöf space, the support of a measure has full measure, and two continuous
functions with values in a Hausdorff space that are almost everywhere equal are equal on it. So a
family of such equalities, over any index type, holds almost everywhere for all the indices at once.

Mathlib proves that a nonzero measure on a hereditarily Lindelöf space has a nonempty support. This
holds in every Lindelöf space, hence in every compact space, although the complement of the support
can then have positive measure.

## Main statements

* `MeasureTheory.Measure.nonempty_support_of_lindelofSpace`: the support of a nonzero measure on a
  Lindelöf space is nonempty.
* `MeasureTheory.ae_forall_eq_of_continuous`: on a hereditarily Lindelöf space, if the continuous
  functions `f i` and `g i`, with values in a Hausdorff space, are almost everywhere equal for every
  `i`, then almost everywhere they are equal for all `i`.
* `MeasureTheory.ae_eq_iSup_of_continuous`: on a hereditarily Lindelöf space, if the continuous
  functions `f i`, with values in a conditionally complete lattice with a Hausdorff topology, are
  pairwise almost everywhere equal, then each of them is almost everywhere equal to `⨆ j, f j`.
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

namespace MeasureTheory

/-- On a hereditarily Lindelöf space, let `f i` and `g i` be continuous functions with values in a
Hausdorff space, for `i` in any index type. If `f i` and `g i` are almost everywhere equal for every
`i`, then almost everywhere they are equal for all `i`. -/
theorem ae_forall_eq_of_continuous {X Y ι : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] {mX : MeasurableSpace X} {μ : Measure X} [TopologicalSpace Y]
    [T2Space Y] {f g : ι → X → Y} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (h : ∀ i, f i =ᵐ[μ] g i) : ∀ᵐ x ∂μ, ∀ i, f i x = g i x := by
  filter_upwards [μ.support_mem_ae] with x hx i
  exact Measure.support_subset_of_isClosed (isClosed_eq (hf i) (hg i)) (h i) hx

/-- On a hereditarily Lindelöf space, let `f i` be continuous functions with values in a
conditionally complete lattice with a Hausdorff topology, for `i` in any index type. If they are
pairwise almost everywhere equal, then each of them is almost everywhere equal to their pointwise
supremum. -/
theorem ae_eq_iSup_of_continuous {X Y ι : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] {mX : MeasurableSpace X} {μ : Measure X} [TopologicalSpace Y]
    [T2Space Y] [ConditionallyCompleteLattice Y] {f : ι → X → Y} (hf : ∀ i, Continuous (f i))
    (h : ∀ i j, f i =ᵐ[μ] f j) (i : ι) : f i =ᵐ[μ] fun x ↦ ⨆ j, f j x := by
  have : Nonempty ι := ⟨i⟩
  filter_upwards [ae_forall_eq_of_continuous hf (fun _ ↦ hf i) fun j ↦ h j i] with x hx
  simp only [hx, ciSup_const]

end MeasureTheory
