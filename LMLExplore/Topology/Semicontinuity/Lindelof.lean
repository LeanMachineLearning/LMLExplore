/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Lindelof
import Mathlib.Data.Fintype.Order

/-!
# The supremum of lower semicontinuous functions, through finite subfamilies

On a hereditarily Lindelöf space, for example a second countable one, Mathlib's
`exists_countable_lowerSemicontinuous_isLUB` gives a countable subfamily of a family of lower
semicontinuous functions with the same supremum. So the pointwise supremum of a nonempty family that
is bounded above at every point, over any index type, is the limit of its maxima over the finite
sets of an increasing sequence, which does not depend on the point. Monotone convergence then
applies to suprema over uncountable families.

## Main statements

* `LowerSemicontinuous.exists_monotone_finset_tendsto_ciSup`: for a nonempty family of lower
  semicontinuous functions `f i` on a hereditarily Lindelöf space that is bounded above at every
  point, with values in a separable and densely ordered conditionally complete linear order, an
  increasing sequence `F n` of nonempty finite sets of indices such that the maximum of `f i x` over
  `i ∈ F n` tends to `⨆ i, f i x` for every `x`.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace LowerSemicontinuous

/-- **The supremum of lower semicontinuous functions is a limit of finite maxima.** On a
hereditarily Lindelöf space, let `f i` be a nonempty family of lower semicontinuous functions, over
any index type, that is bounded above at every point. Then there is an increasing sequence `F n` of
nonempty finite sets of indices such that, for every `x`, the maximum of `f i x` over `i ∈ F n`
tends to `⨆ i, f i x`. The functions take values in a conditionally complete linear order that is
separable and densely ordered, such as `ℝ`. -/
theorem exists_monotone_finset_tendsto_ciSup {X E ι : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [ConditionallyCompleteLinearOrder E] [TopologicalSpace E]
    [OrderTopology E] [DenselyOrdered E] [SeparableSpace E] [Nonempty ι] {f : ι → X → E}
    (hf : ∀ i, LowerSemicontinuous (f i)) (hbdd : ∀ x, BddAbove (range fun i ↦ f i x)) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ (∀ n, (F n).Nonempty) ∧
      ∀ x, Tendsto (fun n ↦ ⨆ i : F n, f i x) atTop (𝓝 (⨆ i, f i x)) := by
  classical
  have hlub : IsLUB (range f) fun x ↦ ⨆ i, f i x := isLUB_pi.2 fun x ↦ by
    rw [← range_comp]
    exact isLUB_ciSup (hbdd x)
  obtain ⟨𝓕, h𝓕, h𝓕c, h𝓕lub⟩ :=
    exists_countable_lowerSemicontinuous_isLUB (forall_mem_range.2 hf) hlub
  -- an enumeration `e` of indices that contain one index of each function of the subfamily
  obtain ⟨t, -, ht⟩ := SurjOn.exists_bijOn_subset (s := univ) (image_univ (f := f) ▸ h𝓕)
  obtain ⟨e, he⟩ := ((countable_of_injective_of_countable_image ht.injOn
    (ht.image_eq ▸ h𝓕c)).insert (Classical.arbitrary ι)).exists_eq_range (insert_nonempty _ _)
  let F (n : ℕ) : Finset ι := (Finset.range (n + 1)).image e
  have hF : Monotone F := fun n m hnm ↦ Finset.image_subset_image (by gcongr)
  have hne (n : ℕ) : (F n).Nonempty := by simp [F]
  have hle (x : X) {n : ℕ} {i : ι} (hi : i ∈ F n) : f i x ≤ ⨆ i : F n, f i x :=
    Finite.le_ciSup (fun i : F n ↦ f i x) ⟨i, hi⟩
  refine ⟨F, hF, hne, fun x ↦ tendsto_atTop_isLUB (fun n m hnm ↦ ?_) ⟨?_, fun b hb ↦ ?_⟩⟩
  · have := (hne n).to_subtype
    exact ciSup_le fun i ↦ hle x (hF hnm i.property)
  · rintro _ ⟨n, rfl⟩
    have := (hne n).to_subtype
    exact ciSup_le fun i ↦ le_ciSup (hbdd x) i.val
  · refine (isLUB_pi.1 h𝓕lub x).2 ?_
    rintro _ ⟨_, hg, rfl⟩
    obtain ⟨i, hi, rfl⟩ := ht.surjOn hg
    obtain ⟨n, rfl⟩ := he.subset (mem_insert_of_mem _ hi)
    exact (hle x (Finset.mem_image_of_mem e (Finset.self_mem_range_succ n))).trans
      (hb (mem_range_self n))

end LowerSemicontinuous
