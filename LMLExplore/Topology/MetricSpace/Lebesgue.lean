/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# A sequence of sets that covers every compact set uniformly

Let `c i` be a family of subsets of a second countable pseudometric space, such that every point of
a set `s` has one of the `c i` as a neighbourhood. For one compact subset `K` of `s`, the Lebesgue
number lemma gives a radius `ε > 0` such that every ball of radius `ε` centered in `K` is contained
in one of the `c i`. This file gives one sequence of indices that is enough for all the compact
subsets of `s`, with finitely many terms of the sequence for each of them.

## Main statements

* `LMLExplore.exists_seq_forall_isCompact_closedBall_subset`: the sequence of indices.

## Implementation notes

Adapted from the proof of `exists_seq_lipschitz_leftInverse` in
`EValuesResearch/Results/SecondOrderIdentification/AltChart.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set Metric Topology

namespace LMLExplore

/-- **A Lebesgue number lemma for all compact sets at once.** Let `c i` be a nonempty family of
subsets of a second countable pseudometric space, such that every point of `s` has some `c i` as a
neighbourhood. There is a sequence `u` of indices such that, for every compact set `K ⊆ s`, there
are `N` and `ε > 0` for which the closed ball of radius `ε` around any point of `K` is contained in
`c (u n)` for some `n ≤ N`. -/
theorem exists_seq_forall_isCompact_closedBall_subset {X ι : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [Nonempty ι] {c : ι → Set X} {s : Set X}
    (hc : ∀ x ∈ s, ∃ i, c i ∈ 𝓝 x) :
    ∃ u : ℕ → ι, ∀ K ⊆ s, IsCompact K →
      ∃ N, ∃ ε > 0, ∀ x ∈ K, ∃ n ≤ N, closedBall x ε ⊆ c (u n) := by
  choose! i hi using hc
  -- countably many of the interiors of the sets `c (i x)` cover `s`
  obtain ⟨t, -, ht, hst⟩ := TopologicalSpace.countable_cover_nhdsWithin fun x hx ↦
    mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hi x hx))
  obtain ⟨u, hu⟩ := countable_iff_exists_subset_range.1 (ht.image i)
  refine ⟨u, fun K hKs hK ↦ ?_⟩
  -- finitely many of them cover `K`
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun n ↦ interior (c (u n))) (fun _ ↦ isOpen_interior)
    fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hst (hKs hx))
      obtain ⟨n, hn⟩ := hu (mem_image_of_mem i hy)
      exact mem_iUnion.2 ⟨n, by rwa [hn]⟩
  obtain ⟨δ, hδ, h⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds hK
    (c := fun n : T ↦ c (u n)) fun x hx ↦ by
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (hT hx)
      exact ⟨⟨n, hn⟩, mem_interior_iff_mem_nhds.1 hxn⟩
  refine ⟨T.sup id, δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := h x hx
  exact ⟨n, T.le_sup (f := id) n.property, (closedBall_subset_ball (half_lt_self hδ)).trans hn⟩

end LMLExplore
