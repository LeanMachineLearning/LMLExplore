/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuity and compact sets

**Uniform neighbourhoods.** Let `f : X × Y → β` be lower semicontinuous within `univ ×ˢ s` at every
point `(x, y)` with `y` in a compact set `C`, and let `c < f (x, y)` for all `y ∈ C`. By compactness
of `C`, the inequality `c < f (x', y)` holds uniformly for `x'` near `x` and `y ∈ s` in a thickening
of `C`. For a singleton `C = {y}`, this is the lower semicontinuity of `f` at `(x, y)` with a
product neighbourhood `U × ball y η`.

**Common points of sublevel sets.** Let `f i` be a directed family of functions, such as a monotone
sequence, that are lower semicontinuous on a compact set `K`. If each of them takes a value at most
`c` on `K`, then they all do at a common point of `K`.

**Finite subfamilies.** Let `f i`, `i ∈ A`, be functions that are upper semicontinuous on a compact
set `K`, such that at every point of `K` one of them is less than `c`. Then finitely many of them
are enough, and they are less than some `b < c` that does not depend on the point.

## Main statements

* `IsCompact.exists_forall_mem_thickening_lt_of_lowerSemicontinuousWithinAt`: a neighbourhood `U`
  of `x` and `η > 0` such that `c < f (x', y)` for all `x' ∈ U` and `y ∈ s ∩ thickening η C`.
* `IsCompact.exists_mem_forall_le_of_directed`: for a nonempty directed family of functions `f i`
  with values in a linear order, lower semicontinuous on a compact set `K` and each at most `c` at
  some point of `K`, a point of `K` at which they are all at most `c`.
* `IsCompact.exists_finset_forall_exists_lt_of_upperSemicontinuousOn`: a finite set `t ⊆ A` and
  `b < c` such that at every point of `K` some `f i` with `i ∈ t` is less than `b`.

## Implementation notes

`IsCompact.exists_mem_forall_le_of_directed` is the compactness step of the proof of
`exists_mem_cellClosure_klDiv_le` in `EValuesResearch/Results/ExplicitEProcesses/Refining.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the functions are relative entropies and
the point is the limit of a subsequence.

`IsCompact.exists_finset_forall_exists_lt_of_upperSemicontinuousOn` is the compactness step of the
proof of `exists_finset_forall_far_measureReal_le` in
`EValuesResearch/Results/SecondOrderIdentification/GaussianCounts.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the functions are linear.
-/

public section

open Filter Topology Metric

variable {X Y β : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] [Preorder β]

/-- Let `f : X × Y → β` be lower semicontinuous within `univ ×ˢ s` at every point `(x, y)` with
`y` in the compact set `C`, and let `c < f (x, y)` for all `y ∈ C`. Then `c < f (x', y)` for all
`x'` in a neighbourhood of `x` and all `y ∈ s` in some thickening of `C`. -/
theorem IsCompact.exists_forall_mem_thickening_lt_of_lowerSemicontinuousWithinAt {C s : Set Y}
    (hC : IsCompact C) {f : X × Y → β} {x : X} {c : β}
    (hf : ∀ y ∈ C, LowerSemicontinuousWithinAt f (Set.univ ×ˢ s) (x, y))
    (hc : ∀ y ∈ C, c < f (x, y)) :
    ∃ U ∈ 𝓝 x, ∃ η > 0, ∀ x' ∈ U, ∀ y ∈ s, y ∈ thickening η C → c < f (x', y) := by
  have h_mem : {q : X × Y | q.2 ∈ s → c < f q} ∈ 𝓝 x ×ˢ 𝓝ˢ C := by
    refine hC.mem_prod_nhdsSet_of_forall fun y hy ↦ ?_
    have h_ev : ∀ᶠ q : X × Y in 𝓝 (x, y), q ∈ Set.univ ×ˢ s → c < f q :=
      eventually_nhdsWithin_iff.1 (hf y hy c (hc y hy))
    rw [nhds_prod_eq] at h_ev
    exact h_ev.mono fun q hq hq2 ↦ hq ⟨Set.mem_univ _, hq2⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 h_mem
  obtain ⟨η, hη, hηV⟩ := (hasBasis_nhdsSet_thickening hC).mem_iff.1 hV
  exact ⟨U, hU, η, hη, fun x' hx' y hy hyC ↦ hUV (Set.mk_mem_prod hx' (hηV hyC)) hy⟩

/-- **A common point of sublevel sets on a compact set.** Let `f i` be a nonempty directed family of
functions that are lower semicontinuous on a compact set `K`. If each of them takes a value at most
`c` on `K`, then they all do at a common point of `K`. -/
theorem IsCompact.exists_mem_forall_le_of_directed {ι γ : Type*} [Nonempty ι] [LinearOrder γ]
    {K : Set X} (hK : IsCompact K) {f : ι → X → γ} (hf : ∀ i, LowerSemicontinuousOn (f i) K)
    (hd : Directed (· ≤ ·) f) {c : γ} (hc : ∀ i, ∃ x ∈ K, f i x ≤ c) :
    ∃ x ∈ K, ∀ i, f i x ≤ c := by
  choose v hv hKv using fun i ↦ lowerSemicontinuousOn_iff_preimage_Iic.1 (hf i) c
  obtain ⟨x, hxK, hx⟩ := hK.inter_iInter_nonempty v hv fun u ↦ by
    obtain ⟨j, hj⟩ := hd.finset_le u
    obtain ⟨x, hx, hxc⟩ := hc j
    exact ⟨x, hx, Set.mem_iInter₂.2 fun i hi ↦ ((hKv i).le ⟨hx, (hj i hi x).trans hxc⟩).2⟩
  exact ⟨x, hxK, fun i ↦ ((hKv i).ge ⟨hxK, Set.mem_iInter.1 hx i⟩).2⟩

/-- Let `f i`, for `i ∈ A`, be functions that are upper semicontinuous on a compact set `K`, with
values in a dense linear order without minimum. If for every `x ∈ K` there is `i ∈ A` with
`f i x < c`, then there are a finite set `t ⊆ A` and `b < c` such that for every `x ∈ K` there is
`i ∈ t` with `f i x < b`. -/
theorem IsCompact.exists_finset_forall_exists_lt_of_upperSemicontinuousOn {ι X β : Type*}
    [TopologicalSpace X] [LinearOrder β] [DenselyOrdered β] [NoMinOrder β] {K : Set X}
    (hK : IsCompact K) {A : Set ι} {f : ι → X → β} (hf : ∀ i ∈ A, UpperSemicontinuousOn (f i) K)
    {c : β} (h : ∀ x ∈ K, ∃ i ∈ A, f i x < c) :
    ∃ t : Finset ι, ↑t ⊆ A ∧ ∃ b < c, ∀ x ∈ K, ∃ i ∈ t, f i x < b := by
  classical
  refine hK.induction_on
    (p := fun s ↦ ∃ t : Finset ι, ↑t ⊆ A ∧ ∃ b < c, ∀ x ∈ s, ∃ i ∈ t, f i x < b)
    ?_ ?_ ?_ fun x hx ↦ ?_
  · obtain ⟨b, hb⟩ := exists_lt c
    exact ⟨∅, by simp, b, hb, by simp⟩
  · rintro s s' hs ⟨t, ht, b, hb, hlt⟩
    exact ⟨t, ht, b, hb, fun x hx ↦ hlt x (hs hx)⟩
  · rintro s s' ⟨t, ht, b, hb, hlt⟩ ⟨t', ht', b', hb', hlt'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], max b b', max_lt hb hb', fun x hx ↦ ?_⟩
    rcases hx with hx | hx
    · obtain ⟨i, hi, hix⟩ := hlt x hx
      exact ⟨i, Finset.mem_union_left _ hi, hix.trans_le (le_max_left _ _)⟩
    · obtain ⟨i, hi, hix⟩ := hlt' x hx
      exact ⟨i, Finset.mem_union_right _ hi, hix.trans_le (le_max_right _ _)⟩
  · obtain ⟨i, hi, hix⟩ := h x hx
    obtain ⟨b, hib, hbc⟩ := exists_between hix
    exact ⟨{y | f i y < b}, hf i hi x hx b hib, {i}, by simpa using hi, b, hbc, by simp⟩
