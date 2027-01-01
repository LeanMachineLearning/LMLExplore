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

Let `f : X × Y → β` be lower semicontinuous within `univ ×ˢ s` at every point `(x, y)` with `y` in
a compact set `C`, and let `c < f (x, y)` for all `y ∈ C`. By compactness of `C`, the inequality
`c < f (x', y)` holds uniformly for `x'` near `x` and `y ∈ s` in a thickening of `C`. For a
singleton `C = {y}`, this is the lower semicontinuity of `f` at `(x, y)` with a product
neighbourhood `U × ball y η`.

Let `f i`, `i ∈ A`, be functions that are upper semicontinuous on a compact set `K`, such that at
every point of `K` one of them is less than `c`. Then finitely many of them are enough, and they are
less than some `b < c` that does not depend on the point.

## Main statements

* `IsCompact.exists_forall_mem_thickening_lt_of_lowerSemicontinuousWithinAt`: a neighbourhood `U`
  of `x` and `η > 0` such that `c < f (x', y)` for all `x' ∈ U` and `y ∈ s ∩ thickening η C`.
* `IsCompact.exists_finset_forall_exists_lt_of_upperSemicontinuousOn`: a finite set `t ⊆ A` and
  `b < c` such that at every point of `K` some `f i` with `i ∈ t` is less than `b`.

## Implementation notes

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
