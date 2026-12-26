/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Topology.Order.IntermediateValue

/-!
# Gaps of a set in an ordered space

A **gap** of a set `s` in an ordered topological space is an open interval `Ioo a b`, `a < b`, that
contains no point of `s` and whose end points are in the closure of `s`. When the order is linear,
dense and conditionally complete, with the order topology, and `s` has a greatest lower bound `m`
and a least upper bound `M`, the gaps are the connected components of `Ioo m M \ closure s` that are
intervals `Ioo a b` with `a < b`.

## Main definitions

* `Set.IsGap s a b`: `Ioo a b` is a gap of `s`.

## Main statements

The topology is the order topology of a linear order, except in `Set.IsGap.eq_of_mem_Ico`, for which
the order relation only has to be closed.

* `Set.isGap_iff_connectedComponentIn_eq`: for a set `s` with greatest lower bound `m` and least
  upper bound `M` in a densely ordered conditionally complete linear order, and `x ∈ Ioo a b`,
  `Ioo a b` is a gap of `s` if and only if it is the connected component of `x` in
  `Ioo m M \ closure s`.
* `Set.exists_isGap_of_notMem_closure`: in a conditionally complete linear order, a point that is
  not in the closure of `s` and lies between two points of `s` is in a gap.
* `Set.IsGap.eq_of_mem_Ico`: two gaps `Ioo a b` and `Ioo a' b'` are equal if `Ico a b` and
  `Ico a' b'` have a common point.
* `Set.countable_setOf_isGap`: in a second-countable space, a set has at most countably many gaps.

## Implementation notes

Adapted from `EValuesResearch/Results/PostHocAdmissibility/Defs.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace Set

variable {α : Type*} [TopologicalSpace α] {s : Set α} {a b a' b' : α}

/-- The interval `Ioo a b`, `a < b`, is a **gap** of the set `s`: it contains no point of `s`, and
its end points are in the closure of `s`. -/
structure IsGap [Preorder α] (s : Set α) (a b : α) : Prop where
  lt : a < b
  left_mem_closure : a ∈ closure s
  right_mem_closure : b ∈ closure s
  disjoint : Disjoint (Ioo a b) s

section LinearOrder

variable [LinearOrder α]

/-- A gap of `s` contains no point of the closure of `s`. -/
theorem IsGap.disjoint_closure [OrderClosedTopology α] (h : s.IsGap a b) :
    Disjoint (Ioo a b) (closure s) :=
  h.disjoint.closure_right isOpen_Ioo

/-- Two gaps `Ioo a b` and `Ioo a' b'` of a set are equal if `Ico a b` and `Ico a' b'` have a common
point. -/
theorem IsGap.eq_of_mem_Ico [OrderClosedTopology α] {c : α} (h : s.IsGap a b) (h' : s.IsGap a' b')
    (hc : c ∈ Ico a b) (hc' : c ∈ Ico a' b') : a = a' ∧ b = b' := by
  -- an end point of one gap is not in the other gap
  have key {a b a' b' : α} (h : s.IsGap a b) (h' : s.IsGap a' b') (h₁ : a < b') (h₂ : a' < b) :
      a ≤ a' ∧ b' ≤ b :=
    ⟨le_of_not_gt fun hlt ↦ disjoint_left.1 h'.disjoint_closure ⟨hlt, h₁⟩ h.left_mem_closure,
      le_of_not_gt fun hlt ↦ disjoint_left.1 h'.disjoint_closure ⟨h₂, hlt⟩ h.right_mem_closure⟩
  have h₁ : a < b' := hc.1.trans_lt hc'.2
  have h₂ : a' < b := hc'.1.trans_lt hc.2
  exact ⟨(key h h' h₁ h₂).1.antisymm (key h' h h₂ h₁).1,
    (key h' h h₂ h₁).2.antisymm (key h h' h₁ h₂).2⟩

/-- In a linear order whose order topology is second-countable, a set has at most countably many
gaps. -/
theorem countable_setOf_isGap [OrderTopology α] [SecondCountableTopology α] (s : Set α) :
    {p : α × α | s.IsGap p.1 p.2}.Countable := by
  -- a gap is determined by its left end point, and gaps with different left end points are disjoint
  choose! r hr using fun a (h : ∃ b, s.IsGap a b) ↦ h
  have hcount : {a | ∃ b, s.IsGap a b}.Countable := by
    refine PairwiseDisjoint.countable_of_Ioo (y := r) (fun a ha a' ha' hne ↦ ?_)
      fun a ha ↦ (hr a ha).lt
    exact disjoint_left.2 fun c hc hc' ↦ hne ((hr a ha).eq_of_mem_Ico (hr a' ha')
      (Ioo_subset_Ico_self hc) (Ioo_subset_Ico_self hc')).1
  refine (hcount.image fun a ↦ (a, r a)).mono ?_
  rintro ⟨a, b⟩ hab
  rw [mem_ofPred_eq] at hab
  have hgap : s.IsGap a (r a) := hr a ⟨b, hab⟩
  refine ⟨a, ⟨b, hab⟩, Prod.ext rfl ?_⟩
  exact (hgap.eq_of_mem_Ico hab (left_mem_Ico.2 hgap.lt) (left_mem_Ico.2 hab.lt)).2

end LinearOrder

section ConditionallyCompleteLinearOrder

variable [ConditionallyCompleteLinearOrder α] [OrderTopology α] {x y c : α}

/-- In a conditionally complete linear order with the order topology, a point `c` that is not in the
closure of `s` and lies between two points of `s` is in a gap of `s`. -/
theorem exists_isGap_of_notMem_closure (hc : c ∉ closure s) (hx : x ∈ s) (hxc : x < c)
    (hy : y ∈ s) (hcy : c < y) : ∃ a b, s.IsGap a b ∧ c ∈ Ioo a b := by
  -- the gap goes from the last point of `closure s` before `c` to the first one after `c`
  have ha : sSup (closure s ∩ Iic c) ∈ closure s ∩ Iic c :=
    (isClosed_closure.inter isClosed_Iic).csSup_mem ⟨x, subset_closure hx, hxc.le⟩
      (bddAbove_Iic.mono inter_subset_right)
  have hb : sInf (closure s ∩ Ici c) ∈ closure s ∩ Ici c :=
    (isClosed_closure.inter isClosed_Ici).csInf_mem ⟨y, subset_closure hy, hcy.le⟩
      (bddBelow_Ici.mono inter_subset_right)
  have hac : sSup (closure s ∩ Iic c) < c := lt_of_le_of_ne ha.2 fun h ↦ hc (h ▸ ha.1)
  have hcb : c < sInf (closure s ∩ Ici c) := lt_of_le_of_ne hb.2 fun h ↦ hc (h ▸ hb.1)
  refine ⟨_, _, ⟨hac.trans hcb, ha.1, hb.1, disjoint_left.2 fun z hz hzs ↦ ?_⟩, hac, hcb⟩
  rcases le_total z c with h | h
  · exact hz.1.not_ge (le_csSup (bddAbove_Iic.mono inter_subset_right) ⟨subset_closure hzs, h⟩)
  · exact hz.2.not_ge (csInf_le (bddBelow_Ici.mono inter_subset_right) ⟨subset_closure hzs, h⟩)

/-- In a densely ordered conditionally complete linear order with the order topology, let `s` be a
set with greatest lower bound `m` and least upper bound `M`. For `x ∈ Ioo a b`, the interval
`Ioo a b` is a gap of `s` if and only if it is the connected component of `x` in
`Ioo m M \ closure s`. -/
theorem isGap_iff_connectedComponentIn_eq [DenselyOrdered α] {m M : α} (hm : IsGLB s m)
    (hM : IsLUB s M) (hx : x ∈ Ioo a b) :
    s.IsGap a b ↔ connectedComponentIn (Ioo m M \ closure s) x = Ioo a b := by
  have hab : a < b := hx.1.trans hx.2
  rw [LMLExplore.connectedComponentIn_eq_Ioo_iff hx]
  refine ⟨fun h ↦ ⟨fun y hy ↦ ⟨⟨?_, ?_⟩, disjoint_left.1 h.disjoint_closure hy⟩,
    fun ha ↦ ha.2 h.left_mem_closure, fun hb ↦ hb.2 h.right_mem_closure⟩, fun ⟨hsub, ha, hb⟩ ↦ ?_⟩
  · exact (closure_minimal hm.1 isClosed_Ici h.left_mem_closure).trans_lt hy.1
  · exact hy.2.trans_le (closure_minimal hM.1 isClosed_Iic h.right_mem_closure)
  obtain ⟨hma, hbM⟩ := (Ioo_subset_Ioo_iff hab).1 (hsub.trans sdiff_subset)
  have hs : s.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact (hab.trans_le (isGLB_empty_iff.1 hm b)).not_ge hma
  -- an end point that is not in `closure s` is `m` or `M`, which are in `closure s`
  refine ⟨hab, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_,
    disjoint_left.2 fun y hy hys ↦ (hsub hy).2 (subset_closure hys)⟩
  · have hma' : m < a := hma.lt_of_ne fun h' ↦ h (h' ▸ hm.mem_closure hs)
    exact ha ⟨⟨hma', hab.trans_le hbM⟩, h⟩
  · have hbM' : b < M := hbM.lt_of_ne fun h' ↦ h (h' ▸ hM.mem_closure hs)
    exact hb ⟨⟨hma.trans_lt hab, hbM'⟩, h⟩

end ConditionallyCompleteLinearOrder

end Set
