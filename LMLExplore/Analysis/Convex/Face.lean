/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The smallest face of a convex set through a point

For a point `x` of a convex set `s`, the directions in which `x` can move both ways inside `s`, the
`v` with `x + ε • v ∈ s` and `x - ε • v ∈ s` for some `ε > 0`, form a submodule
`Convex.faceDirection`. A point `y` of `s` has `y - x` in this submodule exactly when `x` lies in an
open segment from `y` to a point of `s`, and these points `y` form the smallest extreme subset of
`s` containing `x`: the smallest face of `s` through `x`.

In finite dimension, a nonempty convex subset `t` of `s` lies in the smallest face of `s` through
one of its points. For `s` the convex hull of the range of a vector statistic, this face describes
the points that a probability measure with mean in `t` can charge [Cle26b, Lemmas 8, 10].

The scalars are any linearly ordered field, and the space has no topology: the submodule plays the
role of the relative interior of the face.

## Main definitions

* `Convex.faceDirection`: the directions in which a point of a convex set can move both ways.

## Main statements

* `Convex.sub_mem_faceDirection_iff`: for `x` and `y` in `s`, `y - x` is a face direction of `x`
  exactly when `x` lies in an open segment from `y` to a point of `s`.
* `Convex.isLeast_setOf_sub_mem_faceDirection`: the `y ∈ s` such that `y - x` is a face direction of
  `x` form the smallest extreme subset of `s` containing `x`.
* `Convex.vectorSpan_setOf_sub_mem_faceDirection`: the direction of this face is the submodule of
  the face directions of `x`.
* `Convex.exists_forall_sub_mem_faceDirection`: in finite dimension, a nonempty convex subset of `s`
  lies in the smallest face of `s` through one of its points.

## Implementation notes

Adapted from `Clerico2025Optimality/ForLMLExplore/Analysis/Convex/Face.lean` in
`RemyDegenne/Clerico2025Optimality` at commit `f7d0286826ba7fa71e003c4fc23028230e5e2140`.
[Cle26b, Lemma 8] takes a point of the relative interior of `t`; here `x` is a point of `t` whose
submodule of face directions is maximal.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open Set

namespace Convex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E} {x y v : E}

/-- The directions in which a point `x` of a convex set `s` can move both ways inside `s`: the
`v` with `x + ε • v ∈ s` and `x - ε • v ∈ s` for some `ε > 0`. It is the direction of the
smallest face of `s` containing `x`. -/
def faceDirection (hs : Convex 𝕜 s) (hx : x ∈ s) : Submodule 𝕜 E where
  carrier := {v | ∃ ε : 𝕜, 0 < ε ∧ x + ε • v ∈ s ∧ x - ε • v ∈ s}
  zero_mem' := ⟨1, one_pos, by simpa using hx, by simpa using hx⟩
  add_mem' := by
    rintro v w ⟨ε, hε, hv₁, hv₂⟩ ⟨δ, hδ, hw₁, hw₂⟩
    have hsum : δ / (ε + δ) + ε / (ε + δ) = 1 := by field_simp; ring
    refine ⟨ε * δ / (ε + δ), by positivity, ?_, ?_⟩
    · convert hs hv₁ hw₁ (by positivity) (by positivity) hsum using 1
      match_scalars <;> field_simp
      ring
    · convert hs hv₂ hw₂ (by positivity) (by positivity) hsum using 1
      match_scalars <;> field_simp
      ring
  smul_mem' := by
    rintro c v ⟨ε, hε, hv₁, hv₂⟩
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h : ε / -c * c = -ε := by rw [div_neg, neg_mul, div_mul_cancel₀ _ hc.ne]
      refine ⟨ε / -c, div_pos hε (neg_pos.2 hc), ?_, ?_⟩
      · rwa [smul_smul, h, neg_smul, ← sub_eq_add_neg]
      · rwa [smul_smul, h, neg_smul, sub_neg_eq_add]
    · exact ⟨1, one_pos, by simpa using hx, by simpa using hx⟩
    · have h : ε / c * c = ε := by field_simp
      exact ⟨ε / c, div_pos hε hc, by rwa [smul_smul, h], by rwa [smul_smul, h]⟩

/-- A vector `v` is a face direction of `x` when `x` can move inside `s` along `v` and `-v`. -/
@[simp]
lemma mem_faceDirection (hs : Convex 𝕜 s) (hx : x ∈ s) :
    v ∈ hs.faceDirection hx ↔ ∃ ε : 𝕜, 0 < ε ∧ x + ε • v ∈ s ∧ x - ε • v ∈ s :=
  Iff.rfl

/-- A point `y` of `s` differs from `x` by a face direction of `x` exactly when `x` lies in an open
segment from `y` to a point of `s`. -/
lemma sub_mem_faceDirection_iff (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s) :
    y - x ∈ hs.faceDirection hx ↔ ∃ z ∈ s, x ∈ openSegment 𝕜 y z := by
  rw [mem_faceDirection]
  constructor
  · rintro ⟨ε, hε, -, h⟩
    refine ⟨_, h, ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
    match_scalars <;> field_simp <;> ring
  · rintro ⟨z, hz, a, b, ha, hb, hab, rfl⟩
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    refine ⟨a, ha, ?_, ?_⟩
    · convert hs hx hy hb.le ha.le (by ring) using 1
      module
    · convert hs hx hz ha.le hb.le hab using 1
      module

/-- The face directions of an end of an open segment through `x` are face directions of `x`. -/
lemma faceDirection_le_of_mem_openSegment (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s) {z : E}
    (hz : z ∈ s) (h : x ∈ openSegment 𝕜 y z) : hs.faceDirection hy ≤ hs.faceDirection hx := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  intro v hv
  rw [mem_faceDirection] at hv ⊢
  obtain ⟨ε, hε, h₁, h₂⟩ := hv
  refine ⟨a * ε, mul_pos ha hε, ?_, ?_⟩
  · convert hs h₁ hz ha.le hb.le hab using 1
    module
  · convert hs h₂ hz ha.le hb.le hab using 1
    module

/-- If `y - x` is a face direction of `x`, the face directions of `y` are face directions of
`x`. -/
lemma faceDirection_le_of_sub_mem (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s)
    (h : y - x ∈ hs.faceDirection hx) : hs.faceDirection hy ≤ hs.faceDirection hx := by
  obtain ⟨z, hz, hxyz⟩ := (hs.sub_mem_faceDirection_iff hx hy).1 h
  exact hs.faceDirection_le_of_mem_openSegment hx hy hz hxyz

/-- **The smallest face through a point**: the points `y` of a convex set `s` such that `y - x` is a
face direction of `x` form the smallest extreme subset of `s` containing `x`. -/
theorem isLeast_setOf_sub_mem_faceDirection (hs : Convex 𝕜 s) (hx : x ∈ s) :
    IsLeast {F | IsExtreme 𝕜 s F ∧ x ∈ F} {y ∈ s | y - x ∈ hs.faceDirection hx} := by
  refine ⟨⟨⟨sep_subset _ _, fun y₁ hy₁ y₂ hy₂ y ⟨hy, hyx⟩ hseg ↦ ⟨hy₁, ?_⟩⟩, hx, by simp⟩,
    fun F ⟨hF, hxF⟩ y ⟨hy, hyx⟩ ↦ ?_⟩
  · rw [← sub_add_sub_cancel y₁ y x]
    exact add_mem (hs.faceDirection_le_of_sub_mem hx hy hyx
      ((hs.sub_mem_faceDirection_iff hy hy₁).2 ⟨y₂, hy₂, hseg⟩)) hyx
  · obtain ⟨z, hz, hxyz⟩ := (hs.sub_mem_faceDirection_iff hx hy).1 hyx
    exact hF.left_mem_of_mem_openSegment hy hz hxF hxyz

/-- The direction of the smallest face of `s` containing `x` is the submodule of the face directions
of `x`. -/
lemma vectorSpan_setOf_sub_mem_faceDirection (hs : Convex 𝕜 s) (hx : x ∈ s) :
    vectorSpan 𝕜 {y ∈ s | y - x ∈ hs.faceDirection hx} = hs.faceDirection hx := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, ⟨-, hy⟩, z, ⟨-, hz⟩, rfl⟩
    simpa using sub_mem hy hz
  · obtain ⟨ε, hε, hv₁, -⟩ := (hs.mem_faceDirection hx).1 hv
    have h := vsub_mem_vectorSpan 𝕜 (s := {y ∈ s | y - x ∈ hs.faceDirection hx})
      ⟨hv₁, by simpa using Submodule.smul_mem _ ε hv⟩ ⟨hx, by simp⟩
    rw [vsub_eq_sub, add_sub_cancel_left] at h
    exact (Submodule.smul_mem_iff _ hε.ne').1 h

/-- In finite dimension, a nonempty convex subset `t` of a convex set `s` lies in the smallest face
of `s` through one of its points: `t` has a point `x` such that `y - x` is a face direction of `x`
for every `y ∈ t`. -/
lemma exists_forall_sub_mem_faceDirection [FiniteDimensional 𝕜 E] (hs : Convex 𝕜 s) {t : Set E}
    (ht : Convex 𝕜 t) (hts : t ⊆ s) (htne : t.Nonempty) :
    ∃ x, ∃ hx : x ∈ t, ∀ y ∈ t, y - x ∈ hs.faceDirection (hts hx) := by
  -- take `x` with a maximal submodule of face directions
  have := htne.to_subtype
  obtain ⟨_, ⟨⟨x, hx⟩, rfl⟩, hmax⟩ := WellFoundedGT.exists_maximal inferInstance
    (range fun y : t ↦ hs.faceDirection (hts y.property)) (range_nonempty _)
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  -- the midpoint `m` of `x` and `y` has the face directions of `x`, and `x - m` and `y - m`
  let := invertibleOfNonzero (two_ne_zero' 𝕜)
  have hseg : midpoint 𝕜 x y ∈ openSegment 𝕜 x y := midpoint_mem_openSegment x y
  have hm : midpoint 𝕜 x y ∈ t := ht.openSegment_subset hx hy hseg
  have hxm := (hs.sub_mem_faceDirection_iff (hts hm) (hts hx)).2 ⟨y, hts hy, hseg⟩
  have hym := (hs.sub_mem_faceDirection_iff (hts hm) (hts hy)).2
    ⟨x, hts hx, openSegment_symm 𝕜 x y ▸ hseg⟩
  have hle := hmax ⟨⟨_, hm⟩, rfl⟩ (hs.faceDirection_le_of_sub_mem (hts hm) (hts hx) hxm)
  exact sub_sub_sub_cancel_right y x _ ▸ hle (sub_mem hym hxm)

end Convex
