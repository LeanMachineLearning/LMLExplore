/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The Hausdorff measure of a set in the dimension of its affine span

Let `s` be a set of a real normed space whose affine span has a finite dimension `d`. The affine
span is isometric to its direction, a normed space of dimension `d` on which the `d`-dimensional
Hausdorff measure is a Haar measure. Hence `μH[d] s` is finite if `s` is bounded, and positive if
`s` is convex and nonempty, since a convex set has an interior point in its affine span. So the
`d`-dimensional Hausdorff measure is a reference measure on a convex set which need not have
interior points in the ambient space, such as the simplex.

## Main statements

* `Bornology.IsBounded.hausdorffMeasure_finrank_vectorSpan_lt_top`: `μH[d] s < ∞` for a bounded set.
* `Convex.hausdorffMeasure_finrank_vectorSpan_pos`: `0 < μH[d] s` for a nonempty convex set.
-/

public section

open MeasureTheory Module Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The isometry `v ↦ v + x` from the direction of the affine span of `s` to the space. -/
private noncomputable def vectorSpanAddConst (s : Set E) (x : E) : vectorSpan ℝ s →ᵃ[ℝ] E :=
  (vectorSpan ℝ s).subtype.toAffineMap + AffineMap.const ℝ _ x

@[simp]
private lemma vectorSpanAddConst_apply (s : Set E) (x : E) (v : vectorSpan ℝ s) :
    vectorSpanAddConst s x v = v + x := by
  simp [vectorSpanAddConst]

@[simp]
private lemma linear_vectorSpanAddConst (s : Set E) (x : E) :
    (vectorSpanAddConst s x).linear = (vectorSpan ℝ s).subtype := by
  simp [vectorSpanAddConst]

/-- A set `s` containing `x` is the image of its preimage under `v ↦ v + x`. -/
private lemma image_preimage_vectorSpanAddConst {x : E} (hx : x ∈ s) :
    vectorSpanAddConst s x '' (vectorSpanAddConst s x ⁻¹' s) = s :=
  image_preimage_eq_of_subset fun y hy ↦
    ⟨⟨y - x, vsub_mem_vectorSpan ℝ hy hx⟩, by simp⟩

private lemma isometry_vectorSpanAddConst (s : Set E) (x : E) :
    Isometry (vectorSpanAddConst s x) :=
  Isometry.of_dist_eq fun v w ↦ by simp [Subtype.dist_eq]

variable [MeasurableSpace E] [BorelSpace E]

/-- The Hausdorff measure of a set containing `x` is that of its preimage under `v ↦ v + x`. -/
private lemma hausdorffMeasure_preimage_vectorSpanAddConst {d : ℝ} (hd : 0 ≤ d) {x : E}
    (hx : x ∈ s) : μH[d] (vectorSpanAddConst s x ⁻¹' s) = μH[d] s := by
  rw [← (isometry_vectorSpanAddConst s x).hausdorffMeasure_image (.inl hd),
    image_preimage_vectorSpanAddConst hx]

/-- A bounded set whose affine span has a finite dimension `d` has a finite `d`-dimensional
Hausdorff measure. -/
theorem Bornology.IsBounded.hausdorffMeasure_finrank_vectorSpan_lt_top
    [FiniteDimensional ℝ (vectorSpan ℝ s)] (hs : Bornology.IsBounded s) :
    μH[finrank ℝ (vectorSpan ℝ s)] s < ⊤ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  rw [← hausdorffMeasure_preimage_vectorSpanAddConst (Nat.cast_nonneg _) hx]
  exact ((isometry_vectorSpanAddConst s x).antilipschitzWith.isBounded_preimage hs).measure_lt_top

/-- **A nonempty convex set has a positive Hausdorff measure in its own dimension**: if the affine
span of `s` has a finite dimension `d`, then `0 < μH[d] s`. -/
theorem Convex.hausdorffMeasure_finrank_vectorSpan_pos [FiniteDimensional ℝ (vectorSpan ℝ s)]
    (hs : Convex ℝ s) (hne : s.Nonempty) : 0 < μH[finrank ℝ (vectorSpan ℝ s)] s := by
  obtain ⟨x, hx⟩ := hne
  rw [← hausdorffMeasure_preimage_vectorSpanAddConst (Nat.cast_nonneg _) hx]
  -- the preimage of `s` is convex and spans the direction, so it has an interior point
  refine Measure.measure_pos_of_nonempty_interior _ ?_
  have hne : (vectorSpanAddConst s x ⁻¹' s).Nonempty := ⟨0, by simpa using hx⟩
  rw [(hs.affine_preimage _).interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ hne]
  refine Submodule.map_injective_of_injective (vectorSpan ℝ s).subtype_injective ?_
  have h := (vectorSpanAddConst s x).map_vectorSpan
    (s := vectorSpanAddConst s x ⁻¹' s)
  rw [image_preimage_vectorSpanAddConst hx] at h
  simpa using h
