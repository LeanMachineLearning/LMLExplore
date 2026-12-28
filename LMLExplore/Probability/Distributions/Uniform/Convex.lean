/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.MeasureTheory.Measure.Hausdorff
import LMLExplore.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.ConditionalProbability

/-!
# The uniform law on a convex set

Let `V` be a nonempty bounded convex set of a real normed space, whose affine span has a finite
dimension `d`. The uniform law `V.uniformConvexMeasure` is the `d`-dimensional Hausdorff measure
conditioned on `V`: the Lebesgue measure of the affine span of `V`, restricted to `V` and
normalized. The set `V` need not have interior points in the space: the simplex of `k` points has
a uniform law, of dimension `k - 1`. If `V` has interior points, the uniform law is every additive
Haar measure of the space conditioned on `V`, and on a point it is the point mass.

The uniform law is what the volume arguments for continuous mixtures of experts use, through one
property: shrinking `V` toward one of its points `u` by a factor `r ∈ [0, 1]` gives a subset
of `V` of probability `r ^ d`.

## Main definitions

* `Set.uniformConvexMeasure V`: the uniform law on `V`.

## Main statements

* `Convex.isProbabilityMeasure_uniformConvexMeasure`: it is a probability measure for `V` nonempty,
  convex and bounded.
* `Set.uniformConvexMeasure_eq_cond`: for `V` with interior points, it is `μ[|V]` for every
  additive Haar measure `μ`.
* `ContinuousOn.integrable_uniformConvexMeasure`: functions that are continuous on a compact set `V`
  are integrable for the uniform law on `V`.
* `Convex.uniformConvexMeasure_real_image_homothety`: the probability of the homothetic images
  of `V` with center in `V` and ratio in `[0, 1]`.
-/

public section

open MeasureTheory Module Set
open scoped ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : Set E}

namespace Set

/-- **The uniform law on a convex set** `V`: the Hausdorff measure of dimension
`d = finrank ℝ (vectorSpan ℝ V)`, the dimension of the affine span of `V`, conditioned on `V`. It is
a probability measure if `V` is convex, nonempty and bounded and its affine span is
finite-dimensional (`Convex.isProbabilityMeasure_uniformConvexMeasure`). -/
noncomputable def uniformConvexMeasure (V : Set E) : Measure E :=
  (μH[finrank ℝ (vectorSpan ℝ V)] : Measure E)[|V]

lemma uniformConvexMeasure_def (V : Set E) :
    V.uniformConvexMeasure = (μH[finrank ℝ (vectorSpan ℝ V)] : Measure E)[|V] := (rfl)

/-- The measure of a set `s` under the uniform law on a measurable set `V`: the inverse of the
Hausdorff measure of `V`, in the dimension of its affine span, times that of `V ∩ s`. -/
lemma uniformConvexMeasure_apply (hV : MeasurableSet V) (s : Set E) :
    V.uniformConvexMeasure s =
      (μH[finrank ℝ (vectorSpan ℝ V)] V)⁻¹ * μH[finrank ℝ (vectorSpan ℝ V)] (V ∩ s) := by
  rw [uniformConvexMeasure_def, ProbabilityTheory.cond_apply hV]

/-- The uniform law on a point is the point mass. -/
@[simp]
lemma uniformConvexMeasure_singleton (x : E) :
    ({x} : Set E).uniformConvexMeasure = Measure.dirac x := by
  have hd : finrank ℝ (vectorSpan ℝ ({x} : Set E)) = 0 := by simp
  rw [uniformConvexMeasure_def, hd, Nat.cast_zero, ProbabilityTheory.cond,
    Measure.restrict_singleton, Measure.hausdorffMeasure_zero_singleton]
  simp

/-- The uniform law on a measurable set is concentrated on it. -/
lemma ae_mem_uniformConvexMeasure (hV : MeasurableSet V) :
    ∀ᵐ x ∂V.uniformConvexMeasure, x ∈ V := by
  rw [uniformConvexMeasure_def]
  exact ProbabilityTheory.ae_cond_mem hV

/-- **The uniform law on a set with interior points** is every additive Haar measure of the space
conditioned on the set. -/
theorem uniformConvexMeasure_eq_cond [FiniteDimensional ℝ E] (hV : (interior V).Nonempty)
    (μ : Measure E) [μ.IsAddHaarMeasure] : V.uniformConvexMeasure = μ[|V] := by
  have htop : vectorSpan ℝ V = ⊤ := by
    rw [← direction_affineSpan,
      affineSpan_eq_top_of_nonempty_interior (hV.mono (interior_mono (subset_convexHull ℝ V))),
      AffineSubspace.direction_top]
  rw [uniformConvexMeasure_def, htop, finrank_top,
    Measure.isAddLeftInvariant_eq_smul μH[finrank ℝ E] μ]
  exact ProbabilityTheory.cond_smul _ _ (ENNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne') ENNReal.coe_ne_top

end Set

/-- A function that is continuous on a compact set is integrable for the uniform law on it. -/
lemma ContinuousOn.integrable_uniformConvexMeasure {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : ContinuousOn f V) (hV : IsCompact V) : Integrable f V.uniformConvexMeasure := by
  obtain ⟨C, hC⟩ := hV.exists_bound_of_continuousOn hf
  rw [uniformConvexMeasure_def]
  exact ProbabilityTheory.integrable_cond_of_norm_le
    ((hf.aestronglyMeasurable_of_isCompact hV hV.measurableSet).smul_measure _) hC

namespace Convex

/-- The uniform law on a nonempty bounded convex set whose affine span is finite-dimensional is a
probability measure. -/
lemma isProbabilityMeasure_uniformConvexMeasure [FiniteDimensional ℝ (vectorSpan ℝ V)]
    (hV : Convex ℝ V) (hne : V.Nonempty) (hb : Bornology.IsBounded V) :
    IsProbabilityMeasure V.uniformConvexMeasure := by
  rw [uniformConvexMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (hV.hausdorffMeasure_finrank_vectorSpan_pos hne).ne'
    hb.hausdorffMeasure_finrank_vectorSpan_lt_top.ne

/-- **The volume of a shrunk convex set**: for a bounded, measurable convex set `V` whose affine
span has a finite dimension `d`, the image of `V` by the homothety with center `u ∈ V` and ratio
`r ∈ [0, 1]` has probability `r ^ d` under the uniform law on `V`. For `d = 0` this is `1`, also
for `r = 0`. -/
theorem uniformConvexMeasure_real_image_homothety [FiniteDimensional ℝ (vectorSpan ℝ V)]
    (hV : Convex ℝ V) (hb : Bornology.IsBounded V) (hm : MeasurableSet V) {u : E} (hu : u ∈ V)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    V.uniformConvexMeasure.real (AffineMap.homothety u r '' V) =
      r ^ finrank ℝ (vectorSpan ℝ V) := by
  have hsub : AffineMap.homothety u r '' V ⊆ V :=
    image_subset_iff.2 fun y hy ↦ by
      rw [mem_preimage, AffineMap.homothety_eq_lineMap]
      exact hV.lineMap_mem hu hy ⟨hr0, hr1⟩
  rcases V.subsingleton_or_nontrivial with hVs | hVn
  · obtain rfl := hVs.eq_singleton_of_mem hu
    have hd : finrank ℝ (vectorSpan ℝ ({u} : Set E)) = 0 := by simp
    simp [hd]
  rcases hr0.eq_or_lt with rfl | hr0
  · -- the image is the point `u`, a null set in positive dimension
    have himage : AffineMap.homothety u (0 : ℝ) '' V = {u} := by
      rw [AffineMap.homothety_zero, AffineMap.coe_const]
      exact Set.Nonempty.image_const ⟨u, hu⟩ u
    have hd : finrank ℝ (vectorSpan ℝ V) ≠ 0 := by
      rwa [Ne, Submodule.finrank_eq_zero, vectorSpan_eq_bot_iff_subsingleton, not_subsingleton_iff]
    have := Measure.nullSingletonClass_hausdorff E (Nat.cast_pos.2 (pos_iff_ne_zero.2 hd))
    have hnull : V.uniformConvexMeasure {u} = 0 := by
      rw [uniformConvexMeasure_def]
      exact ProbabilityTheory.cond_absolutelyContinuous (measure_singleton u)
    rw [himage]
    simp [measureReal_def, hnull, hd]
  · have hpos : (μH[finrank ℝ (vectorSpan ℝ V)] V).toReal ≠ 0 :=
      (ENNReal.toReal_pos (hV.hausdorffMeasure_finrank_vectorSpan_pos ⟨u, hu⟩).ne'
        hb.hausdorffMeasure_finrank_vectorSpan_lt_top.ne).ne'
    rw [measureReal_def, uniformConvexMeasure_apply hm, inter_eq_right.2 hsub,
      hausdorffMeasure_homothety_image (Nat.cast_nonneg _) u hr0.ne']
    simp [ENNReal.smul_def, abs_of_pos hr0, mul_left_comm, hpos]

end Convex
