/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Continuous linear maps on products

A continuous linear map `L` on `M × R` is determined by its restriction to `M` and its value at
`(0, 1)`. For a continuous linear functional on `E × ℝ`, as obtained by separating an epigraph from
a point, these are the linear functional on `E` and the vertical coefficient.

A continuous linear map on `ι → 𝕜`, with the product topology and values in a normed space,
depends on finitely many coordinates: it is a finite combination of its values at the coordinate
vectors `Pi.single i 1`, even when `ι` is infinite.

## Main statements

* `ContinuousLinearMap.comp_inl_add_smul_apply_zero_one`: `L v` is the sum of the value at `v.1` of
  the restriction of `L` to `M` and of `v.2 • L (0, 1)`.
* `ContinuousLinearMap.exists_finset_apply_eq_sum_smul_apply_single`: a continuous linear map on
  `ι → 𝕜` is `u ↦ ∑ i ∈ A, u i • φ (Pi.single i 1)` for a finite set `A`.
-/

public section

open Topology

namespace ContinuousLinearMap

section Prod

variable {R M M₂ : Type*} [Semiring R] [TopologicalSpace R] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]

/-- The value of a continuous linear map `L` on `M × R` at `v` is the sum of the value at `v.1` of
its restriction to `M` and of `v.2 • L (0, 1)`. -/
lemma comp_inl_add_smul_apply_zero_one (L : M × R →L[R] M₂) (v : M × R) :
    L.comp (.inl R M R) v.1 + v.2 • L (0, 1) = L v := by
  simp [← map_smul, ← map_add]

end Prod

section Pi

variable {𝕜 M ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup M] [NormedSpace 𝕜 M]

/-- A continuous linear map `φ` on `ι → 𝕜`, with the product topology, depends on finitely many
coordinates: for a finite set `A`, `φ u = ∑ i ∈ A, u i • φ (Pi.single i 1)` for every `u`. -/
theorem exists_finset_apply_eq_sum_smul_apply_single [DecidableEq ι] (φ : (ι → 𝕜) →L[𝕜] M) :
    ∃ A : Finset ι, ∀ u, φ u = ∑ i ∈ A, u i • φ (Pi.single i 1) := by
  -- the preimage of the unit ball contains the vectors in a neighbourhood of `0` on a finite set
  have h : φ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : ι → 𝕜) :=
    φ.continuous.continuousAt.preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds (0 : M) one_pos)
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨A, t, ht, hAt⟩ := h
  refine ⟨A, fun u ↦ ?_⟩
  -- `φ` vanishes on the vectors that vanish on `A`, since all their multiples are in the ball
  have hker (v : ι → 𝕜) (hv : ∀ i ∈ A, v i = 0) : φ v = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 ‖φ v‖⁻¹
    have hmem : c • v ∈ φ ⁻¹' Metric.ball 0 1 := hAt fun i hi ↦ by
      rw [Pi.smul_apply, hv i hi, smul_zero]
      exact mem_of_mem_nhds (ht i)
    rw [Set.mem_preimage, mem_ball_zero_iff, map_smul, norm_smul] at hmem
    rw [inv_lt_iff_one_lt_mul₀ (norm_pos_iff.2 hne)] at hc
    linarith
  have h := hker (u - ∑ i ∈ A, u i • Pi.single i 1) fun i hi ↦ by
    simp [Finset.sum_apply, Pi.single_apply, hi]
  rw [map_sub, map_sum, sub_eq_zero] at h
  simpa only [map_smul] using h

end Pi

end ContinuousLinearMap
