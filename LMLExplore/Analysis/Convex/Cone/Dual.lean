/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Data.Finsupp.Defs
import LMLExplore.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Separating a point from a closed cone of functions by finitely many coordinates

On `ι → ℝ` with the product topology, the continuous linear functionals are the finite combinations
`u ↦ ∑ i, w i * u i` of coordinates, for a finitely supported `w : ι →₀ ℝ`. So Mathlib's
separation of a point from a closed convex cone, `ProperCone.hyperplane_separation_point`, gives
finitely supported weights. This is the bipolar theorem for the pairing of the functions on `ι` with
the finitely supported signed measures on `ι`, `⟪u, w⟫ = ∑ i, w i * u i`.

## Main statements

* `ProperCone.hyperplane_separation_point_finsupp`: a point outside a closed convex cone of
  `ι → ℝ` is separated from it by a finitely supported `w`, nonnegative against the cone and
  negative against the point.
-/

public section

namespace ProperCone

variable {ι : Type*}

/-- **Separation by finitely many coordinates.** For the product topology on `ι → ℝ`, a point `u`
outside a closed convex cone `C` is separated from it by finitely supported weights `w`:
`∑ i, w i * v i` is nonnegative for every `v ∈ C` and `∑ i, w i * u i` is negative. -/
theorem hyperplane_separation_point_finsupp (C : ProperCone ℝ (ι → ℝ)) {u : ι → ℝ} (hu : u ∉ C) :
    ∃ w : ι →₀ ℝ, (∀ v ∈ C, 0 ≤ w.sum fun i a ↦ a * v i) ∧ (w.sum fun i a ↦ a * u i) < 0 := by
  classical
  obtain ⟨φ, hφC, hφu⟩ := C.hyperplane_separation_point hu
  obtain ⟨A, hA⟩ := φ.exists_finset_apply_eq_sum_smul_apply_single
  -- the weights of `φ` at the coordinate vectors of `A`
  have hw (v : ι → ℝ) :
      (Finsupp.indicator A fun i _ ↦ φ (Pi.single i 1)).sum (fun i a ↦ a * v i) = φ v := by
    rw [Finsupp.sum_indicator_index _ fun _ _ ↦ zero_mul _, hA]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  refine ⟨Finsupp.indicator A fun i _ ↦ φ (Pi.single i 1), fun v hv ↦ ?_, ?_⟩
  · rw [hw]
    exact hφC v hv
  · rwa [hw]

end ProperCone
