/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Level sets of a bilinear form are null sets

A nonzero real bilinear form on finite-dimensional spaces takes a given value on a null set. This is
the bilinear case of the fact that the zeros of a nonzero polynomial are a null set, in the form of
a statement on almost every pair of vectors that needs no choice of coordinates.

## Main statements

* `LinearMap.ae_ae_apply_ne`: for a nonzero bilinear form `B` and a real number `c`, for almost
  every `x` and then for almost every `y`, `B x y ≠ c`.

## Implementation notes

The statement extracts a step of a proof of
`EValuesResearch/Results/Atlas/HiddenClasses/Letters.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open MeasureTheory Measure Module

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **A nonzero bilinear form avoids a given value almost everywhere.** Let `B` be a nonzero real
bilinear form on the finite-dimensional spaces `E` and `F`, and `c` a real number. For almost every
`x : E`, `B x y ≠ c` for almost every `y : F`, for additive Haar measures on `E` and `F`. -/
theorem ae_ae_apply_ne {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hB : B ≠ 0) (c : ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, B x y ≠ c := by
  -- the vectors `x` such that `B x = 0` form a proper subspace
  have hker : ∀ᵐ x ∂μ, x ∉ ker B :=
    measure_eq_zero_iff_ae_notMem.1 (addHaar_submodule μ _ (mt ker_eq_top.1 hB))
  filter_upwards [hker] with x hx
  exact (ae_comp_linearMap_mem_iff (B x) ν volume (surjective_iff_ne_zero.2 (mt mem_ker.2 hx))
    (measurableSet_singleton c).compl).2 (ae_ne volume c)

end LinearMap
