/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Integrals of functions valued in a finite product of copies of a field

For an integrable function `f` valued in `ι → 𝕜`, with `ι` finite and `𝕜` an `RCLike` field, the
dot product with a fixed vector commutes with the integral, as every coordinate does
(`MeasureTheory.eval_integral`).

## Main statements

* `MeasureTheory.integral_dotProduct`: `(∫ x, f x ∂μ) ⬝ᵥ v = ∫ x, f x ⬝ᵥ v ∂μ`.
-/

public section

namespace MeasureTheory

variable {X ι 𝕜 : Type*} {mX : MeasurableSpace X} {μ : Measure X} [Fintype ι] [RCLike 𝕜]
  {f : X → ι → 𝕜}

/-- The dot product with a fixed vector commutes with the integral of an integrable function valued
in `ι → 𝕜`, for a finite type `ι`. -/
lemma integral_dotProduct (hf : Integrable f μ) (v : ι → 𝕜) :
    (∫ x, f x ∂μ) ⬝ᵥ v = ∫ x, f x ⬝ᵥ v ∂μ := by
  have hfi (i : ι) : Integrable (f · i) μ := hf.eval i
  simp only [dotProduct, eval_integral hfi]
  rw [integral_finsetSum _ fun i _ ↦ (hfi i).mul_const (v i)]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_mul_const (v i) _).symm

end MeasureTheory
