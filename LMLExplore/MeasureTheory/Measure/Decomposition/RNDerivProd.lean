/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd

/-!
# Change of measure between finite products of measures

For σ-finite measures `μ i ≪ ν i` over a finite index type, the finite product `Measure.pi μ` has
the density `x ↦ ∏ i, (μ i).rnDeriv (ν i) (x i)` with respect to `Measure.pi ν` (Statlib's
`MeasureTheory.Measure.pi_eq_withDensity_prod_rnDeriv`). Dividing a function by this density under
`Measure.pi μ` gives back at most its integral under `Measure.pi ν`: the part of `Measure.pi ν` on
which the density vanishes is lost.

## Main statements

* `MeasureTheory.Measure.measurable_prod_rnDeriv`: the product of the densities is measurable.
* `MeasureTheory.Measure.lintegral_mul_inv_prod_rnDeriv_le`: for σ-finite measures `μ i ≪ ν i` and a
  measurable `f`, the integral under `Measure.pi μ` of `f` divided by the product of the densities
  is at most the integral of `f` under `Measure.pi ν`.

## Implementation notes

`lintegral_mul_inv_prod_rnDeriv_le` is adapted from a step of
`EValuesResearch/Results/Atlas/FiniteNull.lean` in the paper project
`RemyDegenne/evalues_research`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The product of the densities `(μ i).rnDeriv (ν i)` of the coordinates is measurable. -/
@[fun_prop]
lemma measurable_prod_rnDeriv (μ ν : (i : ι) → Measure (X i)) :
    Measurable fun x : (i : ι) → X i ↦ ∏ i, (μ i).rnDeriv (ν i) (x i) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_rnDeriv _ _).comp (measurable_pi_apply i)

/-- **Change of measure for finite products**: for σ-finite measures `μ i ≪ ν i`, the integral under
`Measure.pi μ` of a function divided by the density of `Measure.pi μ` with respect to
`Measure.pi ν` is at most the integral of the function under `Measure.pi ν`. -/
theorem lintegral_mul_inv_prod_rnDeriv_le {μ ν : (i : ι) → Measure (X i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (hμν : ∀ i, μ i ≪ ν i) {f : ((i : ι) → X i) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x * (∏ i, (μ i).rnDeriv (ν i) (x i))⁻¹ ∂Measure.pi μ ≤ ∫⁻ x, f x ∂Measure.pi ν := by
  have hL := measurable_prod_rnDeriv μ ν
  have hg : Measurable fun x ↦ f x * (∏ i, (μ i).rnDeriv (ν i) (x i))⁻¹ := hf.mul hL.inv
  rw [pi_eq_withDensity_prod_rnDeriv hμν, lintegral_withDensity_eq_lintegral_mul _ hL hg]
  refine lintegral_mono fun x ↦ ?_
  rw [Pi.mul_apply, mul_left_comm]
  exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)

end MeasureTheory.Measure
