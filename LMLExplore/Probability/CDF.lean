/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes

/-!
# Measurability of distribution functions, and laws coded by their values at the rationals

The distribution function `cdf μ` of a probability measure `μ` on `ℝ`, at a fixed point, is a
measurable function of `μ`.

Conversely, `μ` is a measurable function of the values of `cdf μ` at the rational numbers, which are
a point of the standard Borel space `ℚ → ℝ`. So a random probability measure on `ℝ` can be replaced
by a random variable with values in a standard Borel space. The function is Mathlib's
`stieltjesOfMeasurableRat`, which extends a function on `ℚ` that has the properties of a
distribution function to a function on `ℝ`: it gives back `cdf μ` from its values at the rationals.

## Main statements

* `Measurable.cdf`: the distribution function at a point of a measurable family of probability
  measures is measurable.
* `ProbabilityTheory.stieltjesOfMeasurableRat_eq_cdf`: `stieltjesOfMeasurableRat` extends the
  restriction of a distribution function to the rationals to this distribution function.
* `ProbabilityTheory.exists_isMarkovKernel_cdf_ratCast_eq`: a Markov kernel from `ℚ → ℝ` to `ℝ`
  that maps the restriction to the rationals of the distribution function of every probability
  measure to this measure.

## Implementation notes

The Markov kernel is adapted from `EValuesResearch/ForLMLExplore/Probability/Kernel/RatCDF.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Set Filter

variable {α : Type*} {mα : MeasurableSpace α}

/-- The distribution function at a point `x` of a measurable family of probability measures is
measurable. -/
@[fun_prop]
theorem Measurable.cdf {μ : α → Measure ℝ} [∀ a, IsProbabilityMeasure (μ a)] (hμ : Measurable μ)
    (x : ℝ) : Measurable fun a ↦ ProbabilityTheory.cdf (μ a) x := by
  simp_rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  exact ((Measure.measurable_coe measurableSet_Iic).comp hμ).ennreal_toReal

namespace ProbabilityTheory

/-- The restriction to the rationals of a distribution function has the properties that are asked of
a distribution function on the rationals. -/
theorem isRatStieltjesPoint_of_eq_cdf {f : α → ℚ → ℝ} {a : α} {μ : Measure ℝ}
    (h : ∀ q : ℚ, f a q = cdf μ q) : IsRatStieltjesPoint f a := by
  have hfa : f a = fun q : ℚ ↦ cdf μ q := funext h
  refine ⟨?_, ?_, ?_, fun q ↦ ?_⟩ <;> rw [hfa]
  · exact (monotone_cdf μ).comp Rat.cast_mono
  · exact (tendsto_cdf_atTop μ).comp (tendsto_ratCast_atTop_iff.2 tendsto_id)
  · exact (tendsto_cdf_atBot μ).comp (tendsto_ratCast_atBot_iff.2 tendsto_id)
  · -- `q < r` in `ℚ` or in `ℝ`: the infimum is over the same rationals
    refine Eq.trans ?_ ((cdf μ).iInf_rat_gt_eq q)
    exact (Equiv.subtypeEquivRight fun r ↦ (Rat.cast_lt (K := ℝ)).symm).iInf_congr fun _ ↦ rfl

/-- **A distribution function is determined by its values at the rationals**: Mathlib's
`stieltjesOfMeasurableRat` extends these values to the distribution function. -/
theorem stieltjesOfMeasurableRat_eq_cdf {f : α → ℚ → ℝ} (hf : Measurable f) {a : α}
    {μ : Measure ℝ} (h : ∀ q : ℚ, f a q = cdf μ q) :
    stieltjesOfMeasurableRat f hf a = cdf μ := by
  ext x
  rw [← StieltjesFunction.iInf_rat_gt_eq, ← StieltjesFunction.iInf_rat_gt_eq]
  refine iInf_congr fun r ↦ ?_
  rw [stieltjesOfMeasurableRat_eq,
    toRatCDF_of_isRatStieltjesPoint (isRatStieltjesPoint_of_eq_cdf h), h]

/-- **Probability measures from their distribution functions at the rationals.** There is a Markov
kernel `γ` from `ℚ → ℝ` to `ℝ` with `γ (fun q ↦ cdf μ q) = μ` for every probability measure `μ` on
the line: a probability measure on the line is a measurable function of the values of its
distribution function at the rationals. -/
theorem exists_isMarkovKernel_cdf_ratCast_eq : ∃ γ : Kernel (ℚ → ℝ) ℝ, IsMarkovKernel γ ∧
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], γ (fun q ↦ cdf μ q) = μ := by
  have hid : Measurable (id : (ℚ → ℝ) → ℚ → ℝ) := measurable_id
  refine ⟨⟨fun y ↦ (stieltjesOfMeasurableRat id hid y).measure,
    measurable_measure_stieltjesOfMeasurableRat hid⟩,
    ⟨fun y ↦ instIsProbabilityMeasure_stieltjesOfMeasurableRat hid y⟩, fun μ _ ↦ ?_⟩
  rw [Kernel.coe_mk, stieltjesOfMeasurableRat_eq_cdf (μ := μ) hid (by simp), measure_cdf]

end ProbabilityTheory
