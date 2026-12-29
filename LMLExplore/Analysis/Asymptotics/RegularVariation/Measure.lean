/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import LMLExplore.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LMLExplore.Analysis.Asymptotics.RegularVariation.Abelian
import LMLExplore.Analysis.SpecialFunctions.Gaussian.Integral
import LMLExplore.MeasureTheory.Measure.Interval

/-!
# Measures on the real line that are regularly varying at `0`

A measure `μ` on `ℝ` is regularly varying at `0` with index `β` and proportion `p` on the positive
side if, for a function `R` that is regularly varying of index `β` at `0⁺`, the masses of `(0, x]`
and `[-x, 0)` are equivalent to `p R(x)` and `(1 - p) R(x)` as `x → 0⁺`. For a finite measure and
`β > 0`, the integrals over `y ≠ 0` of the Gaussian functions `exp (a (y / x) - c (y / x)²)`,
divided by `R x`, converge as `x → 0⁺`: the limit is the integral for the density
`β |s| ^ (β - 1) (p 𝟙{s > 0} + (1 - p) 𝟙{s < 0})`.

## Main definitions

* `MeasureTheory.Measure.IsRegularlyVaryingAtZero μ R β p`: the measure `μ` is regularly varying at
  `0`, with the scale function `R`, the index `β` and the proportion `p` on the positive side.

## Main statements

* `MeasureTheory.Measure.IsRegularlyVaryingAtZero.mem_Icc`: the proportion is in `[0, 1]`.
* `MeasureTheory.Measure.isRegularlyVaryingAtZero_neg_iff`: the image by `y ↦ -y` exchanges `p` and
  `1 - p`.
* `MeasureTheory.Measure.IsRegularlyVaryingAtZero.tendsto_setIntegral_exp_div`: the limit of the
  integrals of the Gaussian functions, for a finite measure and `β > 0`.

## Implementation notes

The definition is adapted from `EValuesResearch/Results/MixtureMeanEstimator/LocalLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {R : ℝ → ℝ} {β p : ℝ}

/-- The measure `μ` on `ℝ` is **regularly varying at `0`**, with the scale function `R`, the index
`β` and the proportion `p` on the positive side: `R` is regularly varying of index `β` at `0⁺`, and
as `x → 0⁺` the mass of `(0, x]` is equivalent to `p * R x` and the mass of `[-x, 0)` to
`(1 - p) * R x`. If `p` or `1 - p` is `0`, the corresponding mass is `o(R x)`. The mass of `{0}`
plays no role. The definition is meant for measures that are finite on bounded sets, since the
masses are taken in `ℝ`. -/
structure IsRegularlyVaryingAtZero (μ : Measure ℝ) (R : ℝ → ℝ) (β p : ℝ) : Prop where
  /-- The scale function is regularly varying at `0⁺`. -/
  isRegularlyVarying : Asymptotics.IsRegularlyVarying R β (𝓝[>] 0)
  /-- The mass of `(0, x]` is equivalent to `p * R x`. -/
  tendsto_measureReal_Ioc_div : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) (𝓝[>] 0) (𝓝 p)
  /-- The mass of `[-x, 0)` is equivalent to `(1 - p) * R x`. -/
  tendsto_measureReal_Ico_div : Tendsto (fun x ↦ μ.real (Ico (-x) 0) / R x) (𝓝[>] 0) (𝓝 (1 - p))

/-- The proportion on the positive side is in `[0, 1]`. -/
lemma IsRegularlyVaryingAtZero.mem_Icc (h : μ.IsRegularlyVaryingAtZero R β p) : p ∈ Icc 0 1 := by
  refine ⟨ge_of_tendsto h.tendsto_measureReal_Ioc_div ?_,
    sub_nonneg.1 (ge_of_tendsto h.tendsto_measureReal_Ico_div ?_)⟩ <;>
  · filter_upwards [h.isRegularlyVarying.eventually_pos] with x hx using by positivity

/-- The image by `y ↦ -y` of a measure that is regularly varying at `0`: the proportions of the two
sides are exchanged. -/
lemma IsRegularlyVaryingAtZero.neg (h : μ.IsRegularlyVaryingAtZero R β p) :
    μ.neg.IsRegularlyVaryingAtZero R β (1 - p) where
  isRegularlyVarying := h.isRegularlyVarying
  tendsto_measureReal_Ioc_div := by
    simpa [measureReal_def, neg_apply] using h.tendsto_measureReal_Ico_div
  tendsto_measureReal_Ico_div := by
    simpa [measureReal_def, neg_apply] using h.tendsto_measureReal_Ioc_div

/-- The image of `μ` by `y ↦ -y` is regularly varying at `0` with the proportion `p` exactly when
`μ` is with the proportion `1 - p`. -/
@[simp]
lemma isRegularlyVaryingAtZero_neg_iff :
    μ.neg.IsRegularlyVaryingAtZero R β p ↔ μ.IsRegularlyVaryingAtZero R β (1 - p) :=
  ⟨fun h ↦ by simpa only [Measure.neg_neg] using h.neg,
    fun h ↦ by simpa only [sub_sub_cancel] using h.neg⟩

/-- **The integrals of the Gaussian functions for a measure that is regularly varying at `0`.** Let
`μ` be a finite measure on `ℝ`, regularly varying at `0` with the scale function `R`, the index
`β > 0` and the proportion `p` on the positive side. For `c > 0`, the integral over `y ≠ 0` of
`exp (a (y / x) - c (y / x)²)`, divided by `R x`, tends as `x → 0⁺` to `β` times
`p ∫_0^∞ exp (a s - c s²) s ^ (β - 1) ds + (1 - p) ∫_0^∞ exp (-a s - c s²) s ^ (β - 1) ds`. -/
theorem IsRegularlyVaryingAtZero.tendsto_setIntegral_exp_div [IsFiniteMeasure μ]
    (h : μ.IsRegularlyVaryingAtZero R β p) (hβ : 0 < β) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ (∫ y in {0}ᶜ, Real.exp (a * (y / x) - c * (y / x) ^ 2) ∂μ) / R x) (𝓝[>] 0)
      (𝓝 (β * (p * (∫ s in Ioi 0, Real.exp (a * s - c * s ^ 2) * s ^ (β - 1)) +
        (1 - p) * ∫ s in Ioi 0, Real.exp (-a * s - c * s ^ 2) * s ^ (β - 1)))) := by
  have hside {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℝ} (h : ν.IsRegularlyVaryingAtZero R β q)
      (a : ℝ) := tendsto_setIntegral_exp_mul_sub_mul_sq_div_nhdsGT_zero (fun _ ↦ measure_ne_top ν _)
    h.isRegularlyVarying hβ h.tendsto_measureReal_Ioc_div
    (isBigO_measureReal_Ioc_rpow 0 le_rfl) a hc
  convert (hside h a).add (hside h.neg (-a)) using 2 with x
  · have hneg : ∫ y in Ioi 0, Real.exp (-a * (y / x) - c * (y / x) ^ 2) ∂μ.neg =
        ∫ y in Iio 0, Real.exp (a * (y / x) - c * (y / x) ^ 2) ∂μ := by
      rw [neg_def, measurableEmbedding_neg.setIntegral_map, neg_preimage, neg_Ioi, neg_zero]
      simp only [neg_div, neg_mul_neg, neg_sq]
    have hint := Real.integrable_exp_mul_sub_mul_sq (μ := μ) (X := fun y ↦ y / x)
      (by fun_prop) a hc
    rw [hneg, ← add_div, ← setIntegral_union _ measurableSet_Iio hint.integrableOn
      hint.integrableOn, union_comm, Iio_union_Ioi]
    exact (Iio_disjoint_Ioi_same).symm
  · ring

end MeasureTheory.Measure
