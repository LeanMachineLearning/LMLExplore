/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional expectations and set integrals

Let `m` be a sub-σ-algebra and `f` an integrable real function. If `∫ x in s, f x ∂μ ≤ 0` for
every `m`-measurable set `s`, then the conditional expectation `μ[f | m]` is nonpositive almost
everywhere, and so `∫ x, h x * f x ∂μ ≤ 0` for every nonnegative `m`-measurable weight `h` such that
`h * f` is integrable: the set integrals over `m`-measurable sets are the integrals against
indicators, and the inequality extends to all such weights. If the set integrals vanish, so does
the conditional expectation, and `∫ x, h x * f x ∂μ = 0` for every `m`-measurable `h` with
`h * f` integrable, of either sign. More generally, if `μ[g | m] = 0` for an integrable `g` with
values in a Banach space, then the integral of `B (f x) (g x)` vanishes for every continuous
bilinear map `B` and every `m`-measurable `f` for which it is integrable. With an inner product for
`B`, this says that `g` is orthogonal to these functions `f`.

For an integrable `f` with values in a Banach space and a constant `c`, under a finite measure, the
set integrals of `f - c` over disjoint `m`-measurable sets also bound the distance of `μ[f | m]` to
`c` in `L¹` from below: the sum of their norms is at most `‖μ[f | m] - c‖₁`.

## Main statements

* `LMLExplore.condExp_nonpos_of_forall_setIntegral_nonpos`,
  `LMLExplore.condExp_ae_eq_zero_of_forall_setIntegral_eq_zero`: the conditional expectation is
  nonpositive, or zero, when the set integrals over `m`-measurable sets are.
* `LMLExplore.integral_mul_nonpos_of_forall_setIntegral_nonpos`,
  `LMLExplore.integral_mul_eq_zero_of_forall_setIntegral_eq_zero`: the integrals against
  almost everywhere `m`-measurable weights.
* `LMLExplore.integral_bilin_eq_zero_of_condExp_ae_eq_zero`: `∫ x, B (f x) (g x) ∂μ = 0` for a
  continuous bilinear map `B`, an almost everywhere `m`-measurable `f`, and an integrable `g` with
  zero conditional expectation.
* `LMLExplore.tsum_eNorm_setIntegral_sub_smul_le_eLpNorm_condExp_sub`: the sum of the norms of
  `∫ x in s k, f x ∂μ - μ (s k) • c` over disjoint `m`-measurable sets `s k` is at most the `L¹`
  norm of `μ[f | m] - c`.
-/

public section

open MeasureTheory

namespace LMLExplore

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f h : Ω → ℝ}

/-- If the integral of `f` over every `m`-measurable set is nonpositive, then so is the conditional
expectation of `f` given `m`, almost everywhere. -/
theorem condExp_nonpos_of_forall_setIntegral_nonpos (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) (hfs : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ ≤ 0) :
    μ[f | m] ≤ᵐ[μ] 0 := by
  have h := ae_nonneg_of_forall_setIntegral_nonneg (μ := μ.trim hm) (f := -μ[f | m])
    (integrable_condExp.neg.trim hm stronglyMeasurable_condExp.neg) fun s hs _ ↦ by
      rw [← setIntegral_trim hm stronglyMeasurable_condExp.neg hs, Pi.neg_def, integral_neg,
        setIntegral_condExp hm hf hs, neg_nonneg]
      exact hfs s hs
  filter_upwards [ae_of_ae_trim hm h] with x hx
  simpa using hx

/-- If the integral of `f` over every `m`-measurable set vanishes, then so does the conditional
expectation of `f` given `m`, almost everywhere. -/
theorem condExp_ae_eq_zero_of_forall_setIntegral_eq_zero (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) (hfs : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ = 0) :
    μ[f | m] =ᵐ[μ] 0 :=
  (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ ↦ integrableOn_zero)
    (fun s hs _ ↦ by simp [hfs s hs]) aestronglyMeasurable_zero).symm

/-- If the integral of `f` over every `m`-measurable set is nonpositive, then
`∫ x, h x * f x ∂μ ≤ 0` for every almost everywhere nonnegative and almost everywhere
`m`-measurable `h` such that `h * f` is integrable. -/
theorem integral_mul_nonpos_of_forall_setIntegral_nonpos (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) (hfs : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ ≤ 0)
    (hh : AEStronglyMeasurable[m] h μ) (hh_nonneg : 0 ≤ᵐ[μ] h)
    (hhf : Integrable (fun x ↦ h x * f x) μ) : ∫ x, h x * f x ∂μ ≤ 0 := by
  rw [← integral_condExp hm]
  refine integral_nonpos_of_ae ?_
  filter_upwards [condExp_mul_of_aestronglyMeasurable_left hh hhf hf,
    condExp_nonpos_of_forall_setIntegral_nonpos hm hf hfs, hh_nonneg] with x hx hfx hhx
  simp only [Pi.mul_def] at hx
  rw [hx]
  exact mul_nonpos_of_nonneg_of_nonpos hhx hfx

/-- Let `g`, with values in a Banach space, be an integrable function with `μ[g | m] = 0`. Then
`∫ x, B (f x) (g x) ∂μ = 0` for every continuous bilinear map `B` and every almost everywhere
strongly `m`-measurable `f` such that `x ↦ B (f x) (g x)` is integrable. -/
theorem integral_bilin_eq_zero_of_condExp_ae_eq_zero {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {f : Ω → F} {g : Ω → E}
    (hf : AEStronglyMeasurable[m] f μ) (hfg : Integrable (fun x ↦ B (f x) (g x)) μ)
    (hg : Integrable g μ) (hg_zero : μ[g | m] =ᵐ[μ] 0) : ∫ x, B (f x) (g x) ∂μ = 0 := by
  -- the Bochner integral with values in a space that is not complete is `0`
  by_cases hG : CompleteSpace G; swap
  · exact integral_of_not_completeSpace hG
  rw [← integral_condExp hm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_bilin_of_aestronglyMeasurable_left B hf hfg hg, hg_zero] with x hx hgx
  simp [hx, hgx]

/-- If the integral of `f` over every `m`-measurable set vanishes, then `∫ x, h x * f x ∂μ = 0`
for every almost everywhere `m`-measurable `h` such that `h * f` is integrable. -/
theorem integral_mul_eq_zero_of_forall_setIntegral_eq_zero (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (hf : Integrable f μ)
    (hfs : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ = 0) (hh : AEStronglyMeasurable[m] h μ)
    (hhf : Integrable (fun x ↦ h x * f x) μ) : ∫ x, h x * f x ∂μ = 0 :=
  integral_bilin_eq_zero_of_condExp_ae_eq_zero (ContinuousLinearMap.mul ℝ ℝ) hm hh hhf hf
    (condExp_ae_eq_zero_of_forall_setIntegral_eq_zero hm hf hfs)

/-- The sum of the norms of `∫ x in s k, f x ∂μ - μ (s k) • c`, over any family of pairwise disjoint
`m`-measurable sets `s k`, is at most the `L¹` norm of `μ[f | m] - c`, for an integrable `f` and a
constant `c`. -/
theorem tsum_eNorm_setIntegral_sub_smul_le_eLpNorm_condExp_sub {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {f : Ω → E} (hf : Integrable f μ) (c : E) {s : κ → Set Ω} (hs : ∀ k, MeasurableSet[m] (s k))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    ∑' k, ‖∫ x in s k, f x ∂μ - μ.real (s k) • c‖ₑ ≤ eLpNorm (fun x ↦ (μ[f | m]) x - c) 1 μ := by
  have h (k : κ) : ∫ x in s k, f x ∂μ - μ.real (s k) • c = ∫ x in s k, ((μ[f | m]) x - c) ∂μ := by
    rw [integral_sub integrable_condExp.integrableOn (integrable_const c).integrableOn,
      setIntegral_condExp hm hf (hs k), setIntegral_const]
  -- the integrals of `‖μ[f | m] - c‖` over the sets `s k` are their masses for a measure
  let ν : Measure Ω := μ.withDensity fun x ↦ ‖(μ[f | m]) x - c‖ₑ
  calc ∑' k, ‖∫ x in s k, f x ∂μ - μ.real (s k) • c‖ₑ
  _ ≤ ∑' k, ν (s k) := tsum_le_tsum fun k ↦ by
    rw [h, withDensity_apply _ (hm _ (hs k))]
    exact eNorm_integral_le_lintegral_eNorm _
  _ ≤ ν (⋃ k, s k) := tsum_meas_le_meas_iUnion_of_disjoint ν (fun k ↦ hm _ (hs k)) hd
  _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
  _ ≤ eLpNorm (fun x ↦ (μ[f | m]) x - c) 1 μ := by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact lintegral_eNorm_le_eLpNorm_one

end LMLExplore
