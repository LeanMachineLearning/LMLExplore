/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# The log-likelihood ratios of the points

For two measures `μ` and `ν`, `singletonLLR μ ν x = log (μ {x} / ν {x})` is the logarithm of the
ratio of the masses of a point `x`. On a countable space it is a version of Mathlib's log-likelihood
ratio `llr μ ν`, for a σ-finite `ν` and `μ ≪ ν`. The function `llr μ ν` depends on the choice of a
density, which is arbitrary at the points of mass zero under `ν`, while `singletonLLR μ ν` is `0` at
the points of mass zero under `μ`. So it can be used at every point: it is bounded at each point by
the relative entropy, and it is continuous in the mass of the point under `ν`.

## Main definitions

* `MeasureTheory.singletonLLR μ ν x`: the log-likelihood ratio `log (μ {x} / ν {x})` of a point.

## Main statements

* `MeasureTheory.llr_ae_eq_singletonLLR`: on a countable space, it is `μ`-almost everywhere equal to
  `llr μ ν`, for a σ-finite `ν` and `μ ≪ ν`.
* `MeasureTheory.singletonLLR_eq_singletonLLR_iff`: for σ-finite measures, the log-likelihood
  ratios of a point charged by `μ`, `ν` and `ν'` are equal if and only if `ν {x} = ν' {x}`.
* `MeasureTheory.llr_ae_eq_llr_iff`: on a countable space, for σ-finite measures with `μ ≪ ν` and
  `μ ≪ ν'`, the functions `llr μ ν` and `llr μ ν'` are `μ`-almost everywhere equal if and only if
  `ν` and `ν'` give the same mass to every point charged by `μ`.
* `MeasureTheory.abs_singletonLLR_le`: for a σ-finite `μ` and a finite `ν` with `μ ≪ ν` and an
  integrable log-likelihood ratio, on a space with measurable singletons,
  `|singletonLLR μ ν x| ≤ (∫ llr μ ν dμ + 2 ν(univ)) / μ {x}`.
* `MeasureTheory.tendsto_singletonLLR`: for a σ-finite `ν`, it is continuous in the mass of the
  point under the second measure, at a point `x` that `ν` charges if `μ` does.

## Implementation notes

This file is adapted from `EValuesResearch/Results/SecondOrderRate/AlphabetLetters.lean` and
`EValuesResearch/Results/SecondOrderRate/AlphabetGaussian.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ ν ν' : Measure α} {x : α}

/-- The **log-likelihood ratio of a point**: the logarithm `log (μ {x} / ν {x})` of the ratio of its
masses under two measures. It is `0` if one of the two masses is `0` or `∞`. -/
noncomputable def singletonLLR (μ ν : Measure α) (x : α) : ℝ :=
  Real.log (μ.real {x} / ν.real {x})

lemma singletonLLR_def (μ ν : Measure α) (x : α) :
    singletonLLR μ ν x = Real.log (μ.real {x} / ν.real {x}) := (rfl)

/-- The log-likelihood ratio of a point of mass `0` under the first measure is `0`. -/
@[simp]
lemma singletonLLR_of_measure_eq_zero (hx : μ {x} = 0) : singletonLLR μ ν x = 0 := by
  simp [singletonLLR_def, measureReal_def, hx]

/-- On a countable space, `singletonLLR μ ν` is `μ`-almost everywhere equal to the log-likelihood
ratio `llr μ ν`, for a σ-finite measure `ν` and a measure `μ ≪ ν`. -/
lemma llr_ae_eq_singletonLLR [Countable α] [SigmaFinite ν] (hμν : μ ≪ ν) :
    llr μ ν =ᵐ[μ] singletonLLR μ ν :=
  ae_iff_of_countable.2 fun x hx ↦
    Measure.llr_eq_log_real_div_real_singleton μ ν x (mt (@hμν {x}) hx) measure_singleton_lt_top.ne

/-- For σ-finite measures `μ`, `ν` and `ν'` that charge a point `x`, the log-likelihood ratios of
`x` under `μ` against `ν` and against `ν'` are equal if and only if `ν` and `ν'` give the same mass
to `x`. -/
lemma singletonLLR_eq_singletonLLR_iff [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ν']
    (hμ : μ {x} ≠ 0) (hν : ν {x} ≠ 0) (hν' : ν' {x} ≠ 0) :
    singletonLLR μ ν x = singletonLLR μ ν' x ↔ ν {x} = ν' {x} := by
  have hpos {ρ : Measure α} [SigmaFinite ρ] (h : ρ {x} ≠ 0) : 0 < ρ.real {x} :=
    ENNReal.toReal_pos h measure_singleton_lt_top.ne
  rw [singletonLLR_def, singletonLLR_def]
  refine (Real.log_injOn_pos.eq_iff (mem_Ioi.2 (div_pos (hpos hμ) (hpos hν)))
    (mem_Ioi.2 (div_pos (hpos hμ) (hpos hν')))).trans ?_
  rw [div_eq_div_iff_comm, div_left_inj₀ (hpos hμ).ne', measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' measure_singleton_lt_top.ne measure_singleton_lt_top.ne]

/-- On a countable space, let `μ`, `ν` and `ν'` be σ-finite measures with `μ ≪ ν` and `μ ≪ ν'`. The
log-likelihood ratios of `μ` against `ν` and against `ν'` are `μ`-almost everywhere equal if and
only if `ν` and `ν'` give the same mass to every point charged by `μ`. -/
lemma llr_ae_eq_llr_iff [Countable α] [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ν']
    (hμν : μ ≪ ν) (hμν' : μ ≪ ν') :
    llr μ ν =ᵐ[μ] llr μ ν' ↔ ∀ x, μ {x} ≠ 0 → ν {x} = ν' {x} := by
  rw [(llr_ae_eq_singletonLLR hμν).congr_left, (llr_ae_eq_singletonLLR hμν').congr_right]
  exact ae_iff_of_countable.trans (forall₂_congr fun x hx ↦
    singletonLLR_eq_singletonLLR_iff hx (mt (@hμν {x}) hx) (mt (@hμν' {x}) hx))

/-- **The log-likelihood ratios of the points are bounded by the relative entropy**: for a
σ-finite measure `μ` and a finite measure `ν` with `μ ≪ ν` and an integrable log-likelihood ratio,
on a space with measurable singletons,
`|singletonLLR μ ν x| ≤ (∫ llr μ ν dμ + 2 ν(univ)) / μ {x}`. At a point of mass zero under `μ`, both
sides are `0`. -/
lemma abs_singletonLLR_le [MeasurableSingletonClass α] [SigmaFinite μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (h_int : Integrable (llr μ ν) μ) (x : α) :
    |singletonLLR μ ν x| ≤ (∫ y, llr μ ν y ∂μ + 2 * ν.real univ) / μ.real {x} := by
  rcases eq_or_ne (μ {x}) 0 with hx | hx
  · simp [measureReal_def, hx]
  have hx' : 0 < μ.real {x} := ENNReal.toReal_pos hx measure_singleton_lt_top.ne
  rw [singletonLLR_def, ← Measure.llr_eq_log_real_div_real_singleton μ ν x (mt (@hμν {x}) hx)
    (measure_ne_top _ _), le_div_iff₀ hx']
  calc |llr μ ν x| * μ.real {x} = ∫ y in {x}, |llr μ ν y| ∂μ := by
        rw [integral_singleton, smul_eq_mul, mul_comm]
    _ ≤ ∫ y, |llr μ ν y| ∂μ :=
        setIntegral_le_integral h_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    _ ≤ _ := integral_abs_llr_le hμν h_int

/-- **Continuity of the log-likelihood ratio of a point** in the second measure: let `μ` be a
measure, `ν` a σ-finite measure and `x` a point that `ν` charges if `μ` does. If the masses of `x`
under measures `νs i` tend to its mass under `ν`, then `singletonLLR μ (νs i) x` tends to
`singletonLLR μ ν x`. -/
lemma tendsto_singletonLLR {ι : Type*} {l : Filter ι} {νs : ι → Measure α} [SigmaFinite ν]
    (hx : μ {x} ≠ 0 → ν {x} ≠ 0) (h : Tendsto (fun i ↦ νs i {x}) l (𝓝 (ν {x}))) :
    Tendsto (fun i ↦ singletonLLR μ (νs i) x) l (𝓝 (singletonLLR μ ν x)) := by
  simp only [singletonLLR_def]
  rcases eq_or_ne (μ.real {x}) 0 with h0 | h0
  · simp only [h0, zero_div, tendsto_const_nhds]
  · have hνx : ν {x} ≠ ∞ := measure_singleton_lt_top.ne
    have hν : ν.real {x} ≠ 0 :=
      (measureReal_ne_zero_iff hνx).2 (hx fun hμ ↦ h0 (by simp [measureReal_def, hμ]))
    exact (tendsto_const_nhds.div (tendsto_measureReal_of_tendsto_measure hνx h) hν).log
      (div_ne_zero h0 hν)

end MeasureTheory
