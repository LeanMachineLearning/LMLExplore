/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# The set where a sequence of functions does not tend to zero

Let `φ k : α → ℝ≥0∞` be measurable functions that are at most `g`, with `∫⁻ g ∂μ` finite. By the
reverse Fatou inequality (Mathlib's `MeasureTheory.limsup_lintegral_le`), the upper limit of their
integrals is at most the integral of `g` over the set `{φ k ↛ 0}` of the points at which the
sequence does not tend to `0`. When the integrals of the `φ k` have a finite sum, this set is null
(`TauCeti.ae_tendsto_zero_of_tsum_lintegral_ne_top`).

The set does not depend on the measure. For functions with values in `[0, 1]`, such as randomized
tests, one event therefore separates the measures for which `∑' k, ∫⁻ φ k` is finite, for which it
is null, from the finite measures for which the integrals do not tend to `0`, for which it has a
positive measure. For the indicators of sets `s k`, this is the first Borel–Cantelli lemma together
with `limsup μ (s k) ≤ μ (limsup s)`.

## Main statements

* `MeasureTheory.limsup_lintegral_le_setLIntegral_not_tendsto`: for measurable `φ k ≤ g` with
  `∫⁻ g ∂μ < ∞`, `limsup ∫⁻ φ k ∂μ ≤ ∫⁻ x in {φ k ↛ 0}, g x ∂μ`.
* `MeasureTheory.exists_measurableSet_measure_eq_zero_and_limsup_lintegral_le`: for measurable
  `φ k ≤ 1`, there is a measurable set `B` with `μ B = 0` for every measure `μ` such that
  `∑' k, ∫⁻ φ k ∂μ` is finite, and `limsup ∫⁻ φ k ∂μ ≤ μ B` for every finite measure `μ`.
* `MeasureTheory.exists_measurableSet_measure_eq_zero_and_liminf_lintegral_le`: when the integrals
  of the `φ k` tend to `0` uniformly over a set `S` of measures, there is a measurable set `B` with
  `μ B = 0` for every `μ ∈ S`, and `liminf ∫⁻ φ k ∂μ ≤ μ B` for every finite measure `μ`.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Integral/Lebesgue/Limsup.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the functions are bounded by `1`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {φ : ℕ → α → ℝ≥0∞}

/-- **The reverse Fatou inequality on the set where the functions do not tend to `0`.** For
measurable functions `φ k` that are almost everywhere at most `g`, with `∫⁻ g ∂μ` finite, the upper
limit of the integrals of the `φ k` is at most the integral of `g` over the set of the points `x` at
which `φ k x` does not tend to `0`. -/
theorem limsup_lintegral_le_setLIntegral_not_tendsto {μ : Measure α} (g : α → ℝ≥0∞)
    (hφ : ∀ k, Measurable (φ k)) (hφg : ∀ k, φ k ≤ᵐ[μ] g) (hg : ∫⁻ x, g x ∂μ ≠ ∞) :
    limsup (fun k ↦ ∫⁻ x, φ k x ∂μ) atTop ≤
      ∫⁻ x in {x | ¬ Tendsto (fun k ↦ φ k x) atTop (𝓝 0)}, g x ∂μ := by
  calc limsup (fun k ↦ ∫⁻ x, φ k x ∂μ) atTop
  _ ≤ ∫⁻ x, limsup (fun k ↦ φ k x) atTop ∂μ := limsup_lintegral_le g hφ hφg hg
  _ ≤ ∫⁻ x, {x | ¬ Tendsto (fun k ↦ φ k x) atTop (𝓝 0)}.indicator g x ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_all_iff.2 hφg] with x hx
    by_cases h : Tendsto (fun k ↦ φ k x) atTop (𝓝 0)
    · simp [h.limsup_eq]
    · rw [Set.indicator_of_mem (by simpa using h)]
      exact limsup_le_of_le (by isBoundedDefault) (.of_forall hx)
  _ ≤ ∫⁻ x in {x | ¬ Tendsto (fun k ↦ φ k x) atTop (𝓝 0)}, g x ∂μ := lintegral_indicator_le g _

/-- **One event for all measures.** For measurable functions `φ k` with values in `[0, 1]`, there is
a measurable set `B` that is null for every measure for which the integrals of the `φ k` have a
finite sum, and whose measure is at least the upper limit of the integrals of the `φ k` for every
finite measure. -/
theorem exists_measurableSet_measure_eq_zero_and_limsup_lintegral_le
    (hφ : ∀ k, Measurable (φ k)) (hφ1 : ∀ k, φ k ≤ 1) :
    ∃ B : Set α, MeasurableSet B ∧
      (∀ μ : Measure α, ∑' k, ∫⁻ x, φ k x ∂μ ≠ ∞ → μ B = 0) ∧
      ∀ (μ : Measure α) [IsFiniteMeasure μ], limsup (fun k ↦ ∫⁻ x, φ k x ∂μ) atTop ≤ μ B := by
  refine ⟨{x | ¬ Tendsto (fun k ↦ φ k x) atTop (𝓝 0)}, (measurableSet_tendsto _ hφ).compl,
    fun μ hμ ↦ ?_, fun μ _ ↦ ?_⟩
  · exact ae_iff.1
      (TauCeti.ae_tendsto_zero_of_tsum_lintegral_ne_top (fun k ↦ (hφ k).aemeasurable) hμ)
  · simpa using limsup_lintegral_le_setLIntegral_not_tendsto (μ := μ) 1 hφ
      (fun k ↦ .of_forall (hφ1 k)) (by simp)

/-- **One event for all measures, from integrals that tend to `0` uniformly.** For measurable
functions `φ k` with values in `[0, 1]` whose integrals under every measure of a set `S` are at most
`a k`, with `a k → 0`, there is a measurable set `B` that is null for every measure of `S`, and
whose measure is at least the lower limit of the integrals of the `φ k` for every finite measure. -/
theorem exists_measurableSet_measure_eq_zero_and_liminf_lintegral_le
    (hφ : ∀ k, Measurable (φ k)) (hφ1 : ∀ k, φ k ≤ 1) {S : Set (Measure α)} {a : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 0)) (hS : ∀ k, ∀ μ ∈ S, ∫⁻ x, φ k x ∂μ ≤ a k) :
    ∃ B : Set α, MeasurableSet B ∧ (∀ μ ∈ S, μ B = 0) ∧
      ∀ (μ : Measure α) [IsFiniteMeasure μ], liminf (fun k ↦ ∫⁻ x, φ k x ∂μ) atTop ≤ μ B := by
  -- along a subsequence, the bounds are at most `2⁻¹ ^ j`, which has a finite sum
  obtain ⟨u, hu, hua⟩ := extraction_forall_of_eventually (P := fun j k ↦ a k ≤ 2⁻¹ ^ j)
    fun j ↦ ha.eventually_le_const (ENNReal.pow_pos (by simp) j)
  obtain ⟨B, hB, hB0, hBlim⟩ := exists_measurableSet_measure_eq_zero_and_limsup_lintegral_le
    (fun j ↦ hφ (u j)) fun j ↦ hφ1 (u j)
  refine ⟨B, hB, fun μ hμ ↦ hB0 μ (ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) ?_
    (tsum_le_tsum fun j ↦ (hS (u j) μ hμ).trans (hua j))), fun μ _ ↦ ?_⟩
  · simp [ENNReal.tsum_geometric]
  · calc liminf (fun k ↦ ∫⁻ x, φ k x ∂μ) atTop
    _ ≤ liminf (fun j ↦ ∫⁻ x, φ (u j) x ∂μ) atTop :=
      liminf_le_liminf_of_le (u := fun k ↦ ∫⁻ x, φ k x ∂μ) hu.tendsto_atTop
    _ ≤ limsup (fun j ↦ ∫⁻ x, φ (u j) x ∂μ) atTop := liminf_le_limsup
    _ ≤ μ B := hBlim μ

end MeasureTheory
