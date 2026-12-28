/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat

/-!
# Occupation measure of a sequence before a random time

Let `X n : Ω → α` be a sequence of random variables and `τ : Ω → WithTop ℕ` a random time, on a
space with a measure `μ`. The occupation measure of `X` before `τ` gives to a set `s` of states the
mean number of the times `n < τ` with `X n ∈ s`. The integral of a function `f ≥ 0` for this measure
is the mean of the sum of the `f (X n)` over the `n < τ`, and its total mass is the mean of `τ`.

For a Markov chain started at `x` and its first return time to `x`, it is Tau Ceti's
`ProbabilityTheory.Kernel.cycleOccupation`
(`ProbabilityTheory.Kernel.cycleOccupation_eq_occupation`, in
`LMLExplore.Probability.MarkovChain.HittingTime`).

## Main definitions

* `MeasureTheory.Measure.occupation`: `μ.occupation X τ`, the occupation measure of `X` before `τ`.

## Main statements

* `MeasureTheory.Measure.occupation_apply`, `MeasureTheory.Measure.occupation_apply_singleton`: the
  sum over `n` of the measures of the events that `X n` is in a measurable set, or at a state, and
  that `n < τ`.
* `MeasureTheory.Measure.occupation_apply_eq_lintegral_encard`: the mean number of visits to a
  measurable set before `τ`.
* `MeasureTheory.Measure.lintegral_occupation`: the integral of a function `f ≥ 0` is the mean of
  the sum of the `f (X n)` over the `n < τ`.
* `MeasureTheory.Measure.occupation_univ`: the total mass is the mean of `τ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]

/-- The **occupation measure** of the sequence `X` before the random time `τ`, under `μ`: the sum
over `n` of the laws of `X n` restricted to the event `n < τ`. For a sequence of measurable
functions and a measurable time, a measurable set `s` has as mass the mean number of the `n < τ`
with `X n ∈ s` (`MeasureTheory.Measure.occupation_apply_eq_lintegral_encard`). -/
noncomputable def occupation (μ : Measure Ω) (X : ℕ → Ω → α) (τ : Ω → WithTop ℕ) : Measure α :=
  Measure.sum fun n : ℕ ↦ (μ.restrict {ω | (n : WithTop ℕ) < τ ω}).map (X n)

/-- The defining formula of the occupation measure. -/
lemma occupation_def (μ : Measure Ω) (X : ℕ → Ω → α) (τ : Ω → WithTop ℕ) :
    μ.occupation X τ = Measure.sum fun n : ℕ ↦ (μ.restrict {ω | (n : WithTop ℕ) < τ ω}).map (X n) :=
  (rfl)

variable {μ : Measure Ω} {X : ℕ → Ω → α} {τ : Ω → WithTop ℕ}

/-- The occupation measure under an s-finite measure is s-finite. -/
instance [SFinite μ] : SFinite (μ.occupation X τ) := by
  rw [occupation_def]
  infer_instance

/-- The mass of a measurable set `s` for the occupation measure before `τ` is the sum over `n` of
the measures of the events `X n ∈ s`, `n < τ`. -/
lemma occupation_apply (hX : ∀ n, AEMeasurable (X n) μ) {s : Set α} (hs : MeasurableSet s) :
    μ.occupation X τ s = ∑' n : ℕ, μ {ω | X n ω ∈ s ∧ (n : WithTop ℕ) < τ ω} := by
  rw [occupation_def, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hX n).restrict hs,
    Measure.restrict_apply₀ ((hX n).restrict.nullMeasurableSet_preimage hs)]
  congr

/-- The mass of a state `x` for the occupation measure before `τ` is the sum over `n` of the
measures of the events `X n = x`, `n < τ`. -/
lemma occupation_apply_singleton [MeasurableSingletonClass α] (hX : ∀ n, AEMeasurable (X n) μ)
    (x : α) : μ.occupation X τ {x} = ∑' n : ℕ, μ {ω | X n ω = x ∧ (n : WithTop ℕ) < τ ω} := by
  simpa using occupation_apply hX (measurableSet_singleton x)

/-- The mass of a measurable set `s` for the occupation measure before `τ` is the mean number of the
times `n < τ` with `X n ∈ s`. -/
theorem occupation_apply_eq_lintegral_encard (hX : ∀ n, Measurable (X n)) (hτ : Measurable τ)
    {s : Set α} (hs : MeasurableSet s) :
    μ.occupation X τ s =
      ∫⁻ ω, ENat.toENNReal {n : ℕ | X n ω ∈ s ∧ (n : WithTop ℕ) < τ ω}.encard ∂μ := by
  rw [occupation_apply (fun n ↦ (hX n).aemeasurable) hs]
  exact (lintegral_encard_setOf_eq_tsum μ fun n ↦
    (hX n hs).inter (measurableSet_lt measurable_const hτ)).symm

/-- The integral of a measurable function `f ≥ 0` for the occupation measure before `τ` is the mean
of the sum of the `f (X n)` over the `n < τ`. -/
lemma lintegral_occupation (hX : ∀ n, AEMeasurable (X n) μ) (hτ : AEMeasurable τ μ) {f : α → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂μ.occupation X τ =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < τ ω}.indicator (fun ω ↦ f (X n ω)) ω ∂μ := by
  have hD (n : ℕ) : NullMeasurableSet {ω | (n : WithTop ℕ) < τ ω} μ :=
    nullMeasurableSet_lt aemeasurable_const hτ
  have hfX (n : ℕ) : AEMeasurable (fun ω ↦ f (X n ω)) μ := hf.comp_aemeasurable (hX n)
  rw [occupation_def, lintegral_sum_measure, lintegral_tsum fun n ↦ (hfX n).indicator₀ (hD n)]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_map' hf.aemeasurable (hX n).restrict, lintegral_indicator₀ (hD n)]

/-- The total mass of the occupation measure before `τ` is the mean of `τ`. -/
@[simp]
lemma occupation_univ (hX : ∀ n, AEMeasurable (X n) μ) (hτ : AEMeasurable τ μ) :
    μ.occupation X τ Set.univ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ := by
  simp [occupation_apply hX .univ, lintegral_toENNReal_eq_tsum_measure_lt hτ]

end MeasureTheory.Measure
