/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measures of the closed balls of integer radius, and suprema of norms

In a pseudometric space, the closed balls `closedBall x M`, `M : ℕ`, increase to the whole space,
so every measure gives them a mass tending to the mass of the space: a finite measure gives one of
them a mass more than `μ univ - δ`, for every `δ ≠ 0`, in the form
`μ univ < μ (closedBall x M) + δ` (true also for the zero measure).

For a family `f t` of measurable functions with values in a normed group that is continuous in the
parameter `t` of a separable space, the supremum of the norms `‖f t x‖` is a measurable function of
`x`.

## Main statements

* `MeasureTheory.tendsto_measure_closedBall_nat`: `μ (closedBall x M) → μ univ` as `M → ∞`.
* `MeasureTheory.exists_measure_univ_lt_measure_closedBall_add`: a finite measure gives a mass
  more than `μ univ - δ` to some closed ball `closedBall x M`, `M : ℕ`.
* `MeasureTheory.measurable_ciSup_norm_of_continuous`: the supremum of the norms of a family of
  measurable functions that is continuous in the parameter is measurable.

## Implementation notes

`measurable_ciSup_norm_of_continuous` is adapted from
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Finitary/Completion.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the parameter is in a compact space.
-/

public section

open Set Filter Metric

open scoped ENNReal Topology

namespace MeasureTheory

/-- **The supremum of the norms of a continuous family of measurable functions is measurable.** The
functions `f t` are measurable, with `t ↦ f t x` continuous for every `x` on a separable space of
parameters. At the points `x` where the norms `‖f t x‖` are not bounded, the supremum is `0`. -/
theorem measurable_ciSup_norm_of_continuous {X T E : Type*} [MeasurableSpace X] [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {f : T → X → E} (hfm : ∀ t, Measurable (f t))
    (hf : ∀ x, Continuous fun t ↦ f t x) : Measurable fun x ↦ ⨆ t, ‖f t x‖ := by
  have h : Measurable (⨆ t, fun x ↦ ENNReal.ofReal ‖f t x‖) :=
    measurable_iSup_of_lowerSemicontinuous
      (fun t ↦ (continuous_norm.measurable.comp (hfm t)).ennreal_ofReal) fun x ↦
        (ENNReal.continuous_ofReal.comp (hf x).norm).lowerSemicontinuous
  have h' : (fun x ↦ ⨆ t, ‖f t x‖) =
      fun x ↦ ((⨆ t, fun x ↦ ENNReal.ofReal ‖f t x‖) x).toReal := by
    funext x
    rw [iSup_apply, ENNReal.toReal_iSup fun t ↦ ENNReal.ofReal_ne_top]
    simp
  rw [h']
  exact h.ennreal_toReal

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

/-- The mass of the closed balls `closedBall x M`, `M : ℕ`, tends to the mass of the space. -/
lemma tendsto_measure_closedBall_nat (μ : Measure α) (x : α) :
    Tendsto (fun M : ℕ ↦ μ (closedBall x M)) atTop (𝓝 (μ univ)) := by
  rw [← iUnion_closedBall_nat x]
  exact tendsto_measure_iUnion_atTop fun m n hmn ↦ closedBall_subset_closedBall (by simpa)

/-- A finite measure gives a mass more than `μ univ - δ` to some closed ball `closedBall x M`,
`M : ℕ`, for every `δ ≠ 0`: `μ univ < μ (closedBall x M) + δ`. -/
lemma exists_measure_univ_lt_measure_closedBall_add (μ : Measure α) [IsFiniteMeasure μ] (x : α)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) : ∃ M : ℕ, μ univ < μ (closedBall x M) + δ :=
  (((tendsto_measure_closedBall_nat μ x).add tendsto_const_nhds).eventually
    (lt_mem_nhds (ENNReal.lt_add_right (measure_ne_top μ univ) hδ))).exists

end MeasureTheory
