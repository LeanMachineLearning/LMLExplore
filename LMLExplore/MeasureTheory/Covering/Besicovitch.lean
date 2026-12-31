/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Density points of a set of tuples, for products of laws on small balls

Let `μ` be a measure on a metric space `X`, finite on compact sets, and `A` a measurable set of
`n`-tuples of points of `X`. By Lebesgue's density theorem in `X ^ n`, for almost every tuple
`y ∈ A` the balls of center `y` and small radius are almost filled by `A`. A ball of `X ^ n` for the
supremum distance is the product of the balls of centers `y i`, so this is a statement on the
product of the uniform laws on these balls. It extends to all the laws `R (y i)` that are at most a
constant times the uniform laws on the balls, for instance to laws with smooth densities: their
product gives to the complement of `A` a mass that tends to `0`.

## Main statements

* `MeasureTheory.ae_tendsto_measure_pi_compl_of_le_smul_cond`: for almost every `y ∈ A`, the
  products of laws `R (y i)` that are at most `C` times the uniform laws on the balls of center
  `y i` and radius `ρ` give to `Aᶜ` a mass that tends to `0` with `ρ`.

## Implementation notes

The statement is adapted from `pi_withDensity_le_mul_div` and
`ae_tendsto_volume_compl_cell_inter_closedBall_div` in
`EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, for laws on `ℝ` with densities at most `1 / ρ` on intervals of radius `ρ`.
-/

public section

open Filter Metric ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- **Density points of a set of tuples.** Let `μ` be a measure on a proper metric space, finite on
compact sets, and `A` a measurable set of tuples indexed by a finite type `ι`. For every point `x`,
let `R x b` be measures that are at most `C • μ[|closedBall x (ρ b)]`, with a finite constant `C`
and radii `ρ b > 0` that tend to `0`. Then, for almost every tuple `y ∈ A`, the mass of `Aᶜ` under
the product of the `R (y i) b` tends to `0`. The space of tuples must have the Besicovitch covering
property, which holds if the metric space is a finite-dimensional real normed space. -/
theorem ae_tendsto_measure_pi_compl_of_le_smul_cond {ι X β : Type*} [Fintype ι] [MetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering (ι → X)]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {l : Filter β} {ρ : β → ℝ}
    (hρ : Tendsto ρ l (𝓝[>] 0)) {C : ℝ≥0∞} (hC : C ≠ ∞) {R : X → β → Measure X}
    (hR : ∀ x b, R x b ≤ C • μ[|closedBall x (ρ b)]) {A : Set (ι → X)} (hA : MeasurableSet A) :
    ∀ᵐ y ∂Measure.pi fun _ : ι ↦ μ, y ∈ A →
      Tendsto (fun b ↦ Measure.pi (fun i ↦ R (y i) b) Aᶜ) l (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (Measure.pi fun _ : ι ↦ μ) hA.compl] with y hy hyA
  rw [indicator_of_notMem (by simpa using hyA)] at hy
  have h := ENNReal.Tendsto.const_mul (a := C ^ Fintype.card ι) (hy.comp hρ)
    (.inr (ENNReal.pow_ne_top hC))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hρ.eventually self_mem_nhdsWithin] with b hb
  calc Measure.pi (fun i ↦ R (y i) b) Aᶜ
  _ ≤ Measure.pi (fun i ↦ C • μ[|closedBall (y i) (ρ b)]) Aᶜ :=
    Measure.pi_mono (fun i ↦ hR (y i) b) _
  _ = C ^ Fintype.card ι * (Measure.pi fun _ : ι ↦ μ)[|closedBall y (ρ b)] Aᶜ := by
    rw [Measure.pi_smul_of_ne_top fun _ ↦ hC, Measure.pi_cond fun _ ↦ measure_closedBall_lt_top.ne,
      ← closedBall_pi y (mem_Ioi.1 hb).le]
    simp
  _ = _ := by
    rw [cond_apply measurableSet_closedBall, inter_comm, ← ENNReal.div_eq_inv_mul]
    simp only [Function.comp_apply]

end MeasureTheory
