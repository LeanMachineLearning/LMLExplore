/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import LMLExplore.MeasureTheory.Integral.Scheffe
import LMLExplore.MeasureTheory.Measure.Singletons
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Convergence in total variation on countable spaces

On a countable space with measurable singletons, measures converge in total variation to a finite
measure as soon as the masses of the points and the total masses converge. On a finite space the
convergence of the masses of the points is enough, and Tau Ceti has this case
(`MeasureTheory.tendsto_tvDist_of_tendsto_measureReal_singleton`). On an infinite one, the
convergence of the total masses says that no mass escapes.

## Main statements

* `MeasureTheory.tendsto_etvDist_of_tendsto_measure_singleton`: on a countable space with measurable
  singletons, along a countably generated filter, if the masses of the points and the total masses
  tend to those of a finite measure, then the measures tend to it in total variation.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α ι : Type*} {mα : MeasurableSpace α} [Countable α] [MeasurableSingletonClass α]

/-- **Scheffé's lemma on a countable space.** On a countable space with measurable singletons, if
the masses `μs i {x}` of every point `x` tend to `μ {x}` along a countably generated filter, and the
total masses `μs i univ` tend to that of the finite measure `μ`, then `μs i` tends to `μ` in total
variation. -/
theorem tendsto_etvDist_of_tendsto_measure_singleton {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → Measure α} {μ : Measure α} [IsFiniteMeasure μ]
    (h : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x})))
    (huniv : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ))) :
    Tendsto (fun i ↦ etvDist (μs i) μ) l (𝓝 0) := by
  have hsum (ν : Measure α) : ∫⁻ x, ν {x} ∂Measure.count = ν univ := by
    rw [lintegral_count, Measure.tsum_measure_singleton]
  -- the masses of the points are the densities with respect to the counting measure
  have hlim := tendsto_eLpNorm_toReal_sub_toReal_of_tendsto_lintegral (μ := Measure.count)
    (f := fun i x ↦ μs i {x}) (g := fun x ↦ μ {x}) (fun _ ↦ .of_discrete) .of_discrete
    (by simp [hsum]) (.of_forall h) (by simpa only [hsum] using huniv)
  refine hlim.congr' ?_
  filter_upwards [huniv.eventually_lt_const (measure_lt_top μ univ)] with i hi
  have : IsFiniteMeasure (μs i) := ⟨hi⟩
  rw [etvDist_eq_tsum_enorm_singleton,
    eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
  simp only [measureReal_def]

end MeasureTheory
