/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Process.PathLaw.Continuous

/-!
# Maxima of processes with continuous paths

The maximum over a compact set of times of a process with almost surely continuous paths is almost
everywhere measurable, although it is a supremum over uncountably many times.

## Main statements

* `MeasureTheory.aemeasurable_iSup_of_isCompact`: the maximum over a compact set of times is almost
  everywhere measurable.
-/

public section

open Set

namespace MeasureTheory

/-- The maximum over a compact set of times of a process with almost everywhere measurable
coordinates and almost surely continuous paths is almost everywhere measurable. -/
theorem aemeasurable_iSup_of_isCompact {T Ω E : Type*} [TopologicalSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T] [ConditionallyCompleteLinearOrder E]
    [TopologicalSpace E] [OrderTopology E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → E}
    (hX : ∀ t, AEMeasurable (X t) μ) (hcont : ∀ᵐ ω ∂μ, Continuous (X · ω)) {K : Set T}
    (hK : IsCompact K) : AEMeasurable (fun ω ↦ ⨆ t : K, X t ω) μ := by
  obtain ⟨F, hFm, hF⟩ := TauCeti.exists_measurable_continuousMap_ae_eq hX hcont
  have h : Continuous fun w : C(T, E) ↦ ⨆ t : K, w t := by
    simpa only [sSup_image'] using
      hK.continuous_sSup (f := fun (w : C(T, E)) t ↦ w t) (by fun_prop)
  refine (h.measurable.comp hFm).aemeasurable.congr ?_
  filter_upwards [hF] with ω hω
  simp only [Function.comp_apply, hω]

end MeasureTheory
