/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Completion

/-!
# Functions of a map that generates the σ-algebra up to null sets

If a map `g` generates the σ-algebra up to the null sets of a measure, then every almost everywhere
strongly measurable function is almost everywhere a strongly measurable function of `g`. This is the
version up to null sets of Mathlib's `MeasureTheory.StronglyMeasurable.exists_eq_measurable_comp`.

## Main statements

* `MeasureTheory.AEStronglyMeasurable.exists_ae_eq_comp_of_le_eventuallyMeasurableSpace`: the
  factorization, for functions with values in a nonempty completely metrizable space.
-/

public section

namespace MeasureTheory

/-- If every measurable set is equal, up to a `μ`-null set, to the preimage by `g` of a measurable
set, then every almost everywhere strongly measurable function `f`, with values in a nonempty
completely metrizable space, is `μ`-almost everywhere equal to `h ∘ g` for a strongly measurable
function `h`. The map `g` need not be measurable. -/
theorem AEStronglyMeasurable.exists_ae_eq_comp_of_le_eventuallyMeasurableSpace {α β E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} [TopologicalSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] [Nonempty E] {f : α → E} {g : α → β}
    (hf : AEStronglyMeasurable f μ) (hg : mα ≤ eventuallyMeasurableSpace (mβ.comap g) (ae μ)) :
    ∃ h : β → E, StronglyMeasurable h ∧ f =ᵐ[μ] h ∘ g := by
  have hfg : AEStronglyMeasurable[mβ.comap g] f μ :=
    TauCeti.MeasureTheory.aestronglyMeasurable_eventuallyMeasurableSpace_iff.1 (hf.mono hg)
  obtain ⟨h, hh, hfh⟩ := hfg.stronglyMeasurable_mk.exists_eq_measurable_comp
  exact ⟨h, hh, hfg.ae_eq_mk.trans (.of_eq hfh)⟩

end MeasureTheory
