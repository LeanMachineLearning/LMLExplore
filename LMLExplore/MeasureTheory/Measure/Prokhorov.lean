/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactness of the probability measures carried by a compact set

On a Hausdorff space with its Borel σ-algebra, the probability measures carried by a compact set
form a compact set for the topology of convergence in distribution. This is the special case of
Mathlib's Prokhorov theorem, `isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le`,
in which one compact set carries all the mass, and the analogue for probability measures of
Mathlib's `isCompact_setOfPred_finiteMeasure_le_of_isCompact`.

Since this set is compact, probability measures carried by one compact set have a limit law along
every ultrafilter, for the integrals of the bounded continuous functions. This applies to finitely
supported probability measures on a compact space.

## Main statements

* `MeasureTheory.ProbabilityMeasure.isCompact_setOfPred_ae_mem`: the probability measures carried
  by a compact set form a compact set.
* `MeasureTheory.exists_isProbabilityMeasure_forall_tendsto_integral_ultrafilter`: the limit law,
  along an ultrafilter, of probability measures carried by a compact set.

## Implementation notes

The compactness statement generalizes the lemma `isCompact_unitIntervalLaws` of
`EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research` from `[0, 1]` to any compact set of a Hausdorff space, with another
proof. The limit along an ultrafilter is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/CompactMixtures.lean` (commit `6db2ef6`) in the
same project, where the measures are finitely supported on a compact metrizable space and the limit
is that of a subsequence.
-/

public section

open Filter
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory

namespace ProbabilityMeasure

/-- The probability measures carried by a compact set `K` of a Hausdorff space, with its Borel
σ-algebra, form a compact set for the topology of convergence in distribution. -/
theorem isCompact_setOfPred_ae_mem {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : IsCompact K) :
    IsCompact {P : ProbabilityMeasure E | ∀ᵐ x ∂(P : Measure E), x ∈ K} := by
  convert isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := 0)
    (K := fun _ ↦ K) tendsto_const_nhds (fun _ ↦ hK) (.inr monotone_const) using 3 with P
  simp [ae_iff, null_iff_toMeasure_null, ← Set.compl_def]

end ProbabilityMeasure

/-- **Limits along an ultrafilter of probability measures carried by a compact set.** Let `P i` be
probability measures on a Hausdorff space with its Borel σ-algebra, carried by one compact set `K`
along the ultrafilter `𝒰`: for example, finitely supported probability measures on a compact space,
with `K = univ`. There is a probability measure `μ` carried by `K` such that the integrals of every
bounded continuous real function against `P i` tend to its integral against `μ` along `𝒰`. -/
theorem exists_isProbabilityMeasure_forall_tendsto_integral_ultrafilter {ι E : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hK : IsCompact K) (𝒰 : Ultrafilter ι) {P : ι → Measure E} [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ᶠ i in 𝒰, ∀ᵐ x ∂P i, x ∈ K) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K) ∧
      ∀ f : E →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, f x ∂P i) 𝒰 (𝓝 (∫ x, f x ∂μ)) := by
  -- the ultrafilter of the `P i` converges in the compact set of the laws carried by `K`
  obtain ⟨μ, hμK, hμ⟩ := (ProbabilityMeasure.isCompact_setOfPred_ae_mem hK).ultrafilter_le_nhds'
    (𝒰.map fun i ↦ ⟨P i, inferInstance⟩) (Ultrafilter.mem_map.2 hP)
  exact ⟨μ, inferInstance, hμK, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ⟩

end MeasureTheory
