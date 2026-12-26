/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Regular
import LMLExplore.MeasureTheory.Measure.Regular

/-!
# Comparison of finite measures with bounded continuous functions

Let `X` be a topological space in which the indicators of the closed sets are limits of bounded
continuous functions from above (`HasOuterApproxClosed`), for example a pseudo-metrizable space. The
open sets of `X` are then countable unions of closed sets, so that every measure gives to an open
set the supremum of the measures of its closed subsets, and a finite Borel measure on `X` is weakly
regular. A measure is at most a finite Borel measure as soon as it gives smaller integrals to the
continuous functions with values in `[0, 1]`. Mathlib's
`MeasureTheory.ext_of_forall_lintegral_eq_of_IsFiniteMeasure` is the statement with equalities.

## Main statements

* `MeasureTheory.Measure.InnerRegularWRT.of_hasOuterApproxClosed`: every measure is inner regular on
  the open sets, with respect to the closed sets.
* `MeasureTheory.Measure.WeaklyRegular.of_hasOuterApproxClosed`: a finite Borel measure is weakly
  regular.
* `MeasureTheory.Measure.le_of_forall_lintegral_le`: if every continuous function with values in
  `[0, 1]` has an integral under `μ` at most its integral under a finite `ν`, then `μ ≤ ν`.

## Implementation notes

Mathlib has the two statements on regularity for a pseudo-metrizable space, as
`MeasureTheory.Measure.InnerRegularWRT.of_pseudoMetrizableSpace` and
`MeasureTheory.Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure`.

`MeasureTheory.Measure.le_of_forall_lintegral_le` is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/HasOuterApproxClosed.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for two finite measures on a
pseudo-metrizable space.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [HasOuterApproxClosed X] {mX : MeasurableSpace X}

/-- In a space in which the indicators of the closed sets are limits of bounded continuous functions
from above, every measure gives to an open set the supremum of the measures of its closed
subsets. -/
theorem InnerRegularWRT.of_hasOuterApproxClosed (μ : Measure X) :
    InnerRegularWRT μ IsClosed IsOpen := by
  intro U hU r hr
  -- `U` is the union of the closed sets on which a function of the sequence that approximates the
  -- indicator of its complement is at most `1 / 2`
  let f : ℕ → X →ᵇ ℝ≥0 := hU.isClosed_compl.apprSeq
  let F : ℕ → Set X := fun n ↦ {x | f n x ≤ 1 / 2}
  have hF (n : ℕ) : IsClosed (F n) := isClosed_le (f n).continuous continuous_const
  have hFU (n : ℕ) : F n ⊆ U := by
    intro x hx
    by_contra hxU
    have h : f n x = 1 := HasOuterApproxClosed.apprSeq_apply_eq_one hU.isClosed_compl n hxU
    rw [Set.mem_ofPred_eq, h] at hx
    exact absurd hx (by norm_num)
  have hUF : U = ⋃ n, F n := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset hFU)
    have h := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hU.isClosed_compl) x
    rw [indicator_of_notMem (notMem_compl_iff.2 hx)] at h
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
    exact mem_iUnion.2 ⟨n, hn.le⟩
  rw [hUF, measure_iUnion_eq_iSup_accumulate] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hr
  exact ⟨accumulate F n, accumulate_subset_iUnion n |>.trans (iUnion_subset hFU),
    (finite_Iic n).isClosed_biUnion fun k _ ↦ hF k, hn⟩

/-- In a space in which the indicators of the closed sets are limits of bounded continuous functions
from above, a finite Borel measure is weakly regular. -/
theorem WeaklyRegular.of_hasOuterApproxClosed [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.WeaklyRegular :=
  (InnerRegularWRT.of_hasOuterApproxClosed μ).weaklyRegular_of_finite μ

/-- **Comparison of measures with bounded continuous functions.** Let `X` be a space in which the
indicators of the closed sets are limits of bounded continuous functions from above, with its Borel
σ-algebra. If the integral under `μ` of every continuous function with values in `[0, 1]` is at most
its integral under a finite measure `ν`, then `μ ≤ ν`. -/
theorem le_of_forall_lintegral_le [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure ν]
    (h : ∀ f : X →ᵇ ℝ≥0, (∀ x, f x ≤ 1) → ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν) : μ ≤ ν := by
  have := WeaklyRegular.of_hasOuterApproxClosed ν
  refine le_of_forall_isOpen_le fun U hU ↦ ?_
  rw [(InnerRegularWRT.of_hasOuterApproxClosed μ).measure_eq_iSup hU]
  refine iSup₂_le fun F hFU ↦ iSup_le fun hF ↦ le_trans ?_ (measure_mono hFU)
  exact ge_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν) fun n ↦
    (HasOuterApproxClosed.measure_le_lintegral hF μ n).trans
      (h _ (HasOuterApproxClosed.apprSeq_apply_le_one hF n))

end MeasureTheory.Measure
