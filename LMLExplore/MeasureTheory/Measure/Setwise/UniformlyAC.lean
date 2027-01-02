/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.UniformlyAC
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Topology.Metrizable.Basic
import LMLExplore.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lower setwise limits under uniform absolute continuity

Let `μs i` be measures on a measurable space and `μ` a measure. For finite measures on a
pseudo-metrizable space, the weak convergence of the `μs i` to `μ` gives the bounds
`μ V ≤ liminf (μs i V)` for the open sets `V`. This file gives a condition under which the bounds
for the open sets imply the bounds for all the measurable sets.

The topology is that of a pseudo-metrizable space `β` with its Borel σ-algebra, and the bounds are
known for the preimages of its open sets by a measurable map `φ`. Let `ρ` be a measure that
dominates `μ`, such that every measurable set is, up to a `ρ`-null set, the preimage by `φ` of a
measurable set. The condition is local: the space is covered, up to a `μ`-null set, by the preimages
of countably many open sets, of finite `ρ`-measure, on each of which the measures `μs i` are
asymptotically uniformly absolutely continuous with respect to `ρ`. Outside of these preimages, only
the bounds for the open sets are asked of the measures `μs i`.

## Main statements

* `MeasureTheory.measure_le_liminf_of_asymptoticallyUniformlyAC`: under this condition, the bounds
  for the preimages of the open sets imply `μ s ≤ liminf (μs i s)` for every measurable set `s`.

## Implementation notes

Adapted from `EValuesResearch/Results/ExplicitEProcesses/LocallyUAC.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`, where `φ` is the sequence of the cells of a
sequence of finite partitions, and where the measurable sets are approximated by unions of cells
instead of open sets.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {α β ι κ : Type*} {mα : MeasurableSpace α} {μ ρ : Measure α} {μs : ι → Measure α}
  {l : Filter ι} [TopologicalSpace β] [PseudoMetrizableSpace β] {mβ : MeasurableSpace β}
  [BorelSpace β] {φ : α → β}

/-- The case of `MeasureTheory.measure_le_liminf_of_asymptoticallyUniformlyAC` of a measurable set
contained in the preimage of one open set `U`. -/
private lemma measure_le_liminf_of_subset_preimage (hφ : Measurable φ)
    (hgen : mα ≤ eventuallyMeasurableSpace (mβ.comap φ) (ae ρ)) (hμ : μ ≪ ρ)
    (h : ∀ V, IsOpen V → μ (φ ⁻¹' V) ≤ liminf (fun i ↦ μs i (φ ⁻¹' V)) l) {U : Set β}
    (hU : IsOpen U) (hUρ : ρ (φ ⁻¹' U) ≠ ∞)
    (hac : AsymptoticallyUniformlyAC (fun i ↦ (μs i).restrict (φ ⁻¹' U)) l {ρ}) {s : Set α}
    (hs : MeasurableSet s) (hsU : s ⊆ φ ⁻¹' U) : μ s ≤ liminf (fun i ↦ μs i s) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  -- `s` is the preimage of a measurable set `t`, up to a `ρ`-null set
  obtain ⟨t, ht, hst⟩ := measurableSet_eventuallyMeasurableSpace_comap_iff.1 (hgen _ hs)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hacδ⟩ := (asymptoticallyUniformlyAC_restrict_iff (hφ hU.measurableSet)).1 hac ε
    (by exact_mod_cast hε)
  -- an open set `V` that contains `t`, with a small difference in `U`
  have : IsFiniteMeasure (ρ.restrict (φ ⁻¹' U)) := ⟨by simpa using hUρ.lt_top⟩
  obtain ⟨V, htV, hV, -, hVδ⟩ := ht.exists_isOpen_sdiff_lt (μ := (ρ.restrict (φ ⁻¹' U)).map φ)
    (measure_ne_top _ _) hδ.ne'
  rw [Measure.map_apply hφ (hV.measurableSet.diff ht),
    Measure.restrict_apply (hφ (hV.measurableSet.diff ht))] at hVδ
  have hVs : ρ (φ ⁻¹' (V ∩ U) \ s) ≤ δ := by
    refine (measure_mono_ae ?_).trans hVδ.le
    filter_upwards [hst.mem_iff] with x hx hxV
    exact ⟨⟨hxV.1.1, fun hxt ↦ hxV.2 (hx.2 hxt)⟩, hxV.1.2⟩
  calc μ s
  _ ≤ μ (φ ⁻¹' (V ∩ U)) := by
    refine measure_mono_ae ?_
    filter_upwards [hμ.ae_le hst.mem_iff] with x hx hxs
    exact ⟨htV (hx.1 hxs), hsU hxs⟩
  _ ≤ liminf (fun i ↦ μs i (φ ⁻¹' (V ∩ U))) l := h _ (hV.inter hU)
  _ ≤ liminf (fun i ↦ μs i s + ε) l := by
    refine liminf_le_liminf (hacδ.mono fun i hi ↦ ?_)
    calc μs i (φ ⁻¹' (V ∩ U))
    _ ≤ μs i s + μs i (φ ⁻¹' (V ∩ U) \ s) := tsub_le_iff_left.1 le_measure_sdiff
    _ ≤ μs i s + ε := by
      gcongr
      exact hi _ (sdiff_subset.trans (preimage_mono inter_subset_right))
        ((hφ (hV.inter hU).measurableSet).diff hs) (by simpa using hVs)
  _ = liminf (fun i ↦ μs i s) l + ε :=
    liminf_add_const l _ _ (by isBoundedDefault) (by isBoundedDefault)

/-- **Bounds on open sets extend to measurable sets under local uniform absolute continuity.** Let
`φ` be a measurable map to a pseudo-metrizable space with its Borel σ-algebra, and `μ ≪ ρ` measures
such that every measurable set is equal, up to a `ρ`-null set, to the preimage by `φ` of a
measurable set. Let `μs i` be measures with `μ (φ ⁻¹' V) ≤ liminf (μs i (φ ⁻¹' V))` along a filter
for every open set `V`. Suppose that countably many open sets `U n` have preimages of finite
`ρ`-measure that cover the space up to a `μ`-null set, and that, for every `n`, the restrictions of
the `μs i` to the preimage of `U n` are asymptotically uniformly absolutely continuous with respect
to `ρ`. Then `μ s ≤ liminf (μs i s)` for every measurable set `s`. -/
theorem measure_le_liminf_of_asymptoticallyUniformlyAC [Countable κ] (hφ : Measurable φ)
    (hgen : mα ≤ eventuallyMeasurableSpace (mβ.comap φ) (ae ρ)) (hμ : μ ≪ ρ)
    (h : ∀ V, IsOpen V → μ (φ ⁻¹' V) ≤ liminf (fun i ↦ μs i (φ ⁻¹' V)) l) {U : κ → Set β}
    (hU : ∀ n, IsOpen (U n)) (hUρ : ∀ n, ρ (φ ⁻¹' U n) ≠ ∞) (hUμ : μ (⋃ n, φ ⁻¹' U n)ᶜ = 0)
    (hac : ∀ n, AsymptoticallyUniformlyAC (fun i ↦ (μs i).restrict (φ ⁻¹' U n)) l {ρ}) {s : Set α}
    (hs : MeasurableSet s) : μ s ≤ liminf (fun i ↦ μs i s) l := by
  -- `s` is exhausted by its intersections with the preimages of the finite unions of the `U n`
  have hdir : Directed (· ⊆ ·) fun t : Finset κ ↦ s ∩ φ ⁻¹' ⋃ n ∈ t, U n :=
    Monotone.directed_le fun t t' htt' ↦
      inter_subset_inter_right s (preimage_mono (biUnion_subset_biUnion_left htt'))
  calc μ s
  _ = μ (s ∩ ⋃ n, φ ⁻¹' U n) := (measure_inter_conull hUμ).symm
  _ ≤ μ (⋃ t : Finset κ, s ∩ φ ⁻¹' ⋃ n ∈ t, U n) := by
    refine measure_mono fun x ⟨hxs, hx⟩ ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨{n}, hxs, by simpa using hn⟩
  _ = ⨆ t : Finset κ, μ (s ∩ φ ⁻¹' ⋃ n ∈ t, U n) := hdir.measure_iUnion
  _ ≤ liminf (fun i ↦ μs i s) l := by
    refine iSup_le fun t ↦ ?_
    have hUt : IsOpen (⋃ n ∈ t, U n) := isOpen_biUnion fun n _ ↦ hU n
    refine (measure_le_liminf_of_subset_preimage hφ hgen hμ h hUt ?_ ?_
      (hs.inter (hφ hUt.measurableSet)) inter_subset_right).trans
      (liminf_le_liminf (.of_forall fun i ↦ measure_mono inter_subset_left))
    · rw [preimage_iUnion₂]
      exact (measure_biUnion_lt_top t.finite_toSet fun n _ ↦ (hUρ n).lt_top).ne
    · simp only [preimage_iUnion₂]
      exact .restrict_biUnion t fun n _ ↦ hac n

end MeasureTheory
