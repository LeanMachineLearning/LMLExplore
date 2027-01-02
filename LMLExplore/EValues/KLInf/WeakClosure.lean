/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Null.WeakClosure
import LMLExplore.EValues.KLInf.Finite
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Countable
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Limit
import LMLExplore.Topology.Semicontinuity.Compact

/-!
# The smallest relative entropy to the weak closure of a null on a compact space

Let `𝓨` be a compact Hausdorff space with its Borel σ-algebra, such as a product of finite discrete
spaces, and `S` a nonempty set of measures on `𝓨` of mass at most `c < ∞`. Along a continuous map
`g` from `𝓨` to a finite discrete space, that is, a finite partition of `𝓨` in clopen cells, the
smallest relative entropy from a finite measure to the images of the members of `S` is the one to
the images of the members of the weak closure of `S`, and it is attained there: the weak closure is
compact, and the masses of the cells are weakly continuous.

Let `g n` be a sequence of such maps, whose σ-algebras increase and generate the σ-algebra of `𝓨`.
The relative entropies between the images by `g n` of two finite measures increase to the relative
entropy between the measures. By compactness, the supremum over `n` of the smallest relative
entropies to the images of `S` by `g n` is the smallest relative entropy to the weak closure of `S`,
and it is attained. It can be less than the smallest relative entropy to `S`.

## Main statements

* `ProbabilityTheory.isLeast_klIntegral_map_weakClosure`: for a continuous map `g` from `𝓨` to a
  finite discrete space and a finite measure `μ` on this space, `klInf μ (mapNull g S)` is the
  smallest divergence `klIntegral μ (R.map g)`, for `R` in the weak closure of `S`.
* `ProbabilityTheory.isLeast_klIntegral_weakClosure`: for continuous maps `g n` from `𝓨` to finite
  discrete spaces whose σ-algebras increase and generate that of `𝓨`, and a finite measure `μ` on
  `𝓨`, `⨆ n, klInf (μ.map (g n)) (mapNull (g n) S)` is the smallest divergence `klIntegral μ R`, for
  `R` in the weak closure of `S`.

## Implementation notes

Adapted from `EValuesResearch/Results/ExplicitEProcesses/Refining.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the space is the product of the sets of
cells of a sequence of finite partitions, the measures are probability measures, and the minimizer
is the limit of a subsequence of almost optimal members of the null.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71, *Explicit e-processes at the bipolar rate: finite partitions*, Section 5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} [TopologicalSpace 𝓨] [BorelSpace 𝓨] [CompactSpace 𝓨]
  [T2Space 𝓨] {S : Set (Measure 𝓨)} {c : ℝ≥0∞}

/-- **The smallest relative entropy between images in a finite space is attained at the weak
closure.** Let `𝓨` be a compact Hausdorff space with its Borel σ-algebra, `g` a continuous map from
`𝓨` to a finite discrete space, and `S` a nonempty set of measures on `𝓨` of mass at most `c < ∞`.
For a finite measure `μ` on the finite space, `klInf μ (mapNull g S)` is the least value of
`klIntegral μ (R.map g)` for `R` in the weak closure of `S`. -/
theorem isLeast_klIntegral_map_weakClosure {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [TopologicalSpace α] [DiscreteTopology α] (μ : Measure α)
    [IsFiniteMeasure μ] (hc : c ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ c) (hS_ne : S.Nonempty) {g : 𝓨 → α}
    (hg : Continuous g) :
    IsLeast ((fun R ↦ klIntegral μ (R.map g)) '' weakClosure S) (klInf μ (mapNull g S)) := by
  have hle {R : Measure 𝓨} (hR : R ∈ weakClosure S) :
      klInf μ (mapNull g S) ≤ klIntegral μ (R.map g) := by
    rw [← klInf_pointwiseClosure_of_finite hc fun P hP ↦ ?_]
    · exact klInf_le_klIntegral (map_mem_pointwiseClosure_of_mem_weakClosure hg hR)
    · obtain ⟨P, hPS, rfl⟩ := mem_mapNull.1 hP
      rw [Measure.map_apply hg.measurable .univ]
      exact hS P hPS
  have hmem {P : Measure 𝓨} (hP : P ∈ S) : P ∈ weakClosure S :=
    subset_weakClosure (fun P hP ↦ ⟨(hS P hP).trans_lt hc.lt_top⟩) hP
  have hfin {P : Measure 𝓨} (hP : P ∈ S) : IsFiniteMeasure P :=
    isFiniteMeasure_of_mem_weakClosure (hmem hP)
  -- the divergence is weakly continuous on the weak closure, which is compact
  obtain ⟨P, hP⟩ := hS_ne
  obtain ⟨R, hR, hRmin⟩ := (isCompact_setOfPred_mem_weakClosure hc hS).exists_isMinOn
    ⟨⟨P, hfin hP⟩, hmem hP⟩ (continuous_klIntegral_map_right μ hg).continuousOn
  refine ⟨⟨R, hR, (le_klInf_iff.2 fun _ hμ ↦ ?_).antisymm (hle hR)⟩,
    forall_mem_image.2 fun R hR ↦ hle hR⟩
  obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hμ
  exact hRmin (a := ⟨P, hfin hP⟩) (hmem hP)

/-- **The smallest relative entropy to the weak closure, through finite partitions.** Let `𝓨` be a
compact Hausdorff space with its Borel σ-algebra, and `g n` continuous maps from `𝓨` to finite
discrete spaces, whose σ-algebras increase and generate the σ-algebra of `𝓨`. Let `S` be a nonempty
set of measures on `𝓨` of mass at most `c < ∞`. For a finite measure `μ` on `𝓨`, the supremum over
`n` of the smallest relative entropies `klInf (μ.map (g n)) (mapNull (g n) S)` is the least value of
`klIntegral μ R` for `R` in the weak closure of `S`. -/
theorem isLeast_klIntegral_weakClosure {α : ℕ → Type*} [∀ n, Finite (α n)]
    [mα : ∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSingletonClass (α n)]
    [∀ n, TopologicalSpace (α n)] [∀ n, DiscreteTopology (α n)] (μ : Measure 𝓨) [IsFiniteMeasure μ]
    (hc : c ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ c) (hS_ne : S.Nonempty) {g : ∀ n, 𝓨 → α n}
    (hg : ∀ n, Continuous (g n)) (h_mono : Monotone fun n ↦ (mα n).comap (g n))
    (h_sup : ⨆ n, (mα n).comap (g n) = m𝓨) :
    IsLeast (klIntegral μ '' weakClosure S) (⨆ n, klInf (μ.map (g n)) (mapNull (g n) S)) := by
  have hle (n : ℕ) := isLeast_klIntegral_map_weakClosure (μ.map (g n)) hc hS hS_ne (hg n)
  -- the divergences between the images by `g n` increase to the divergence
  have hsup {R : Measure 𝓨} (hR : R ∈ weakClosure S) :
      klIntegral μ R = ⨆ n, klIntegral (μ.map (g n)) (R.map (g n)) :=
    have := isFiniteMeasure_of_mem_weakClosure hR
    klIntegral_eq_iSup_map (fun n ↦ (hg n).measurable) h_mono h_sup
  let F (n : ℕ) (R : FiniteMeasure 𝓨) : EReal :=
    klIntegral (μ.map (g n)) ((R : Measure 𝓨).map (g n))
  have hF_mono : Monotone F := fun i j hij R ↦
    klIntegral_map_le_klIntegral_map_of_factorsThrough (hg j).measurable
      ((measurable_iff_comap_le.2 (h_mono hij)).factorsThrough)
  have hF (n : ℕ) : LowerSemicontinuous (F n) :=
    (continuous_klIntegral_map_right _ (hg n)).lowerSemicontinuous
  -- they are all at most the supremum at a common member of the weak closure, by compactness
  obtain ⟨R, hR, hRF⟩ := (isCompact_setOfPred_mem_weakClosure hc
    hS).exists_mem_forall_le_of_directed (fun n ↦ (hF n).lowerSemicontinuousOn _)
      hF_mono.directed_le (c := ⨆ n, klInf (μ.map (g n)) (mapNull (g n) S)) fun n ↦ by
    obtain ⟨R, hR, hRn⟩ := (hle n).1
    exact ⟨⟨R, isFiniteMeasure_of_mem_weakClosure hR⟩, hR, hRn.trans_le (le_iSup_of_le n le_rfl)⟩
  have hlower {R : Measure 𝓨} (hR : R ∈ weakClosure S) :
      ⨆ n, klInf (μ.map (g n)) (mapNull (g n) S) ≤ klIntegral μ R :=
    (iSup_mono fun n ↦ (hle n).2 (mem_image_of_mem _ hR)).trans_eq (hsup hR).symm
  exact ⟨⟨R, hR, ((hsup hR).trans_le (iSup_le hRF)).antisymm (hlower hR)⟩,
    forall_mem_image.2 fun R hR ↦ hlower hR⟩

end ProbabilityTheory
