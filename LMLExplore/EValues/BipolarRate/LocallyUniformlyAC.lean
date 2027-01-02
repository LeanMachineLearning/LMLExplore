/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.EProcess.Quantized.Mixture
public import LMLExplore.EValues.Null.WeakClosure
public import LMLExplore.MeasureTheory.Measure.UniformlyAC
public import Mathlib.Order.Fin.Clamp
public import TauCeti.InformationTheory.KullbackLeibler.Projection
import LMLExplore.EValues.BipolarRate.RefiningPartitions
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import LMLExplore.MeasureTheory.Measure.Setwise.UniformlyAC
import LMLExplore.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Nulls for which an explicit mixture over partitions attains the bipolar rate

Let `f k : 𝓧 → ι k`, for `k : ℕ`, be finite measurable partitions of a measurable space `𝓧`, written
as measurable maps to their finite sets of cells, such that `f (k + 1)` refines `f k`, that is,
`(f k).FactorsThrough (f (k + 1))`. For a null `S₁` of probability measures on `𝓧` and nonzero
weights `w k` of sum at most one, the mixture `quantizedMixture w S₁ f` of the quantized e-processes
of the partitions is an explicit e-process for independent observations. At an alternative `Q`, it
grows at least at the rate `⨆ k, cellRate Q S₁ (f k)`, which is at most the bipolar rate, the best
rate of an e-process. This file gives conditions on the null for the equality of the two rates, so
that the mixture attains the bipolar rate [EVR26, Note 71, Sections 5 and 6].

* **Local uniform absolute continuity.** The null is locally uniformly absolutely continuous with
  respect to a measure `ρ` along the partitions, `ProbabilityTheory.LocallyUniformlyAC S₁ ρ f`, when
  every sequence of members of `S₁` has a subsequence and sets `A i`, `i : ℕ`, with the following
  properties. Each `A i` is a union of cells of one of the partitions and has finite `ρ`-measure,
  the `A i` cover the space up to a `ρ`-null set, and the subsequence is asymptotically uniformly
  absolutely continuous with respect to `ρ` on each `A i`. If the partitions generate the σ-algebra
  up to `ρ`-null sets, then the mixture attains the bipolar rate at every `Q ≪ ρ`.
* **Uniform absolute continuity.** If the null is uniformly absolutely continuous with respect to a
  finite measure and the partitions generate the σ-algebra, then the mixture attains the bipolar
  rate at every `Q`.
* **First cases.** The mixture attains the bipolar rate at every `Q` for a finite null, if the
  partitions generate the σ-algebra, and for every null on a countable space, if every point is
  alone in its cell for some `k`. For an injective enumeration `e : 𝓧 → ℕ` of a countable space, the
  cells of the partition `fun x ↦ Fin.clamp (e x) k` are the points `x` with `e x < k`, one by one,
  and the set of the other points.

The sets `A i` can depend on the sequence, and nothing is asked of the null outside of them. The
condition allows members of the null whose densities with respect to `ρ` are unbounded near a closed
`ρ`-null set, and sequences of members that concentrate near it: the sets `A i` can then be unions
of cells at a positive distance from it.

## Main definitions

* `ProbabilityTheory.LocallyUniformlyAC S₁ ρ f`: the null `S₁` is locally uniformly absolutely
  continuous with respect to the measure `ρ` along the partitions `f k`.

## Main statements

The partitions `f k` are finite and measurable, and `f (k + 1)` refines `f k`. They generate the
σ-algebra, up to `ρ`-null sets in the statements on local uniform absolute continuity. The weights
of the mixture are nonzero and of sum at most one. The null is a set of probability measures in the
statements on the mixture, and of measures of mass at most one in the statements on the rates. The
alternatives `Q` are probability measures.

* `ProbabilityTheory.LocallyUniformlyAC.fitLaw_mem_iidSaturation`: if the null `S₁`, a set of
  σ-finite measures, is locally uniformly absolutely continuous with respect to `ρ`, then for every
  `R` in the weak closure of the set of the laws under the null of the sequence `φ x = (f k x)_k` of
  the cells, the measure `ρ.fitLaw φ R` is in the i.i.d. saturation of the null. Here the
  partitions can be countable, and they need not refine each other.
* `ProbabilityTheory.iSup_cellRate_eq_bipolarRate_of_locallyUniformlyAC`,
  `ProbabilityTheory.attainsBipolarRate_quantizedMixture_of_locallyUniformlyAC`: under local uniform
  absolute continuity with respect to `ρ`, `⨆ k, cellRate Q S₁ (f k)` is the bipolar rate at every
  `Q ≪ ρ`, and the mixture attains it.
* `ProbabilityTheory.iSup_cellRate_eq_bipolarRate_of_uniformlyAC`,
  `ProbabilityTheory.attainsBipolarRate_quantizedMixture_of_uniformlyAC`: the same at every `Q`,
  under uniform absolute continuity with respect to a finite measure.
  `ProbabilityTheory.iSup_cellRate_eq_top_of_uniformlyAC_of_not_absolutelyContinuous`: both rates
  are infinite if `Q` is not absolutely continuous with respect to this finite measure.
* `ProbabilityTheory.attainsBipolarRate_quantizedMixture_of_finite`: the mixture attains the bipolar
  rate at every `Q` for a finite null.
* `ProbabilityTheory.iSup_cellRate_eq_bipolarRate_of_exists_cell_eq_singleton`,
  `ProbabilityTheory.attainsBipolarRate_quantizedMixture_of_exists_cell_eq_singleton`,
  `ProbabilityTheory.attainsBipolarRate_quantizedMixture_clamp`: if every point is alone in its cell
  for some `k`, the rates are equal and the mixture attains the bipolar rate at every `Q`, for every
  null. The partitions `fun x ↦ Fin.clamp (e x) k`, for an injective `e : 𝓧 → ℕ` on a space with
  measurable singletons, have this property.

## Implementation notes

Adapted from `EValuesResearch/Results/ExplicitEProcesses/LocallyUAC.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`, where the definition is `IsLocallyUAC`. There
the measurable sets are approximated by unions of cells. Here they are approximated by preimages of
open sets of the product `Π k, ι k`, with
`MeasureTheory.measure_le_liminf_of_asymptoticallyUniformlyAC`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71, *Explicit e-processes at the bipolar rate: finite partitions*, Sections 5
  and 6.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 κ : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ T₁ : Set (Measure 𝓧)} {Q ρ : Measure 𝓧}

/-! ### Local uniform absolute continuity along partitions -/

section Definition

variable {ι : κ → Type*} {f : ∀ k, 𝓧 → ι k}

/-- A null `S₁` is **locally uniformly absolutely continuous** with respect to a measure `ρ` along
partitions `f k` [EVR26, Note 71, Theorem 8, condition (U)] when every sequence of members of `S₁`
has a subsequence for which there are sets `A i`, `i : ℕ`, such that each `A i` is a union of cells
of one of the partitions and has finite `ρ`-measure, the `A i` cover the space up to a `ρ`-null set,
and, for every `i`, the restrictions of the measures of the subsequence to `A i` are asymptotically
uniformly absolutely continuous with respect to `ρ`. -/
def LocallyUniformlyAC (S₁ : Set (Measure 𝓧)) (ρ : Measure 𝓧) (f : ∀ k, 𝓧 → ι k) : Prop :=
  ∀ P : ℕ → Measure 𝓧, (∀ j, P j ∈ S₁) → ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ A : ℕ → Set 𝓧,
    (∀ i, ∃ k s, f k ⁻¹' s = A i) ∧ (∀ i, ρ (A i) ≠ ∞) ∧ ρ (⋃ i, A i)ᶜ = 0 ∧
      ∀ i, AsymptoticallyUniformlyAC (fun j ↦ (P (u j)).restrict (A i)) atTop {ρ}

/-- The defining property of `ProbabilityTheory.LocallyUniformlyAC`. -/
theorem locallyUniformlyAC_iff : LocallyUniformlyAC S₁ ρ f ↔
    ∀ P : ℕ → Measure 𝓧, (∀ j, P j ∈ S₁) → ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ A : ℕ → Set 𝓧,
      (∀ i, ∃ k s, f k ⁻¹' s = A i) ∧ (∀ i, ρ (A i) ≠ ∞) ∧ ρ (⋃ i, A i)ᶜ = 0 ∧
        ∀ i, AsymptoticallyUniformlyAC (fun j ↦ (P (u j)).restrict (A i)) atTop {ρ} :=
  Iff.rfl

/-- Local uniform absolute continuity passes to smaller nulls. -/
theorem LocallyUniformlyAC.mono (h : LocallyUniformlyAC S₁ ρ f) (hTS : T₁ ⊆ S₁) :
    LocallyUniformlyAC T₁ ρ f :=
  fun P hP ↦ h P fun j ↦ hTS (hP j)

/-- If a nonempty null is locally uniformly absolutely continuous with respect to `ρ`, then `ρ` is
σ-finite. -/
theorem LocallyUniformlyAC.sigmaFinite (h : LocallyUniformlyAC S₁ ρ f) (hS₁ : S₁.Nonempty) :
    SigmaFinite ρ := by
  obtain ⟨P, hP⟩ := hS₁
  obtain ⟨-, -, A, -, hA, hAc, -⟩ := h (fun _ ↦ P) fun _ ↦ hP
  exact Measure.sigmaFinite_of_measure_compl_iUnion_eq_zero hA hAc

/-- A null that is uniformly absolutely continuous with respect to `ρ` is locally so along the
partitions `f k`, if countably many unions of cells of finite `ρ`-measure cover the space up to a
`ρ`-null set. For a finite measure `ρ`, the space itself is such a union. -/
theorem _root_.MeasureTheory.UniformlyAC.locallyUniformlyAC (h : UniformlyAC S₁ {ρ})
    {A : ℕ → Set 𝓧} (hA : ∀ i, ∃ k s, f k ⁻¹' s = A i) (hAρ : ∀ i, ρ (A i) ≠ ∞)
    (hAc : ρ (⋃ i, A i)ᶜ = 0) : LocallyUniformlyAC S₁ ρ f :=
  fun _ hP ↦ ⟨id, strictMono_id, A, hA, hAρ, hAc, fun _ ↦
    (h.asymptoticallyUniformlyAC (.of_forall hP)).mono (.of_forall fun _ ↦ Measure.restrict_le_self)
      le_rfl subset_rfl⟩

variable [Countable κ] [∀ k, Countable (ι k)] [mι : ∀ k, MeasurableSpace (ι k)]
  [∀ k, MeasurableSingletonClass (ι k)] [∀ k, TopologicalSpace (ι k)] [∀ k, DiscreteTopology (ι k)]

/-- **The limits of a locally uniformly absolutely continuous null are in its i.i.d. saturation**
[EVR26, Note 71, Theorem 8]. Let `f k` be countably many countable measurable partitions that
generate the σ-algebra up to `ρ`-null sets, and `S₁` a null of σ-finite measures, locally uniformly
absolutely continuous with respect to `ρ` along these partitions. Let `R` be in the weak closure of
the set of the laws of the family `φ x = (f k x)_k` of the cells under the members of the null. Then
the measure `ρ.fitLaw φ R` is in the i.i.d. saturation of the null. Its density with respect to `ρ`
is a function of the cells, and its image by `φ` is the part of `R` dominated by the image of `ρ`.
The partitions need not refine each other. -/
theorem LocallyUniformlyAC.fitLaw_mem_iidSaturation (h : LocallyUniformlyAC S₁ ρ f)
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hf : ∀ k, Measurable (f k))
    (hgen : m𝓧 ≤ eventuallyMeasurableSpace (⨆ k, (mι k).comap (f k)) (ae ρ))
    {R : Measure (∀ k, ι k)} (hR : R ∈ weakClosure (mapNull (fun x k ↦ f k x) S₁)) :
    ρ.fitLaw (fun x k ↦ f k x) R ∈ iidSaturation S₁ := by
  have hφ : Measurable fun x k ↦ f k x := .of_eval hf
  have hRfin := isFiniteMeasure_of_mem_weakClosure hR
  have := Measure.isFiniteMeasure_fitLaw (π := ρ) (μ := R) hφ
  -- `R` is the weak limit of the laws `R' j` of the cells under members `P j` of the null
  obtain ⟨R', hR', hlim⟩ := (coe_mem_weakClosure_iff_exists_seq (R := ⟨R, hRfin⟩)).1 hR
  choose P hP hPR using fun j ↦ mem_mapNull.1 (hR' j)
  obtain ⟨u, hu, A, hA, hAρ, hAc, hac⟩ := h P hP
  choose k s hA using hA
  -- the union of cells `A i` is the preimage by `φ` of an open set
  have hU (i : ℕ) : IsOpen ((fun z : ∀ k, ι k ↦ z (k i)) ⁻¹' s i) :=
    (isOpen_discrete (s i)).preimage (continuous_apply (k i))
  have hUA (i : ℕ) : (fun x k ↦ f k x) ⁻¹' ((fun z : ∀ k, ι k ↦ z (k i)) ⁻¹' s i) = A i := hA i
  refine mem_iidSaturation_of_measure_le_liminf hS₁ (.of_forall fun j ↦ hP (u j)) fun t ht ↦
    measure_le_liminf_of_asymptoticallyUniformlyAC hφ ?_ Measure.fitLaw_absolutelyContinuous
      (fun V hV ↦ ?_) hU (by simpa only [hUA] using hAρ)
      (by simpa only [hUA] using Measure.fitLaw_absolutelyContinuous hAc)
      (by simpa only [hUA] using hac) ht
  · rwa [MeasurableSpace.comap_process_pi]
  · calc ρ.fitLaw (fun x k ↦ f k x) R ((fun x k ↦ f k x) ⁻¹' V)
    _ ≤ R V := by
      rw [← Measure.map_apply hφ hV.measurableSet, Measure.map_fitLaw hφ]
      exact Measure.withDensity_rnDeriv_le _ _ V
    _ ≤ liminf (fun j ↦ (R' (u j) : Measure (∀ k, ι k)) V) atTop :=
      ((FiniteMeasure.lowerSemicontinuous_apply_of_isOpen hV).le_liminf _).trans
        (hlim.comp hu.tendsto_atTop).liminf_le_liminf_comp
    _ = liminf (fun j ↦ P (u j) ((fun x k ↦ f k x) ⁻¹' V)) atTop := by
      simp only [← hPR, Measure.map_apply hφ hV.measurableSet]

end Definition

/-! ### The rate of the partitions -/

section Rate

variable {ι : ℕ → Type*} {f : ∀ k, 𝓧 → ι k} [∀ k, Finite (ι k)]
  [mι : ∀ k, MeasurableSpace (ι k)] [∀ k, MeasurableSingletonClass (ι k)]

/-- **The partitions have the bipolar rate under local uniform absolute continuity** [EVR26,
Note 71, Theorem 8]. Let `f k` be finite measurable partitions such that `f (k + 1)` refines `f k`,
and `ρ` a measure such that they generate the σ-algebra up to `ρ`-null sets. Let `S₁` be a null of
measures of mass at most one, locally uniformly absolutely continuous with respect to `ρ` along the
partitions. Then the supremum of the rates of the partitions is the bipolar rate at every
probability measure `Q ≪ ρ`. -/
theorem iSup_cellRate_eq_bipolarRate_of_locallyUniformlyAC [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1)))
    (hgen : m𝓧 ≤ eventuallyMeasurableSpace (⨆ k, (mι k).comap (f k)) (ae ρ))
    (h : LocallyUniformlyAC S₁ ρ f) (hQ : Q ≪ ρ) :
    ⨆ k, cellRate Q S₁ (f k) = bipolarRate Q S₁ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · simp [cellRate_def, bipolarRate_empty]
  let : ∀ k, TopologicalSpace (ι k) := fun _ ↦ ⊥
  have : ∀ k, DiscreteTopology (ι k) := fun _ ↦ ⟨rfl⟩
  have := h.sigmaFinite hne
  have : SigmaFinite (ρ.map fun x k ↦ f k x) :=
    (Measurable.of_eval hf).sigmaFinite_map_of_le_eventuallyMeasurableSpace
      (by rwa [MeasurableSpace.comap_process_pi])
  refine iSup_cellRate_eq_bipolarRate_of_forall_fitLaw_mem hS₁ hf href hgen (fun R hR ↦
    h.fitLaw_mem_iidSaturation (fun P hP ↦ ?_) hf hgen hR) hQ
  have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  infer_instance

/-- **The partitions have an infinite rate at a law that is not dominated.** Let `f k` be finite
measurable partitions that generate the σ-algebra, such that `f (k + 1)` refines `f k`. Let `S₁` be
a null of measures of mass at most one, uniformly absolutely continuous with respect to a finite
measure `ρ`. Then the supremum of the rates of the partitions is infinite at every finite measure
`Q` that is not absolutely continuous with respect to `ρ`. -/
theorem iSup_cellRate_eq_top_of_uniformlyAC_of_not_absolutelyContinuous
    [IsFiniteMeasure ρ] [IsFiniteMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1))) (hgen : m𝓧 ≤ ⨆ k, (mι k).comap (f k))
    (h : UniformlyAC S₁ {ρ}) (hQ : ¬ Q ≪ ρ) : ⨆ k, cellRate Q S₁ (f k) = ⊤ := by
  let : ∀ k, TopologicalSpace (ι k) := fun _ ↦ ⊥
  have : ∀ k, DiscreteTopology (ι k) := fun _ ↦ ⟨rfl⟩
  have hφ : Measurable fun x k ↦ f k x := .of_eval hf
  -- the limits of the null are dominated by the image of `ρ`, and the image of `Q` is not
  have hcl : UniformlyAC (weakClosure (mapNull (fun x k ↦ f k x) S₁)) {ρ.map fun x k ↦ f k x} :=
    ((h.map hφ).mono (fun _ ↦ mem_mapNull.1) image_singleton.subset).weakClosure
  rw [iSup_cellRate_eq_klInf_weakClosure hS₁ hf href, eq_top_iff, le_klInf_iff]
  refine fun R hR ↦ (klIntegral_of_not_ac fun hQR ↦ hQ (.mk fun s hs hρs ↦ ?_)).ge
  have hQρ : Q.map (fun x k ↦ f k x) ≪ ρ.map fun x k ↦ f k x :=
    hQR.trans (Measure.absolutelyContinuousSet_singleton_iff.1 (hcl.absolutelyContinuousSet hR))
  obtain ⟨t, ht, rfl⟩ : MeasurableSet[MeasurableSpace.pi.comap fun x k ↦ f k x] s := by
    rw [MeasurableSpace.comap_process_pi]
    exact hgen s hs
  rw [← Measure.map_apply hφ ht] at hρs ⊢
  exact hQρ hρs

/-- **The partitions have the bipolar rate under uniform absolute continuity** [EVR26, Note 71,
Theorem 8]. Let `f k` be finite measurable partitions that generate the σ-algebra, such that
`f (k + 1)` refines `f k`. Let `S₁` be a null of measures of mass at most one, uniformly absolutely
continuous with respect to a finite measure `ρ`. Then the supremum of the rates of the partitions is
the bipolar rate at every probability measure `Q`, dominated by `ρ` or not. -/
theorem iSup_cellRate_eq_bipolarRate_of_uniformlyAC [IsFiniteMeasure ρ] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1))) (hgen : m𝓧 ≤ ⨆ k, (mι k).comap (f k))
    (h : UniformlyAC S₁ {ρ}) : ⨆ k, cellRate Q S₁ (f k) = bipolarRate Q S₁ := by
  by_cases hQ : Q ≪ ρ
  · exact iSup_cellRate_eq_bipolarRate_of_locallyUniformlyAC hS₁ hf href
      (hgen.trans le_eventuallyMeasurableSpace) (h.locallyUniformlyAC (A := fun _ ↦ univ)
        (fun _ ↦ ⟨0, univ, rfl⟩) (fun _ ↦ measure_ne_top _ _) (by simp [iUnion_const])) hQ
  · refine le_antisymm (iSup_le fun k ↦ cellRate_le_bipolarRate hS₁ (hf k)) ?_
    rw [iSup_cellRate_eq_top_of_uniformlyAC_of_not_absolutelyContinuous hS₁ hf href hgen h hQ]
    exact le_top

/-- **The partitions have the bipolar rate on a countable space** [EVR26, Note 71, Corollary 9 (2)].
Let `f k` be finite measurable partitions such that `f (k + 1)` refines `f k`, and such that every
point is alone in its cell for some `k`, which makes the space countable. For every null of measures
of mass at most one, the supremum of the rates of the partitions is the bipolar rate at every
probability measure `Q`. -/
theorem iSup_cellRate_eq_bipolarRate_of_exists_cell_eq_singleton [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1))) (hcell : ∀ x, ∃ k, f k ⁻¹' {f k x} = {x}) :
    ⨆ k, cellRate Q S₁ (f k) = bipolarRate Q S₁ := by
  choose k hk using hcell
  have : Countable 𝓧 := Function.Injective.countable (f := fun x ↦ (⟨k x, f (k x) x⟩ : Σ k, ι k))
    fun x y h ↦ singleton_injective (by
      simpa only [hk] using congrArg (fun p : Σ k, ι k ↦ f p.1 ⁻¹' {p.2}) h)
  have hx (x : 𝓧) : MeasurableSet[⨆ k, (mι k).comap (f k)] {x} := by
    rw [← hk x]
    exact le_iSup (fun k ↦ (mι k).comap (f k)) (k x) _ ⟨_, measurableSet_singleton _, rfl⟩
  have hgen : m𝓧 ≤ ⨆ k, (mι k).comap (f k) := fun s _ ↦ by
    rw [← biUnion_of_singleton s]
    exact .biUnion s.to_countable fun x _ ↦ hx x
  have : MeasurableSingletonClass 𝓧 := ⟨fun x ↦ iSup_le (fun k ↦ (hf k).comap_le) _ (hx x)⟩
  have hQ : Q ≪ Measure.count := Measure.absolutelyContinuousSet_singleton_iff.1
    ((uniformlyAC_count {Q}).absolutelyContinuousSet rfl)
  have : Nonempty 𝓧 := nonempty_of_isProbabilityMeasure Q
  obtain ⟨x, hx'⟩ := exists_surjective_nat 𝓧
  refine iSup_cellRate_eq_bipolarRate_of_locallyUniformlyAC hS₁ hf href
    (hgen.trans le_eventuallyMeasurableSpace) ((uniformlyAC_count S₁).locallyUniformlyAC
      (A := fun i ↦ {x i}) (fun i ↦ ⟨_, _, hk (x i)⟩) (by simp) ?_) hQ
  simp [iUnion_singleton_eq_range, hx'.range_eq]

end Rate

/-! ### The explicit e-process -/

section Mixture

variable {ι : ℕ → Type*} {f : ∀ k, 𝓧 → ι k} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  [mι : ∀ k, MeasurableSpace (ι k)] [∀ k, MeasurableSingletonClass (ι k)] {w : ℕ → ℝ≥0∞}

/-- **An explicit e-process with the bipolar rate under local uniform absolute continuity** [EVR26,
Note 71, Theorem 8]. Let `f k` be finite measurable partitions such that `f (k + 1)` refines `f k`,
and `ρ` a measure such that they generate the σ-algebra up to `ρ`-null sets. Let `S₁` be a null of
probability measures, locally uniformly absolutely continuous with respect to `ρ` along the
partitions. Then the mixture of the quantized e-processes of the partitions, with nonzero weights of
sum at most one, attains the bipolar rate at every probability measure `Q ≪ ρ`. -/
theorem attainsBipolarRate_quantizedMixture_of_locallyUniformlyAC
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1)))
    (hgen : m𝓧 ≤ eventuallyMeasurableSpace (⨆ k, (mι k).comap (f k)) (ae ρ))
    (h : LocallyUniformlyAC S₁ ρ f) (hw0 : ∀ k, w k ≠ 0) (hw : ∑' k, w k ≤ 1) :
    AttainsBipolarRate (quantizedMixture w S₁ f) S₁ {Q | Q ≪ ρ} :=
  attainsBipolarRate_quantizedMixture hS₁ hf hw0 hw fun _ _ hQ ↦
    (iSup_cellRate_eq_bipolarRate_of_locallyUniformlyAC (fun P hP ↦ (hS₁ P hP).measure_univ.le) hf
      href hgen h hQ).ge

/-- **An explicit e-process with the bipolar rate under uniform absolute continuity** [EVR26,
Note 71, Theorem 8]. Let `f k` be finite measurable partitions that generate the σ-algebra, such
that `f (k + 1)` refines `f k`. Let `S₁` be a null of probability measures, uniformly absolutely
continuous with respect to a finite measure `ρ`. Then the mixture of the quantized e-processes of
the partitions, with nonzero weights of sum at most one, attains the bipolar rate at every
probability measure. -/
theorem attainsBipolarRate_quantizedMixture_of_uniformlyAC [IsFiniteMeasure ρ]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1))) (hgen : m𝓧 ≤ ⨆ k, (mι k).comap (f k))
    (h : UniformlyAC S₁ {ρ}) (hw0 : ∀ k, w k ≠ 0) (hw : ∑' k, w k ≤ 1) :
    AttainsBipolarRate (quantizedMixture w S₁ f) S₁ univ :=
  attainsBipolarRate_quantizedMixture hS₁ hf hw0 hw fun _ _ _ ↦
    (iSup_cellRate_eq_bipolarRate_of_uniformlyAC (fun P hP ↦ (hS₁ P hP).measure_univ.le) hf href
      hgen h).ge

/-- **An explicit e-process with the bipolar rate for a finite null** [EVR26, Note 71,
Corollary 9 (1)]. Let `f k` be finite measurable partitions that generate the σ-algebra, such that
`f (k + 1)` refines `f k`, and `S₁` a finite set of probability measures. Then the mixture of the
quantized e-processes of the partitions, with nonzero weights of sum at most one, attains the
bipolar rate at every probability measure. -/
theorem attainsBipolarRate_quantizedMixture_of_finite (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hS₁_fin : S₁.Finite) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1))) (hgen : m𝓧 ≤ ⨆ k, (mι k).comap (f k))
    (hw0 : ∀ k, w k ≠ 0) (hw : ∑' k, w k ≤ 1) :
    AttainsBipolarRate (quantizedMixture w S₁ f) S₁ univ := by
  have := hS₁_fin.to_subtype
  have (P : S₁) : IsProbabilityMeasure (P : Measure 𝓧) := hS₁ P P.property
  exact attainsBipolarRate_quantizedMixture_of_uniformlyAC hS₁ hf href hgen (uniformlyAC_sum S₁)
    hw0 hw

/-- **An explicit e-process with the bipolar rate for every null on a countable space** [EVR26,
Note 71, Corollary 9 (2)]. Let `f k` be finite measurable partitions such that `f (k + 1)` refines
`f k`, and such that every point is alone in its cell for some `k`, which makes the space countable.
For every null of probability measures, the mixture of the quantized e-processes of the partitions,
with nonzero weights of sum at most one, attains the bipolar rate at every probability measure. -/
theorem attainsBipolarRate_quantizedMixture_of_exists_cell_eq_singleton
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hf : ∀ k, Measurable (f k))
    (href : ∀ k, (f k).FactorsThrough (f (k + 1))) (hcell : ∀ x, ∃ k, f k ⁻¹' {f k x} = {x})
    (hw0 : ∀ k, w k ≠ 0) (hw : ∑' k, w k ≤ 1) :
    AttainsBipolarRate (quantizedMixture w S₁ f) S₁ univ :=
  attainsBipolarRate_quantizedMixture hS₁ hf hw0 hw fun _ _ _ ↦
    (iSup_cellRate_eq_bipolarRate_of_exists_cell_eq_singleton
      (fun P hP ↦ (hS₁ P hP).measure_univ.le) hf href hcell).ge

/-- **The explicit e-process of an enumeration of a countable space** [EVR26, Note 71,
Corollary 9 (2)]. Let `e : 𝓧 → ℕ` be an injective map on a space with measurable singletons. The
cells of the partition `fun x ↦ Fin.clamp (e x) k` are the singletons of the points `x` with
`e x < k`, and the set of the points `x` with `k ≤ e x`. For every null of probability measures, the
mixture of the quantized e-processes of these partitions, with nonzero weights of sum at most one,
attains the bipolar rate at every probability measure. -/
theorem attainsBipolarRate_quantizedMixture_clamp [MeasurableSingletonClass 𝓧] {e : 𝓧 → ℕ}
    (he : Function.Injective e) (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hw0 : ∀ k, w k ≠ 0)
    (hw : ∑' k, w k ≤ 1) :
    AttainsBipolarRate (quantizedMixture w S₁ fun k x ↦ Fin.clamp (e x) k) S₁ univ := by
  have := he.countable
  refine attainsBipolarRate_quantizedMixture_of_exists_cell_eq_singleton hS₁
    (fun _ ↦ measurable_of_countable _) (fun k x y h ↦ ?_) (fun x ↦ ⟨e x + 1, ?_⟩) hw0 hw
  · simp only [Fin.ext_iff, Fin.val_clamp] at h ⊢
    omega
  · ext y
    simp only [mem_preimage, mem_singleton_iff, Fin.ext_iff, Fin.val_clamp, ← he.eq_iff]
    omega

end Mixture

end ProbabilityTheory
