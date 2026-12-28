/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import LMLExplore.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Null sets of outer regular measures, and comparison with them

On a second countable space, two properties of an outer regular measure `ν` reduce to countably many
open sets. The null sets of `ν` are all contained in the sections of one Borel subset of
`(ℕ → Bool) × X` whose sections are null, where `ℕ → Bool` is the Cantor space. A measure is at most
`ν` as soon as it is at most `ν` on the finite unions of the sets of a countable basis. On any
topological space, it is enough to compare the measures on the open sets. The measures need not be
finite, nor σ-finite, and the open sets need not be measurable.

## Main statements

* `MeasureTheory.Measure.exists_measurableSet_prod_forall_measure_eq_zero_subset`: for an outer
  regular measure on a second countable space, some Borel subset of `(ℕ → Bool) × X` has null
  sections, such that every null set is contained in one of them.
* `MeasureTheory.Measure.le_of_forall_isOpen_le`: if `μ` is at most `ν` on the open sets, and `ν` is
  outer regular, then `μ ≤ ν`.
* `TopologicalSpace.IsTopologicalBasis.measure_le_of_forall_finite_sUnion_le`: if `μ` is at most `ν`
  on the finite unions of the sets of a basis of a hereditarily Lindelöf space, and `ν` is outer
  regular, then `μ ≤ ν`.
* `MeasureTheory.Measure.exists_countable_isOpen_forall_measure_le_imp_le`: a countable family of
  open sets determines the inequality `μ ≤ ν` between measures with `ν` outer regular.

## Implementation notes

A point `c : ℕ → Bool` codes a sequence of open sets, the `n`-th one being the union of the sets of
a countable basis chosen by the bits of `c` attached to `n`. The section at `c` is the intersection
of these open sets if the `n`-th one has measure at most `n⁻¹` for every `n`, and it is empty
otherwise. This condition on `c` is measurable for every measure
(`MeasureTheory.measurable_measure_biUnion`), so that the proof does not go through the
measurability of the measures of the sections (`measurable_measure_prodMk_left`), which is for
s-finite measures.

Adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/NullSetFamily.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Encodable Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] {mX : MeasurableSpace X} {μ ν : Measure X}

/-- **A Borel family of null sets that contain all null sets.** For an outer regular measure `μ` on
a second countable space `X`, there is a Borel subset of `(ℕ → Bool) × X` with `μ`-null sections,
such that every `μ`-null set, measurable or not, is contained in one of the sections.

The σ-algebra of `X` need not be the Borel one. If the open sets of `X` are measurable, then the
Borel subset is also measurable for the product σ-algebra (`OpensMeasurableSpace.borel_le`). -/
theorem exists_measurableSet_prod_forall_measure_eq_zero_subset [SecondCountableTopology X]
    (μ : Measure X) [μ.OuterRegular] :
    ∃ s : Set ((ℕ → Bool) × X), MeasurableSet[borel ((ℕ → Bool) × X)] s ∧
      (∀ c, μ (Prod.mk c ⁻¹' s) = 0) ∧ ∀ t, μ t = 0 → ∃ c, t ⊆ Prod.mk c ⁻¹' s := by
  classical
  -- the open set number `n` coded by `c` is the union of the basic open sets in `I n c`
  let I (n : ℕ) (c : ℕ → Bool) : Set (countableBasis X) := {i | c (encode (n, i)) = true}
  let O (n : ℕ) (c : ℕ → Bool) : Set X := ⋃ i ∈ I n c, i
  have hI (n : ℕ) : Measurable (I n) := measurable_set_iff.2 fun i ↦ by
    simp only [I, mem_ofPred_eq]
    fun_prop
  let s : Set ((ℕ → Bool) × X) :=
    {p | (∀ n : ℕ, μ (O n p.1) ≤ (n : ℝ≥0∞)⁻¹) ∧ ∀ n, p.2 ∈ O n p.1}
  have mem_s (c : ℕ → Bool) (x : X) :
      x ∈ Prod.mk c ⁻¹' s ↔ (∀ n : ℕ, μ (O n c) ≤ (n : ℝ≥0∞)⁻¹) ∧ ∀ n, x ∈ O n c := by
    simp only [s, mem_preimage, mem_ofPred_eq]
  refine ⟨s, ?_, fun c ↦ ?_, fun t ht ↦ ?_⟩
  · -- the product carries its Borel σ-algebra here, not the product with the σ-algebra of `X`
    let : MeasurableSpace ((ℕ → Bool) × X) := borel _
    have : BorelSpace ((ℕ → Bool) × X) := ⟨rfl⟩
    have h_fst : Measurable (Prod.fst : (ℕ → Bool) × X → ℕ → Bool) := continuous_fst.measurable
    have h_le (n : ℕ) : MeasurableSet {p : (ℕ → Bool) × X | μ (O n p.1) ≤ (n : ℝ≥0∞)⁻¹} :=
      measurableSet_le ((measurable_measure_biUnion μ _).comp ((hI n).comp h_fst))
        measurable_const
    have h_mem (n : ℕ) : MeasurableSet {p : (ℕ → Bool) × X | p.2 ∈ O n p.1} := by
      simp only [O, mem_iUnion, exists_prop, ofPred_exists, ofPred_and]
      exact .iUnion fun i ↦ (h_fst ((hI n) (measurableSet_mem i))).inter
        ((isOpen_of_mem_countableBasis i.prop).preimage continuous_snd).measurableSet
    simp only [s, ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter h_le).inter (.iInter h_mem)
  · refine nonpos_iff_eq_zero.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ ?_)
    rcases (Prod.mk c ⁻¹' s).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, measure_empty]
      exact zero_le
    · have h_sub : Prod.mk c ⁻¹' s ⊆ O n c := fun y hy ↦ ((mem_s c y).1 hy).2 n
      exact (measure_mono h_sub).trans (((mem_s c x).1 hx).1 n)
  · have h (n : ℕ) : ∃ U, t ⊆ U ∧ IsOpen U ∧ μ U < (n : ℝ≥0∞)⁻¹ :=
      t.exists_isOpen_lt_of_lt _ (by simp [ht])
    choose U htU hU hμU using h
    obtain ⟨c, hc⟩ := (encode_injective (α := ℕ × countableBasis X)).surjective_comp_right
      fun p ↦ decide ((p.2 : Set X) ⊆ U p.1)
    have hO (n : ℕ) : O n c = U n := by
      have hcn (i : countableBasis X) : i ∈ I n c ↔ (i : Set X) ⊆ U n := by
        simpa [I] using congr($hc (n, i) = true)
      rw [(isBasis_countableBasis X).open_eq_sUnion' (hU n)]
      ext x
      simp only [O, hcn, mem_iUnion, Subtype.exists, exists_prop, mem_sUnion, mem_ofPred_eq]
      grind
    refine ⟨c, fun x hx ↦ (mem_s c x).2 ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
    · simpa only [hO] using (hμU n).le
    · simpa only [hO] using htU n hx

/-- **Comparison with an outer regular measure on the open sets.** If `μ` is at most `ν` on the open
sets, and `ν` is outer regular, then `μ ≤ ν`. -/
theorem le_of_forall_isOpen_le [ν.OuterRegular] (h : ∀ U, IsOpen U → μ U ≤ ν U) : μ ≤ ν := by
  refine le_iff.2 fun s _ ↦ ?_
  rw [s.measure_eq_iInf_isOpen ν]
  exact le_iInf₂ fun U hsU ↦ le_iInf fun hU ↦ (measure_mono hsU).trans (h U hU)

/-- **Comparison with an outer regular measure on the finite unions of the sets of a basis.** On a
hereditarily Lindelöf space, in particular on a second countable space, let `B` be a basis of the
topology, countable or not. If `μ` is at most `ν` on the finite unions of sets of `B`, and `ν` is
outer regular, then `μ ≤ ν`. -/
theorem _root_.TopologicalSpace.IsTopologicalBasis.measure_le_of_forall_finite_sUnion_le
    [HereditarilyLindelofSpace X] {B : Set (Set X)} (hB : IsTopologicalBasis B) [ν.OuterRegular]
    (h : ∀ S ⊆ B, S.Finite → μ (⋃₀ S) ≤ ν (⋃₀ S)) : μ ≤ ν := by
  refine le_of_forall_isOpen_le fun U hU ↦ ?_
  obtain ⟨S, hSB, rfl⟩ := hB.open_eq_sUnion hU
  obtain ⟨T, hT, hTS⟩ := eq_open_union_countable (fun i : S ↦ (i : Set X))
    fun i ↦ hB.isOpen (hSB i.prop)
  have := hT.to_subtype
  rw [sUnion_eq_iUnion, ← hTS, biUnion_eq_iUnion, measure_iUnion_eq_iSup_finset,
    measure_iUnion_eq_iSup_finset]
  refine iSup_mono fun t ↦ ?_
  have := h ((fun i : T ↦ (i.val : Set X)) '' t) ?_ (t.finite_toSet.image _)
  · simpa only [sUnion_image, Finset.mem_coe] using this
  · rintro _ ⟨i, -, rfl⟩
    exact hSB i.val.prop

/-- **Countably many open sets determine whether a measure is at most an outer regular one.** On a
second countable space, there is a countable family of open sets such that, for all measures `μ` and
`ν` with `ν` outer regular, `μ U ≤ ν U` for every `U` in the family implies `μ ≤ ν`. -/
theorem exists_countable_isOpen_forall_measure_le_imp_le (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] :
    ∃ 𝒰 : Set (Set X), 𝒰.Countable ∧ (∀ U ∈ 𝒰, IsOpen U) ∧
      ∀ (μ ν : Measure X) [ν.OuterRegular], (∀ U ∈ 𝒰, μ U ≤ ν U) → μ ≤ ν := by
  have hB := isBasis_countableBasis X
  exact ⟨sUnion '' {S | S.Finite ∧ S ⊆ countableBasis X},
    (countable_ofPred_finite_subset (countable_countableBasis X)).image _,
    fun U hU ↦ hB.finite_sUnion.isOpen hU,
    fun μ ν _ h ↦ hB.measure_le_of_forall_finite_sUnion_le fun S hS hSf ↦
      h _ (mem_image_of_mem _ ⟨hSf, hS⟩)⟩

end MeasureTheory.Measure
