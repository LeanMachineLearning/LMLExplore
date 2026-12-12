/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.Topology.MetricSpace.PiNat

/-!
# Novikov's separation theorem and Borel majorants

Lusin's separation theorem (`MeasureTheory.AnalyticSet.measurablySeparable`) puts two disjoint
analytic sets in disjoint Borel sets. Novikov's separation theorem does the same for countably many
analytic sets `A i` with empty intersection, which need not be pairwise disjoint: there are Borel
sets `B i ⊇ A i` with empty intersection [Kec95, Theorem 28.5].

Hence, when countably many analytic sets have empty intersection, a measurable map can choose, at
each point, one of the sets that do not contain it.

A consequence is that a real function `u` whose superlevel sets `{x | n < u x}`, for natural numbers
`n`, are analytic is at most some real Borel function. This contains [Cle26c, Lemma 2], in which all
the strict superlevel sets of `u` are analytic. Such functions arise as suprema of Borel functions
over a parameter, and are not Borel in general; the majorant replaces them by a Borel function that
is still finite everywhere.

## Main statements

In a Hausdorff space whose open sets are measurable:

* `MeasureTheory.AnalyticSet.exists_measurableSet_superset_iInter_eq_empty`: Novikov's separation
  theorem, for a countable family of analytic sets.
* `MeasureTheory.AnalyticSet.exists_measurable_forall_notMem`: for countably many analytic sets with
  empty intersection, a measurable choice, at each point, of a set that does not contain it.
* `MeasureTheory.exists_measurable_ge_of_analyticSet`: a real function whose strict superlevel sets
  at the natural numbers are analytic has a real measurable majorant.

## Implementation notes

The proof extends that of Lusin's separation theorem in Mathlib
(`MeasureTheory.measurablySeparable_range_of_disjoint`) to countably many sets. Nonempty analytic
sets `A i` are the ranges of continuous maps `g i` on one Baire space `ℕ → ℕ`, chosen such that each
coordinate of the Baire space acts on at most one of the maps. Bar induction
(`PiNat.cylinder_induction`) then shows that the images `g i '' s` can be separated, for `s` the
whole space. If they can be for each of the cylinders that partition a cylinder `s` according to its
next coordinate, they can be for `s`, since only one of the images `g i '' s` is cut into pieces.
Around a sequence `z`, two of the points `g i z` differ, and disjoint neighbourhoods of these two
points separate the images of a small cylinder.

This file is adapted from `ForLMLExplore/MeasureTheory/Constructions/Polish/Novikov.lean` in the
formalization of E. Clerico, *On the optimality of coin-betting for mean estimation*, in the paper
project `RemyDegenne/Clerico2025Optimality`, at commit `9755e2115091dc08092634d5834574ac2c69da28`
(Apache 2.0).

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
* [Cle26c] E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
-/

public section

open Function Set PiNat

namespace MeasureTheory

variable {α ι : Type*}

section Separable

variable [MeasurableSpace α]

/-- A family of sets is separable if it has measurable supersets with empty intersection. -/
private def SeparableFamily (C : ι → Set α) : Prop :=
  ∃ B : ι → Set α, (∀ i, C i ⊆ B i) ∧ (∀ i, MeasurableSet (B i)) ∧ ⋂ i, B i = ∅

private lemma separableFamily_iff {C : ι → Set α} : SeparableFamily C ↔
    ∃ B : ι → Set α, (∀ i, C i ⊆ B i) ∧ (∀ i, MeasurableSet (B i)) ∧ ⋂ i, B i = ∅ :=
  Iff.rfl

/-- If `C a` is covered by countably many sets `D j a`, if `C i ⊆ D j i` for all `j` when `i ≠ a`,
and if each family `D j` is separable, then `C` is separable. -/
private lemma SeparableFamily.of_iUnion {κ : Type*} [Countable κ] {C : ι → Set α}
    {D : κ → ι → Set α} {a : ι} (hD : ∀ j, SeparableFamily (D j)) (ha : C a ⊆ ⋃ j, D j a)
    (hC : ∀ i ≠ a, ∀ j, C i ⊆ D j i) : SeparableFamily C := by
  classical
  choose B hDB hB hBe using fun j ↦ separableFamily_iff.1 (hD j)
  refine ⟨update (fun i ↦ ⋂ j, B j i) a (⋃ j, B j a), fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rcases eq_or_ne i a with rfl | hi
    · simpa using ha.trans (iUnion_mono fun j ↦ hDB j i)
    · simpa [hi] using fun j ↦ (hC i hi j).trans (hDB j i)
  · rcases eq_or_ne i a with rfl | hi
    · simpa using .iUnion fun j ↦ hB j i
    · simpa [hi] using .iInter fun j ↦ hB j i
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_iInter] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (by simpa using hx a)
    rw [← mem_empty_iff_false x, ← hBe j, mem_iInter]
    intro i
    rcases eq_or_ne i a with rfl | hi
    · exact hj
    · exact mem_iInter.1 (by simpa [hi] using hx i) j

/-- A family of sets is separable if two of its sets (or one of them, when `i = j`) lie in disjoint
measurable sets. -/
private lemma separableFamily_of_disjoint {C : ι → Set α} {i j : ι} {U V : Set α}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hiU : C i ⊆ U) (hjV : C j ⊆ V)
    (hUV : Disjoint U V) : SeparableFamily C := by
  refine ⟨fun k ↦ {x | k = i → x ∈ U} ∩ {x | k = j → x ∈ V}, fun k ↦ subset_inter ?_ ?_,
    fun k ↦ (MeasurableSet.imp (.const _) hU).inter (MeasurableSet.imp (.const _) hV),
    eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  · rintro x hx rfl
    exact hiU hx
  · rintro x hx rfl
    exact hjV hx
  · simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq] at hx
    exact disjoint_left.1 hUV ((hx i).1 rfl) ((hx j).2 rfl)

end Separable

variable [TopologicalSpace α]

/-- Countably many nonempty analytic sets are the ranges of continuous maps `g i` on the Baire
space, such that each coordinate `m` of the Baire space acts on at most one of the maps. -/
private lemma exists_continuous_image_univ_eq [Countable ι] [Nonempty ι] {A : ι → Set α}
    (hA : ∀ i, AnalyticSet (A i)) (hne : ∀ i, (A i).Nonempty) :
    ∃ g : ι → (ℕ → ℕ) → α, (∀ i, Continuous (g i)) ∧ (∀ i, g i '' univ = A i) ∧
      ∀ m, ∃ a, ∀ i ≠ a, ∀ z y, g i (update z m y) = g i z := by
  choose f hf hfA using fun i ↦ (hA i).exists_continuous_range_eq (hne i)
  -- One sequence `z` codes a family of sequences, of which `k ↦ z (e (i, k))` is the `i`-th one.
  obtain ⟨e, he⟩ := exists_injective_nat (ι × ℕ)
  refine ⟨fun i ↦ f i ∘ fun z k ↦ z (e (i, k)), fun i ↦ by fun_prop, fun i ↦ ?_, fun m ↦ ?_⟩
  · have hsurj : Surjective fun (z : ℕ → ℕ) k ↦ z (e (i, k)) :=
      (he.comp (Prod.mk_right_injective i)).surjective_comp_right
    rw [image_univ, hsurj.range_comp, hfA]
  · by_cases hm : ∃ p, e p = m
    · obtain ⟨p, rfl⟩ := hm
      exact ⟨p.1, fun i hi z y ↦ by simp [he.eq_iff, Prod.ext_iff, hi]⟩
    · exact ⟨Classical.arbitrary ι, fun i _ z y ↦ by simp [not_exists.1 hm]⟩

variable [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- **Novikov's separation theorem** [Kec95, Theorem 28.5]: in a Hausdorff space whose open sets
are measurable, countably many analytic sets with empty intersection have measurable supersets with
empty intersection. -/
theorem AnalyticSet.exists_measurableSet_superset_iInter_eq_empty [Countable ι] {A : ι → Set α}
    (hA : ∀ i, AnalyticSet (A i)) (h : ⋂ i, A i = ∅) :
    ∃ B : ι → Set α, (∀ i, A i ⊆ B i) ∧ (∀ i, MeasurableSet (B i)) ∧ ⋂ i, B i = ∅ := by
  rw [← separableFamily_iff]
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨A, fun _ ↦ subset_rfl, isEmptyElim, h⟩
  by_cases hne : ∃ i, A i = ∅
  · obtain ⟨i, hi⟩ := hne
    exact separableFamily_of_disjoint .empty .empty hi.subset hi.subset (disjoint_empty ∅)
  simp only [not_exists, ← ne_eq, ne_empty_iff_nonempty] at hne
  obtain ⟨g, hg, hgA, hupdate⟩ := exists_continuous_image_univ_eq hA hne
  rw [← funext hgA]
  refine cylinder_induction (P := fun s ↦ SeparableFamily fun i ↦ g i '' s)
    (fun z m hz ↦ ?_) fun z ↦ ?_
  · -- The coordinate `m` acts on `g a` only, so it cuts only the image by `g a` into pieces.
    obtain ⟨a, ha⟩ := hupdate m
    refine .of_iUnion (a := a) hz (by rw [← image_iUnion, iUnion_cylinder_update z m])
      fun i hi y ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨update x m y, mem_cylinder_iff.2 fun n hn ↦ ?_, ha i hi x y⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · simpa [hn.ne] using mem_cylinder_iff.1 hx n hn
    · simp
  · -- Two of the points `g i z` differ, and have disjoint neighbourhoods.
    obtain ⟨i, j, hij⟩ : ∃ i j, g i z ≠ g j z := by
      by_contra! H
      have hz : g (Classical.arbitrary ι) z ∈ ⋂ i, A i := mem_iInter.2 fun i ↦ by
        rw [← hgA i, H _ i]
        exact mem_image_of_mem _ (mem_univ z)
      simp [h] at hz
    obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := t2_separation hij
    obtain ⟨n, hn⟩ := exists_cylinder_subset (Filter.inter_mem
      ((hg i).continuousAt.preimage_mem_nhds (hU.mem_nhds hiU))
      ((hg j).continuousAt.preimage_mem_nhds (hV.mem_nhds hjV)))
    exact ⟨n, separableFamily_of_disjoint hU.measurableSet hV.measurableSet
      (image_subset_iff.2 fun x hx ↦ (hn hx).1) (image_subset_iff.2 fun x hx ↦ (hn hx).2) hUV⟩

/-- Let `A i` be countably many analytic sets with empty intersection, in a Hausdorff space whose
open sets are measurable. Then some measurable map `f` chooses, at each point `x`, an index `f x`
such that `x ∉ A (f x)`. -/
theorem AnalyticSet.exists_measurable_forall_notMem [Countable ι] [MeasurableSpace ι]
    {A : ι → Set α} (hA : ∀ i, AnalyticSet (A i)) (h : ⋂ i, A i = ∅) :
    ∃ f : α → ι, Measurable f ∧ ∀ x, x ∉ A (f x) := by
  classical
  obtain ⟨B, hAB, hB, hBe⟩ := AnalyticSet.exists_measurableSet_superset_iInter_eq_empty hA h
  have hex (x : α) : ∃ i, x ∉ B i := by
    by_contra! H
    simpa [hBe] using mem_iInter.2 H
  cases isEmpty_or_nonempty α
  · exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  have : Nonempty ι := (hex (Classical.arbitrary α)).nonempty
  -- Along an enumeration `e` of the indices, take the first one such that `x ∉ B (e n)`.
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hex' (x : α) : ∃ n, x ∉ B (e n) := he.exists.1 (hex x)
  exact ⟨fun x ↦ e (Nat.find (hex' x)),
    measurable_from_nat.comp (measurable_find hex' fun n ↦ (hB (e n)).compl),
    fun x hx ↦ Nat.find_spec (hex' x) (hAB _ hx)⟩

/-- A real function whose superlevel sets `{x | n < u x}`, for natural numbers `n`, are analytic is
at most some real measurable function, in a Hausdorff space whose open sets are measurable. The
hypothesis holds for an upper semi-analytic `u`, all of whose strict superlevel sets are analytic:
this is the case of [Cle26c, Lemma 2]. -/
theorem exists_measurable_ge_of_analyticSet {u : α → ℝ}
    (hu : ∀ n : ℕ, AnalyticSet {x | (n : ℝ) < u x}) : ∃ f : α → ℝ, Measurable f ∧ u ≤ f := by
  obtain ⟨f, hf, huf⟩ := AnalyticSet.exists_measurable_forall_notMem hu <|
    eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (u x)
      exact hn.not_gt (mem_iInter.1 hx n)
  exact ⟨fun x ↦ f x, measurable_from_nat.comp hf, fun x ↦ not_lt.1 (huf x)⟩

end MeasureTheory
