/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Statistics.Experiments.Mixture

/-!
# Absolute continuity with respect to a set of measures

A measure `Q` is absolutely continuous with respect to a set of measures `S`,
`Q.AbsolutelyContinuousSet S`, when every measurable set that is null for every member of `S` is
`Q`-null. For a singleton `{P}` this is `Q ≪ P`. This is the condition `Q ≪ S` under which the
e-variables for a null `S` are `Q`-almost surely finite [LRR25, Theorem 2.6].

The dominating laws `dominatingLaws Q S` are the members `P` of `S` with `Q ≪ P`. If the other
members of `S` are finitely many, or if the space has finitely many measurable sets, then finitely
many events charged by `Q` detect these other members: each of them gives mass zero to one of the
events.

## Main definitions

* `MeasureTheory.Measure.AbsolutelyContinuousSet Q S`: every measurable set that is null for every
  member of `S` is `Q`-null.
* `MeasureTheory.Measure.dominatingLaws Q S`: the members `P` of `S` with `Q ≪ P`.

## Main statements

* `MeasureTheory.Measure.AbsolutelyContinuousSet.ae_of_forall_ae`: a property `p` with
  `{ω | p ω}` measurable that holds almost surely under every member of `S` holds `Q`-almost
  surely.
* `MeasureTheory.Measure.AbsolutelyContinuousSet.absolutelyContinuous`: `Q` is absolutely
  continuous with respect to every measure that dominates all members of `S`.
* `MeasureTheory.Measure.absolutelyContinuousSet_singleton_iff`: absolute continuity with respect
  to `{P}` is `Q ≪ P`.
* `MeasureTheory.Measure.exists_isFiniteMeasure_absolutelyContinuousSet`: a set of measures
  dominated by an s-finite measure has a finite measure `R`, absolutely continuous with respect to
  the set, that dominates every member: the null sets of `R` are those of the set.
* `MeasureTheory.Measure.exists_finite_forall_absolutelyContinuous_or`: the finitely many events
  that detect the members of `S` that do not dominate `Q`.

## Implementation notes

`dominatingLaws` and the events that detect the other laws are adapted from
`EValuesResearch/Results/Atlas/ThreeHulls.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, Theorem 2.6.
-/

public section

open MeasureTheory Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : Set (Measure Ω)} {P Q Q' ν : Measure Ω}

namespace MeasureTheory.Measure

/-- A measure `Q` is absolutely continuous with respect to a set of measures `S` when every
measurable set that is null for every member of `S` is `Q`-null. For a singleton `{P}` this is
`Q ≪ P` (`MeasureTheory.Measure.absolutelyContinuousSet_singleton_iff`). -/
def AbsolutelyContinuousSet (Q : Measure Ω) (S : Set (Measure Ω)) : Prop :=
  ∀ ⦃s : Set Ω⦄, MeasurableSet s → (∀ P ∈ S, P s = 0) → Q s = 0

/-- The defining property of `MeasureTheory.Measure.AbsolutelyContinuousSet`. -/
theorem absolutelyContinuousSet_iff :
    Q.AbsolutelyContinuousSet S ↔
      ∀ ⦃s : Set Ω⦄, MeasurableSet s → (∀ P ∈ S, P s = 0) → Q s = 0 :=
  Iff.rfl

/-- A measurable set that is null for every member of `S` is null for a measure absolutely
continuous with respect to `S`. -/
theorem AbsolutelyContinuousSet.measure_eq_zero (hQS : Q.AbsolutelyContinuousSet S) {s : Set Ω}
    (hs : MeasurableSet s) (h : ∀ P ∈ S, P s = 0) : Q s = 0 :=
  hQS hs h

/-- A property `p` with `{ω | p ω}` measurable that holds almost surely under every member of `S`
holds almost surely under a measure absolutely continuous with respect to `S`. This is the
counterpart of `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`. -/
theorem AbsolutelyContinuousSet.ae_of_forall_ae (hQS : Q.AbsolutelyContinuousSet S)
    {p : Ω → Prop} (hp : MeasurableSet {ω | p ω}) (h : ∀ P ∈ S, ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ ω ∂Q, p ω :=
  ae_iff.mpr (hQS hp.compl fun P hP ↦ ae_iff.mp (h P hP))

/-- A measure absolutely continuous with respect to `S` is absolutely continuous with respect to
every measure `ν` that dominates all members of `S`. -/
theorem AbsolutelyContinuousSet.absolutelyContinuous (hQS : Q.AbsolutelyContinuousSet S)
    (h : ∀ P ∈ S, P ≪ ν) : Q ≪ ν :=
  .mk fun _ hs hνs ↦ hQS hs fun P hP ↦ h P hP hνs

/-- Absolute continuity with respect to a set of measures is monotone in the set. -/
theorem AbsolutelyContinuousSet.mono (hQS : Q.AbsolutelyContinuousSet S) (hST : S ⊆ T) :
    Q.AbsolutelyContinuousSet T :=
  fun _ hs h ↦ hQS hs fun P hP ↦ h P (hST hP)

/-- A measure absolutely continuous with respect to a measure absolutely continuous with respect
to `S` is absolutely continuous with respect to `S`. -/
theorem AbsolutelyContinuous.trans_absolutelyContinuousSet (hQ'Q : Q' ≪ Q)
    (hQS : Q.AbsolutelyContinuousSet S) : Q'.AbsolutelyContinuousSet S :=
  fun _ hs h ↦ hQ'Q (hQS hs h)

/-- Absolute continuity with respect to a singleton is absolute continuity. -/
@[simp]
theorem absolutelyContinuousSet_singleton_iff : Q.AbsolutelyContinuousSet {P} ↔ Q ≪ P :=
  ⟨fun h ↦ .mk fun _ hs hPs ↦ h hs (by simpa using hPs), fun h _ _ hs ↦ h (hs P rfl)⟩

/-- A measure absolutely continuous with respect to a member of `S` is absolutely continuous
with respect to `S`. -/
theorem AbsolutelyContinuous.absolutelyContinuousSet (hQP : Q ≪ P) (hP : P ∈ S) :
    Q.AbsolutelyContinuousSet S :=
  (absolutelyContinuousSet_singleton_iff.mpr hQP).mono (singleton_subset_iff.mpr hP)

/-- **A finite measure equivalent to a dominated set of measures**, a form of the Halmos–Savage
lemma. If every member of `S` is absolutely continuous with respect to an s-finite measure `ν`,
some finite measure `R` has as null sets exactly the measurable sets that are null for every member
of `S`: `R` is absolutely continuous with respect to `S`, and every member of `S` is absolutely
continuous with respect to `R`. -/
theorem exists_isFiniteMeasure_absolutelyContinuousSet [SFinite ν] (hS : ∀ P ∈ S, P ≪ ν) :
    ∃ R : Measure Ω, IsFiniteMeasure R ∧ R.AbsolutelyContinuousSet S ∧ ∀ P ∈ S, P ≪ R := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, inferInstance, fun _ _ _ ↦ by simp, by simp⟩
  have : Nonempty S := hne.to_subtype
  -- a countable mixture of members dominates `S`, and is s-finite since `ν` dominates it
  obtain ⟨Ps, hPs⟩ := TauCeti.exists_absolutelyContinuous_countableMixture
    (fun P : S ↦ (P : Measure Ω)) ν fun P ↦ hS P P.property
  set M := TauCeti.countableMixture (fun P : S ↦ (P : Measure Ω)) Ps
  have : SFinite M := sfinite_of_absolutelyContinuous
    (TauCeti.countableMixture_absolutelyContinuous fun n ↦ hS _ (Ps n).property)
  exact ⟨M.toFinite, inferInstance, fun _ _ hs ↦ toFinite_absolutelyContinuous M <|
      TauCeti.countableMixture_apply_eq_zero_iff.2 fun n ↦ hs _ (Ps n).property,
    fun P hP ↦ (hPs ⟨P, hP⟩).trans (absolutelyContinuous_toFinite M)⟩

/-! ### The members of a set that dominate a measure -/

/-- The **dominating laws** of a set `S` of measures for `Q`: the members `P` of `S` with
`Q ≪ P`. -/
def dominatingLaws (Q : Measure Ω) (S : Set (Measure Ω)) : Set (Measure Ω) := {P ∈ S | Q ≪ P}

@[simp]
lemma mem_dominatingLaws_iff : P ∈ dominatingLaws Q S ↔ P ∈ S ∧ Q ≪ P := Iff.rfl

lemma dominatingLaws_subset : dominatingLaws Q S ⊆ S := fun _ hP ↦ hP.1

@[simp]
lemma dominatingLaws_eq_self_iff : dominatingLaws Q S = S ↔ ∀ P ∈ S, Q ≪ P :=
  sep_eq_self_iff_mem_true

@[gcongr]
lemma dominatingLaws_mono (hST : S ⊆ T) : dominatingLaws Q S ⊆ dominatingLaws Q T :=
  fun _ hP ↦ ⟨hST hP.1, hP.2⟩

@[simp]
lemma dominatingLaws_empty : dominatingLaws Q ∅ = ∅ := subset_empty_iff.1 dominatingLaws_subset

/-- **Finitely many events detect the laws that do not dominate `Q`.** If only finitely many members
of the set `S` of measures do not dominate `Q`, or if the space has finitely many measurable sets,
then there is a finite set `𝒩` of measurable sets that `Q` charges such that every `P ∈ S` satisfies
`Q ≪ P` or gives mass zero to a member of `𝒩`. -/
theorem exists_finite_forall_absolutelyContinuous_or (Q : Measure Ω)
    (hS : (S \ dominatingLaws Q S).Finite ∨ {s : Set Ω | MeasurableSet s}.Finite) :
    ∃ 𝒩 : Set (Set Ω), 𝒩.Finite ∧ (∀ s ∈ 𝒩, MeasurableSet s ∧ Q s ≠ 0) ∧
      ∀ P ∈ S, Q ≪ P ∨ ∃ s ∈ 𝒩, P s = 0 := by
  have h (P : Measure Ω) (hP : ¬ Q ≪ P) : ∃ s, (MeasurableSet s ∧ Q s ≠ 0) ∧ P s = 0 := by
    by_contra! h
    exact hP (.mk fun s hs hPs ↦ by_contra fun hQs ↦ h s ⟨hs, hQs⟩ hPs)
  rcases hS with hS | hΩ
  · choose! N hN using h
    refine ⟨N '' (S \ dominatingLaws Q S), hS.image N, ?_, fun P hP ↦ or_iff_not_imp_left.2
      fun hQP ↦ ⟨N P, mem_image_of_mem N ⟨hP, fun h ↦ hQP h.2⟩, (hN P hQP).2⟩⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (hN P fun hQP ↦ hP.2 ⟨hP.1, hQP⟩).1
  · exact ⟨{s | MeasurableSet s ∧ Q s ≠ 0}, hΩ.subset fun s hs ↦ hs.1, fun _ hs ↦ hs,
      fun P _ ↦ or_iff_not_imp_left.2 (h P)⟩

end MeasureTheory.Measure
