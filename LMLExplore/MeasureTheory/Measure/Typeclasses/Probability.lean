/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Finite convex combinations, singletons, updated families, complements and images

This file adds basic facts to Mathlib's file on probability measures.

A combination `∑ i, w i • P i` of finitely many probability measures with weights `w i : ℝ≥0` of
sum `1` is a probability measure. This is the finite form of Tau Ceti's
`TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul`, for two measures. A family of
probability measures in which one member is replaced by a probability measure is again a family of
probability measures. If the complement of a set has probability at most `c`, then the set has
probability at least `1 - c`, and the set need not be measurable. The odds against an event `s` of
positive probability `p` are `p⁻¹ - 1`, and their product with `p` is the probability of `sᶜ`.
A probability measure carried by the image of a set `s` under a measurable embedding is the image of
a probability measure carried by `s`.

## Main statements

* `MeasureTheory.isProbabilityMeasure_sum_smul`: a finite convex combination of probability
  measures is a probability measure.
* `MeasureTheory.convex_setOfPred_isProbabilityMeasure`: the probability measures form a convex
  set of measures over `ℝ≥0∞`.
* `MeasureTheory.isProbabilityMeasure_of_mem_convexHull`: the members of the convex hull of a set of
  probability measures are probability measures.
* `MeasureTheory.forall_isProbabilityMeasure_mem_singleton`: a property of the probability measures
  in a singleton `{Q}` is a property of the probability measure `Q`.
* `MeasureTheory.isProbabilityMeasure_update`: the instance for a family `Function.update μ j ν`.
* `MeasureTheory.one_sub_le_prob_of_prob_compl_le`: if `P sᶜ ≤ c`, then `1 - c ≤ P s`.
* `MeasureTheory.inv_prob_sub_one_mul_prob`: `((P s)⁻¹ - 1) * P s = P sᶜ` for a null measurable set
  `s` with `P s ≠ 0`.
* `MeasurableEmbedding.exists_isProbabilityMeasure_map_eq`: a probability measure `ν` carried by
  `f '' s`, for a measurable embedding `f`, is `μ.map f` for a probability measure `μ` carried by
  `s`.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

/-- A combination of probability measures with weights in `ℝ≥0` of sum `1` is a probability
measure. -/
lemma isProbabilityMeasure_sum_smul {α ι : Type*} {mα : MeasurableSpace α} [Fintype ι]
    {P : ι → Measure α} [∀ i, IsProbabilityMeasure (P i)] {w : ι → ℝ≥0} (hw : ∑ i, w i = 1) :
    IsProbabilityMeasure (∑ i, w i • P i) := by
  constructor
  simp only [sum_apply, smul_apply, measure_univ, ENNReal.smul_one]
  exact_mod_cast hw

/-- The probability measures form a convex set of measures over `ℝ≥0∞`. -/
lemma convex_setOfPred_isProbabilityMeasure {α : Type*} {mα : MeasurableSpace α} :
    Convex ℝ≥0∞ {P : Measure α | IsProbabilityMeasure P} := by
  intro P (_ : IsProbabilityMeasure P) Q (_ : IsProbabilityMeasure Q) a b _ _ hab
  exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab P Q

/-- The members of the convex hull of a set of probability measures are probability measures. -/
lemma isProbabilityMeasure_of_mem_convexHull {α : Type*} {mα : MeasurableSpace α}
    {T : Set (Measure α)} {ν : Measure α} (hT : ∀ P ∈ T, IsProbabilityMeasure P)
    (hν : ν ∈ convexHull ℝ≥0∞ T) : IsProbabilityMeasure ν :=
  convexHull_min (t := {P | IsProbabilityMeasure P}) hT convex_setOfPred_isProbabilityMeasure hν

/-- A property of the probability measures in the singleton of a probability measure `Q` is a
property of `Q`. -/
lemma forall_isProbabilityMeasure_mem_singleton {α : Type*} {mα : MeasurableSpace α}
    {Q : Measure α} [IsProbabilityMeasure Q] {p : Measure α → Prop} :
    (∀ (Q' : Measure α) [IsProbabilityMeasure Q'], Q' ∈ ({Q} : Set (Measure α)) → p Q') ↔ p Q :=
  ⟨fun hp ↦ hp Q (Set.mem_singleton Q), fun hp Q' _ hQ' ↦ by rwa [Set.mem_singleton_iff.1 hQ']⟩

/-- If one member of a family of probability measures is replaced by a probability measure, the
members of the new family are probability measures. -/
instance isProbabilityMeasure_update {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : ι) (ν : Measure (X j)) [IsProbabilityMeasure ν] (i : ι) :
    IsProbabilityMeasure (Function.update μ j ν i) :=
  (Function.forall_update_iff μ fun _ ρ ↦ IsProbabilityMeasure ρ).2
    ⟨inferInstance, fun _ _ ↦ inferInstance⟩ i

/-- If the complement of a set `s` has probability at most `c`, then `s` has probability at least
`1 - c`. The set need not be measurable, unlike in Mathlib's
`prob_compl_le_one_sub_of_le_prob`. -/
lemma one_sub_le_prob_of_prob_compl_le {α : Type*} {mα : MeasurableSpace α} {P : Measure α}
    [IsProbabilityMeasure P] {s : Set α} {c : ℝ≥0∞} (h : P sᶜ ≤ c) : 1 - c ≤ P s := by
  rw [tsub_le_iff_right, ← measure_univ (μ := P)]
  exact (measure_univ_le_add_compl s).trans (by gcongr)

/-- The odds `(P s)⁻¹ - 1` against an event `s` of positive probability, times `P s`, are the
probability of the complement of `s`. -/
lemma inv_prob_sub_one_mul_prob {α : Type*} {mα : MeasurableSpace α} {P : Measure α}
    [IsProbabilityMeasure P] {s : Set α} (hs : NullMeasurableSet s P) (h0 : P s ≠ 0) :
    ((P s)⁻¹ - 1) * P s = P sᶜ := by
  have h := measure_ne_top P s
  rw [ENNReal.sub_mul fun _ _ ↦ h, ENNReal.inv_mul_cancel h0 h, one_mul, prob_compl_eq_one_sub₀ hs]

/-- A probability measure `ν` carried by the image `f '' s` of a set `s` under a measurable
embedding `f` is the image by `f` of a probability measure carried by `s`. The set need not be
measurable. -/
lemma _root_.MeasurableEmbedding.exists_isProbabilityMeasure_map_eq {α β : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {f : α → β} (hf : MeasurableEmbedding f)
    {s : Set α} {ν : Measure β} [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, y ∈ f '' s) :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ μ.map f = ν ∧ ∀ᵐ x ∂μ, x ∈ s := by
  have hrange : ∀ᵐ y ∂ν, y ∈ Set.range f := hν.mono fun _ hy ↦ Set.image_subset_range f s hy
  have hmap : (ν.comap f).map f = ν := by
    rw [hf.map_comap, Measure.restrict_eq_self_of_ae_mem hrange]
  refine ⟨ν.comap f, hf.isProbabilityMeasure_comap hrange, hmap, ?_⟩
  rw [← hmap] at hν
  exact (ae_of_ae_map hf.measurable.aemeasurable hν).mono fun _ hx ↦
    hf.injective.mem_set_image.1 hx

end MeasureTheory
