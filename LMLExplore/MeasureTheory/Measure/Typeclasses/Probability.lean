/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Finite convex combinations, singletons and updated families of probability measures

A combination `∑ i, w i • P i` of finitely many probability measures with weights `w i : ℝ≥0` of
sum `1` is a probability measure. This is the finite form of Tau Ceti's
`TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul`, for two measures. A family of
probability measures in which one member is replaced by a probability measure is again a family of
probability measures.

## Main statements

* `MeasureTheory.isProbabilityMeasure_sum_smul`: a finite convex combination of probability
  measures is a probability measure.
* `MeasureTheory.convex_setOfPred_isProbabilityMeasure`: the probability measures form a convex
  set of measures over `ℝ≥0∞`.
* `MeasureTheory.forall_isProbabilityMeasure_mem_singleton`: a property of the probability measures
  in a singleton `{Q}` is a property of the probability measure `Q`.
* `MeasureTheory.isProbabilityMeasure_update`: the instance for a family `Function.update μ j ν`.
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

end MeasureTheory
