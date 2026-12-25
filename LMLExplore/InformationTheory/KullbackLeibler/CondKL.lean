/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.Divergence.KullbackLeibler.CondKL
import LMLExplore.InformationTheory.KullbackLeibler.Finite
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd

/-!
# The conditional relative entropy on finite spaces

For a finite measure `μ` on a finite space `α` and Markov kernels `κ η : Kernel α β` to a finite
space `β`, the conditional relative entropy `condKL κ η μ` is finite if `η a {b} ≠ 0` for every pair
`(a, b)` with a positive mass under `μ ⊗ₘ κ`. It is then the sum over the pairs of
`(μ ⊗ₘ κ) {(a, b)} * (log (κ a {b}) - log (η a {b}))`.

## Main statements

* `ProbabilityTheory.condKL_ne_top_of_forall_singleton`: the finiteness.
* `ProbabilityTheory.toReal_condKL_eq_sum`: the formula. The relative entropy of the two laws at
  each point does not appear in it, which makes it linear in the law `μ ⊗ₘ κ` of the pairs.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β] {μ : Measure α} {κ η : Kernel α β}

/-- On countable spaces, `μ ⊗ₘ κ ≪ μ ⊗ₘ η` if `η a {b} ≠ 0` for every pair `(a, b)` with a positive
mass under `μ ⊗ₘ κ`. -/
lemma absolutelyContinuous_compProd_of_forall_singleton [Countable α] [Countable β] [SFinite μ]
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : ∀ p : α × β, (μ ⊗ₘ κ) {p} ≠ 0 → η p.1 {p.2} ≠ 0) : μ ⊗ₘ κ ≪ μ ⊗ₘ η := by
  intro s hs
  refine (measure_null_iff_singleton s.to_countable).2 fun p hp ↦ ?_
  have h1 := measure_mono_null (Set.singleton_subset_iff.2 hp) hs
  by_contra h2
  have h3 := h2
  rw [Measure.compProd_apply_singleton] at h1 h3
  exact mul_ne_zero (left_ne_zero_of_mul h3) (h p h2) h1

/-- On finite spaces, the conditional relative entropy `condKL κ η μ` is finite if `η a {b} ≠ 0` for
every pair `(a, b)` with a positive mass under `μ ⊗ₘ κ`. -/
lemma condKL_ne_top_of_forall_singleton [Finite α] [Finite β] [IsFiniteMeasure μ]
    [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : ∀ p : α × β, (μ ⊗ₘ κ) {p} ≠ 0 → η p.1 {p.2} ≠ 0) : condKL κ η μ ≠ ∞ :=
  klDiv_ne_top (absolutelyContinuous_compProd_of_forall_singleton h) .of_finite

/-- **The conditional relative entropy of two Markov kernels between finite spaces**, as the mean of
`log (κ a {b}) - log (η a {b})` under the law `μ ⊗ₘ κ` of the pairs `(a, b)`, if `η a {b} ≠ 0` for
every pair with a positive mass. -/
theorem toReal_condKL_eq_sum [Fintype α] [Fintype β] [IsFiniteMeasure μ] [IsMarkovKernel κ]
    [IsMarkovKernel η] (h : ∀ p : α × β, (μ ⊗ₘ κ) {p} ≠ 0 → η p.1 {p.2} ≠ 0) :
    (condKL κ η μ).toReal = ∑ p : α × β, (μ ⊗ₘ κ).real {p} *
      (Real.log ((κ p.1).real {p.2}) - Real.log ((η p.1).real {p.2})) := by
  rw [condKL, LMLExplore.toReal_klDiv_eq_sum_mul_log_div
    (absolutelyContinuous_compProd_of_forall_singleton h)]
  have hmass : (μ ⊗ₘ η).real Set.univ = (μ ⊗ₘ κ).real Set.univ := by
    simp [measureReal_def, Measure.compProd_apply_univ]
  rw [hmass, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : (μ ⊗ₘ κ) {p} = 0
  · simp [measureReal_def, hp]
  have hp' := hp
  rw [Measure.compProd_apply_singleton] at hp'
  have hμ : μ.real {p.1} ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨left_ne_zero_of_mul hp', measure_ne_top _ _⟩
  have hκ : (κ p.1).real {p.2} ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨right_ne_zero_of_mul hp', measure_ne_top _ _⟩
  have hη : (η p.1).real {p.2} ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h p hp, measure_ne_top _ _⟩
  rw [← Real.log_div hκ hη]
  congr 2
  simp only [measureReal_def, Measure.compProd_apply_singleton, ENNReal.toReal_mul] at hμ hκ hη ⊢
  field_simp

end ProbabilityTheory
