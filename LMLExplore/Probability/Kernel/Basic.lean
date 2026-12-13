/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Basic

/-!
# Kernels and families of measures

## Main statements

* `ProbabilityTheory.Kernel.setOf_forall_mem_range_eq_range`: the kernels whose values all lie in
  the range of a family `f` of measures are the range of a parametrization `κ` of the kernels
  `a ↦ f (x a)`.
* `ProbabilityTheory.Kernel.ofFunOfCountable_apply`: `Kernel.ofFunOfCountable f a = f a`.
* `ProbabilityTheory.Kernel.isMarkovKernel_ofFunOfCountable`: the kernel `Kernel.ofFunOfCountable f`
  of a family of probability measures `f` is a Markov kernel.
* `ProbabilityTheory.Kernel.exists_isSFiniteKernel_forall_apply_eq`: finitely many s-finite kernels
  `η i`, `i ∈ s`, glued along the values of a measurable function `Z` into a space with measurable
  singletons, form an s-finite kernel equal to `η (Z a) a` at every `a` with `Z a ∈ s`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

/-- The kernels whose values all lie in the range of a family `f` of measures are the range of a
parametrization `κ` of the kernels `a ↦ f (x a)`. -/
theorem setOf_forall_mem_range_eq_range {α β X : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} {f : X → Measure β} {κ : (α → X) → Kernel α β}
    (hκ : ∀ x a, κ x a = f (x a)) :
    {ν : Kernel α β | ∀ a, ν a ∈ Set.range f} = Set.range κ := by
  ext ν
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose x hx using h
    exact ⟨x, Kernel.ext fun a ↦ (hκ x a).trans (hx a)⟩
  · rintro ⟨x, rfl⟩ a
    exact ⟨x a, (hκ x a).symm⟩

section Countable

variable {α β : Type*} [MeasurableSpace α] {_ : MeasurableSpace β} [Countable α]
  [MeasurableSingletonClass α]

/-- The kernel `Kernel.ofFunOfCountable f` maps `a` to `f a`. -/
@[simp]
theorem ofFunOfCountable_apply (f : α → Measure β) (a : α) : ofFunOfCountable f a = f a :=
  rfl

/-- The kernel `Kernel.ofFunOfCountable f` of a family of probability measures `f` is a Markov
kernel. -/
instance isMarkovKernel_ofFunOfCountable (f : α → Measure β) [∀ a, IsProbabilityMeasure (f a)] :
    IsMarkovKernel (ofFunOfCountable f) :=
  ⟨fun a ↦ by rw [ofFunOfCountable_apply]; infer_instance⟩

end Countable

/-- **Gluing finitely many kernels.** For a measurable function `Z` with values in a space with
measurable singletons and s-finite kernels `η i`, `i` in a finite set `s`, some s-finite kernel is
equal to `η (Z a) a` at every `a` with `Z a ∈ s`. -/
theorem exists_isSFiniteKernel_forall_apply_eq {α β ι : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} [MeasurableSpace ι] [MeasurableSingletonClass ι] {Z : α → ι}
    (hZ : Measurable Z) {s : Finset ι} {η : ι → Kernel α β}
    (hη : ∀ i ∈ s, IsSFiniteKernel (η i)) :
    ∃ κ : Kernel α β, IsSFiniteKernel κ ∧ ∀ a, Z a ∈ s → κ a = η (Z a) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, inferInstance, by simp⟩
  | insert i s _ ih =>
    rw [Finset.forall_mem_insert] at hη
    obtain ⟨κ, hκ, h⟩ := ih hη.2
    have := hη.1
    refine ⟨piecewise (hZ (measurableSet_singleton i)) (η i) κ, inferInstance, fun a ha ↦ ?_⟩
    by_cases hi : Z a = i
    · simp [piecewise_apply, hi]
    · simpa [piecewise_apply, hi] using h a (Finset.mem_of_mem_insert_of_ne ha hi)

end ProbabilityTheory.Kernel
