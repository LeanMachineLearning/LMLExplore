/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Kernels and families of measures

## Main statements

* `ProbabilityTheory.Kernel.deterministic_apply_singleton_eq_zero_iff`: the deterministic kernel of
  `f` gives mass `0` to `{b}` at `a` if and only if `f a ≠ b`.
* `ProbabilityTheory.Kernel.deterministic_real_singleton`: the real mass that the deterministic
  kernel of `f` gives to `{b}` at `a` is `Pi.single (f a) 1 b`.
* `ProbabilityTheory.Kernel.measurable_apply_singleton`: for an s-finite kernel `κ` to a space with
  a measurable diagonal, `(x, y) ↦ κ x {y}` is measurable.
* `ProbabilityTheory.Kernel.measurable_map_of_measurable_uncurry`: for an s-finite kernel `κ` and a
  jointly measurable `f`, the image of `κ a` by `f a` is a measurable function of `a`.
* `ProbabilityTheory.Kernel.setOf_forall_mem_range_eq_range`: the kernels whose values all lie in
  the range of a family `f` of measures are the range of a parametrization `κ` of the kernels
  `a ↦ f (x a)`.
* `ProbabilityTheory.Kernel.ofFunOfCountable_apply`: `Kernel.ofFunOfCountable f a = f a`.
* `ProbabilityTheory.Kernel.isMarkovKernel_ofFunOfCountable`: the kernel `Kernel.ofFunOfCountable f`
  of a family of probability measures `f` is a Markov kernel.
* `ProbabilityTheory.Kernel.exists_isMarkovKernel_apply_eq_and_forall_ne`: the value of a Markov
  kernel at one point can be replaced by any probability measure.
* `ProbabilityTheory.Kernel.exists_isSFiniteKernel_forall_apply_eq`: finitely many s-finite kernels
  `η i`, `i ∈ s`, glued along the values of a measurable function `Z` into a space with measurable
  singletons, form an s-finite kernel equal to `η (Z a) a` at every `a` with `Z a ∈ s`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

/-- The deterministic kernel of `f` gives mass `0` to the singleton `{b}` at `a` if and only if
`f a ≠ b`. -/
@[simp]
theorem deterministic_apply_singleton_eq_zero_iff {α β : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f) {a : α}
    {b : β} : deterministic f hf a {b} = 0 ↔ f a ≠ b := by
  simp [deterministic_apply' hf a (measurableSet_singleton b)]

/-- The real mass that the deterministic kernel of `f` gives to the singleton `{b}` at `a` is
`Pi.single (f a) 1 b`: `1` if `b = f a` and `0` otherwise. -/
@[simp]
theorem deterministic_real_singleton {α β : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β}
    [MeasurableSingletonClass β] [DecidableEq β] {f : α → β} (hf : Measurable f) (a : α) (b : β) :
    (deterministic f hf a).real {b} = (Pi.single (f a) 1 : β → ℝ) b := by
  simp [deterministic_apply, Set.indicator_apply, Pi.single_apply, eq_comm]

/-- The mass `κ x {y}` that an s-finite kernel gives to the points is a measurable function of the
pair `(x, y)`, for a target space with a measurable diagonal, such as a countable space with
measurable singletons or a standard Borel space. -/
theorem measurable_apply_singleton {α β : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β}
    [MeasurableEq β] (κ : Kernel α β) [IsSFiniteKernel κ] :
    Measurable fun p : α × β ↦ κ p.1 {p.2} := by
  have h : MeasurableSet {q : (α × β) × β | q.2 = q.1.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  -- the section of this set at the pair `p` is `{p.2}`
  exact measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) h

/-- For an s-finite kernel `κ` and a jointly measurable function `f`, the image of the measure `κ a`
by the map `f a` is a measurable function of `a`. This is Tau Ceti's
`TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry` with a measure that depends
on `a`. -/
theorem measurable_map_of_measurable_uncurry {α β γ : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} {_ : MeasurableSpace γ} (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : α → β → γ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ (κ a).map (f a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h (a : α) : (κ a).map (f a) s = κ a (Prod.mk a ⁻¹' (Function.uncurry f ⁻¹' s)) :=
    Measure.map_apply (hf.comp measurable_prodMk_left) hs
  simp_rw [h]
  exact measurable_kernel_prodMk_left (hf hs)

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

/-- The value of a Markov kernel on a countable space at one point `a` can be replaced by any
probability measure `Q`: some Markov kernel has the value `Q` at `a` and the values of `κ`
elsewhere. -/
theorem exists_isMarkovKernel_apply_eq_and_forall_ne (κ : Kernel α β) [IsMarkovKernel κ] (a : α)
    (Q : Measure β) [IsProbabilityMeasure Q] :
    ∃ κ' : Kernel α β, IsMarkovKernel κ' ∧ κ' a = Q ∧ ∀ b ≠ a, κ' b = κ b := by
  classical
  refine ⟨ofFunOfCountable (Function.update (fun b ↦ κ b) a Q), ⟨fun b ↦ ?_⟩, by simp,
    fun b hb ↦ by simp [Function.update_of_ne hb]⟩
  rcases eq_or_ne b a with rfl | hb
  · simpa
  · rw [ofFunOfCountable_apply, Function.update_of_ne hb]
    infer_instance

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
