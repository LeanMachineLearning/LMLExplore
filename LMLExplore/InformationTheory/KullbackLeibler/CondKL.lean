/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.WithDensity
public import Statlib.Divergence.KullbackLeibler.CondKL
import LMLExplore.InformationTheory.KullbackLeibler.Continuity
import LMLExplore.InformationTheory.KullbackLeibler.Finite
import LMLExplore.InformationTheory.KullbackLeibler.WithDensity
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.Probability.Kernel.Disintegration.Density
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# The conditional relative entropy: kernels with a density, and finite spaces

The conditional relative entropy `condKL κ η μ` is the mean over `μ` of the relative entropies
`klDiv (κ a) (η a)` if the target is countably generated or the source is countable
(`ProbabilityTheory.condKL_eq_lintegral`). On arbitrary measurable spaces, this holds for finite
measures and kernels if `κ` has a jointly measurable density with respect to `η`. So a finite
measure `ρ` on a product `α × β` that is absolutely continuous with respect to `ρ.fst ⊗ₘ η`, for a
Markov kernel `η`, has a conditional kernel `κ` such that the mean over `ρ.fst` of the relative
entropies `klDiv (κ a) (η a)` is the relative entropy of `ρ` with respect to `ρ.fst ⊗ₘ η`.

For a finite measure `μ` on a finite space `α` and Markov kernels `κ η : Kernel α β` to a finite
space `β`, the conditional relative entropy `condKL κ η μ` is finite if `η a {b} ≠ 0` for every pair
`(a, b)` with a positive mass under `μ ⊗ₘ κ`. It is then the sum over the pairs of
`(μ ⊗ₘ κ) {(a, b)} * (log (κ a {b}) - log (η a {b}))`.

## Main statements

* `ProbabilityTheory.condKL_withDensity_left`: the conditional relative entropy as a mean, for a
  finite measure and finite kernels, the first one with a density with respect to the second one.
* `ProbabilityTheory.exists_isCondKernel_klDiv_eq_lintegral`: the conditional kernel of a finite
  measure `ρ` that is absolutely continuous with respect to `ρ.fst ⊗ₘ η`, for a Markov kernel `η`.
* `ProbabilityTheory.condKL_ne_top_of_forall_singleton`: the finiteness on finite spaces.
* `ProbabilityTheory.toReal_condKL_eq_sum`: the formula on finite spaces. The relative entropy of
  the two laws at each point does not appear in it, which makes it linear in the law `μ ⊗ₘ κ` of the
  pairs.
* `ProbabilityTheory.tendsto_condKL_of_tendsto_measure_singleton`: on finite spaces, the continuity
  in the second kernel for the convergence of the masses `η a {b}`, infinite values included.

## Implementation notes

The statements on kernels with a density are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/CondProduct.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where `η` is constant.
-/

public section

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {κ η : Kernel α β}

/-! ### Kernels with a density -/

section WithDensity

variable {q : α → β → ℝ≥0∞}

/-- For finite kernels `η` and `η.withDensity q`, with `q` jointly measurable, the relative entropy
of `η.withDensity q a` with respect to `η a` is the integral of `klFun ∘ q a`. -/
private lemma klDiv_withDensity_apply_left (η : Kernel α β) [IsFiniteKernel η]
    (hq : Measurable (Function.uncurry q)) [IsFiniteKernel (η.withDensity q)] (a : α) :
    klDiv (η.withDensity q a) (η a) = ∫⁻ b, ENNReal.ofReal (klFun (q a b).toReal) ∂η a := by
  have h := Kernel.withDensity_apply η hq a
  have : IsFiniteMeasure ((η a).withDensity (q a)) := by rw [← h]; infer_instance
  rw [h, klDiv_withDensity_left_self hq.of_uncurry_left.aemeasurable]

/-- For finite kernels `η` and `η.withDensity q`, with `q` jointly measurable, the relative entropy
of the measure `η.withDensity q a` with respect to `η a` is a measurable function of `a`. -/
lemma Kernel.measurable_klDiv_withDensity_left (η : Kernel α β) [IsFiniteKernel η]
    (hq : Measurable (Function.uncurry q)) [IsFiniteKernel (η.withDensity q)] :
    Measurable fun a ↦ klDiv (η.withDensity q a) (η a) := by
  simp_rw [klDiv_withDensity_apply_left η hq]
  exact Measurable.lintegral_kernel_prod_right (by fun_prop)

/-- **The conditional relative entropy of a kernel with a density.** For a finite measure `μ` and
finite kernels `η` and `η.withDensity q`, with `q` jointly measurable, the conditional relative
entropy of `η.withDensity q` with respect to `η` is the integral over `μ` of the relative entropies
of the measures `η.withDensity q a` with respect to `η a`. The measurable spaces are arbitrary. -/
theorem condKL_withDensity_left (μ : Measure α) [IsFiniteMeasure μ] (η : Kernel α β)
    [IsFiniteKernel η] (hq : Measurable (Function.uncurry q)) [IsFiniteKernel (η.withDensity q)] :
    condKL (η.withDensity q) η μ = ∫⁻ a, klDiv (η.withDensity q a) (η a) ∂μ := by
  have h := Measure.compProd_withDensity (μ := μ) (κ := η) hq
  have : IsFiniteMeasure ((μ ⊗ₘ η).withDensity fun p ↦ q p.1 p.2) := by
    rw [← h]; infer_instance
  have hq' : Measurable fun p : α × β ↦ q p.1 p.2 := hq
  simp_rw [klDiv_withDensity_apply_left η hq]
  rw [condKL, h, klDiv_withDensity_left_self hq'.aemeasurable,
    Measure.lintegral_compProd (by fun_prop)]

/-- **A conditional kernel whose mean relative entropy is the relative entropy of the joint law.**
Let `ρ` be a finite measure on a product `α × β` of two measurable spaces and `η` a Markov kernel
such that `ρ` is absolutely continuous with respect to `ρ.fst ⊗ₘ η`. Then `ρ` has a conditional
kernel `κ` which is a Markov kernel, such that `klDiv (κ a) (η a)` is a measurable function of `a`
and its integral over `ρ.fst` is the relative entropy of `ρ` with respect to `ρ.fst ⊗ₘ η`. -/
theorem exists_isCondKernel_klDiv_eq_lintegral {ρ : Measure (α × β)} [IsFiniteMeasure ρ]
    {η : Kernel α β} [IsMarkovKernel η] (hρ : ρ ≪ ρ.fst ⊗ₘ η) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ρ.IsCondKernel κ ∧
      (Measurable fun a ↦ klDiv (κ a) (η a)) ∧
      klDiv ρ (ρ.fst ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂ρ.fst := by
  obtain ⟨q, hq, hκ, hρq⟩ := Measure.exists_isCondKernel_withDensity hρ
  refine ⟨η.withDensity q, hκ, hρq, η.measurable_klDiv_withDensity_left hq, ?_⟩
  rw [← condKL_withDensity_left _ _ hq, condKL, ρ.disintegrate (η.withDensity q)]

end WithDensity

/-! ### Finite spaces -/

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β]

/-- On finite spaces, the conditional relative entropy `condKL κ η μ` is finite if `η a {b} ≠ 0` for
every pair `(a, b)` with a positive mass under `μ ⊗ₘ κ`. -/
lemma condKL_ne_top_of_forall_singleton [Finite α] [Finite β] [IsFiniteMeasure μ]
    [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : ∀ p : α × β, (μ ⊗ₘ κ) {p} ≠ 0 → η p.1 {p.2} ≠ 0) : condKL κ η μ ≠ ∞ :=
  klDiv_ne_top (Measure.absolutelyContinuous_compProd_of_forall_singleton h) .of_finite

/-- **The conditional relative entropy of two Markov kernels between finite spaces**, as the mean of
`log (κ a {b}) - log (η a {b})` under the law `μ ⊗ₘ κ` of the pairs `(a, b)`, if `η a {b} ≠ 0` for
every pair with a positive mass. -/
theorem toReal_condKL_eq_sum [Fintype α] [Fintype β] [IsFiniteMeasure μ] [IsMarkovKernel κ]
    [IsMarkovKernel η] (h : ∀ p : α × β, (μ ⊗ₘ κ) {p} ≠ 0 → η p.1 {p.2} ≠ 0) :
    (condKL κ η μ).toReal = ∑ p : α × β, (μ ⊗ₘ κ).real {p} *
      (Real.log ((κ p.1).real {p.2}) - Real.log ((η p.1).real {p.2})) := by
  rw [condKL, LMLExplore.toReal_klDiv_eq_sum_mul_log_div
    (Measure.absolutelyContinuous_compProd_of_forall_singleton h)]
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

/-- **Continuity of the conditional relative entropy in the second kernel, on finite spaces.** Let
`μ` be a finite measure and `κ` and `η` finite kernels between finite spaces with measurable
singletons. If, along a filter, the masses `ηs i a {b}` of s-finite kernels `ηs i` tend to `η a {b}`
for every pair `(a, b)`, then `condKL κ (ηs i) μ` tends to `condKL κ η μ`, which may be infinite. -/
theorem tendsto_condKL_of_tendsto_measure_singleton [Finite α] [Finite β] [IsFiniteMeasure μ]
    [IsFiniteKernel κ] [IsFiniteKernel η] {ι : Type*} {l : Filter ι} {ηs : ι → Kernel α β}
    [∀ i, IsSFiniteKernel (ηs i)]
    (h : ∀ a b, Tendsto (fun i ↦ ηs i a {b}) l (𝓝 (η a {b}))) :
    Tendsto (fun i ↦ condKL κ (ηs i) μ) l (𝓝 (condKL κ η μ)) := by
  refine tendsto_klDiv_of_tendsto_measure_singleton (fun _ ↦ tendsto_const_nhds) (fun p ↦ ?_)
    fun p hp _ ↦ .of_forall fun _ ↦ hp
  simp only [Measure.compProd_apply_singleton]
  exact ENNReal.Tendsto.const_mul (h p.1 p.2) (.inr (measure_ne_top _ _))

end ProbabilityTheory
