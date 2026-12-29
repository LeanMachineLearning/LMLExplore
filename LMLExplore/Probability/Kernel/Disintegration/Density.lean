/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Basic
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Conditional kernels given by densities

A finite measure `ρ` on a product `Ω × 𝓨` has a conditional kernel given the first coordinate if `𝓨`
is a nonempty standard Borel space (`MeasureTheory.Measure.condKernel`). On arbitrary measurable
spaces, it has one if `ρ` is absolutely continuous with respect to `ρ.fst ⊗ₘ η` for a Markov kernel
`η`, for example with respect to the product `ρ.fst.prod ν` with a probability measure `ν` (the case
`η = Kernel.const Ω ν`). The conditional kernel then has a jointly measurable density with respect
to `η`.

## Main statements

* `MeasureTheory.Measure.exists_isCondKernel_withDensity`: the existence of this kernel.

## Implementation notes

The statement is adapted from `exists_measurable_density_prod` in
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/CondProduct.lean`, in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the kernel `η` is constant.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨}

/-- **Disintegration by a density.** Let `ρ` be a finite measure on a product `Ω × 𝓨` of two
measurable spaces and `η` a Markov kernel from `Ω` to `𝓨`, such that `ρ` is absolutely continuous
with respect to `ρ.fst ⊗ₘ η`. Then there is a jointly measurable function `q` such that
`η.withDensity q` is a Markov kernel and a conditional kernel of `ρ`. -/
theorem exists_isCondKernel_withDensity {ρ : Measure (Ω × 𝓨)} [IsFiniteMeasure ρ]
    {η : Kernel Ω 𝓨} [IsMarkovKernel η] (hρ : ρ ≪ ρ.fst ⊗ₘ η) :
    ∃ q : Ω → 𝓨 → ℝ≥0∞, Measurable (Function.uncurry q) ∧ IsMarkovKernel (η.withDensity q) ∧
      ρ.IsCondKernel (η.withDensity q) := by
  classical
  set f := ρ.rnDeriv (ρ.fst ⊗ₘ η)
  have hf : Measurable f := measurable_rnDeriv _ _
  have hρf : (ρ.fst ⊗ₘ η).withDensity f = ρ := withDensity_rnDeriv_eq _ _ hρ
  have hm : Measurable fun x ↦ ∫⁻ y, f (x, y) ∂η x := hf.lintegral_kernel_prod_right'
  -- almost every section of the Radon-Nikodym derivative has integral `1`
  have hf1 : ∀ᵐ x ∂ρ.fst, ∫⁻ y, f (x, y) ∂η x = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm measurable_const fun s hs _ ↦ ?_
    have h : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set 𝓨) := by ext; simp
    rw [setLIntegral_const, one_mul, fst_apply hs]
    conv_rhs => rw [← hρf, withDensity_apply _ (measurable_fst hs), h,
      setLIntegral_compProd hf hs .univ]
    simp only [restrict_univ]
  -- replace the other sections by `1`
  set q : Ω → 𝓨 → ℝ≥0∞ := fun x y ↦ if ∫⁻ y, f (x, y) ∂η x = 1 then f (x, y) else 1
  have hq : Measurable (Function.uncurry q) :=
    .ite (measurable_fst (hm (measurableSet_singleton 1))) hf measurable_const
  have hq1 (x : Ω) : ∫⁻ y, q x y ∂η x = 1 := by
    by_cases hx : ∫⁻ y, f (x, y) ∂η x = 1 <;> simp [q, hx]
  have hMarkov : IsMarkovKernel (η.withDensity q) :=
    ⟨fun x ↦ ⟨by rw [Kernel.withDensity_apply' _ hq, setLIntegral_univ, hq1]⟩⟩
  refine ⟨q, hq, hMarkov, ⟨?_⟩⟩
  rw [compProd_withDensity hq]
  conv_rhs => rw [← hρf]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_compProd_of_ae_fst η (hm (measurableSet_singleton 1)) hf1] with p hp
  rw [Set.mem_singleton_iff] at hp
  simp [q, hp]

end MeasureTheory.Measure
