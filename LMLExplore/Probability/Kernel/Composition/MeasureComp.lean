/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Compositions of a measure with a kernel

Complements to Mathlib's `Mathlib.Probability.Kernel.Composition.MeasureComp`.

The composition `(κ ×ₖ η) ∘ₘ π` is the mixture under `π` of the product measures `κ k ⊗ η k`. The
integral of a product `f x * g y` against it is the mean under `π` of the products of the integrals
of `f` against `κ k` and of `g` against `η k`.

If a Markov kernel `κ : Kernel 𝓨 Ω` is carried by the fibers of a statistic `T : Ω → 𝓨`, that is,
`κ y` is carried by `T ⁻¹' {y}`, then the law of `T` under `κ ∘ₘ ν` is `ν`: the composition with
`κ` draws a point of the fiber of each `y`.

## Main statements

* `ProbabilityTheory.Kernel.lintegral_comp_prod_mul`:
  `∫⁻ f x * g y d((κ ×ₖ η) ∘ₘ π) = ∫⁻ (∫⁻ f dκ k) * (∫⁻ g dη k) dπ(k)`.
* `ProbabilityTheory.map_comp_eq_of_ae_eq`: `(κ ∘ₘ ν).map T = ν`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

section Prod

variable {K 𝓧 𝓨 : Type*} {mK : MeasurableSpace K} {m𝓧 : MeasurableSpace 𝓧}
  {m𝓨 : MeasurableSpace 𝓨}

/-- The integral of `f x * g y` against the mixture `(κ ×ₖ η) ∘ₘ π` of the product measures
`κ k ⊗ η k` is the mean under `π` of the products of the integrals of `f` and of `g`. -/
lemma Kernel.lintegral_comp_prod_mul {π : Measure K} (κ : Kernel K 𝓧) [IsSFiniteKernel κ]
    (η : Kernel K 𝓨) [IsSFiniteKernel η] {f : 𝓧 → ℝ≥0∞} {g : 𝓨 → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ p, f p.1 * g p.2 ∂((κ ×ₖ η) ∘ₘ π) = ∫⁻ k, (∫⁻ x, f x ∂κ k) * ∫⁻ y, g y ∂η k ∂π := by
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  refine lintegral_congr fun k ↦ ?_
  rw [Kernel.prod_apply, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

end Prod

variable {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨} {T : Ω → 𝓨}
  {κ : Kernel 𝓨 Ω}

/-- If `κ y` is a probability measure carried by the fiber `T ⁻¹' {y}` for `ν`-almost every `y`,
the law of `T` under `κ ∘ₘ ν` is `ν`. -/
theorem map_comp_eq_of_ae_eq [IsMarkovKernel κ] (hT : Measurable T) {ν : Measure 𝓨}
    (hκ : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, T x = y) : (κ ∘ₘ ν).map T = ν := by
  ext A hA
  rw [Measure.map_apply hT hA, Measure.bind_apply (hT hA) κ.aemeasurable,
    ← lintegral_indicator_one hA]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ] with y hκ
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy, Pi.one_apply, ← measure_univ (μ := κ y)]
    refine measure_congr ?_
    filter_upwards [hκ] with x hx
    simp [hx, hy]
  · rw [indicator_of_notMem hy]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hκ] with x hx
    simpa [hx] using hy

end ProbabilityTheory
