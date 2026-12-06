/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composition-products: pointwise congruence and constant kernels

The value of a composition-product of kernels `κ ⊗ₖ η` at a point `a` is the composition-product
of measures `κ a ⊗ₘ η.sectR a`, so it depends only on `κ a` and on the measures `η (a, b)`.
The composition-product `μ ⊗ₘ Kernel.const α ν` of a measure with a constant kernel is the product
`μ.prod ν`, so a function integrable for `ν` is integrable in the second coordinate for it.

## Main statements

* `ProbabilityTheory.Kernel.compProd_apply_congr`: if `κ a = κ' a` and `η (a, b) = η' (a, b)`
  for all `b`, then `(κ ⊗ₖ η) a = (κ' ⊗ₖ η') a`.
* `MeasureTheory.Integrable.comp_snd_compProd_const`: if `f` is integrable for `ν`, then
  `fun p ↦ f p.2` is integrable for `μ ⊗ₘ Kernel.const α ν`, for a finite measure `μ`.
-/

public section

open ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {κ κ' : Kernel α β} {η η' : Kernel (α × β) γ} {a : α}

/-- Two composition-products of kernels agree at a point `a` if the first kernels agree at `a`
and the second kernels agree at every `(a, b)`. -/
lemma compProd_apply_congr [IsSFiniteKernel κ] [IsSFiniteKernel κ'] [IsSFiniteKernel η]
    [IsSFiniteKernel η'] (hκ : κ a = κ' a) (hη : ∀ b, η (a, b) = η' (a, b)) :
    (κ ⊗ₖ η) a = (κ' ⊗ₖ η') a := by
  rw [compProd_apply_eq_compProd_sectR, compProd_apply_eq_compProd_sectR, hκ]
  congr 1
  ext b : 1
  exact hη b

end ProbabilityTheory.Kernel

namespace MeasureTheory.Integrable

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E]
  {ν : Measure β} {f : β → E}

/-- If `f` is integrable for `ν`, then `fun p ↦ f p.2` is integrable for the composition-product
`μ ⊗ₘ Kernel.const α ν` of a finite measure `μ` and the constant kernel of `ν`. -/
lemma comp_snd_compProd_const [SFinite ν] (hf : Integrable f ν) (μ : Measure α)
    [IsFiniteMeasure μ] : Integrable (fun p ↦ f p.2) (μ ⊗ₘ Kernel.const α ν) := by
  rw [Measure.compProd_const]
  exact hf.comp_snd μ

end MeasureTheory.Integrable
