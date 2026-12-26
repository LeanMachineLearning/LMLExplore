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
# Composition-products: pointwise congruence, piecewise kernels and constant kernels

The value of a composition-product of kernels `κ ⊗ₖ η` at a point `a` is the composition-product
of measures `κ a ⊗ₘ η.sectR a`, so it depends only on `κ a` and on the measures `η (a, b)`.
The composition-product of the restriction of a measure to a set `s` with a kernel equal to `κ` on
`s` and to `η` elsewhere is the one with `κ`, and on the complement of `s` it is the one with `η`.
The composition-product `μ ⊗ₘ Kernel.const α ν` of a measure with a constant kernel is the product
`μ.prod ν`, so a function integrable for `ν` is integrable in the second coordinate for it.

## Main statements

* `ProbabilityTheory.Kernel.compProd_apply_congr`: if `κ a = κ' a` and `η (a, b) = η' (a, b)`
  for all `b`, then `(κ ⊗ₖ η) a = (κ' ⊗ₖ η') a`.
* `MeasureTheory.Measure.restrict_compProd_piecewise`,
  `MeasureTheory.Measure.restrict_compl_compProd_piecewise`: the composition-products of the
  restrictions of a measure to `s` and to `sᶜ` with `Kernel.piecewise hs κ η`.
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

namespace MeasureTheory.Measure

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {s : Set α}
  [DecidablePred (· ∈ s)]

/-- On `s`, the kernel equal to `κ` on `s` and to `η` elsewhere can be replaced by `κ` in a
composition-product. -/
lemma restrict_compProd_piecewise (μ : Measure α) (κ η : Kernel α β) [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (hs : MeasurableSet s) :
    μ.restrict s ⊗ₘ Kernel.piecewise hs κ η = μ.restrict s ⊗ₘ κ :=
  compProd_congr ((ae_restrict_mem hs).mono fun x hx ↦ by simp [Kernel.piecewise_apply, hx])

/-- On the complement of `s`, the kernel equal to `κ` on `s` and to `η` elsewhere can be replaced by
`η` in a composition-product. -/
lemma restrict_compl_compProd_piecewise (μ : Measure α) (κ η : Kernel α β) [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (hs : MeasurableSet s) :
    μ.restrict sᶜ ⊗ₘ Kernel.piecewise hs κ η = μ.restrict sᶜ ⊗ₘ η :=
  compProd_congr ((ae_restrict_mem hs.compl).mono fun x hx ↦ by
    simp [Kernel.piecewise_apply, Set.notMem_of_mem_compl hx])

end MeasureTheory.Measure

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
