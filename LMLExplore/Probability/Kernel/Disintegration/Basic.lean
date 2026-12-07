/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Basic

/-!
# Disintegration of a product measure

A product measure `μ.prod ν` with `ν` a probability measure is disintegrated by the constant kernel
`Kernel.const α ν`: the second coordinate is independent of the first, with law `ν`. This is the
conditional kernel of a product for Mathlib's predicate `MeasureTheory.Measure.IsCondKernel`, so
that statements about measures `ρ` with a conditional kernel `ρCond` apply to products.

## Main statements

* `MeasureTheory.Measure.instIsCondKernelProdConst`: `(μ.prod ν).IsCondKernel (Kernel.const α ν)`
  for a probability measure `ν`.
* `MeasureTheory.Measure.instIsCondKernelMapSwapProdConst`: read with the second coordinate first,
  `((μ.prod ν).map Prod.swap).IsCondKernel (Kernel.const Ω μ)` for a probability measure `μ`.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {α Ω : Type*} {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω}

/-- The constant kernel `Kernel.const α ν` disintegrates the product `μ.prod ν` of a measure `μ`
and a probability measure `ν`. -/
instance instIsCondKernelProdConst (μ : Measure α) [SFinite μ] (ν : Measure Ω)
    [IsProbabilityMeasure ν] : (μ.prod ν).IsCondKernel (Kernel.const α ν) where
  disintegrate := by rw [fst_prod, compProd_const]

/-- The constant kernel `Kernel.const Ω μ` disintegrates the product `μ.prod ν` of a probability
measure `μ` and a measure `ν`, read with the second coordinate first. -/
instance instIsCondKernelMapSwapProdConst (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [SFinite ν] : ((μ.prod ν).map Prod.swap).IsCondKernel (Kernel.const Ω μ) := by
  rw [prod_swap]
  exact instIsCondKernelProdConst ν μ

end MeasureTheory.Measure
