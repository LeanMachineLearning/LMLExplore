/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Sigma

/-!
# Measurable maps between sigma types

A complement to `LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Sigma`.

## Main statements

* `Measurable.sigma_map`: the map `Sigma.map f₁ f₂` between two sigma types, which sends `⟨i, x⟩` to
  `⟨f₁ i, f₂ i x⟩`, is measurable when every `f₂ i` is.
-/

public section

/-- The map `Sigma.map f₁ f₂` between two sigma types is measurable if every `f₂ i` is measurable,
whatever the map `f₁` of the indices is. -/
@[fun_prop]
lemma Measurable.sigma_map {ι κ : Type*} {α : ι → Type*} {β : κ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ k, MeasurableSpace (β k)] {f₁ : ι → κ}
    {f₂ : ∀ i, α i → β (f₁ i)} (hf : ∀ i, Measurable (f₂ i)) : Measurable (Sigma.map f₁ f₂) :=
  measurable_sigma fun i ↦ (measurable_sigmaMk (f₁ i)).comp (hf i)
