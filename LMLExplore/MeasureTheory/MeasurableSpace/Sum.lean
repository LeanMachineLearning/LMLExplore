/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable singletons of a sum, and measurable functions of a sum and a parameter

Mathlib's measurable structure on a sum `α ⊕ β` (`Sum.instMeasurableSpace`) makes the images of
measurable sets under `Sum.inl` and `Sum.inr` measurable (`measurableSet_inl_image`,
`measurableSet_inr_image`). Hence `α ⊕ β` has measurable singletons whenever `α` and `β` do.

A function on `α ⊕ β` is measurable as soon as its two restrictions are (`measurable_fun_sum`), and
the same holds for a function on `(α ⊕ β) × γ` (`MeasureTheory.measurable_fun_sum_prod`).
-/

public section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A function on `(α ⊕ β) × γ` is measurable if its restrictions to `α × γ` and to `β × γ` are
measurable. -/
theorem MeasureTheory.measurable_fun_sum_prod {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {f : (α ⊕ β) × γ → δ} (hl : Measurable fun p : α × γ ↦ f (Sum.inl p.1, p.2))
    (hr : Measurable fun p : β × γ ↦ f (Sum.inr p.1, p.2)) : Measurable f :=
  (MeasurableEquiv.sumProdDistrib α β γ).symm.measurable_comp_iff.1 (measurable_fun_sum hl hr)

namespace Sum

/-- A sum has measurable singletons when both of its summands do. -/
instance instMeasurableSingletonClass [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    MeasurableSingletonClass (α ⊕ β) where
  measurableSet_singleton x := by
    rcases x with a | b
    · rw [← Set.image_singleton]
      exact (measurableSet_singleton a).inl_image
    · rw [← Set.image_singleton]
      exact (measurableSet_singleton b).inr_image

end Sum
