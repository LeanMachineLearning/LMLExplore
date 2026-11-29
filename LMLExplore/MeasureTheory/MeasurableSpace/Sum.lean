/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable singletons of a sum

Mathlib's measurable structure on a sum `α ⊕ β` (`Sum.instMeasurableSpace`) makes the images of
measurable sets under `Sum.inl` and `Sum.inr` measurable (`measurableSet_inl_image`,
`measurableSet_inr_image`). Hence `α ⊕ β` has measurable singletons whenever `α` and `β` do.
-/

public section

namespace Sum

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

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
