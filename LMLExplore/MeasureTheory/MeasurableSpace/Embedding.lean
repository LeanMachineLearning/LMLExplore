/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable equivalences of the coordinates of a product

Mathlib's `MeasurableEquiv.piCongrRight e` is the measurable equivalence of the products
`∀ i, X i` and `∀ i, Y i` given by a family `e` of measurable equivalences of the coordinates. This
file gives its underlying function and its inverse, as Mathlib does for `Equiv.piCongrRight`.
-/

public section

namespace MeasurableEquiv

variable {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

/-- The equivalence `MeasurableEquiv.piCongrRight e` applies `e i` to the coordinate `i`. -/
@[simp]
lemma coe_piCongrRight (e : ∀ i, X i ≃ᵐ Y i) : ⇑(piCongrRight e) = fun x i ↦ e i (x i) :=
  (rfl)

/-- The inverse of `MeasurableEquiv.piCongrRight e` is given by the inverses of the `e i`. -/
@[simp]
lemma piCongrRight_symm (e : ∀ i, X i ≃ᵐ Y i) :
    (piCongrRight e).symm = piCongrRight fun i ↦ (e i).symm :=
  (rfl)

end MeasurableEquiv
