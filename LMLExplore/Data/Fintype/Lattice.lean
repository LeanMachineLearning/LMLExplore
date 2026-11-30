/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Fintype.Lattice

/-!
# Largest values on a finite type, away from a point

A function from a finite type to a linear order attains its largest value
(`Finite.exists_max`). If it does not attain it at the point `a` only, that is if some `b ≠ a` has
`f a ≤ f b`, then it attains it at some point other than `a`.

## Main statements

* `Finite.exists_ne_forall_le`: if `f a ≤ f b` for some `b ≠ a`, then `f` is maximal at some
  `b ≠ a`.
-/

public section

/-- If a function `f` from a finite type to a linear order has `f a ≤ f b` for some `b ≠ a`, then
it attains its largest value at some `b ≠ a`. -/
theorem Finite.exists_ne_forall_le {ι β : Type*} [Finite ι] [LinearOrder β] {f : ι → β} {a : ι}
    (h : ∃ b ≠ a, f a ≤ f b) : ∃ b ≠ a, ∀ c, f c ≤ f b := by
  obtain ⟨b, hba, hab⟩ := h
  have : Nonempty ι := ⟨a⟩
  obtain ⟨d, hd⟩ := Finite.exists_max f
  rcases eq_or_ne d a with rfl | hda
  · exact ⟨b, hba, fun c ↦ (hd c).trans hab⟩
  · exact ⟨d, hda, hd⟩
