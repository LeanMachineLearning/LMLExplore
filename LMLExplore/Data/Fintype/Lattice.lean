/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Fintype.Lattice

/-!
# Largest and smallest values on a finite type, with a point or a value excluded

A function from a finite type to a linear order attains its largest value
(`Finite.exists_max`). If it does not attain it at the point `a` only, that is if some `b ≠ a` has
`f a ≤ f b`, then it attains it at some point other than `a`.

The values of such a function that differ from a given `a` have a lower bound that also differs from
`a`. For `a = 0` and a function with values in `[0, ∞]`, this is a positive lower bound of the
positive values.

## Main statements

* `Finite.exists_ne_forall_le`: if `f a ≤ f b` for some `b ≠ a`, then `f` is maximal at some
  `b ≠ a`.
* `Finite.exists_ne_forall_ne_le`: some `c ≠ a` is at most all the values of `f` that are not `a`.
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

/-- For a function `f` from a finite type to a nontrivial linear order and any `a`, there is `c ≠ a`
that is at most all the values of `f` that are not `a`. -/
theorem Finite.exists_ne_forall_ne_le {ι β : Type*} [Finite ι] [LinearOrder β] [Nontrivial β]
    (f : ι → β) (a : β) : ∃ c ≠ a, ∀ i, f i ≠ a → c ≤ f i := by
  classical
  cases nonempty_fintype ι
  by_cases! h : ∃ i, f i ≠ a
  · obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter (f · ≠ a)).exists_min_image f
      (by simpa [Finset.Nonempty] using h)
    exact ⟨f i, by simpa using hi, by simpa using hmin⟩
  · obtain ⟨c, hc⟩ := exists_ne a
    exact ⟨c, hc, fun i hi ↦ absurd (h i) hi⟩
