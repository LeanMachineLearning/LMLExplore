/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Correlation with an antitone function in a canonically ordered semiring

For an antitone `φ`, `(a - 1) * (φ a - φ 1) ≤ 0`. In a canonically ordered commutative semiring,
such as `ℕ`, `ℝ≥0` or `ℝ≥0∞`, this is stated with no subtraction, as
`a * φ a + φ 1 ≤ a * φ 1 + φ a`.

## Main statements

* `mul_add_le_mul_add_of_antitone`: `a * φ a + φ 1 ≤ a * φ 1 + φ a` for an antitone `φ`.
-/

public section

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [CanonicallyOrderedAdd R]

/-- For an antitone `φ`, `(a - 1) * (φ a - φ 1) ≤ 0`, in the form
`a * φ a + φ 1 ≤ a * φ 1 + φ a` with no subtraction. -/
theorem mul_add_le_mul_add_of_antitone {φ : R → R} (hφ : Antitone φ) (a : R) :
    a * φ a + φ 1 ≤ a * φ 1 + φ a := by
  rcases le_total a 1 with ha | ha
  · obtain ⟨d, hd⟩ := exists_add_of_le (hφ ha)
    rw [hd]
    calc a * (φ 1 + d) + φ 1 = a * φ 1 + φ 1 + a * d := by ring
      _ ≤ a * φ 1 + φ 1 + d := by gcongr; exact mul_le_of_le_one_left zero_le ha
      _ = a * φ 1 + (φ 1 + d) := by ring
  · obtain ⟨d, hd⟩ := exists_add_of_le (hφ ha)
    rw [hd]
    calc a * φ a + (φ a + d) = a * φ a + φ a + d := by ring
      _ ≤ a * φ a + φ a + a * d := by gcongr; exact le_mul_of_one_le_left zero_le ha
      _ = a * (φ a + d) + φ a := by ring
