/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Tactic.Abel

/-!
# Rearrangement inequalities in a canonically ordered semiring

In a canonically ordered semiring, such as `ℕ`, `ℝ≥0` or `ℝ≥0∞`, the rearrangement
inequality `(b - a) * (d - c) ≥ 0` for `a ≤ b` and `c ≤ d` is stated with no subtraction, as
`a * d + b * c ≤ a * c + b * d`. Mathlib's `mul_add_mul_le_mul_add_mul` needs addition to be
order-reflecting, which fails in `ℝ≥0∞`. A special case is the correlation with an antitone
function: `(a - 1) * (φ a - φ 1) ≤ 0` for an antitone `φ`.

## Main statements

* `CanonicallyOrderedAdd.mul_add_mul_le_mul_add_mul`: `a * d + b * c ≤ a * c + b * d` for `a ≤ b`
  and `c ≤ d`.
* `mul_add_le_mul_add_of_antitone`: `a * φ a + φ 1 ≤ a * φ 1 + φ a` for an antitone `φ`.
-/

public section

/-- **The rearrangement inequality** `(b - a) * (d - c) ≥ 0` in a canonically ordered semiring,
written with no subtraction: `a * d + b * c ≤ a * c + b * d` for `a ≤ b` and `c ≤ d`. -/
theorem CanonicallyOrderedAdd.mul_add_mul_le_mul_add_mul {R : Type*} [Semiring R]
    [PartialOrder R] [CanonicallyOrderedAdd R] {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  obtain ⟨x, rfl⟩ := exists_add_of_le hab
  obtain ⟨z, rfl⟩ := exists_add_of_le hcd
  calc a * (c + z) + (a + x) * c = a * c + (a * c + a * z + x * c) := by
        simp only [mul_add, add_mul]; abel
    _ ≤ a * c + (a * c + a * z + x * c) + x * z := le_self_add
    _ = a * c + (a + x) * (c + z) := by simp only [mul_add, add_mul]; abel

variable {R : Type*} [Semiring R] [LinearOrder R] [CanonicallyOrderedAdd R]

/-- For an antitone `φ`, `(a - 1) * (φ a - φ 1) ≤ 0`, in the form
`a * φ a + φ 1 ≤ a * φ 1 + φ a` with no subtraction. -/
theorem mul_add_le_mul_add_of_antitone {φ : R → R} (hφ : Antitone φ) (a : R) :
    a * φ a + φ 1 ≤ a * φ 1 + φ a := by
  rcases le_total a 1 with ha | ha
  · simpa using CanonicallyOrderedAdd.mul_add_mul_le_mul_add_mul ha (hφ ha)
  · simpa [add_comm] using CanonicallyOrderedAdd.mul_add_mul_le_mul_add_mul ha (hφ ha)
