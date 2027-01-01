/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
import TauCeti.Algebra.Order.Rearrangement

/-!
# Correlation with an antitone function in a canonically ordered semiring

In a canonically ordered semiring, such as `ℕ`, `ℝ≥0` or `ℝ≥0∞`, Tau Ceti's
`TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd` states the rearrangement inequality
`(b - a) * (d - c) ≥ 0` for `a ≤ b` and `c ≤ d` with no subtraction. A special case is the
correlation with an antitone function: `(a - 1) * (φ a - φ 1) ≤ 0` for an antitone `φ`.

## Main statements

* `mul_add_le_mul_add_of_antitone`: `a * φ a + φ 1 ≤ a * φ 1 + φ a` for an antitone `φ`.
-/

public section

variable {R : Type*} [Semiring R] [LinearOrder R] [CanonicallyOrderedAdd R]

/-- For an antitone `φ`, `(a - 1) * (φ a - φ 1) ≤ 0`, in the form
`a * φ a + φ 1 ≤ a * φ 1 + φ a` with no subtraction. -/
theorem mul_add_le_mul_add_of_antitone {φ : R → R} (hφ : Antitone φ) (a : R) :
    a * φ a + φ 1 ≤ a * φ 1 + φ a := by
  rcases le_total a 1 with ha | ha
  · simpa using TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd ha (hφ ha)
  · simpa [add_comm] using TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd ha (hφ ha)
