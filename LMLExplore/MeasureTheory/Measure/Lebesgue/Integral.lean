/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Integrals over the real line and over the half-line

The integral of a function over `ℝ` is the sum of two integrals over `(0, ∞)`: that of the function
and that of its reflection. Mathlib has the case of a function of `|x|`, `integral_comp_abs`.

## Main statements

* `MeasureTheory.integral_eq_integral_Ioi_add_integral_Ioi_comp_neg`: for an integrable `f`, the
  integral `∫ x, f x` is `∫ x in Ioi 0, f x` plus `∫ x in Ioi 0, f (-x)`.
-/

public section

open Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral over `ℝ` of an integrable function is the sum of the integrals over `(0, ∞)` of the
function and of its reflection. -/
theorem integral_eq_integral_Ioi_add_integral_Ioi_comp_neg {f : ℝ → E} (hf : Integrable f) :
    ∫ x, f x = (∫ x in Ioi 0, f x) + ∫ x in Ioi 0, f (-x) := by
  rw [integral_comp_neg_Ioi, neg_zero, add_comm,
    intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn]

end MeasureTheory
