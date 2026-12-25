/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup

/-!
# Functions with a bounded essential oscillation

If the values of a real function at almost all pairs of points differ by at most `δ`, the function
is almost everywhere within `δ / 2` of a constant. The constant is the middle of the interval of
length `δ` that starts at the essential infimum.

## Main statements

* `MeasureTheory.exists_ae_abs_sub_le_div_two`: if `|f x - f y| ≤ δ` for almost every `x` and
  almost every `y`, there is `c` with `|f x - c| ≤ δ / 2` for almost every `x`.
-/

public section

open Filter

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- If `|f x - f y| ≤ δ` for `μ`-almost every `x` and `μ`-almost every `y`, there is a constant `c`
such that `|f x - c| ≤ δ / 2` for `μ`-almost every `x`. The function `f` need not be measurable. -/
theorem exists_ae_abs_sub_le_div_two {f : α → ℝ} {δ : ℝ}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, |f x - f y| ≤ δ) :
    ∃ c, ∀ᵐ x ∂μ, |f x - c| ≤ δ / 2 := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  obtain ⟨x₀, hx₀⟩ := h.exists
  have hbdd : IsBoundedUnder (· ≥ ·) (ae μ) f :=
    ⟨f x₀ - δ, eventually_map.2 (hx₀.mono fun y hy ↦ by linarith [(abs_le.1 hy).2])⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae μ) f :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨f x₀ + δ, eventually_map.2 (hx₀.mono fun y hy ↦ by linarith [(abs_le.1 hy).1])⟩
  refine ⟨essInf f μ + δ / 2, ?_⟩
  filter_upwards [h, ae_essInf_le hbdd] with x hx hx'
  have hle : f x - δ ≤ essInf f μ :=
    le_essInf_of_ae_le _ (hx.mono fun y hy ↦ by linarith [(abs_le.1 hy).2]) hcobdd
  exact abs_le.2 ⟨by linarith, by linarith⟩

end MeasureTheory
