/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability on a product of a family bounded below

A family `f t` of real functions, jointly measurable in `(t, x)`, bounded below by a constant and
with integrals bounded above uniformly in `t`, is integrable on the product of two finite measures.
Its absolute value is at most `f t x + 2 |m|` for a lower bound `m`, whose integrals are bounded.
Fubini's theorem then exchanges the order of integration, as for a mixture of constraints with
nonpositive means.

## Main statements

* `MeasureTheory.integrable_uncurry_of_le_of_integral_le`: the integrability criterion above.
-/

public section

open Set Function

namespace MeasureTheory

variable {T X : Type*} {mT : MeasurableSpace T} {mX : MeasurableSpace X} {ν : Measure T}
  {μ : Measure X}

/-- A family `f t` of real functions, almost everywhere strongly measurable in `(t, x)` for
`ν.prod μ`, almost everywhere at least `m` and integrable with integral at most `C` for `ν`-almost
every `t`, is integrable on `ν.prod μ` when `ν` and `μ` are finite. -/
theorem integrable_uncurry_of_le_of_integral_le [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {f : T → X → ℝ} (hf : AEStronglyMeasurable (uncurry f) (ν.prod μ)) {m C : ℝ}
    (hm : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, m ≤ f t x) (hfi : ∀ᵐ t ∂ν, Integrable (f t) μ)
    (hC : ∀ᵐ t ∂ν, ∫ x, f t x ∂μ ≤ C) :
    Integrable (uncurry f) (ν.prod μ) := by
  refine (integrable_prod_iff hf).2 ⟨hfi, ?_⟩
  -- `|f t x| ≤ f t x + 2 |m|`, whose integral is at most `C + 2 |m| μ X`
  refine (integrable_const (C + 2 * |m| * μ.real univ)).mono' hf.norm.integral_prod_right' ?_
  filter_upwards [hm, hfi, hC] with t hmt hft hCt
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ x, ‖uncurry f (t, x)‖ ∂μ ≤ ∫ x, f t x + 2 * |m| ∂μ := by
        refine integral_mono_ae hft.norm (hft.add (integrable_const _)) ?_
        filter_upwards [hmt] with x hx
        simp only [uncurry_apply_pair, Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [neg_abs_le m], by linarith [abs_nonneg m]⟩
    _ ≤ C + 2 * |m| * μ.real univ := by
        rw [integral_add hft (integrable_const _), integral_const, smul_eq_mul]
        linarith

end MeasureTheory
