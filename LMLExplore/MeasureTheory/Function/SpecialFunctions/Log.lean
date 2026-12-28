/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Integrability of truncated logarithms

The logarithm grows more slowly than every power, so for a finite measure, the logarithm of an
integrable function, truncated from below at a positive level, is in every `Lᵖ` with `p < ∞`.

## Main statements

* `MeasureTheory.Integrable.memLp_log_max`: `x ↦ log (max (f x) c)` is in `Lᵖ` for `f` integrable,
  `c > 0` and `p ≠ ∞`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- For a finite measure, an integrable function `f`, a level `c > 0` and an exponent `p ≠ ∞`, the
function `x ↦ log (max (f x) c)` is in `Lᵖ`. -/
theorem Integrable.memLp_log_max {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun x ↦ Real.log (max (f x) c)) p μ := by
  have hm : AEStronglyMeasurable (fun x ↦ Real.log (max (f x) c)) μ :=
    (hf.aemeasurable.max aemeasurable_const).log.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hm
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- the function `|f| ^ (1 / p)` is in `Lᵖ`
  have hfp : MemLp (fun x ↦ ‖f x‖ ^ p.toReal⁻¹) p μ := by
    simpa using (memLp_one_iff_integrable.2 hf).norm_rpow_div p⁻¹
  refine ((memLp_const |Real.log c|).add (hfp.const_mul p.toReal)).mono' hm
    (ae_of_all _ fun x ↦ ?_)
  have hpow : 0 ≤ p.toReal * ‖f x‖ ^ p.toReal⁻¹ := by positivity
  rw [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total (max (f x) c) 1 with h1 | h1
  · -- both logarithms are nonpositive
    have hle := Real.log_le_log hc (le_max_right (f x) c)
    have h0 := Real.log_nonpos (hc.le.trans (le_max_right _ _)) h1
    rw [abs_of_nonpos h0, abs_of_nonpos (hle.trans h0)]
    linarith
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    rcases le_total (f x) c with h | h
    · rw [max_eq_right h]
      linarith [le_abs_self (Real.log c)]
    · rw [max_eq_left h]
      have h2 := Real.log_le_rpow_div (hc.le.trans h) (inv_pos.2 hp')
      rw [div_inv_eq_mul, mul_comm] at h2
      rw [Real.norm_of_nonneg (hc.le.trans h)]
      linarith [abs_nonneg (Real.log c)]

end MeasureTheory
