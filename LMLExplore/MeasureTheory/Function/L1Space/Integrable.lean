/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real

/-!
# Integrability of powers, of functions with integrable parts, and of inverse masses of points

Under a finite measure, the powers `f ^ j` with `j ≤ k` of a function `f` in `L^k` are integrable.
Mathlib has this for the powers of the norm (`MeasureTheory.MemLp.integrable_norm_pow'`). For a real
random variable, these are the functions whose integrals are the moments of order at most `k`.

A real function is integrable when its positive and negative parts have finite integrals.

On a countable space whose points have finite mass, the inverse `x ↦ (μ {x})⁻¹` of the masses of the
points is integrable exactly when `μ` has finitely many atoms.

## Main statements

* `MeasureTheory.MemLp.integrable_pow_of_le`: `f ^ j` is integrable for `j ≤ k` and `f` in `L^k`.
* `MeasureTheory.integrable_of_lintegral_ofReal_ne_top`: an almost everywhere strongly measurable
  real function whose positive and negative parts have finite integrals is integrable.
* `MeasureTheory.integrable_inv_measureReal_singleton_iff`: on a countable space whose points have
  finite mass, `x ↦ (μ.real {x})⁻¹` is integrable exactly when finitely many points have nonzero
  mass.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- Under a finite measure, the power `f ^ j` of a function `f` in `L^k` is integrable for
`j ≤ k`. -/
theorem MemLp.integrable_pow_of_le {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] [NormedDivisionRing 𝕜] {f : α → 𝕜} {j k : ℕ} (hf : MemLp f k μ)
    (hjk : j ≤ k) : Integrable (fun x ↦ f x ^ j) μ := by
  refine (integrable_norm_iff (hf.aestronglyMeasurable.pow j)).1 ?_
  simpa only [Pi.pow_apply, norm_pow] using
    (hf.mono_exponent (Nat.cast_le.2 hjk)).integrable_norm_pow'

/-- An almost everywhere strongly measurable real function whose positive part and negative part
have finite integrals is integrable. -/
theorem integrable_of_lintegral_ofReal_ne_top {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hpos : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞)
    (hneg : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ∞) : Integrable f μ := by
  refine ⟨hf, ?_⟩
  have h (x : ℝ) : ‖x‖ₑ ≤ ENNReal.ofReal x + ENNReal.ofReal (-x) := by
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx]
  refine (lintegral_mono fun x ↦ h (f x)).trans_lt ?_
  rw [lintegral_add_left' hf.aemeasurable.ennreal_ofReal]
  exact ENNReal.add_lt_top.2 ⟨hpos.lt_top, hneg.lt_top⟩

/-- On a countable space with measurable singletons, if every point has finite mass, the inverse of
the masses of the points is integrable exactly when finitely many points have nonzero mass. -/
theorem integrable_inv_measureReal_singleton_iff {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ : Measure α} (hμ : ∀ x, μ {x} ≠ ∞) :
    Integrable (fun x ↦ (μ.real {x})⁻¹) μ ↔ {x | μ {x} ≠ 0}.Finite := by
  have h : ∫⁻ x, ‖(μ.real {x})⁻¹‖ₑ ∂μ = ∫⁻ x, (μ {x})⁻¹ ∂μ := by
    simp_rw [lintegral_countable']
    refine tsum_congr fun x ↦ ?_
    by_cases hx : μ {x} = 0
    · simp [hx]
    · rw [eNorm_inv (by simp [measureReal_eq_zero_iff (hμ x), hx]),
        Real.eNorm_of_nonneg measureReal_nonneg, ofReal_measureReal (hμ x)]
  rw [Integrable, and_iff_right Measurable.of_discrete.aestronglyMeasurable, HasFiniteIntegral, h,
    lintegral_inv_measure_singleton hμ, ENat.toENNReal_lt_top, Set.encard_lt_top_iff]

end MeasureTheory
