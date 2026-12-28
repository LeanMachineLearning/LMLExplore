/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Forms of Pinsker's inequality

Tau Ceti proves Pinsker's inequality `etvDist μ ν ^ 2 ≤ 2 * klDiv μ ν` for probability measures,
in `ℝ≥0∞` (`TauCeti.etvDist_sq_le_two_mul_klDiv`). This file states it for the real total
variation distance `tvDist`, at finite relative entropy, in the two forms in which lower bounds use
it: `tvDist μ ν ^ 2 ≤ 2 * KL` and `tvDist μ ν / 2 ≤ √(KL / 2)`, where `KL = (klDiv μ ν).toReal`.
The second form is also given in `ℝ≥0∞`, where the relative entropy may be infinite. It bounds the
difference of the integrals of a bounded function under the two probability measures.

## Main statements

* `LMLExplore.tvDist_sq_le_two_mul_toReal_klDiv`: `tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal`.
* `LMLExplore.tvDist_div_two_le_sqrt_toReal_klDiv_div_two`:
  `tvDist μ ν / 2 ≤ √((klDiv μ ν).toReal / 2)`.
* `LMLExplore.etvDist_div_two_le_klDiv_div_two_rpow`:
  `etvDist μ ν / 2 ≤ (klDiv μ ν / 2) ^ (1 / 2)`.
* `LMLExplore.lintegral_le_lintegral_add_mul_klDiv_div_two_rpow`: for `0 ≤ f ≤ c`,
  `∫⁻ f ∂ν ≤ ∫⁻ f ∂μ + c * (klDiv μ ν / 2) ^ (1 / 2)`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Section 14.2.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace LMLExplore

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Pinsker's inequality** for the real total variation distance: for probability measures at
finite relative entropy, `tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal`. -/
theorem tvDist_sq_le_two_mul_toReal_klDiv (h : klDiv μ ν ≠ ∞) :
    tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
  have h2 := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [← ENNReal.ofReal_toReal h, ← ofReal_tvDist, ← ENNReal.ofReal_pow tvDist_nonneg,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- **Pinsker's inequality** for the real total variation distance, in the form
`tvDist μ ν / 2 ≤ √((klDiv μ ν).toReal / 2)`, for probability measures at finite relative
entropy. -/
theorem tvDist_div_two_le_sqrt_toReal_klDiv_div_two (h : klDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤ √((klDiv μ ν).toReal / 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [tvDist_sq_le_two_mul_toReal_klDiv h]

/-- **Pinsker's inequality** in `ℝ≥0∞`, in the form `etvDist μ ν / 2 ≤ (klDiv μ ν / 2) ^ (1 / 2)`,
for probability measures. The relative entropy may be infinite. -/
theorem etvDist_div_two_le_klDiv_div_two_rpow :
    etvDist μ ν / 2 ≤ (klDiv μ ν / 2) ^ (1 / 2 : ℝ) := by
  rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_ofNat]
  calc (etvDist μ ν / 2) ^ 2 = etvDist μ ν ^ 2 * (2⁻¹ * 2⁻¹) := by rw [div_eq_mul_inv]; ring
  _ ≤ 2 * klDiv μ ν * (2⁻¹ * 2⁻¹) := by gcongr; exact TauCeti.etvDist_sq_le_two_mul_klDiv
  _ = klDiv μ ν / 2 * (2 * 2⁻¹) := by rw [div_eq_mul_inv]; ring
  _ = klDiv μ ν / 2 := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **Integrals of a bounded function under two laws at a small relative entropy.** For probability
measures `μ` and `ν` and a function `f` with values in `[0, c]` `ν`-almost everywhere, the integral
of `f` against `ν` is at most its integral against `μ` plus `c * (klDiv μ ν / 2) ^ (1 / 2)`. The
relative entropy may be infinite. -/
theorem lintegral_le_lintegral_add_mul_klDiv_div_two_rpow {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ᵐ x ∂ν, f x ≤ c) :
    ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ + c * (klDiv μ ν / 2) ^ (1 / 2 : ℝ) := by
  refine (lintegral_le_lintegral_add_mul_etvDist_div_two (ν := μ) (by simp) hf).trans ?_
  rw [etvDist_comm]
  gcongr
  exact etvDist_div_two_le_klDiv_div_two_rpow

end LMLExplore
