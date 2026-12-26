/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuity of functions to `ℝ≥0∞`

Multiplication by a finite constant `c : ℝ≥0∞` is continuous and monotone, so it preserves lower
and upper semicontinuity of functions to `ℝ≥0∞`. Rescaling a rate function of a large deviation
principle by a positive weight uses the first, and rescaling a p-to-e calibrator the second.

The quotient `a / c` is a lower semicontinuous function of its denominator `c : ℝ≥0∞`, for every
numerator `a`, infinite or not.

## Main statements

* `LowerSemicontinuousWithinAt.ennreal_const_mul`: if `f` is lower semicontinuous at `y` within `s`
  and `c ≠ ∞`, then so is `y ↦ c * f y`.
* `LowerSemicontinuous.ennreal_const_mul`: if `f` is lower semicontinuous and `c ≠ ∞`, then
  `y ↦ c * f y` is lower semicontinuous.
* `UpperSemicontinuous.ennreal_const_mul`: if `f` is upper semicontinuous and `c ≠ ∞`, then
  `y ↦ c * f y` is upper semicontinuous.
* `ENNReal.lowerSemicontinuous_const_div`: `c ↦ a / c` is lower semicontinuous, for every `a`.
-/

public section

open scoped ENNReal

variable {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ≥0∞}

/-- A finite multiple `y ↦ c * f y` of a function `f` to `ℝ≥0∞` that is lower semicontinuous at `y`
within `s` is lower semicontinuous at `y` within `s`. -/
theorem LowerSemicontinuousWithinAt.ennreal_const_mul {s : Set Y} {y : Y}
    (hf : LowerSemicontinuousWithinAt f s y) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    LowerSemicontinuousWithinAt (fun y ↦ c * f y) s y :=
  (ENNReal.continuous_const_mul hc).continuousAt.comp_lowerSemicontinuousWithinAt hf
    fun _ _ h ↦ by dsimp only; gcongr

/-- A finite multiple `y ↦ c * f y` of a lower semicontinuous function `f` to `ℝ≥0∞` is lower
semicontinuous. -/
theorem LowerSemicontinuous.ennreal_const_mul (hf : LowerSemicontinuous f) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : LowerSemicontinuous fun y ↦ c * f y :=
  lowerSemicontinuousOn_univ_iff.1 fun y _ ↦
    (hf.lowerSemicontinuousWithinAt Set.univ y).ennreal_const_mul hc

/-- A finite multiple `y ↦ c * f y` of an upper semicontinuous function `f` to `ℝ≥0∞` is upper
semicontinuous. -/
theorem UpperSemicontinuous.ennreal_const_mul (hf : UpperSemicontinuous f) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : UpperSemicontinuous fun y ↦ c * f y :=
  (ENNReal.continuous_const_mul hc).comp_upperSemicontinuous hf fun _ _ h ↦ by dsimp only; gcongr

/-- The quotient `c ↦ a / c` is a lower semicontinuous function of the denominator `c : ℝ≥0∞`, for
every numerator `a`, infinite or not. -/
theorem ENNReal.lowerSemicontinuous_const_div (a : ℝ≥0∞) :
    LowerSemicontinuous fun c : ℝ≥0∞ ↦ a / c := by
  rcases eq_or_ne a ∞ with rfl | ha
  · have h : (fun c : ℝ≥0∞ ↦ ∞ / c) = ({∞}ᶜ : Set ℝ≥0∞).indicator fun _ ↦ ∞ := by
      ext c
      rcases eq_or_ne c ∞ with rfl | hc
      · simp
      · simp [hc, ENNReal.top_div_of_ne_top]
    rw [h]
    exact isOpen_compl_singleton.lowerSemicontinuous_indicator zero_le
  · simp_rw [div_eq_mul_inv]
    exact ((ENNReal.continuous_const_mul ha).comp continuous_inv).lowerSemicontinuous
