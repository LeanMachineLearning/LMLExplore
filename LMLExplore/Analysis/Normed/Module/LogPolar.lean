/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Normed.Module.Normalize.Measurable

/-!
# Log-polar coordinates

The log-polar coordinates of a real normed space `F` are `y ↦ (log ‖y‖, y / ‖y‖)`, with values in
`ℝ × F`; they send `0` to `(0, 0)`. The map `(u, m) ↦ e^u m` is a left inverse. A scaling
`y ↦ σ y` by `σ > 0` acts on the coordinates of `y ≠ 0` by the shift `u ↦ u + log σ` of the
log-radius, which turns a scale family into a location family in the log-radius.

## Main definitions

* `LMLExplore.logPolar`: the log-polar coordinates `y ↦ (log ‖y‖, y / ‖y‖)`.
* `LMLExplore.expPolar`: the map `(u, m) ↦ e^u m`.

## Main statements

* `LMLExplore.expPolar_logPolar`: `expPolar` is a left inverse of `logPolar`.
* `LMLExplore.logPolar_smul`: for `σ > 0` and `y ≠ 0`,
  `logPolar (σ y) = (log ‖y‖ + log σ, y / ‖y‖)`.
* `LMLExplore.measurable_logPolar`, `LMLExplore.measurable_expPolar`: both maps are measurable.
* `LMLExplore.snd_map_logPolar`: the second marginal of the image of a measure by `logPolar` is
  its image by `NormedSpace.normalize`.

## Implementation notes

Adapted from `Grunwald2024Safe/ForLMLExplore/EValues/TTest.lean` in `RemyDegenne/Grunwald2024Safe`
at commit `c163db4`.
-/

public section

open MeasureTheory

namespace LMLExplore

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The log-polar coordinates `y ↦ (log ‖y‖, y / ‖y‖)` of a real normed space. They send `0` to
`(0, 0)`. -/
noncomputable def logPolar (y : F) : ℝ × F := (Real.log ‖y‖, NormedSpace.normalize y)

/-- The map `(u, m) ↦ e^u m`, a left inverse of the log-polar coordinates. -/
noncomputable def expPolar (x : ℝ × F) : F := Real.exp x.1 • x.2

theorem logPolar_def :
    (logPolar : F → ℝ × F) = fun y ↦ (Real.log ‖y‖, NormedSpace.normalize y) := (rfl)

theorem expPolar_def : (expPolar : ℝ × F → F) = fun x ↦ Real.exp x.1 • x.2 := (rfl)

theorem expPolar_apply (x : ℝ × F) : expPolar x = Real.exp x.1 • x.2 := (rfl)

@[simp]
theorem expPolar_mk (u : ℝ) (m : F) : expPolar (u, m) = Real.exp u • m := (rfl)

@[simp]
theorem fst_logPolar (y : F) : (logPolar y).1 = Real.log ‖y‖ := (rfl)

@[simp]
theorem snd_logPolar (y : F) : (logPolar y).2 = NormedSpace.normalize y := (rfl)

@[simp]
theorem logPolar_zero : logPolar (0 : F) = (0, 0) := by
  simp [logPolar_def]

/-- `expPolar` is a left inverse of the log-polar coordinates. -/
@[simp]
theorem expPolar_logPolar (y : F) : expPolar (logPolar y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [expPolar, logPolar]
  · rw [expPolar, logPolar, Real.exp_log (norm_pos_iff.mpr hy),
      NormedSpace.norm_smul_normalize]

theorem logPolar_injective : Function.Injective (logPolar : F → ℝ × F) :=
  Function.LeftInverse.injective expPolar_logPolar

/-- A scaling by `σ > 0` shifts the log-radius of a nonzero vector by `log σ` and keeps its
direction. -/
theorem logPolar_smul {σ : ℝ} (hσ : 0 < σ) {y : F} (hy : y ≠ 0) :
    logPolar (σ • y) = (Real.log ‖y‖ + Real.log σ, NormedSpace.normalize y) := by
  rw [logPolar, norm_smul, Real.norm_of_nonneg hσ.le,
    Real.log_mul hσ.ne' (norm_ne_zero_iff.mpr hy), add_comm, NormedSpace.normalize_smul_of_pos hσ]

variable [MeasurableSpace F] [BorelSpace F]

@[fun_prop]
theorem measurable_logPolar : Measurable (logPolar : F → ℝ × F) := by
  rw [logPolar_def]
  fun_prop

@[fun_prop]
theorem measurable_expPolar : Measurable (expPolar : ℝ × F → F) := by
  rw [expPolar_def]
  fun_prop

/-- The second marginal of the image of a measure by the log-polar coordinates is its image by
`NormedSpace.normalize`, the law of the direction. -/
theorem snd_map_logPolar (μ : Measure F) :
    (μ.map logPolar).snd = μ.map NormedSpace.normalize := by
  rw [logPolar_def]
  exact Measure.snd_map_prodMk (by fun_prop) TauCeti.measurable_normalize

end LMLExplore
