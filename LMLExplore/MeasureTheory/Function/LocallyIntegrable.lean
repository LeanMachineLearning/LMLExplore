/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Continuous functions on a compact set that carries the measure

A function continuous on a compact set `K` is integrable on `K` for every measure that is finite on
compact sets (`ContinuousOn.integrableOn_compact`). When the measure is concentrated on `K`, the
function is integrable.

## Main statements

* `ContinuousOn.integrable_of_ae_mem`: a function continuous on a compact set `K` is integrable for
  every measure finite on compact sets under which almost every point lies in `K`.
-/

public section

open MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X}
  {f : X → E}

/-- A function continuous on a compact set `K` is integrable for a measure finite on compact sets
under which almost every point lies in `K`. -/
theorem ContinuousOn.integrable_of_ae_mem (hf : ContinuousOn f K) (hK : IsCompact K)
    (hμK : ∀ᵐ x ∂μ, x ∈ K) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμK]
  exact hf.integrableOn_compact hK
