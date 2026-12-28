/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The relative entropy on a countable space

On a countable space with measurable singletons, the relative entropy of finite measures `μ ≪ ν` is
the sum `∑' x, ν {x} * klFun (μ {x} / ν {x})` over the points, in `[0, ∞]`. Its terms are
nonnegative, which makes it possible to compute with the relative entropy point by point, with no
integrability condition. This extends Tau Ceti's `TauCeti.klDiv_eq_sum_klFun_singleton`, the case of
a finite space whose points all have positive mass under `ν`.

## Main statements

* `InformationTheory.klDiv_eq_tsum_klFun`: the formula for finite measures `μ ≪ ν`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α} [Countable α] [MeasurableSingletonClass α]

/-- On a countable space with measurable singletons, the relative entropy of finite measures
`μ ≪ ν` is the sum over the points `x` of `ν {x} * klFun (μ {x} / ν {x})`. -/
theorem klDiv_eq_tsum_klFun {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    klDiv μ ν = ∑' x, ν {x} * ENNReal.ofReal (klFun (μ.real {x} / ν.real {x})) := by
  rw [klDiv_eq_lintegral_klFun_of_ac hμν, lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  rcases eq_or_ne (ν {x}) 0 with h | h
  · simp [h]
  · rw [Measure.rnDeriv_eq_measure_singleton_div h (measure_ne_top _ _), ENNReal.toReal_div,
      mul_comm]
    simp_rw [measureReal_def]

end InformationTheory
