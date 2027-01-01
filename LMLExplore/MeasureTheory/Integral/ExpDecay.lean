/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.Exp.Damped
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Measures with an integrable exponential

A measure on `ℝ` with a finite Laplace transform at one real number `c`, of any sign, is locally
finite. If the measure is carried by `[0, ∞)`, its Laplace transform is then finite at every larger
real number. A measure on `(a, ∞)` with a finite Laplace transform at one real number has a finite
mass on every interval `(a, s]`.

## Main statements

* `MeasureTheory.integrable_exp_neg_mul_of_le`: if `y ↦ exp (-(c₀ * y))` is integrable for a measure
  carried by `[0, ∞)`, then so is `y ↦ exp (-(c * y))` for every `c ≥ c₀`.
* `MeasureTheory.isLocallyFiniteMeasure_of_integrable_exp_neg_mul`: if `y ↦ exp (-(c * y))` is
  `μ`-integrable, then `μ` is locally finite.
* `MeasureTheory.measure_Ioc_ne_top_of_integrableOn_exp_neg_mul`: if `y ↦ exp (-(c * y))` is
  `μ`-integrable on `(a, ∞)`, then `μ (a, s] ≠ ∞` for every `s`.

## Implementation notes

The statement of `MeasureTheory.measure_Ioc_ne_top_of_integrableOn_exp_neg_mul` is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {μ : Measure ℝ}

/-- If `y ↦ exp (-(c₀ * y))` is integrable for a measure `μ` carried by `[0, ∞)`, then so is
`y ↦ exp (-(c * y))` for every `c ≥ c₀`. -/
theorem integrable_exp_neg_mul_of_le {c₀ c : ℝ}
    (hμ : Integrable (fun y ↦ Real.exp (-(c₀ * y))) μ) (h0 : ∀ᵐ y ∂μ, 0 ≤ y) (hc : c₀ ≤ c) :
    Integrable (fun y ↦ Real.exp (-(c * y))) μ := by
  simpa using TauCeti.integrable_exp_neg_mul_smul_of_le (G := fun _ ↦ (1 : ℝ))
    (by simpa using hμ) h0 hc

/-- If `y ↦ exp (-(c * y))` is `μ`-integrable for one real number `c`, then `μ` is locally
finite. -/
theorem isLocallyFiniteMeasure_of_integrable_exp_neg_mul {c : ℝ}
    (hμ : Integrable (fun y ↦ Real.exp (-(c * y))) μ) : IsLocallyFiniteMeasure μ :=
  Measure.isLocallyFiniteMeasure_of_integrable_of_continuous (by fun_prop)
    (fun y ↦ Real.exp_pos (-(c * y))) hμ

/-- If `y ↦ exp (-(c * y))` is `μ`-integrable on `(a, ∞)` for one real number `c`, then
`μ (a, s] ≠ ∞` for every `s`. -/
theorem measure_Ioc_ne_top_of_integrableOn_exp_neg_mul {a c : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi a) μ) (s : ℝ) : μ (Ioc a s) ≠ ∞ := by
  have := isLocallyFiniteMeasure_of_integrable_exp_neg_mul hμ
  have h : μ.restrict (Ioi a) (Ioc a s) ≠ ∞ := measure_Ioc_lt_top.ne
  rwa [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self] at h

end MeasureTheory
