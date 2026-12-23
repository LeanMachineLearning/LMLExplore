/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Gamma laws: density of shape two and tails

Facts about Mathlib's gamma laws `gammaMeasure a r` of shape `a` and rate `r`: the density of
`gammaMeasure 2 r` at `x ≥ 0` is `r ^ 2 * x * exp (- r x)`, the rate and the level play symmetric
roles in the lower tail, and Chernoff's bound holds for the upper tail.

## Main statements

* `ProbabilityTheory.gammaPDF_two`: the density of `Gamma(2, r)` on `[0, ∞)`.
* `ProbabilityTheory.gammaMeasure_Iic_comm`: `P(X ≤ y) = P(Y ≤ x)` for `X ∼ Gamma(a, x)` and
  `Y ∼ Gamma(a, y)`.
* `ProbabilityTheory.measureReal_Ici_gammaMeasure_le`: Chernoff's bound
  `P(X ≥ x) ≤ exp (-(r x - a - a log (r x / a)))` for `X ∼ Gamma(a, r)` and `x ≥ a / r`.
-/

public section

open MeasureTheory Set Real

namespace ProbabilityTheory

/-- The density of `Gamma(2, r)` on `[0, ∞)` is `r ^ 2 * x * exp (- r x)`. -/
theorem gammaPDF_two {r x : ℝ} (hx : 0 ≤ x) :
    gammaPDF 2 r x = ENNReal.ofReal (r ^ 2 * x * exp (-(r * x))) := by
  rw [gammaPDF_of_nonneg hx, Real.Gamma_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two, div_one]

/-- **The rate and the level play symmetric roles in the lower tail of a gamma law**: for
`x, y > 0`, the gamma law of shape `a` and rate `x` gives `(-∞, y]` the mass that the gamma law of
shape `a` and rate `y` gives `(-∞, x]`. -/
theorem gammaMeasure_Iic_comm {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    gammaMeasure a x (Iic y) = gammaMeasure a y (Iic x) := by
  have := isProbabilityMeasure_gammaMeasure ha hx
  have := isProbabilityMeasure_gammaMeasure ha hy
  rw [← ofReal_measureReal, ← ofReal_measureReal,
    TauCeti.Probability.measureReal_Iic_gammaMeasure ha hx,
    TauCeti.Probability.measureReal_Iic_gammaMeasure ha hy, mul_comm]

/-- **Chernoff's bound for the upper tail of a gamma law**: for `x ≥ a / r`, the gamma law of shape
`a` and rate `r` gives `[x, ∞)` a mass at most `exp (-(r x - a - a log (r x / a)))`. -/
theorem measureReal_Ici_gammaMeasure_le {a r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : a / r ≤ x) :
    (gammaMeasure a r).real (Ici x) ≤ exp (-(r * x - a - a * log (r * x / a))) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hx0 : 0 < x := (div_pos ha hr).trans_le hx
  have hu : 0 ≤ r - a / x := by
    rw [sub_nonneg, div_le_iff₀ hx0, mul_comm]
    exact (div_le_iff₀ hr).1 hx
  have hur : r - a / x < r := sub_lt_self r (div_pos ha hx0)
  refine (measure_ge_le_exp_cgf (X := id) x hu
    (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr hur)).trans_eq ?_
  have h1 : 1 - (r - a / x) / r = (r * x / a)⁻¹ := by field_simp; ring
  rw [TauCeti.Probability.cgf_id_gammaMeasure ha hr hur, h1, log_inv]
  congr 1
  field_simp
  ring

end ProbabilityTheory
