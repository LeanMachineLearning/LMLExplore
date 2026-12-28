/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.Distributions.StudentT.Quantile

/-!
# Two-sided tails of Student's law

The law of Student with `d > 0` degrees of freedom is symmetric, so its two-sided tails are given by
its quantiles: for `p ∈ (0, 1 / 2]`, a variable of this law exceeds in absolute value the quantile
of level `1 - p` with probability `2 p`.

## Main statements

* `TauCeti.Probability.quantile_studentTMeasure_nonneg`: the quantiles of Student's law at the
  levels of `[1 / 2, 1)` are nonnegative.
* `TauCeti.Probability.measureReal_quantile_lt_abs_studentTMeasure`: the mass of the two-sided
  tail.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The quantiles of Student's law at the levels of `[1 / 2, 1)` are nonnegative. -/
lemma quantile_studentTMeasure_nonneg {d u : ℝ} (hd : 0 < d) (hu : 1 / 2 ≤ u) (hu1 : u < 1) :
    0 ≤ (studentTMeasure d).quantile u := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [one_div, quantile_studentTMeasure_half]
  · exact (quantile_studentTMeasure_pos hd ⟨by linarith, hu1⟩).le

/-- **Two-sided tail of Student's law.** For `d > 0` degrees of freedom and `p ∈ (0, 1 / 2]`, a
variable of Student's law exceeds in absolute value the quantile of level `1 - p` with probability
`2 p`. -/
theorem measureReal_quantile_lt_abs_studentTMeasure {d p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) :
    (studentTMeasure d).real {x | (studentTMeasure d).quantile (1 - p) < |x|} = 2 * p := by
  have := isProbabilityMeasure_studentTMeasure hd
  have hc := Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hd) (t := 1 - p)
    (by linarith) (by linarith)
  set q := (studentTMeasure d).quantile (1 - p)
  have hq : 0 ≤ q := quantile_studentTMeasure_nonneg hd (by linarith) (by linarith)
  have h_abs := (studentTMeasure d).cdf_map_abs_of_isNegInvariant hq
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, hc] at h_abs
  have h_compl : {x : ℝ | q < |x|} = ((|·|) ⁻¹' Set.Iic q)ᶜ := by
    ext
    simp
  rw [h_compl, probReal_compl_eq_one_sub (measurableSet_Iic.preimage (by fun_prop)), h_abs]
  ring

end TauCeti.Probability
