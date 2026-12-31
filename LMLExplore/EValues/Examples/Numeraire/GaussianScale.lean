/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.Probability.Distributions.Gaussian.Real
import LMLExplore.MeasureTheory.Measure.Tilted
import LMLExplore.Probability.Moments.Basic

/-!
# The numeraire of the Gaussian scale family

The null hypothesis is the Gaussian scale family `{𝒩(0, σ²) : σ ≠ 0}`, an exponential family with
statistic `x ↦ x²`, and the alternative is `𝒩(m, v)` with `v ≠ 0`. The member of the null in which
the statistic has the same mean as under the alternative is `𝒩(0, v + m²)`. The likelihood ratio of
`𝒩(m, v)` to `𝒩(0, v + m²)` is an e-variable for the whole null, hence its numeraire under
`𝒩(m, v)`: although the null is composite, the numeraire is a likelihood ratio to one member.

## Main statements

* `ProbabilityTheory.isNumeraire_rnDeriv_gaussianReal_scale`: the numeraire of the Gaussian scale
  family under `𝒩(m, v)`.

## Implementation notes

The tilts of `𝒩(0, w)` by `t x²` are the members of the null, so the statement reduces to a
comparison of the moment generating functions of `x²` under `𝒩(m, v)` and `𝒩(0, v + m²)`. This is
the fourth of the equivalent conditions of
`ProbabilityTheory.tfae_isEVar_rnDeriv_exponentialFamilyMeasure`, checked here for one alternative.

## References

* [GLHBdJ24] P. Grünwald, T. Lardy, Y. Hao, S. K. Bar-Lev and M. de Jong, *Optimal e-values for
  exponential families: the simple case*, arXiv:2404.19465v2, Section 4.3.2.
-/

public section

open MeasureTheory Real Set LMLExplore
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {m t : ℝ} {v w : ℝ≥0}

/-- The moment generating function of `x²` under `𝒩(m, v)` is at most that under `𝒩(0, v + m²)`,
where the latter is finite. -/
private lemma mgf_sq_gaussianReal_le (hw : (w : ℝ) = v + m ^ 2) (htv : 2 * v * t < 1)
    (ht : 2 * w * t < 1) :
    mgf (fun x ↦ (x - 0) ^ 2) (gaussianReal m v) t ≤
      mgf (fun x ↦ (x - 0) ^ 2) (gaussianReal 0 w) t := by
  have hB : 0 < 1 - 2 * w * t := by linarith
  have hA : 0 < 1 - 2 * v * t := by linarith
  have h_exp : m ^ 2 * t / (1 - 2 * v * t) = (1 - (1 - 2 * w * t) / (1 - 2 * v * t)) / 2 := by
    rw [hw, one_sub_div hA.ne', div_div, div_eq_div_iff hA.ne' (by positivity)]
    ring
  have h_log := log_le_sub_one_of_pos (div_pos hB hA)
  rw [log_div hB.ne' hA.ne'] at h_log
  have h_inv {a : ℝ} (ha : 0 < a) : (√a)⁻¹ = exp (-(log a / 2)) := by
    rw [exp_neg, exp_half, exp_log ha]
  rw [mgf_sub_const_sq_gaussianReal 0 m v htv, mgf_sub_sq_gaussianReal 0 w ht, sub_zero, h_exp]
  rw [h_inv hA, h_inv hB, ← exp_add]
  gcongr
  linarith

/-- The likelihood ratio of `𝒩(m, v)` to `𝒩(0, v + m²)` is an e-variable for the Gaussian scale
family. -/
private lemma isEVar_rnDeriv_gaussianReal_scale (hv : v ≠ 0) (hw : (w : ℝ) = v + m ^ 2) :
    IsEVar ((gaussianReal m v).rnDeriv (gaussianReal 0 w)) (gaussianReal 0 '' {0}ᶜ) := by
  have hw0 : 0 < (w : ℝ) := by rw [hw]; positivity
  refine ⟨Measure.measurable_rnDeriv _ _, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs0 : 0 < (s : ℝ) := by simpa [pos_iff_ne_zero] using hs
  -- `𝒩(0, s)` is the tilt of `𝒩(0, w)` by `t x²` for `t = (w⁻¹ - s⁻¹) / 2`.
  set t : ℝ := ((w : ℝ)⁻¹ - (s : ℝ)⁻¹) / 2
  have h_eq : 1 - 2 * w * t = w / s := by simp only [t]; field_simp; ring
  have ht : 2 * w * t < 1 := by linarith [div_pos hw0 hs0]
  have htv : 2 * v * t < 1 := by
    rcases le_total t 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans_lt one_pos
    · refine lt_of_le_of_lt ?_ ht
      gcongr
      exact NNReal.coe_le_coe.1 (by linarith [sq_nonneg m])
  have h_tilt := tilted_mul_sub_sq_gaussianReal 0 w ht
  rw [h_eq, div_div_cancel₀ hw0.ne', toNNReal_coe] at h_tilt
  rw [← h_tilt, lintegral_rnDeriv_tilted_le_one_iff
    (gaussianReal_absolutelyContinuous_gaussianReal hv (by simpa using hw0.ne')) (by fun_prop),
    ← ofReal_mgf (integrable_exp_mul_sub_const_sq_gaussianReal _ _ _ htv),
    ← ofReal_mgf (integrable_exp_mul_sub_const_sq_gaussianReal _ _ _ ht)]
  exact ENNReal.ofReal_le_ofReal (mgf_sq_gaussianReal_le hw htv ht)

/-- **The numeraire of the Gaussian scale family** [GLHBdJ24, Section 4.3.2]. For `v ≠ 0` and
`w = v + m²`, the likelihood ratio of `𝒩(m, v)` to `𝒩(0, w)` is the numeraire of the null
`{𝒩(0, s) : s ≠ 0}` under `𝒩(m, v)`. -/
theorem isNumeraire_rnDeriv_gaussianReal_scale (hv : v ≠ 0) (hw : (w : ℝ) = v + m ^ 2) :
    IsNumeraire ((gaussianReal m v).rnDeriv (gaussianReal 0 w)) (gaussianReal 0 '' {0}ᶜ)
      (gaussianReal m v) := by
  have hw0 : w ≠ 0 := by rw [← NNReal.coe_ne_zero, hw]; positivity
  exact isNumeraire_of_ae_eq_rnDeriv (by rintro _ ⟨s, -, rfl⟩; exact prob_le_one)
    (isEVar_rnDeriv_gaussianReal_scale hv hw) (subset_effectiveSet (mem_image_of_mem _ hw0))
    (gaussianReal_absolutelyContinuous_gaussianReal hv hw0) .rfl

end ProbabilityTheory
