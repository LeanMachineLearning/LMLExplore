/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Integrals of Lipschitz functions with values in a normed space

The integrals of a `K`-Lipschitz function against two measures are at distance at most `K` times the
`1`-Wasserstein distance between the measures. Tau Ceti has this inequality for real functions and
`K = 1`, `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`, as the weak duality of
Kantorovich and Rubinstein; here the function has values in a normed space. For the identity of a
normed space, it bounds the distance between the means of two laws.

The constant `K` is nonzero. For `K = 0` the inequality fails if the measures have different masses:
their Wasserstein distance is `∞`, with `0 * ∞ = 0`, and the integrals of a nonzero constant differ.

## Main statements

* `LipschitzWith.eNorm_integral_sub_integral_le_mul_wassersteinEDist_one`: the inequality.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

/-- **Kantorovich–Rubinstein weak duality in a normed space.** The integrals of an integrable
`K`-Lipschitz function under two measures, for `K ≠ 0`, are at distance at most `K` times the
`1`-Wasserstein distance between the measures. -/
theorem LipschitzWith.eNorm_integral_sub_integral_le_mul_wassersteinEDist_one {X F : Type*}
    [MeasurableSpace X] [PseudoEMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure X} {f : X → F} {K : ℝ≥0} (hf : LipschitzWith K f) (hK : K ≠ 0)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ₑ ≤ K * wassersteinEDist 1 μ ν := by
  have hK' : (K : ENNReal) ≠ 0 := by simpa
  rw [← ENNReal.div_le_iff' hK' ENNReal.coe_ne_top]
  refine le_wassersteinEDist fun π hπ ↦ (ENNReal.div_le_iff' hK' ENNReal.coe_ne_top).2 ?_
  rw [← hπ.integral_comp_fst hμ.aestronglyMeasurable,
    ← hπ.integral_comp_snd hν.aestronglyMeasurable,
    ← integral_sub (hπ.integrable_comp_fst hμ) (hπ.integrable_comp_snd hν)]
  calc ‖∫ z, f z.1 - f z.2 ∂π‖ₑ
  _ ≤ ∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂π := eNorm_integral_le_lintegral_eNorm _
  _ ≤ ∫⁻ z, K * ‖edist z.1 z.2‖ₑ ∂π := lintegral_mono fun z ↦ by
    simpa [eDist_eq_eNorm_sub] using hf z.1 z.2
  _ = K * ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π := lintegral_const_mul' _ _ ENNReal.coe_ne_top
  _ ≤ K * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
    gcongr
    exact lintegral_eNorm_le_eLpNorm_one
