/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Integrals of Lipschitz functions with values in a normed space

The integrals of a `1`-Lipschitz function against two measures are at distance at most the
`1`-Wasserstein distance between the measures. Tau Ceti has this inequality for real functions,
`TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`, as the weak duality of
Kantorovich and Rubinstein; here the function has values in a normed space. For the identity of a
normed space, it bounds the distance between the means of two laws.

## Main statements

* `LipschitzWith.eNorm_integral_sub_integral_le_wassersteinEDist_one`: the inequality.
-/

public section

open MeasureTheory TauCeti

/-- **Kantorovich–Rubinstein weak duality in a normed space.** The integrals of an integrable
`1`-Lipschitz function under two measures are at distance at most the `1`-Wasserstein distance
between the measures. -/
theorem LipschitzWith.eNorm_integral_sub_integral_le_wassersteinEDist_one {X F : Type*}
    [MeasurableSpace X] [PseudoEMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure X} {f : X → F} (hf : LipschitzWith 1 f) (hμ : Integrable f μ)
    (hν : Integrable f ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ₑ ≤ wassersteinEDist 1 μ ν := by
  refine le_wassersteinEDist fun π hπ ↦ ?_
  rw [← hπ.integral_comp_fst hμ.aestronglyMeasurable,
    ← hπ.integral_comp_snd hν.aestronglyMeasurable,
    ← integral_sub (hπ.integrable_comp_fst hμ) (hπ.integrable_comp_snd hν)]
  calc ‖∫ z, f z.1 - f z.2 ∂π‖ₑ
  _ ≤ ∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂π := eNorm_integral_le_lintegral_eNorm _
  _ ≤ ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π := lintegral_mono fun z ↦ by
    simpa [eDist_eq_eNorm_sub] using hf z.1 z.2
  _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := lintegral_eNorm_le_eLpNorm_one
