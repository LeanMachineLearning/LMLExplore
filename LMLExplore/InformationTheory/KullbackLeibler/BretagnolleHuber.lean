/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.BretagnolleHuber

/-!
# Integral forms of the Bretagnolle–Huber inequality

For probability measures `μ` and `ν` and a set `A`, the Bretagnolle–Huber inequality
[LS, Theorem 14.2] is `μ A + ν Aᶜ ≥ exp (-KL(μ ‖ ν)) / 2`. Tau Ceti proves it
(`TauCeti.half_exp_neg_klDiv_le_measureReal_add_measureReal_compl`), and its form for the total
variation distance, `exp (-KL(μ ‖ ν)) / 2 ≤ 1 - tvDist μ ν / 2` (`TauCeti.half_exp_neg_klDiv_le`).
This file states the integral form [LS, (14.8)], a lower bound on the integral of the minimum of the
two densities, and two bounds on the integral of the square root of the density.

## Main statements

* `LMLExplore.lintegral_min_rnDeriv_one_le`: `∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν ≤ μ A + ν Aᶜ` for a
  measurable set `A`.
* `LMLExplore.ofReal_exp_neg_klDiv_div_two_le_lintegral_min_rnDeriv`: the stronger form
  `exp (-KL(μ ‖ ν)) / 2 ≤ ∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν` of the Bretagnolle–Huber inequality.
* `LMLExplore.lintegral_rnDeriv_rpow_half_le`: the Cauchy–Schwarz bound
  `(∫⁻ √(μ.rnDeriv ν) ∂ν)² ≤ (μ univ + ν univ) ∫⁻ min (μ.rnDeriv ν) 1 ∂ν`.
* `LMLExplore.ofReal_exp_neg_toReal_klDiv_div_two_le_lintegral_rnDeriv_rpow_half`: the Jensen
  bound `exp (-KL(μ ‖ ν) / 2) ≤ ∫⁻ √(μ.rnDeriv ν) ∂ν`.

## Proof sketch

Let `f = μ.rnDeriv ν`. At finite relative entropy `μ ≪ ν`, so Scheffé's identity with `ν` as
reference measure (`MeasureTheory.integral_min_rnDeriv_eq_one_sub_tvDist_div_two`) reads
`∫ min f 1 ∂ν = 1 - tvDist μ ν / 2`, and (14.8) is Tau Ceti's bound on the total variation distance.

The integral `∫⁻ √f ∂ν` is Tau Ceti's Hellinger affinity of `μ` and `ν`, and the Jensen bound is
`TauCeti.exp_neg_toReal_klDiv_div_two_le_hellingerAffinity`. With the Cauchy–Schwarz bound, it gives
another proof of (14.8): `exp (-KL(μ ‖ ν)) ≤ (∫⁻ √f ∂ν)² ≤ 2 ∫⁻ min f 1 ∂ν`.

## References

* J. Bretagnolle and C. Huber, *Estimation des densités : risque minimax*, Z. Wahrsch. Verw.
  Gebiete 47 (1979).
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Lemma 2.6.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Theorem 14.2 and (14.8).

The Cauchy–Schwarz and Jensen bounds are adapted from the formalization in the LMLPapers project
(`LeanMachineLearning/ForMathlib/InformationTheory/KullbackLeibler/BretagnolleHuber.lean` in
`LeanMachineLearning/LMLPapers`). The stronger form (14.8) is new here.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace LMLExplore

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {A : Set Ω}

/-- Lower bound on `μ A + ν Aᶜ` by the integral of the minimum of the density `μ.rnDeriv ν`
and `1`. -/
lemma lintegral_min_rnDeriv_one_le (hA : MeasurableSet A) :
    ∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν ≤ μ A + ν Aᶜ := by
  rw [← lintegral_add_compl _ hA]
  gcongr
  · exact (lintegral_mono fun x ↦ min_le_left _ _).trans (Measure.setLIntegral_rnDeriv_le A)
  · exact (lintegral_mono fun x ↦ min_le_right _ _).trans (setLIntegral_one _).le

/-- The stronger form of the Bretagnolle–Huber inequality [LS, (14.8)]: for probability measures
`μ` and `ν` at finite relative entropy, the integral of the minimum of the two densities,
`∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν`, is at least `exp (-KL(μ ‖ ν)) / 2`. -/
theorem ofReal_exp_neg_klDiv_div_two_le_lintegral_min_rnDeriv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : klDiv μ ν ≠ ∞) :
    ENNReal.ofReal (exp (-(klDiv μ ν).toReal) / 2) ≤ ∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν := by
  have h_le := TauCeti.half_exp_neg_klDiv_le h
  rw [← integral_min_rnDeriv_eq_one_sub_tvDist_div_two (klDiv_ne_top_iff.mp h).1 .rfl] at h_le
  -- The density of `ν` with respect to itself is `1`, so the minimum of the two densities with
  -- respect to `ν` is `min (μ.rnDeriv ν) 1`.
  refine ENNReal.ofReal_le_of_le_toReal (h_le.trans_eq ?_)
  rw [← integral_toReal ((Measure.measurable_rnDeriv μ ν).min measurable_const).aemeasurable
    (.of_forall fun x ↦ (min_le_right _ _).trans_lt ENNReal.one_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_self ν, Measure.rnDeriv_lt_top μ ν] with x hx hlt
  rw [hx, ENNReal.toReal_min hlt.ne ENNReal.one_ne_top]

/-! ### The integral of the square root of the density -/

/-- Cauchy–Schwarz bound: the integral of the square root of the density `μ.rnDeriv ν` is bounded
by the geometric mean of `μ univ + ν univ` and of the integral of `min (μ.rnDeriv ν) 1`. -/
lemma lintegral_rnDeriv_rpow_half_le :
    ∫⁻ x, μ.rnDeriv ν x ^ (1 / 2 : ℝ) ∂ν
      ≤ ((μ univ + ν univ) * ∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν) ^ (1 / 2 : ℝ) := by
  have h_eq : ∀ x, μ.rnDeriv ν x ^ (1 / 2 : ℝ)
      = min (μ.rnDeriv ν x) 1 ^ (1 / 2 : ℝ) * max (μ.rnDeriv ν x) 1 ^ (1 / 2 : ℝ) := by
    intro x
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), min_mul_max, mul_one]
  simp_rw [h_eq]
  calc ∫⁻ x, min (μ.rnDeriv ν x) 1 ^ (1 / 2 : ℝ) * max (μ.rnDeriv ν x) 1 ^ (1 / 2 : ℝ) ∂ν
      ≤ (∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν) ^ (1 / 2 : ℝ)
        * (∫⁻ x, max (μ.rnDeriv ν x) 1 ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_norm_pow_le
          ((Measure.measurable_rnDeriv _ _).min measurable_const).aemeasurable
          ((Measure.measurable_rnDeriv _ _).max measurable_const).aemeasurable
          (by norm_num) (by norm_num) (by norm_num)
    _ ≤ (∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν) ^ (1 / 2 : ℝ) * (μ univ + ν univ) ^ (1 / 2 : ℝ) := by
        gcongr
        calc ∫⁻ x, max (μ.rnDeriv ν x) 1 ∂ν ≤ ∫⁻ x, μ.rnDeriv ν x + 1 ∂ν :=
              lintegral_mono fun x ↦ max_le (le_add_right le_rfl) (le_add_left le_rfl)
          _ ≤ μ univ + ν univ := by
              rw [lintegral_add_right _ measurable_const, lintegral_one]
              gcongr
              exact Measure.lintegral_rnDeriv_le
    _ = ((μ univ + ν univ) * ∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]

/-- The integral of the square root of the density `μ.rnDeriv ν` with respect to `ν` is the
integral of `exp (-llr μ ν / 2)` with respect to `μ`. -/
lemma lintegral_rnDeriv_rpow_half_eq [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    ∫⁻ x, μ.rnDeriv ν x ^ (1 / 2 : ℝ) ∂ν
      = ∫⁻ x, ENNReal.ofReal (exp (-llr μ ν x / 2)) ∂μ := by
  rw [← lintegral_rnDeriv_mul hμν (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
  by_cases h0 : μ.rnDeriv ν x = 0
  · simp [h0, ENNReal.zero_rpow_of_pos]
  · have hpos : 0 < (μ.rnDeriv ν x).toReal := ENNReal.toReal_pos h0 hx.ne
    have h_exp : exp (-llr μ ν x / 2) = (μ.rnDeriv ν x).toReal ^ (-1 / 2 : ℝ) := by
      rw [llr, Real.rpow_def_of_pos hpos]
      congr 1
      ring
    rw [h_exp, ← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_toReal hx.ne]
    calc μ.rnDeriv ν x ^ (1 / 2 : ℝ) = μ.rnDeriv ν x ^ (1 + (-1 / 2) : ℝ) := by norm_num
      _ = μ.rnDeriv ν x ^ (1 : ℝ) * μ.rnDeriv ν x ^ (-1 / 2 : ℝ) := ENNReal.rpow_add _ _ h0 hx.ne
      _ = μ.rnDeriv ν x * μ.rnDeriv ν x ^ (-1 / 2 : ℝ) := by rw [ENNReal.rpow_one]

/-- Jensen bound: for probability measures at finite relative entropy,
`exp (-KL(μ ‖ ν) / 2) ≤ ∫⁻ x, (μ.rnDeriv ν x) ^ (1 / 2) ∂ν`. Together with
`lintegral_rnDeriv_rpow_half_le`, it bounds `∫⁻ x, min (μ.rnDeriv ν x) 1 ∂ν` below by
`exp (-KL(μ ‖ ν)) / 2` without the total variation distance. -/
lemma ofReal_exp_neg_toReal_klDiv_div_two_le_lintegral_rnDeriv_rpow_half
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : klDiv μ ν ≠ ∞) :
    ENNReal.ofReal (exp (-(klDiv μ ν).toReal / 2)) ≤ ∫⁻ x, μ.rnDeriv ν x ^ (1 / 2 : ℝ) ∂ν := by
  rw [← TauCeti.hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl (by norm_num)),
    TauCeti.hellingerIntegral_one_half]
  exact ENNReal.ofReal_le_ofReal (TauCeti.exp_neg_toReal_klDiv_div_two_le_hellingerAffinity h)

end LMLExplore
