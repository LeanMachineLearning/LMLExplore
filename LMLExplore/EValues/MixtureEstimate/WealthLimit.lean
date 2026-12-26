/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LMLExplore.Analysis.SpecialFunctions.Gaussian.Integral
import LMLExplore.Probability.Moments.IntegrableExpMul
import LMLExplore.Probability.Moments.MGF.Minimizer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The limit of the wealth of a mixture around the empirical mean

A gambler bets a constant fraction `l` of its wealth against the hypothesis that observations in
`[0, 1]` have the mean `θ`, and the bet `l` is drawn from a measure `π`. The mixture estimate of the
mean is a minimizer in `θ` of the wealth of this mixture [WR26, Section 4.1]. Suppose that near `0`
the measure `π` behaves like the measure of density `|l| ^ (β - 1)`, with a proportion `p` of its
mass on the positive side. If the empirical variances tend to `V > 0`, then the wealth against
`θ = m n + z √(V / n)`, where `m n` is the empirical mean of the first `n` observations, minus the
mass `π {0}` and once rescaled, tends to a multiple of
`Ψ(z) = ∫ exp (-z s - s² / 2) |s| ^ (β - 1) (p 𝟙{s > 0} + (1 - p) 𝟙{s < 0}) ds`
[EVR26, Note 65, Theorem 3.2]: here `s = √(n V) l` is the rescaled bet.

This file studies the function `Ψ`. It is strictly convex, and for `0 < p < 1` it has a unique
minimizer, whose sign is the sign of `p - 1 / 2`. This minimizer is the limit of the difference
between the mixture estimate and the empirical mean, in the unit `√(V / n)`. For `p = 1` and `p = 0`
the function is strictly monotone, and it has no minimizer.

## Main definitions

* `ProbabilityTheory.mixtureWealthLimit p β`: the function `Ψ`.

## Main statements

The index `β` is positive.

* `ProbabilityTheory.mixtureWealthLimit_eq_add`: the contributions of the bets of each sign.
* `ProbabilityTheory.mixtureWealthLimit_one_sub_neg`: the symmetry between `p` and `1 - p`.
* `ProbabilityTheory.strictConvexOn_mixtureWealthLimit`: `Ψ` is strictly convex.
* `ProbabilityTheory.existsUnique_isMinOn_mixtureWealthLimit`: for `0 < p < 1`, the function `Ψ` has
  a unique minimizer.
* `ProbabilityTheory.sign_eq_sign_sub_half_of_isMinOn_mixtureWealthLimit`: the minimizer has the
  sign of `p - 1 / 2`; in particular it is `0` if and only if `p = 1 / 2`.
* `ProbabilityTheory.strictAnti_mixtureWealthLimit_one`,
  `ProbabilityTheory.strictMono_mixtureWealthLimit_zero`: the cases `p = 1` and `p = 0`.

## Implementation notes

Up to the sign of its variable, `Ψ` is the moment generating function of the identity under the
measure of density `exp (-s² / 2) |s| ^ (β - 1) (p 𝟙{s > 0} + (1 - p) 𝟙{s < 0})`. Its properties
follow from the general ones of `LMLExplore.Probability.Moments.MGF.Minimizer`.

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/MixtureLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [WR26] H. Wang and A. Ramdas, *M-estimation with e-statistics*, arXiv:2605.30485.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open MeasureTheory Set Real

namespace ProbabilityTheory

variable {p β z : ℝ}

/-! ### Definition -/

/-- The **limit wealth** of a mixture of constant bets around the empirical mean, up to a factor:
`Ψ(z) = ∫ exp (-z s - s² / 2) |s| ^ (β - 1) (p 𝟙{s > 0} + (1 - p) 𝟙{s < 0}) ds`, for a mixing
measure of index `β` at `0` with a proportion `p` of its mass on the positive side. The variable `z`
is the difference between the tested mean and the empirical mean, in the unit `√(V / n)`, where `V`
is the variance. -/
noncomputable def mixtureWealthLimit (p β z : ℝ) : ℝ :=
  ∫ s, exp (-(z * s) - s ^ 2 / 2) * |s| ^ (β - 1) * if 0 < s then p else 1 - p

/-- The formula that defines the limit wealth. -/
lemma mixtureWealthLimit_def (p β z : ℝ) : mixtureWealthLimit p β z =
    ∫ s, exp (-(z * s) - s ^ 2 / 2) * |s| ^ (β - 1) * if 0 < s then p else 1 - p := (rfl)

/-- The density at the bet `s` of the measure of which `mixtureWealthLimit p β` is, up to the sign
of the variable, the moment generating function. -/
private noncomputable def weight (p β s : ℝ) : ℝ :=
  exp (-(s ^ 2 / 2)) * |s| ^ (β - 1) * if 0 < s then p else 1 - p

/-- The measure of density `weight p β`. -/
private noncomputable def betLaw (p β : ℝ) : Measure ℝ :=
  volume.withDensity fun s ↦ ENNReal.ofReal (weight p β s)

private lemma measurable_weight : Measurable (weight p β) := by
  unfold weight
  exact (by fun_prop : Measurable fun s : ℝ ↦ exp (-(s ^ 2 / 2)) * |s| ^ (β - 1)).mul
    (measurable_const.ite measurableSet_Ioi measurable_const)

private lemma weight_nonneg (hp : p ∈ Icc 0 1) (s : ℝ) : 0 ≤ weight p β s := by
  have h1 := hp.1
  have h2 := sub_nonneg.2 hp.2
  unfold weight
  split_ifs <;> positivity

private lemma integrable_weight_mul (hβ : 0 < β) (t : ℝ) :
    Integrable fun s ↦ weight p β s * exp (t * s) := by
  have h := integrable_exp_mul_sub_mul_sq_mul_abs_rpow t one_half_pos (by linarith : -1 < β - 1)
  refine (h.mul_bdd (c := max |p| |1 - p|) (measurable_const.ite measurableSet_Ioi
    measurable_const).aestronglyMeasurable (g := fun s ↦ if 0 < s then p else 1 - p)
    (ae_of_all _ fun s ↦ ?_)).congr (ae_of_all _ fun s ↦ ?_)
  · split_ifs <;> simp
  · simp only [weight]
    rw [show t * s - 1 / 2 * s ^ 2 = -(s ^ 2 / 2) + t * s by ring, exp_add]
    ring

private lemma integral_betLaw (hp : p ∈ Icc 0 1) (f : ℝ → ℝ) :
    ∫ s, f s ∂(betLaw p β) = ∫ s, weight p β s * f s := by
  rw [betLaw, integral_withDensity_eq_integral_toReal_smul measurable_weight.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (weight_nonneg hp _)]

private lemma integrable_exp_mul_betLaw (hp : p ∈ Icc 0 1) (hβ : 0 < β) (t : ℝ) :
    Integrable (fun s ↦ exp (t * id s)) (betLaw p β) := by
  rw [betLaw, integrable_withDensity_iff_integrable_smul' measurable_weight.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa [ENNReal.toReal_ofReal (weight_nonneg hp _)] using integrable_weight_mul hβ t

private lemma mixtureWealthLimit_eq_mgf (hp : p ∈ Icc 0 1) (z : ℝ) :
    mixtureWealthLimit p β z = mgf id (betLaw p β) (-z) := by
  rw [mgf, integral_betLaw hp, mixtureWealthLimit]
  congr with s
  rw [weight, id, show -(z * s) - s ^ 2 / 2 = -(s ^ 2 / 2) + -z * s by ring, exp_add]
  ring

/-- The two sides of the limit wealth: the bets of each sign contribute an integral over `(0, ∞)`,
with the factors `p` and `1 - p`. -/
lemma mixtureWealthLimit_eq_add (p : ℝ) (hβ : 0 < β) (z : ℝ) :
    mixtureWealthLimit p β z =
      p * (∫ s in Ioi 0, exp (-(z * s) - s ^ 2 / 2) * s ^ (β - 1)) +
        (1 - p) * ∫ s in Ioi 0, exp (z * s - s ^ 2 / 2) * s ^ (β - 1) := by
  have hint : Integrable fun s ↦
      exp (-(z * s) - s ^ 2 / 2) * |s| ^ (β - 1) * if 0 < s then p else 1 - p := by
    refine (integrable_weight_mul (p := p) hβ (-z)).congr (ae_of_all _ fun s ↦ ?_)
    simp only [weight]
    rw [show -(z * s) - s ^ 2 / 2 = -(s ^ 2 / 2) + -z * s by ring, exp_add]
    ring
  rw [mixtureWealthLimit, ← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn (b := 0)
    hint.integrableOn, add_comm]
  congr 1
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [mem_Ioi] at hs
    simp only [hs, ite_true, abs_of_pos hs]
    ring
  · have h := integral_comp_neg_Ioi 0 fun s ↦
      exp (-(z * s) - s ^ 2 / 2) * |s| ^ (β - 1) * if 0 < s then p else 1 - p
    rw [neg_zero] at h
    rw [← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [mem_Ioi] at hs
    simp only [neg_pos, hs.not_gt, ite_false, abs_neg, abs_of_pos hs, neg_sq, mul_neg, neg_neg]
    ring

/-- Exchanging the two signs of the bets changes the sign of the variable of the limit wealth. -/
lemma mixtureWealthLimit_one_sub_neg (p : ℝ) (hβ : 0 < β) (z : ℝ) :
    mixtureWealthLimit (1 - p) β (-z) = mixtureWealthLimit p β z := by
  simp only [mixtureWealthLimit_eq_add _ hβ, neg_mul, neg_neg, sub_sub_cancel]
  exact add_comm _ _

/-! ### Convexity and minimizer -/

private lemma betLaw_ne_zero {s : Set ℝ} (hs : MeasurableSet s) (hs0 : volume s ≠ 0)
    (h : ∀ x ∈ s, 0 < weight p β x) : betLaw p β s ≠ 0 := by
  rw [betLaw, withDensity_apply _ hs, ← pos_iff_ne_zero, setLIntegral_pos_iff
    measurable_weight.ennreal_ofReal]
  refine (pos_iff_ne_zero.2 hs0).trans_le (measure_mono fun x hx ↦ ⟨?_, hx⟩)
  simpa using h x hx

private lemma betLaw_Ioi_ne_zero (hp : 0 < p) : betLaw p β (Ioi 0) ≠ 0 :=
  betLaw_ne_zero measurableSet_Ioi (by simp) fun x hx ↦ by
    have hx' : 0 < x := hx
    simp only [weight, hx', ite_true]
    positivity

private lemma betLaw_Iio_ne_zero (hp : p < 1) : betLaw p β (Iio 0) ≠ 0 :=
  betLaw_ne_zero measurableSet_Iio (by simp) fun x hx ↦ by
    have hx' : x < 0 := hx
    have h1 : 0 < 1 - p := sub_pos.2 hp
    have h2 : 0 < |x| := abs_pos.2 hx'.ne
    simp only [weight, hx'.not_gt, ite_false]
    positivity

private lemma not_id_ae_eq_zero_betLaw (p β : ℝ) : ¬ id =ᵐ[betLaw p β] 0 := by
  intro h
  rcases lt_or_ge 0 p with hp | hp
  · exact betLaw_Ioi_ne_zero (β := β) hp
      (measure_mono_null (fun x (hx : 0 < x) ↦ hx.ne') h)
  · exact betLaw_Iio_ne_zero (β := β) (hp.trans_lt one_pos)
      (measure_mono_null (fun x (hx : x < 0) ↦ hx.ne) h)

/-- **The limit wealth is strictly convex** [EVR26, Note 65, Theorem 3.2], for `β > 0` and
`p ∈ [0, 1]`. -/
theorem strictConvexOn_mixtureWealthLimit (hp : p ∈ Icc 0 1) (hβ : 0 < β) :
    StrictConvexOn ℝ univ (mixtureWealthLimit p β) := by
  have h := strictConvexOn_mgf (not_id_ae_eq_zero_betLaw p β)
  rw [show integrableExpSet id (betLaw p β) = univ from
    eq_univ_of_forall (integrable_exp_mul_betLaw hp hβ)] at h
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h1 := h.2 (mem_univ (-x)) (mem_univ (-y)) (fun h ↦ hxy (neg_injective h)) ha hb hab
  simp only [mixtureWealthLimit_eq_mgf hp]
  convert h1 using 2
  simp only [smul_eq_mul]
  ring

private lemma isMinOn_mixtureWealthLimit_iff (hp : p ∈ Icc 0 1) :
    IsMinOn (mixtureWealthLimit p β) univ z ↔ IsMinOn (mgf id (betLaw p β)) univ (-z) := by
  simp only [isMinOn_univ_iff, mixtureWealthLimit_eq_mgf hp]
  exact ⟨fun h t ↦ by simpa using h (-t), fun h t ↦ h (-t)⟩

/-- **The minimizer of the limit wealth** [EVR26, Note 65, Theorem 3.2]: for `β > 0` and
`p ∈ (0, 1)`, the limit wealth has a unique minimizer. -/
theorem existsUnique_isMinOn_mixtureWealthLimit (hp : p ∈ Ioo 0 1) (hβ : 0 < β) :
    ∃! z, IsMinOn (mixtureWealthLimit p β) univ z := by
  have hp' : p ∈ Icc 0 1 := Ioo_subset_Icc_self hp
  obtain ⟨t, ht, h⟩ := existsUnique_isMinOn_mgf (integrable_exp_mul_betLaw hp' hβ)
    (betLaw_Ioi_ne_zero hp.1) (betLaw_Iio_ne_zero hp.2)
  simp_rw [isMinOn_mixtureWealthLimit_iff hp']
  exact ⟨-t, by simpa using ht, fun z hz ↦ by rw [← h _ hz, neg_neg]⟩

/-- For `p = 1`, when the part of the mixing measure on the negative side is negligible near `0`,
the limit wealth is strictly decreasing. In particular, it has no minimizer. -/
theorem strictAnti_mixtureWealthLimit_one (hβ : 0 < β) : StrictAnti (mixtureWealthLimit 1 β) := by
  have hp : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.2 zero_le_one
  have h0 : 0 ≤ᵐ[betLaw 1 β] id := by
    rw [betLaw, Filter.EventuallyLE, ae_withDensity_iff measurable_weight.ennreal_ofReal]
    refine ae_of_all _ fun s hs ↦ ?_
    by_contra h
    have h1 : ¬ 0 < s := (not_le.1 h).not_gt
    exact hs (by simp [weight, h1])
  intro x y hxy
  rw [mixtureWealthLimit_eq_mgf hp, mixtureWealthLimit_eq_mgf hp]
  exact strictMonoOn_mgf h0 (not_id_ae_eq_zero_betLaw 1 β) (integrable_exp_mul_betLaw hp hβ _)
    (integrable_exp_mul_betLaw hp hβ _) (neg_lt_neg hxy)

/-- For `p = 0`, when the part of the mixing measure on the positive side is negligible near `0`,
the limit wealth is strictly increasing. In particular, it has no minimizer. -/
theorem strictMono_mixtureWealthLimit_zero (hβ : 0 < β) : StrictMono (mixtureWealthLimit 0 β) := by
  intro x y hxy
  have h := strictAnti_mixtureWealthLimit_one hβ (neg_lt_neg hxy)
  rwa [← sub_zero (1 : ℝ), mixtureWealthLimit_one_sub_neg _ hβ,
    mixtureWealthLimit_one_sub_neg _ hβ] at h

/-- The integral of the identity under `betLaw p β` has the sign of `p - 1 / 2`: it is
`(2 p - 1) ∫ s in (0, ∞), exp (-s² / 2) s ^ β`. -/
private lemma sign_integral_betLaw (hp : p ∈ Icc 0 1) (hβ : 0 < β) :
    SignType.sign (∫ s, id s ∂(betLaw p β)) = SignType.sign (p - 1 / 2) := by
  have hf : Integrable fun s ↦ exp (0 * s - 1 / 2 * s ^ 2) * |s| ^ β :=
    integrable_exp_mul_sub_mul_sq_mul_abs_rpow 0 one_half_pos (by linarith)
  have hpos : 0 < ∫ s in Ioi (0 : ℝ), exp (0 * s - 1 / 2 * s ^ 2) * |s| ^ β :=
    TauCeti.setIntegral_pos_of_ae_pos (by simp) hf.integrableOn <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have : 0 < |s| := abs_pos.2 (ne_of_gt hs)
      positivity
  set K := ∫ s in Ioi (0 : ℝ), exp (0 * s - 1 / 2 * s ^ 2) * |s| ^ β with hK
  have h1 (s : ℝ) (hs : 0 < s) : weight p β s * s =
      p * (exp (0 * s - 1 / 2 * s ^ 2) * |s| ^ β) := by
    simp only [weight, hs, ite_true, abs_of_pos hs]
    rw [rpow_sub_one hs.ne', show 0 * s - 1 / 2 * s ^ 2 = -(s ^ 2 / 2) by ring]
    field_simp
  have h2 (s : ℝ) (hs : 0 < s) : weight p β (-s) * -s =
      -(1 - p) * (exp (0 * s - 1 / 2 * s ^ 2) * |s| ^ β) := by
    simp only [weight, neg_pos, hs.not_gt, ite_false, abs_neg, abs_of_pos hs, neg_sq]
    rw [rpow_sub_one hs.ne', show 0 * s - 1 / 2 * s ^ 2 = -(s ^ 2 / 2) by ring]
    field_simp
  have hint : Integrable fun s ↦ weight p β s * s := by
    have h := integrable_exp_mul_betLaw hp hβ
    have h3 : Integrable id (betLaw p β) := integrable_of_mem_interior_integrableExpSet <| by
      rw [LMLExplore.interior_integrableExpSet_eq_univ h]
      exact mem_univ 0
    rw [betLaw, integrable_withDensity_iff_integrable_smul' measurable_weight.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h3
    simpa [ENNReal.toReal_ofReal (weight_nonneg hp _)] using h3
  have h3 : ∫ s, id s ∂(betLaw p β) = (2 * p - 1) * K := by
    simp only [integral_betLaw hp, id]
    rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn (b := 0) hint.integrableOn,
      ← neg_zero, ← integral_comp_neg_Ioi 0 fun s ↦ weight p β s * s,
      setIntegral_congr_fun measurableSet_Ioi h2, neg_zero,
      setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, integral_const_mul]
    ring
  rw [h3, sign_mul, sign_pos hpos, mul_one, show 2 * p - 1 = 2 * (p - 1 / 2) by ring, sign_mul,
    sign_pos two_pos, one_mul]

/-- **The sign of the minimizer of the limit wealth** is the sign of `p - 1 / 2`
[EVR26, Note 65, Theorem 3.2]. In particular, the minimizer is `0` if and only if `p = 1 / 2`. -/
theorem sign_eq_sign_sub_half_of_isMinOn_mixtureWealthLimit (hp : p ∈ Icc 0 1) (hβ : 0 < β)
    (hz : IsMinOn (mixtureWealthLimit p β) univ z) :
    SignType.sign z = SignType.sign (p - 1 / 2) := by
  have h := sign_eq_neg_sign_integral_of_isMinOn_mgf (integrable_exp_mul_betLaw hp hβ)
    (not_id_ae_eq_zero_betLaw p β) ((isMinOn_mixtureWealthLimit_iff hp).1 hz)
  rwa [Left.sign_neg, neg_inj, sign_integral_betLaw hp hβ] at h

end ProbabilityTheory
