/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.PVariable
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
import LMLExplore.Analysis.Asymptotics.Lemmas
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Probability.Distributions.Gamma
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Probability.Quantile

/-!
# The lower-tail p-variable and its inverse under an exponential tilt

For a finite inner regular measure `Q` on a linear order with its order topology and Borel
`σ`-algebra, for instance a finite measure on `ℝ`, the lower tail `x ↦ Q (Iic x)` is a p-variable
for the simple null `{Q}`: small observations are evidence against `Q`. For a probability measure
`Q`, the inverse of the lower tail need not have a finite expectation under `Q`, but the inverse
truncated at `a ≥ 1` has expectation at most `1 + log a`, and its power `r < 1` has expectation at
most `1 / (1 - r)`. If `Q` is a law on `ℝ` without atoms, the lower tail is uniform on `[0, 1]`, and
the expectation of its inverse on the event that it is at least `δ` is exactly `log (1 / δ)`.

This file bounds the expectation of functions of the odds `Q (Iic x)⁻¹ - 1`, such as the truncated
odds `min (Q (Iic x)⁻¹ - 1) a` or a power `r < 1` of the odds, under the exponential tilts
`Q.tilted (t * ·)`, `t ≥ 0`, of a probability measure `Q` on `ℝ`. A tilt makes the small
observations less likely, by the factor `exp (t x₀ - Λ(t))` at least below a level `x₀`, for the
cumulant generating function `Λ` of `Q`; above `x₀` the odds are at most
`Q (Ioi x₀) / Q (Iic x₀)`. For the gamma law `Q` of shape `k` and rate `l`, whose tilts are the
gamma laws of shape `k` and smaller rates, this factor and this bound on the odds both decay
exponentially in `k` for a suitable level `x₀`. Letting `x₀` tend to `0` instead gives the exact
constant of the logarithmic growth of the expectation of the truncated odds.

## Main statements

* `ProbabilityTheory.isPVar_measure_Iic`: `x ↦ Q (Iic x)` is a p-variable for `{Q}`, for a finite
  inner regular measure `Q` on a linear order.
* `ProbabilityTheory.lintegral_comp_measure_Iic`: for a probability measure `Q` on `ℝ` without
  atoms, `E_Q[φ (Q (Iic x))]` is the integral of `φ` on `[0, 1]`, and
  `ProbabilityTheory.lintegral_indicator_inv_measure_Iic`: the expectation of `Q (Iic x)⁻¹` on the
  event `Q (Iic x) ≥ δ` is `log (1 / δ)`, for `0 < δ ≤ 1`.
* `ProbabilityTheory.lintegral_tilted_comp_inv_measure_Iic_sub_one_le`: the expectation of
  `φ (Q (Iic x)⁻¹ - 1)` under `Q.tilted (t * ·)`, for `t ≥ 0` and a monotone `φ`, is at most
  `exp (t x₀ - Λ(t)) E_Q[φ (Q (Iic x)⁻¹)] + φ (Q (Ioi x₀) / Q (Iic x₀))` for every level `x₀`.
* `ProbabilityTheory.exists_lintegral_comp_inv_gammaMeasure_Iic_sub_one_le`: its form for gamma
  laws. For rates `0 < l' < l`, `Q = gammaMeasure k l` and a monotone `φ`, the expectation of
  `φ (Q (Iic x)⁻¹ - 1)` under `gammaMeasure k l'` is at most
  `exp (-δ k) E_Q[φ (Q (Iic x)⁻¹)] + φ (C exp (-δ k))`, with constants `C` and `δ > 0` that depend
  neither on `φ` nor on the shape `k ≥ κ`, for a lower bound `κ > 0`.
* `ProbabilityTheory.exists_lintegral_min_inv_gammaMeasure_Iic_sub_one_le`: for rates
  `0 < l' < l`, the expectation of `min (gammaMeasure k l (Iic x)⁻¹ - 1) n` under
  `gammaMeasure k l'` is at most `C exp (-δ k) (1 + log n)`, with constants `C` and `δ > 0` that
  depend neither on `n` nor on the shape `k ≥ κ`.
* `ProbabilityTheory.exists_lintegral_inv_gammaMeasure_Iic_sub_one_rpow_le`: for rates
  `0 < l' < l` and `0 < r < 1`, the expectation of `(gammaMeasure k l (Iic x)⁻¹ - 1) ^ r` under
  `gammaMeasure k l'` is at most `C exp (-δ k)`, with constants `C` and `δ > 0` that do not depend
  on the shape `k ≥ κ`.
* `ProbabilityTheory.ofReal_mul_neg_log_le_lintegral_indicator_inv_gammaMeasure_Iic`: for rates
  `0 < l' ≤ l` and `Q = gammaMeasure k l`, the expectation of `Q (Iic x)⁻¹` under
  `gammaMeasure k l'`, on the event `Q (Iic x) ≥ δ`, is at least `(l' / l) ^ k log (1 / δ)`.
* `ProbabilityTheory.tendsto_lintegral_min_inv_gammaMeasure_Iic_sub_one_div_log`: for a shape
  `k > 0` and rates `0 < l' ≤ l`, the expectation of `min (gammaMeasure k l (Iic x)⁻¹ - 1) n` under
  `gammaMeasure k l'`, divided by `log n`, tends to `(l' / l) ^ k`.
-/

public section

open Asymptotics Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- **The lower-tail p-variable**: for a finite inner regular measure `Q` on a linear order,
`Q {x | Q (Iic x) ≤ α} ≤ α` for every level `α`. -/
theorem isPVar_measure_Iic {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [MeasurableSpace X] [BorelSpace X] (Q : Measure X) [IsFiniteMeasure Q]
    [Q.InnerRegularCompactLTTop] :
    IsPVar (fun x ↦ Q (Iic x)) {Q} := by
  have hm := measurable_measure_Iic Q
  refine isPVar_singleton_iff.2 ⟨hm, fun α ↦ ?_⟩
  -- a compact subset has a greatest element `x`, hence measure at most `Q (Iic x) ≤ α`
  rw [(measurableSet_le hm measurable_const).measure_eq_iSup_isCompact_of_ne_top
    (measure_ne_top Q _)]
  refine iSup₂_le fun K hK ↦ iSup_le fun hKc ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hxK, hx⟩ := hKc.exists_isGreatest hne
  exact (measure_mono hx).trans (hK hxK)

/-- **The lower-tail p-variable of an atomless law is uniform**: for a probability measure `Q` on
`ℝ` without atoms and every measurable `φ ≥ 0`, the expectation of `φ (Q (Iic x))` under `Q` is the
integral of `φ` on `[0, 1]`. -/
theorem lintegral_comp_measure_Iic (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ (Q (Iic x)) ∂Q = ∫⁻ u in Icc (0 : ℝ) 1, φ (ENNReal.ofReal u) := by
  rw [← Measure.cdf_map_eq_volume_restrict Q,
    lintegral_map (by fun_prop) (monotone_cdf Q).measurable]
  simp_rw [ofReal_cdf]

/-- **The inverse of the lower-tail p-variable of an atomless law, truncated at a level**: for a
probability measure `Q` on `ℝ` without atoms and `0 < δ ≤ 1`, the expectation under `Q` of
`Q (Iic x)⁻¹` on the event `Q (Iic x) ≥ δ` is `log (1 / δ)`. -/
theorem lintegral_indicator_inv_measure_Iic (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ x, (Ici (ENNReal.ofReal δ)).indicator (·⁻¹) (Q (Iic x)) ∂Q = ENNReal.ofReal (-log δ) := by
  rw [lintegral_comp_measure_Iic Q (measurable_inv.indicator measurableSet_Ici)]
  have hind (u : ℝ) (hu : u ∈ Icc 0 1) :
      (Ici (ENNReal.ofReal δ)).indicator (·⁻¹) (ENNReal.ofReal u) =
        (Icc δ 1).indicator (fun u ↦ ENNReal.ofReal u⁻¹) u := by
    by_cases h : δ ≤ u
    · rw [indicator_of_mem (mem_Ici.2 (ENNReal.ofReal_le_ofReal h)),
        indicator_of_mem (mem_Icc.2 ⟨h, hu.2⟩), ENNReal.ofReal_inv_of_pos (hδ0.trans_le h)]
    · rw [indicator_of_notMem (by simpa [ENNReal.ofReal_le_ofReal_iff hu.1] using h),
        indicator_of_notMem fun h' ↦ h (mem_Icc.1 h').1]
  have hint : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Icc δ 1) :=
    (continuousOn_inv₀.mono fun u (hu : u ∈ Icc δ 1) ↦ (hδ0.trans_le hu.1).ne').integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc δ 1)] fun u : ℝ ↦ u⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact inv_nonneg.2 (hδ0.le.trans hu.1)
  calc _ = ∫⁻ u in Icc δ 1, ENNReal.ofReal u⁻¹ := by
        rw [setLIntegral_congr_fun measurableSet_Icc hind, setLIntegral_indicator measurableSet_Icc,
          inter_eq_left.2 (Icc_subset_Icc_left hδ0.le)]
    _ = ENNReal.ofReal (∫ u in δ..1, u⁻¹) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le hδ1]
    _ = _ := by simp [integral_inv_of_pos hδ0 one_pos]

/-- **The odds of the lower tail under an exponential tilt.** For a probability measure `Q` on `ℝ`
with cumulant generating function `Λ`, a monotone `φ`, a tilt `t ≥ 0` and a level `x₀`, the
expectation of `φ (Q (Iic x)⁻¹ - 1)` under `Q.tilted (t * ·)` is at most
`exp (t x₀ - Λ(t)) E_Q[φ (Q (Iic x)⁻¹)] + φ (Q (Ioi x₀) / Q (Iic x₀))`. -/
theorem lintegral_tilted_comp_inv_measure_Iic_sub_one_le (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Monotone φ) {t : ℝ} (ht : 0 ≤ t) (x₀ : ℝ) :
    ∫⁻ x, φ ((Q (Iic x))⁻¹ - 1) ∂(Q.tilted (t * ·)) ≤
      ENNReal.ofReal (exp (t * x₀ - cgf id Q t)) * ∫⁻ x, φ (Q (Iic x))⁻¹ ∂Q +
        φ (Q (Ioi x₀) / Q (Iic x₀)) := by
  by_cases h_int : Integrable (fun x ↦ exp (t * x)) Q
  swap
  · simp [tilted_of_not_integrable h_int]
  have := isProbabilityMeasure_tilted h_int
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := x₀)), compl_Iic]
  gcongr
  · -- below `x₀`, the density of the tilt is at most `exp (t x₀ - Λ(t))`
    have hZ : ∫ x, exp (t * x) ∂Q = exp (cgf id Q t) := (exp_cgf h_int).symm
    rw [setLIntegral_tilted]
    calc ∫⁻ x in Iic x₀, ENNReal.ofReal (exp (t * x) / ∫ x, exp (t * x) ∂Q) *
          φ ((Q (Iic x))⁻¹ - 1) ∂Q
        ≤ ∫⁻ x in Iic x₀, ENNReal.ofReal (exp (t * x₀ - cgf id Q t)) * φ (Q (Iic x))⁻¹ ∂Q := by
          refine setLIntegral_mono' measurableSet_Iic fun x (hx : x ≤ x₀) ↦ ?_
          rw [hZ, ← exp_sub]
          gcongr
          exact hφ tsub_le_self
      _ ≤ _ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_le_lintegral _ _
  · -- above `x₀`, the odds are at most their value at `x₀`
    have hodds (x : ℝ) (hx : x ∈ Ioi x₀) : (Q (Iic x))⁻¹ - 1 ≤ Q (Ioi x₀) / Q (Iic x₀) := by
      refine tsub_le_iff_right.2 ?_
      have h1 : Q (Ioi x₀) + Q (Iic x₀) = 1 := by
        rw [← compl_Iic, add_comm, prob_add_prob_compl measurableSet_Iic]
      calc (Q (Iic x))⁻¹ ≤ (Q (Ioi x₀) + Q (Iic x₀)) / Q (Iic x₀) := by
            rw [h1, one_div]
            exact ENNReal.inv_le_inv.2 (measure_mono (Iic_subset_Iic.2 hx.le))
        _ ≤ Q (Ioi x₀) / Q (Iic x₀) + 1 := by
            rw [ENNReal.add_div]
            gcongr
            exact ENNReal.div_self_le_one
    refine (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ hφ (hodds x hx)).trans ?_
    rw [setLIntegral_const]
    exact mul_le_of_le_one_right' prob_le_one

/-- The inverse of the lower tail of a probability measure `Q` on `ℝ`, truncated at `n ≥ 1`, has
expectation at most `1 + log n` under `Q`. -/
private lemma lintegral_min_inv_measure_Iic_le (Q : Measure ℝ) [IsProbabilityMeasure Q] {n : ℕ}
    (hn : 1 ≤ n) : ∫⁻ x, min (Q (Iic x))⁻¹ n ∂Q ≤ ENNReal.ofReal (1 + log n) := by
  simpa using (isPVar_measure_Iic Q).lintegral_min_inv_le rfl measure_univ.le (Nat.one_le_cast.2 hn)

/-- **The odds of the lower tail of a gamma law under a gamma law of smaller rate.** For rates
`0 < l' < l` and a lower bound `κ > 0` on the shapes, there are constants `δ > 0` and `C ≥ 0` such
that for every shape `k ≥ κ` and every monotone `φ`, with `Q = gammaMeasure k l`, the expectation of
`φ (Q (Iic x)⁻¹ - 1)` under `gammaMeasure k l'` is at most
`exp (-δ k) E_Q[φ (Q (Iic x)⁻¹)] + φ (C exp (-δ k))`. -/
theorem exists_lintegral_comp_inv_gammaMeasure_Iic_sub_one_le {κ l l' : ℝ} (hκ : 0 < κ)
    (hl' : 0 < l') (hll' : l' < l) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ k ≥ κ, ∀ φ : ℝ≥0∞ → ℝ≥0∞, Monotone φ →
      ∫⁻ x, φ ((gammaMeasure k l (Iic x))⁻¹ - 1) ∂(gammaMeasure k l') ≤
        ENNReal.ofReal (exp (-(δ * k))) *
            ∫⁻ x, φ (gammaMeasure k l (Iic x))⁻¹ ∂(gammaMeasure k l) +
          φ (ENNReal.ofReal (C * exp (-(δ * k)))) := by
  have hl : 0 < l := hl'.trans hll'
  have hd : 0 < l - l' := sub_pos.2 hll'
  -- Step 1: a level `τ` per unit of shape, between `1 / l` and `log (l / l') / (l - l')`
  have hτ_ex : 1 / l < log (l / l') / (l - l') := by
    have h := log_lt_sub_one_of_pos (div_pos hl' hl) (div_lt_one hl |>.2 hll').ne
    rw [lt_div_iff₀ hd, ← inv_div l' l, log_inv]
    calc 1 / l * (l - l') = -(l' / l - 1) := by field_simp; ring
      _ < _ := neg_lt_neg h
  obtain ⟨τ, hτl, hτ⟩ := exists_between hτ_ex
  rw [lt_div_iff₀ hd] at hτ
  have hτ0 : 0 < τ := (one_div_pos.2 hl).trans hτl
  have hlτ : 1 < l * τ := by rwa [div_lt_iff₀ hl, mul_comm] at hτl
  -- Step 2: the exponents of the tilt and of the upper tail are positive
  set δ₁ := log (l / l') - τ * (l - l')
  have hδ₁ : 0 < δ₁ := sub_pos.2 hτ
  set δ₂ := l * τ - 1 - log (l * τ)
  have hδ₂ : 0 < δ₂ := sub_pos.2 (log_lt_sub_one_of_pos (one_pos.trans hlτ) hlτ.ne')
  set q := 1 - exp (-(δ₂ * κ))
  have hq : 0 < q := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hδ₂ hκ)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, q⁻¹, by positivity, fun k hk φ hφ ↦ ?_⟩
  have hk0 : 0 < k := hκ.trans_le hk
  have := isProbabilityMeasure_gammaMeasure hk0 hl
  -- Step 3: the upper tail at the level `k τ`
  have htail : (gammaMeasure k l).real (Ioi (k * τ)) ≤ exp (-(δ₂ * k)) := by
    have hle : k / l ≤ k * τ := by
      rw [div_eq_mul_one_div]
      gcongr
    refine (measureReal_mono Ioi_subset_Ici_self).trans
      ((measureReal_Ici_gammaMeasure_le hk0 hl hle).trans_eq ?_)
    rw [show l * (k * τ) / k = l * τ by field_simp]
    congr 1
    ring
  have hlower : q ≤ (gammaMeasure k l).real (Iic (k * τ)) := by
    have h := probReal_compl_eq_one_sub (μ := gammaMeasure k l) (measurableSet_Iic (a := k * τ))
    rw [compl_Iic] at h
    have : exp (-(δ₂ * k)) ≤ exp (-(δ₂ * κ)) := by gcongr
    linarith
  -- Step 4: the two terms of the bound for the tilt by `l - l'`
  have h := lintegral_tilted_comp_inv_measure_Iic_sub_one_le (gammaMeasure k l) hφ hd.le (k * τ)
  rw [TauCeti.Probability.gammaMeasure_tilted_mul hk0 hl (sub_lt_self l hl'), sub_sub_cancel] at h
  have hratio : gammaMeasure k l (Ioi (k * τ)) / gammaMeasure k l (Iic (k * τ)) ≤
      ENNReal.ofReal (q⁻¹ * exp (-(min δ₁ δ₂ * k))) := by
    rw [inv_mul_eq_div, ENNReal.ofReal_div_of_pos hq, ← ofReal_measureReal, ← ofReal_measureReal]
    gcongr
    refine htail.trans ?_
    gcongr
    exact min_le_right _ _
  have hexp : (l - l') * (k * τ) - cgf id (gammaMeasure k l) (l - l') = -(δ₁ * k) := by
    rw [TauCeti.Probability.cgf_id_gammaMeasure hk0 hl (sub_lt_self l hl'),
      show 1 - (l - l') / l = (l / l')⁻¹ by field_simp; ring, log_inv]
    ring
  rw [hexp] at h
  refine h.trans ?_
  gcongr
  · exact min_le_left _ _
  · exact hφ hratio

/-- **The truncated odds of the lower tail of a gamma law under a gamma law of smaller rate.** For
rates `0 < l' < l` and a lower bound `κ > 0` on the shapes, there are constants `δ > 0` and `C ≥ 0`
such that for every shape `k ≥ κ` and every `n`, the expectation of
`min (gammaMeasure k l (Iic x)⁻¹ - 1) n` under `gammaMeasure k l'` is at most
`C exp (-δ k) (1 + log n)`. -/
theorem exists_lintegral_min_inv_gammaMeasure_Iic_sub_one_le {κ l l' : ℝ} (hκ : 0 < κ)
    (hl' : 0 < l') (hll' : l' < l) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ k ≥ κ, ∀ n : ℕ,
      ∫⁻ x, min ((gammaMeasure k l (Iic x))⁻¹ - 1) n ∂(gammaMeasure k l') ≤
        ENNReal.ofReal (C * exp (-(δ * k)) * (1 + log n)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_lintegral_comp_inv_gammaMeasure_Iic_sub_one_le hκ hl' hll'
  refine ⟨δ, hδ, 1 + C, by positivity, fun k hk n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hL : 0 ≤ log n := log_natCast_nonneg n
  have := isProbabilityMeasure_gammaMeasure (hκ.trans_le hk) (hl'.trans hll')
  calc _ ≤ ENNReal.ofReal (exp (-(δ * k))) * ENNReal.ofReal (1 + log n) +
          ENNReal.ofReal (C * exp (-(δ * k))) := by
        refine (h k hk (fun y ↦ min y n) fun _ _ hy ↦ min_le_min_right _ hy).trans ?_
        gcongr
        · exact lintegral_min_inv_measure_Iic_le _ hn
        · exact min_le_left _ _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg (mul_nonneg hC (exp_pos (-(δ * k))).le) hL]

/-- **Moments of the odds of the lower tail of a gamma law under a gamma law of smaller rate.** For
rates `0 < l' < l`, a lower bound `κ > 0` on the shapes and an order `0 < r < 1`, there are
constants `δ > 0` and `C ≥ 0` such that for every shape `k ≥ κ`, the expectation of
`(gammaMeasure k l (Iic x)⁻¹ - 1) ^ r` under `gammaMeasure k l'` is at most `C exp (-δ k)`. -/
theorem exists_lintegral_inv_gammaMeasure_Iic_sub_one_rpow_le {κ l l' r : ℝ} (hκ : 0 < κ)
    (hl' : 0 < l') (hll' : l' < l) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ k ≥ κ,
      ∫⁻ x, ((gammaMeasure k l (Iic x))⁻¹ - 1) ^ r ∂(gammaMeasure k l') ≤
        ENNReal.ofReal (C * exp (-(δ * k))) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_lintegral_comp_inv_gammaMeasure_Iic_sub_one_le hκ hl' hll'
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  refine ⟨r * δ, by positivity, (1 - r)⁻¹ + C ^ r, by positivity, fun k hk ↦ ?_⟩
  have hk0 : 0 < k := hκ.trans_le hk
  have := isProbabilityMeasure_gammaMeasure hk0 (hl'.trans hll')
  calc _ ≤ ENNReal.ofReal (exp (-(δ * k))) * ENNReal.ofReal (1 - r)⁻¹ +
          ENNReal.ofReal (C * exp (-(δ * k))) ^ r := by
        refine (h k hk (fun y ↦ y ^ r) (ENNReal.monotone_rpow_of_nonneg hr0.le)).trans ?_
        gcongr
        exact (isPVar_measure_Iic _).lintegral_inv_rpow_le rfl measure_univ.le hr0.le hr1
    _ ≤ _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
          ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          mul_rpow hC (exp_pos _).le, ← exp_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : exp (-(δ * k)) ≤ exp (-(r * δ * k)) := by
          gcongr
          exact mul_le_of_le_one_left hδ.le hr1.le
        rw [show -(δ * k) * r = -(r * δ * k) by ring, add_mul, mul_comm (exp _)]
        gcongr

/-- **The inverse of the lower tail of a gamma law under a gamma law of smaller rate, from below.**
For a shape `k > 0`, rates `0 < l' ≤ l` and a threshold `0 < δ ≤ 1`, with `Q = gammaMeasure k l`,
the expectation of `Q (Iic x)⁻¹` under `gammaMeasure k l'`, on the event `Q (Iic x) ≥ δ`, is at
least `(l' / l) ^ k log (1 / δ)`. -/
theorem ofReal_mul_neg_log_le_lintegral_indicator_inv_gammaMeasure_Iic {k l l' δ : ℝ} (hk : 0 < k)
    (hl' : 0 < l') (hll' : l' ≤ l) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal ((l' / l) ^ k * -log δ) ≤
      ∫⁻ x, (Ici (ENNReal.ofReal δ)).indicator (·⁻¹) (gammaMeasure k l (Iic x))
        ∂(gammaMeasure k l') := by
  have hl : 0 < l := hl'.trans_le hll'
  have := isProbabilityMeasure_gammaMeasure hk hl
  have hle := lintegral_mono' (gammaMeasure_le_smul_gammaMeasure hk hl' hll')
    (le_refl fun x ↦ (Ici (ENNReal.ofReal δ)).indicator (·⁻¹) (gammaMeasure k l (Iic x)))
  rw [lintegral_indicator_inv_measure_Iic _ hδ0 hδ1, lintegral_smul_measure, smul_eq_mul] at hle
  have hone : (l' / l) ^ k * (l / l') ^ k = 1 := by
    rw [← mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hl.ne', div_self hl'.ne',
      one_rpow]
  rw [ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal ((l' / l) ^ k) * (ENNReal.ofReal ((l / l') ^ k) * _) := by gcongr
    _ = _ := by simp [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ (l' / l) ^ k by positivity), hone]

/-- The truncated odds of the lower tail of a gamma law under a gamma law of smaller rate, from
below: for a shape `k > 0`, rates `0 < l' ≤ l` and `n ≥ 1`, the expectation of
`min (gammaMeasure k l (Iic x)⁻¹ - 1) n` under `gammaMeasure k l'` is at least
`(l' / l) ^ k log n - 1`. -/
private lemma ofReal_mul_log_le_lintegral_min_inv_gammaMeasure_Iic_sub_one_add_one {k l l' : ℝ}
    (hk : 0 < k) (hl' : 0 < l') (hll' : l' ≤ l) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((l' / l) ^ k * log n) ≤
      ∫⁻ x, min ((gammaMeasure k l (Iic x))⁻¹ - 1) n ∂(gammaMeasure k l') + 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have := isProbabilityMeasure_gammaMeasure hk hl'
  have h := ofReal_mul_neg_log_le_lintegral_indicator_inv_gammaMeasure_Iic hk hl' hll'
    (inv_pos.2 hn0) (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hn))
  rw [log_inv, neg_neg] at h
  refine h.trans ?_
  calc _ ≤ ∫⁻ x, (min ((gammaMeasure k l (Iic x))⁻¹ - 1) n + 1) ∂(gammaMeasure k l') := by
        refine lintegral_mono fun x ↦ ?_
        -- the odds are at most `n` where `Q (Iic x) ≥ 1 / n`
        by_cases hx : gammaMeasure k l (Iic x) ∈ Ici (ENNReal.ofReal (n : ℝ)⁻¹)
        · have hxn : (gammaMeasure k l (Iic x))⁻¹ ≤ n := by
            simpa [ENNReal.ofReal_inv_of_pos hn0] using ENNReal.inv_le_inv.2 (mem_Ici.1 hx)
          rw [indicator_of_mem hx, min_eq_left (tsub_le_self.trans hxn)]
          exact le_tsub_add
        · simp [indicator_of_notMem hx]
    _ = _ := by
        rw [lintegral_add_right _ measurable_const]
        simp

/-- The truncated odds of the lower tail of a gamma law under a gamma law of smaller rate, at a
level `x₀ > 0`: for a shape `k > 0` and rates `0 < l' ≤ l`, there is a constant `B ≥ 0` such that
for every `n ≥ 1`, the expectation of `min (gammaMeasure k l (Iic x)⁻¹ - 1) n` under
`gammaMeasure k l'` is at most `exp ((l - l') x₀) (l' / l) ^ k (1 + log n) + B`. -/
private lemma exists_lintegral_min_inv_gammaMeasure_Iic_sub_one_le_add {k l l' x₀ : ℝ} (hk : 0 < k)
    (hl' : 0 < l') (hll' : l' ≤ l) (hx₀ : 0 < x₀) :
    ∃ B ≥ 0, ∀ n : ℕ, 1 ≤ n →
      ∫⁻ x, min ((gammaMeasure k l (Iic x))⁻¹ - 1) n ∂(gammaMeasure k l') ≤
        ENNReal.ofReal (exp ((l - l') * x₀) * (l' / l) ^ k * (1 + log n) + B) := by
  have hl : 0 < l := hl'.trans_le hll'
  have := isProbabilityMeasure_gammaMeasure hk hl
  have hQ0 : gammaMeasure k l (Iic x₀) ≠ 0 := by
    have hpos : 0 < (gammaMeasure k l).real (Ioc 0 x₀) := by
      refine lt_of_lt_of_le ?_
        (rpow_mul_exp_neg_div_Gamma_le_measureReal_Ioc_gammaMeasure hk hl hx₀.le)
      have := Gamma_pos_of_pos (add_pos hk one_pos)
      positivity
    refine fun h0 ↦ hpos.ne' ?_
    rw [measureReal_def, measure_mono_null Ioc_subset_Iic_self h0, ENNReal.toReal_zero]
  have hB : gammaMeasure k l (Ioi x₀) / gammaMeasure k l (Iic x₀) ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hQ0
  refine ⟨(gammaMeasure k l (Ioi x₀) / gammaMeasure k l (Iic x₀)).toReal, ENNReal.toReal_nonneg,
    fun n hn ↦ ?_⟩
  have hL : 0 ≤ log n := log_natCast_nonneg n
  have h := lintegral_tilted_comp_inv_measure_Iic_sub_one_le (gammaMeasure k l)
    (φ := fun y ↦ min y n) (fun _ _ hy ↦ min_le_min_right _ hy) (sub_nonneg.2 hll') x₀
  have hexp : exp ((l - l') * x₀ - cgf id (gammaMeasure k l) (l - l')) =
      exp ((l - l') * x₀) * (l' / l) ^ k := by
    rw [TauCeti.Probability.cgf_id_gammaMeasure hk hl (sub_lt_self l hl'),
      show 1 - (l - l') / l = l' / l by field_simp; ring, neg_mul, sub_neg_eq_add, exp_add,
      mul_comm k, ← rpow_def_of_pos (by positivity)]
  rw [TauCeti.Probability.gammaMeasure_tilted_mul hk hl (sub_lt_self l hl'), sub_sub_cancel,
    hexp] at h
  refine h.trans ?_
  have ha : 0 ≤ exp ((l - l') * x₀) * (l' / l) ^ k := by positivity
  rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB,
    ENNReal.ofReal_mul ha]
  gcongr
  · exact lintegral_min_inv_measure_Iic_le _ hn
  · exact min_le_left _ _

/-- **The logarithmic rate of the truncated odds of the lower tail of a gamma law under a gamma law
of smaller rate.** For a shape `k > 0` and rates `0 < l' ≤ l`, the expectation of
`min (gammaMeasure k l (Iic x)⁻¹ - 1) n` under `gammaMeasure k l'`, divided by `log n`, tends to
`(l' / l) ^ k`. -/
theorem tendsto_lintegral_min_inv_gammaMeasure_Iic_sub_one_div_log {k l l' : ℝ} (hk : 0 < k)
    (hl' : 0 < l') (hll' : l' ≤ l) :
    Tendsto (fun n : ℕ ↦ (∫⁻ x, min ((gammaMeasure k l (Iic x))⁻¹ - 1) n
      ∂(gammaMeasure k l')).toReal / log n) atTop (𝓝 ((l' / l) ^ k)) := by
  have := isProbabilityMeasure_gammaMeasure hk hl'
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_div_of_eventually_mul_le (hlog.eventually_gt_atTop 0) (fun c hc ↦ ?_)
    fun c hc ↦ ?_
  · filter_upwards [(hlog.const_mul_atTop (sub_pos.2 hc)).eventually_ge_atTop 1,
      eventually_ge_atTop 1] with n hn hn1
    have hE : ∫⁻ x, min ((gammaMeasure k l (Iic x))⁻¹ - 1) n ∂(gammaMeasure k l') ≠ ∞ :=
      lintegral_min_const_ne_top _ (ENNReal.natCast_ne_top n)
    have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hE, ENNReal.one_ne_top⟩)).1
      (ofReal_mul_log_le_lintegral_min_inv_gammaMeasure_Iic_sub_one_add_one hk hl' hll' hn1)
    rw [ENNReal.toReal_add hE ENNReal.one_ne_top, ENNReal.toReal_one] at h
    linarith
  · -- a level `x₀ > 0` at which the constant of the upper bound is still less than `c`
    obtain ⟨x₀, hx₀c, hx₀⟩ : ∃ x₀, exp ((l - l') * x₀) * (l' / l) ^ k < c ∧ 0 < x₀ := by
      have h : ContinuousAt (fun x ↦ exp ((l - l') * x) * (l' / l) ^ k) 0 := by fun_prop
      exact (((h.eventually_lt_const (by simpa using hc)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
    obtain ⟨B, hB, hle⟩ :=
      exists_lintegral_min_inv_gammaMeasure_Iic_sub_one_le_add hk hl' hll' hx₀
    filter_upwards [(hlog.const_mul_atTop (sub_pos.2 hx₀c)).eventually_ge_atTop
      (exp ((l - l') * x₀) * (l' / l) ^ k + B), eventually_ge_atTop 1] with n hn hn1
    have hL : 0 ≤ log n := log_natCast_nonneg n
    have hl : 0 < l := hl'.trans_le hll'
    have h := ENNReal.toReal_le_of_le_ofReal (by positivity) (hle n hn1)
    linarith

end ProbabilityTheory
