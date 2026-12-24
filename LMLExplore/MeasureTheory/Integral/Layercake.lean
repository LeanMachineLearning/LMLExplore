/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
import LMLExplore.Basic.ENNReal.Floor
import LMLExplore.Data.ENat.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import Mathlib.MeasureTheory.Function.Floor

/-!
# Layer cake formula and bounds: power tails and finitely many levels

The layer cake formula `∫⁻ f ∂μ = ∫_0^∞ μ {t < f} dt` holds for every almost everywhere measurable
`f : α → ℝ≥0∞`. Mathlib has it with `{t ≤ f}` for such functions,
`MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le`, and with `{t < f}` for real functions.

By the layer cake formula, the expectation of the positive part of a real random variable `f` is
`E[f⁺] = ∫_0^∞ P(x < f) dx`. If `P(x < f) ≤ c x ^ p` for every level `x > b > 0`, with `p < -1`,
then bounding the tail probability by `1` below `b` and by `c x ^ p` above gives
`∫_0^∞ P(x < f) dx ≤ b - c b ^ (p + 1) / (p + 1)`.

For a quadratic tail `P(x < f) ≤ a / x ²` and the level `b = √a`, this gives `E[f⁺] ≤ 2 √a`. The
proof of [LS, Theorem 9.1] uses this to bound the expected amount by which the index of an optimal
arm under the MOSS algorithm falls below its mean.

A discrete form of the layer cake formula bounds the integral of a function `g ≤ 1` by finitely
many events: for `k : ℕ`, the levels `{j < k g}`, `j < k`, have total measure between `k ∫⁻ g ∂μ`
and `k ∫⁻ g ∂μ + μ univ`, since at least `k g x` and at most `k g x + 1` of the numbers `j < k` lie
below `k g x`. This replaces a test by finitely many events, up to an error `1 / k`, for set
functions on which only the values on finitely many sets are controlled. Comparing `‖f‖` with its
ceiling, the tail-sum formula for `WithTop ℕ`-valued functions bounds `∫⁻ ‖f‖ₑ ∂μ` by the measures
of the sets `{n < ‖f‖}`.

## Main statements

* `MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt`: the layer cake formula with strict
  superlevel sets, for a function with values in `ℝ≥0∞`.
* `MeasureTheory.lintegral_Ioi_measure_lt_le_of_le_rpow`: if `P(x < f) ≤ c x ^ p` for every
  `x > b > 0`, with `p < -1`, then
  `∫⁻ x in Ioi 0, P {ω | x < f ω} ≤ ofReal (b - c b ^ (p + 1) / (p + 1))`.
* `MeasureTheory.lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le`: if
  `P(x < f) ≤ a / x ^ 2` for every `x > 0`, then `∫⁻ ω, ofReal (f ω) ∂P ≤ ofReal (2 √a)`.
* `MeasureTheory.sum_measure_lt_eq_lintegral`: for an almost everywhere measurable `g`,
  `∑ j < k, μ {j < k g} = ∫⁻ #{j < k | j < k g} ∂μ`.
* `MeasureTheory.mul_lintegral_le_sum_measure_lt`,
  `MeasureTheory.sum_measure_lt_le_mul_lintegral_add`: for an almost everywhere measurable `g ≤ 1`,
  `k ∫⁻ g ∂μ ≤ ∑ j < k, μ {j < k g} ≤ k ∫⁻ g ∂μ + μ univ`.
* `MeasureTheory.lintegral_enorm_le_tsum_measure_lt`: `∫⁻ ‖f‖ₑ ∂μ ≤ ∑' n, μ {n < ‖f‖}`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  proof of Theorem 9.1.
-/

public section

open Set Real

open scoped ENNReal

namespace MeasureTheory

/-- **The layer cake formula** for an almost everywhere measurable function with values in `ℝ≥0∞`,
with the strict superlevel sets `{t < f}`. See
`MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le` for the sets `{t ≤ f}`. -/
theorem lintegral_eq_lintegral_measure_ofReal_lt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi 0, μ {x | .ofReal t < f x} := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hf]
  -- the measures of `{t ≤ f}` and `{t < f}` differ at countably many levels only
  have hc : {t ∈ Ioi (0 : ℝ) | μ {x | .ofReal t ≤ f x} ≠ μ {x | .ofReal t < f x}}.Countable := by
    refine MapsTo.countable_of_injOn (f := ENNReal.ofReal) (fun t ht ↦ ht.2) ?_
      (countable_meas_le_ne_meas_lt μ f)
    exact fun s hs t ht h ↦ (ENNReal.ofReal_eq_ofReal_iff hs.1.le ht.1.le).1 h
  refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
  filter_upwards [hc.ae_notMem volume] with t ht ht0
  by_contra h
  exact ht ⟨ht0, h⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {a : ℝ}

/-- **Layer cake bound from a power tail.** If `P(x < f) ≤ c x ^ p` for every level `x > b`, where
`b > 0` and `p < -1`, then bounding the tail probability by `1` below the level `b` and by `c x ^ p`
above it gives `∫⁻ x in Ioi 0, P {ω | x < f ω} ≤ ofReal (b - c b ^ (p + 1) / (p + 1))`. -/
theorem lintegral_Ioi_measure_lt_le_of_le_rpow {b c p : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hp : p < -1)
    (h : ∀ x > b, P {ω | x < f ω} ≤ ENNReal.ofReal (c * x ^ p)) :
    ∫⁻ x in Ioi 0, P {ω | x < f ω} ≤ ENNReal.ofReal (b - c * b ^ (p + 1) / (p + 1)) := by
  have h_integrable : IntegrableOn (fun x ↦ c * x ^ p) (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt hp hb).const_mul c
  calc ∫⁻ x in Ioi 0, P {ω | x < f ω}
  _ = (∫⁻ x in Ioc 0 b, P {ω | x < f ω}) + ∫⁻ x in Ioi b, P {ω | x < f ω} := by
    rw [← Ioc_union_Ioi_eq_Ioi hb.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  _ ≤ (∫⁻ _ in Ioc 0 b, 1) + ∫⁻ x in Ioi b, ENNReal.ofReal (c * x ^ p) :=
    add_le_add (setLIntegral_mono measurable_const fun _ _ ↦ prob_le_one)
      (setLIntegral_mono (by fun_prop) h)
  _ = ENNReal.ofReal b + ENNReal.ofReal (c * (-b ^ (p + 1) / (p + 1))) := by
    rw [← integral_Ioi_rpow_of_lt hp hb, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal h_integrable ?_]
    · simp
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : b < x) ↦ by
      positivity [(hb.trans hx).le]
  _ = ENNReal.ofReal (b - c * b ^ (p + 1) / (p + 1)) := by
    have hp1 : p + 1 < 0 := by linarith
    rw [← ENNReal.ofReal_add hb.le
      (mul_nonneg hc (div_nonneg_of_nonpos (neg_nonpos.2 (rpow_pos_of_pos hb _).le) hp1.le))]
    congr 1
    ring

/-- **Expectation from a quadratic tail.** If a real random variable `f` on a probability space
satisfies `P(x < f) ≤ a / x ^ 2` for every `x > 0`, then the expectation of its positive part is
at most `2 √a`: `∫⁻ ω, ofReal (f ω) ∂P ≤ ofReal (2 * √a)`. -/
theorem lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le (hf : AEMeasurable f P) (ha : 0 ≤ a)
    (h : ∀ x > 0, P {ω | x < f ω} ≤ ENNReal.ofReal (a / x ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (2 * √a) := by
  -- the layer cake formula for the positive part of `f`
  have h_layer : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ∫⁻ x in Ioi 0, P {ω | x < f ω} := by
    rw [lintegral_eq_lintegral_measure_ofReal_lt P hf.ennreal_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mem_Ioi.1 hx).le]
  rw [h_layer]
  rcases ha.eq_or_lt with rfl | ha
  · -- for `a = 0`, every tail probability vanishes
    calc ∫⁻ x in Ioi 0, P {ω | x < f ω}
    _ ≤ ∫⁻ _ in Ioi (0 : ℝ), 0 :=
      setLIntegral_mono measurable_const fun x hx ↦ by simpa using h x hx
    _ ≤ ENNReal.ofReal (2 * √0) := by simp
  -- split the levels at `√a`: below, bound the probability by `1`; above, by `a x ^ (-2)`
  have hb0 : 0 < √a := sqrt_pos.mpr ha
  refine (lintegral_Ioi_measure_lt_le_of_le_rpow hb0 ha.le (by norm_num : (-2 : ℝ) < -1)
    fun x hx ↦ (h x (hb0.trans hx)).trans_eq ?_).trans_eq ?_
  · rw [rpow_neg (hb0.trans hx).le, rpow_two, div_eq_mul_inv]
  · rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
    congr 1
    field_simp
    rw [sq_sqrt ha.le]
    ring

/-! ### A discrete layer cake formula -/

section Discrete

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {g : α → ℝ≥0∞}

/-- **A discrete layer cake formula.** The levels `{j < k g}`, `j < k`, of an almost everywhere
measurable function `g` have total measure `∫⁻ #{j < k | j < k g} ∂μ`. -/
theorem sum_measure_lt_eq_lintegral (hg : AEMeasurable g μ) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x} =
      ∫⁻ x, (((Finset.range k).filter fun j : ℕ ↦ (j : ℝ≥0∞) < k * g x).card : ℝ≥0∞) ∂μ := by
  have hA (j : ℕ) : NullMeasurableSet {x | (j : ℝ≥0∞) < k * g x} μ :=
    nullMeasurableSet_lt aemeasurable_const (hg.const_mul _)
  calc ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x}
      = ∑ j ∈ Finset.range k, ∫⁻ x, {x | (j : ℝ≥0∞) < k * g x}.indicator 1 x ∂μ := by
        simp_rw [lintegral_indicator_one₀ (hA _)]
    _ = ∫⁻ x, ∑ j ∈ Finset.range k, {x | (j : ℝ≥0∞) < k * g x}.indicator 1 x ∂μ :=
        (lintegral_finsetSum' _ fun j _ ↦ aemeasurable_one.indicator₀ (hA j)).symm
    _ = _ := by simp [Set.indicator_apply]

/-- **A discrete layer cake bound from below.** For an almost everywhere measurable `g ≤ 1` and
`k : ℕ`, the levels `{j < k g}`, `j < k`, have total measure at least `k ∫⁻ g ∂μ`. -/
theorem mul_lintegral_le_sum_measure_lt (hg : AEMeasurable g μ) (hg1 : g ≤ 1) (k : ℕ) :
    k * ∫⁻ x, g x ∂μ ≤ ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x} := by
  rw [sum_measure_lt_eq_lintegral hg, ← lintegral_const_mul'' _ hg]
  exact lintegral_mono fun x ↦ ENNReal.le_card_filter_natCast_lt
    (mul_le_of_le_one_right zero_le (hg1 x))

/-- **A discrete layer cake bound from above.** For an almost everywhere measurable `g` and
`k : ℕ`, the levels `{j < k g}`, `j < k`, have total measure at most `k ∫⁻ g ∂μ + μ univ`. -/
theorem sum_measure_lt_le_mul_lintegral_add (hg : AEMeasurable g μ) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x} ≤ k * ∫⁻ x, g x ∂μ + μ univ := by
  rw [sum_measure_lt_eq_lintegral hg, ← lintegral_const_mul'' _ hg, ← lintegral_one,
    ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun x ↦ ENNReal.card_filter_natCast_lt_le_add_one k _

/-- The lower integral of `‖f‖` is at most the sum over `n : ℕ` of the measures of the sets
`{n < ‖f‖}`. With `ProbabilityTheory.tsum_prob_mem_Ioi_lt_top`, a real random variable is
integrable exactly when these probabilities are summable. -/
theorem lintegral_enorm_le_tsum_measure_lt {E : Type*} [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∑' n : ℕ, μ {x | (n : ℝ) < ‖f x‖} := by
  -- compare `‖f‖` with `⌈‖f‖⌉₊` and apply the tail-sum formula to the latter
  have hceil : AEMeasurable (fun x ↦ ((⌈‖f x‖⌉₊ : ℕ) : WithTop ℕ)) μ :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → WithTop ℕ))).comp_aemeasurable
      (Nat.measurable_ceil.comp_aemeasurable hf.norm.aemeasurable)
  calc ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ x, ENat.toENNReal ((⌈‖f x‖⌉₊ : ℕ) : WithTop ℕ) ∂μ :=
        lintegral_mono fun x ↦ by
        rw [← ofReal_norm, ENat.toENNReal_withTop_natCast, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    _ = ∑' n : ℕ, μ {x | (n : WithTop ℕ) < (⌈‖f x‖⌉₊ : ℕ)} :=
        lintegral_toENNReal_eq_tsum_measure_lt hceil
    _ = ∑' n : ℕ, μ {x | (n : ℝ) < ‖f x‖} := by simp_rw [Nat.cast_lt, Nat.lt_ceil]

end Discrete

end MeasureTheory
