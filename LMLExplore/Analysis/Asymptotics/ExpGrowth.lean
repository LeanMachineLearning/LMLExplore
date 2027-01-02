/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
import Statlib.ForMathlib.EReal

/-!
# Limits of exponential rates

The exponential rate of a sequence `u : ℕ → ℝ≥0∞` is the limit of `log (u n) / n` in `EReal`, finite
or infinite, when it exists. Mathlib's `ExpGrowth.expGrowthInf u` and `ExpGrowth.expGrowthSup u` are
the lower and the upper limits of `log (u n) / n`, with their calculus. This file adds the
statements on limits, and the characterizations by the exponentials `exp (n r)` of real rates `r`.

A constant in `(0, ∞)` has rate `0`: this is Mathlib's
`EReal.tendsto_const_div_atTop_nhds_zero_nat` for the limit, and `ExpGrowth.expGrowthInf_const`,
`ExpGrowth.expGrowthSup_const` for the two growths.

## Main statements

* `ExpGrowth.tendsto_log_div_iff_expGrowth`: `log (u n) / n` tends to `a` if and only if
  `a ≤ expGrowthInf u` and `expGrowthSup u ≤ a`, and `ExpGrowth.tendsto_neg_log_div_iff_expGrowth`
  is the same for `-log (u n) / n` and `-a`.
* `ExpGrowth.le_expGrowthInf_iff_forall_real`, `ExpGrowth.expGrowthSup_le_iff_forall_real`: the
  bounds `a ≤ expGrowthInf u` and `expGrowthSup u ≤ a` are the eventual bounds
  `exp (n r) ≤ u n` for every real `r < a`, and `u n ≤ exp (n r)` for every real `r > a`.
* `ExpGrowth.expGrowthSup_le_of_eventually_le_ofReal_exp`: if `u n ≤ exp (n r)` eventually, for a
  real `r`, then `expGrowthSup u ≤ r`.
* `ExpGrowth.expGrowthSup_nonpos_of_eventually_le`: a sequence eventually at most a finite constant
  has a nonpositive upper exponential growth.
* `ExpGrowth.expGrowthSup_div_le_of_eventually_mul_le`: if `u n` is eventually at least a positive
  constant times `v n`, the upper exponential growth of `f n / u n` is at most that of `f n / v n`.
* `ExpGrowth.iSup_expGrowthInf_le_expGrowthInf_tsum_mul`: the lower exponential growth of a mixture
  `∑' i, w i * u i n` with nonzero weights is at least those of its terms.
* `ExpGrowth.tendsto_log_div_iff`: `log (u n) / n` tends to `a` if and only if both families of
  exponential bounds hold.
* `ExpGrowth.eventually_lt_of_expGrowthSup_lt_expGrowthInf`: if `expGrowthSup u < expGrowthInf v`,
  then `u n < v n` eventually.
* `ExpGrowth.tendsto_log_pow_div`: the powers `x ^ n` have rate `log x`, and
  `ExpGrowth.tendsto_log_ofReal_exp_div`: the exponentials `exp (n r)` have rate `r`.
* `ExpGrowth.tendsto_log_natCast_pow_div`: the powers `n ^ k`, for a fixed `k`, have rate `0`.
* `ExpGrowth.tendsto_log_mul_div`: the rate of a product is the sum of the rates, when this is not
  the sum of `⊥` and `⊤`, and `ExpGrowth.tendsto_log_div_div`: the rate of a quotient is the
  difference of the rates, when they are neither both `⊤` nor both `⊥`.
* `ExpGrowth.tendsto_log_div_div_of_tendsto_neg_log`: if `-log (u n) / n` and `-log (v n) / n` tend
  to `h` and `d + h` in `[0, ∞]`, with `h` finite, then the rate of `u n / v n` is `d`.
* `ExpGrowth.expGrowthInf_mul_of_tendsto_zero`, `ExpGrowth.expGrowthSup_mul_of_tendsto_zero`: a
  factor of rate `0` does not change the lower and the upper exponential growth.
* `ExpGrowth.tendsto_log_mul_div_iff`: a factor of rate `0` does not change the rate `a`, finite or
  infinite, and `ExpGrowth.tendsto_log_const_mul_div_iff` is the case of a constant factor.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/Analysis/SpecialFunctions/Log/ENNRealLogRate.lean` and
`EValuesResearch/ForLMLExplore/Analysis/SpecialFunctions/Log/ENNRealLogExp.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and restated on top of Mathlib's `expGrowthInf`
and `expGrowthSup`.
-/

public section

open ENNReal Filter
open scoped Topology

namespace ExpGrowth

variable {u v : ℕ → ℝ≥0∞} {a b : EReal}

/-- The limit of `log (u n) / n` is `a` if and only if `a` is at most the lower exponential growth
of `u` and at least its upper exponential growth. -/
lemma tendsto_log_div_iff_expGrowth :
    Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 a) ↔
      a ≤ expGrowthInf u ∧ expGrowthSup u ≤ a := by
  rw [expGrowthInf, expGrowthSup]
  exact ⟨fun h ↦ ⟨h.liminf_eq.ge, h.limsup_eq.le⟩,
    fun h ↦ tendsto_of_le_liminf_of_limsup_le h.1 h.2⟩

/-- The limit of `-log (u n) / n` is `a` if and only if `-a` is at most the lower exponential growth
of `u` and at least its upper exponential growth. -/
lemma tendsto_neg_log_div_iff_expGrowth :
    Tendsto (fun n : ℕ ↦ -log (u n) / n) atTop (𝓝 a) ↔
      -a ≤ expGrowthInf u ∧ expGrowthSup u ≤ -a := by
  rw [← tendsto_log_div_iff_expGrowth, ← tendsto_neg_iff]
  simp only [EReal.neg_div, neg_neg]

/-! ### Exponential bounds -/

/-- The exponential of `r n`, taken in `EReal`, is the real number `exp (n r)`. -/
private lemma exp_coe_mul_natCast (r : ℝ) (n : ℕ) :
    EReal.exp (r * n) = ENNReal.ofReal (Real.exp (n * r)) := by
  rw [← EReal.exp_coe, mul_comm (n : ℝ), EReal.coe_mul, EReal.coe_natCast]

/-- The lower exponential growth of `u` is at least `a` if and only if, for every real `r < a`,
`exp (n r) ≤ u n` eventually. -/
lemma le_expGrowthInf_iff_forall_real :
    a ≤ expGrowthInf u ↔ ∀ r : ℝ, r < a →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (n * r)) ≤ u n := by
  simp only [le_expGrowthInf_iff, ← exp_coe_mul_natCast]
  refine ⟨fun h r ↦ h r, fun h b hb ↦ ?_⟩
  obtain ⟨r, hbr, hra⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  filter_upwards [h r hra] with n hn
  exact le_trans (by gcongr) hn

/-- The upper exponential growth of `u` is at most `a` if and only if, for every real `r > a`,
`u n ≤ exp (n r)` eventually. -/
lemma expGrowthSup_le_iff_forall_real :
    expGrowthSup u ≤ a ↔ ∀ r : ℝ, a < r →
      ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (Real.exp (n * r)) := by
  simp only [expGrowthSup_le_iff, ← exp_coe_mul_natCast]
  refine ⟨fun h r ↦ h r, fun h b hb ↦ ?_⟩
  obtain ⟨r, har, hrb⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  filter_upwards [h r har] with n hn
  exact hn.trans (by gcongr)

/-- If `u n ≤ exp (n r)` eventually, for a real `r`, then the upper exponential growth of `u` is at
most `r`. -/
lemma expGrowthSup_le_of_eventually_le_ofReal_exp {r : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (Real.exp (n * r))) : expGrowthSup u ≤ r :=
  Eventually.expGrowthSup_le (by simpa only [exp_coe_mul_natCast] using h)

/-- A sequence eventually at most a constant `C < ∞` has a nonpositive upper exponential growth. -/
lemma expGrowthSup_nonpos_of_eventually_le {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ᶠ n in atTop, u n ≤ C) :
    expGrowthSup u ≤ 0 :=
  (expGrowthSup_le_of_eventually_le (v := 1) hC (by simpa using h)).trans_eq
    (expGrowthSup_const one_ne_zero one_ne_top)

/-- If the denominators `u n` are eventually at least a positive multiple of `v n`, the upper
exponential growth of `f n / u n` is at most that of `f n / v n`. -/
lemma expGrowthSup_div_le_of_eventually_mul_le {w : ℝ≥0∞} (hw : w ≠ 0)
    (h : ∀ᶠ n in atTop, w * v n ≤ u n) (f : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ f n / u n) ≤ expGrowthSup (fun n ↦ f n / v n) := by
  -- the constant `min w 1` is positive and finite
  have h0 : min w 1 ≠ 0 := by simp [hw]
  have htop : min w 1 ≠ ∞ := by simp
  refine expGrowthSup_le_of_eventually_le (inv_ne_top.2 h0) (h.mono fun n hn ↦ ?_)
  calc f n / u n
  _ ≤ f n / (min w 1 * v n) := by
    gcongr
    exact le_trans (by gcongr; exact min_le_left _ _) hn
  _ = (min w 1)⁻¹ * (f n / v n) := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (.inl h0) (.inl htop), mul_left_comm, div_eq_mul_inv]

/-- **A mixture grows at least at the rate of each of its terms.** For weights `w i ≠ 0`, the lower
exponential growth of `∑' i, w i * u i n` is at least the supremum of those of the sequences
`u i`. -/
lemma iSup_expGrowthInf_le_expGrowthInf_tsum_mul {ι : Type*} {w : ι → ℝ≥0∞} (hw : ∀ i, w i ≠ 0)
    (u : ι → ℕ → ℝ≥0∞) :
    ⨆ i, expGrowthInf (u i) ≤ expGrowthInf fun n ↦ ∑' i, w i * u i n :=
  iSup_le fun i ↦ expGrowthInf_of_eventually_ge (hw i) (.of_forall fun n ↦
    le_tsum (fun i ↦ w i * u i n) i)

/-- **The limit of an exponential rate and exponential bounds.** For every `a`, finite or infinite,
`log (u n) / n` tends to `a` if and only if `exp (n r) ≤ u n` eventually for every real `r < a`, and
`u n ≤ exp (n r)` eventually for every real `r > a`. -/
theorem tendsto_log_div_iff :
    Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 a) ↔
      (∀ r : ℝ, r < a → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (n * r)) ≤ u n) ∧
        ∀ r : ℝ, a < r → ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (Real.exp (n * r)) := by
  rw [tendsto_log_div_iff_expGrowth, le_expGrowthInf_iff_forall_real,
    expGrowthSup_le_iff_forall_real]

/-- If the upper exponential growth of `u` is smaller than the lower exponential growth of `v`, then
`u n < v n` for all large `n`. -/
lemma eventually_lt_of_expGrowthSup_lt_expGrowthInf (h : expGrowthSup u < expGrowthInf v) :
    ∀ᶠ n in atTop, u n < v n := by
  obtain ⟨b, hub, hbv⟩ := exists_between h
  rw [expGrowthSup_def] at hub
  rw [expGrowthInf_def] at hbv
  filter_upwards [eventually_lt_of_limsup_lt hub, eventually_lt_of_lt_liminf hbv] with n hu hv
  refine lt_of_not_ge fun hle ↦ (hu.trans hv).not_ge ?_
  exact EReal.div_le_div_right_of_nonneg n.cast_nonneg' (log_monotone hle)

/-! ### Powers -/

/-- The powers `x ^ n` have the exponential rate `log x`, also when `x` is `0` or `∞`. -/
lemma tendsto_log_pow_div (x : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦ log (x ^ n) / n) atTop (𝓝 (log x)) :=
  tendsto_log_div_iff_expGrowth.2 ⟨expGrowthInf_pow.ge, expGrowthSup_pow.le⟩

/-- The exponentials `exp (n r)` have the exponential rate `r`. -/
lemma tendsto_log_ofReal_exp_div (r : ℝ) :
    Tendsto (fun n : ℕ ↦ log (ENNReal.ofReal (Real.exp (n * r))) / n) atTop (𝓝 r) := by
  simp only [← exp_coe_mul_natCast]
  exact tendsto_log_div_iff_expGrowth.2 ⟨expGrowthInf_exp.ge, expGrowthSup_exp.le⟩

/-- The powers `n ^ k` of the index, for a fixed exponent `k`, have the exponential rate `0`. -/
lemma tendsto_log_natCast_pow_div (k : ℕ) :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ≥0∞) ^ k) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ k * (Real.log n / n)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (k : ℝ)
  refine (EReal.tendsto_coe.2 h).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [log_pow, log_pos_real (by simpa) (by simp), toReal_natCast, ← mul_div_assoc]
  norm_cast

/-! ### Products -/

/-- The exponential rate of a product is the sum of the rates, finite or infinite, when it is
neither `⊥ + ⊤` nor `⊤ + ⊥`. -/
lemma tendsto_log_mul_div (hu : Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ ↦ log (v n) / n) atTop (𝓝 b)) (h : a ≠ ⊤ ∨ b ≠ ⊥)
    (h' : a ≠ ⊥ ∨ b ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ log (u n * v n) / n) atTop (𝓝 (a + b)) := by
  refine ((EReal.continuousAt_add (p := (a, b)) h h').tendsto.comp (hu.prodMk_nhds hv)).congr
    fun n ↦ ?_
  rw [Function.comp_apply, log_mul_add, EReal.add_div_of_nonneg_right n.cast_nonneg']

/-- The exponential rate of a quotient is the difference of the rates, finite or infinite, when they
are neither both `⊤` nor both `⊥`. -/
lemma tendsto_log_div_div (hu : Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ ↦ log (v n) / n) atTop (𝓝 b)) (h : a ≠ ⊤ ∨ b ≠ ⊤)
    (h' : a ≠ ⊥ ∨ b ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ log (u n / v n) / n) atTop (𝓝 (a - b)) := by
  simp only [div_eq_mul_inv (u _), sub_eq_add_neg]
  refine tendsto_log_mul_div hu ?_ (by simpa using h) (by simpa using h')
  simpa only [log_inv, EReal.neg_div] using hv.neg

/-- If `-log (u n) / n` and `-log (v n) / n` tend to `h` and `d + h` in `[0, ∞]`, with `h` finite,
then the exponential rate of the quotient `u n / v n` is `d`. -/
lemma tendsto_log_div_div_of_tendsto_neg_log {d h : ℝ≥0∞} (hh : h ≠ ∞)
    (hu : Tendsto (fun n : ℕ ↦ -log (u n) / n) atTop (𝓝 (h : EReal)))
    (hv : Tendsto (fun n : ℕ ↦ -log (v n) / n) atTop (𝓝 ((d + h : ℝ≥0∞) : EReal))) :
    Tendsto (fun n : ℕ ↦ log (u n / v n) / n) atTop (𝓝 (d : EReal)) := by
  have h1 := tendsto_log_div_div (by simpa only [EReal.neg_div, neg_neg] using hu.neg)
    (by simpa only [EReal.neg_div, neg_neg] using hv.neg) (.inl (by simp)) (.inl (by simpa))
  have h2 : ((d + h : ℝ≥0∞) : EReal) - h = d := by
    simpa using EReal.coe_ennreal_sub_eq_of_add_eq (a := d + h) (b := d) (d := 0) (by ring) hh
      ENNReal.zero_ne_top
  convert h1 using 2
  rw [sub_eq_add_neg, neg_neg, add_comm (-(h : EReal)), ← sub_eq_add_neg, h2]

/-- A factor of exponential rate `0` does not change the lower exponential growth. -/
lemma expGrowthInf_mul_of_tendsto_zero (hu : Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 0)) :
    expGrowthInf (u * v) = expGrowthInf v := by
  have hinf : expGrowthInf u = 0 := by rw [expGrowthInf, hu.liminf_eq]
  have hsup : expGrowthSup u = 0 := by rw [expGrowthSup, hu.limsup_eq]
  apply le_antisymm
  · simpa [hsup] using expGrowthInf_mul_le (u := u) (v := v) (by simp [hsup]) (by simp [hsup])
  · simpa [hinf] using le_expGrowthInf_mul (u := u) (v := v)

/-- A factor of exponential rate `0` does not change the upper exponential growth. -/
lemma expGrowthSup_mul_of_tendsto_zero (hu : Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 0)) :
    expGrowthSup (u * v) = expGrowthSup v := by
  have hinf : expGrowthInf u = 0 := by rw [expGrowthInf, hu.liminf_eq]
  have hsup : expGrowthSup u = 0 := by rw [expGrowthSup, hu.limsup_eq]
  apply le_antisymm
  · simpa [hsup] using expGrowthSup_mul_le (u := u) (v := v) (by simp [hsup]) (by simp [hsup])
  · simpa [hinf] using le_expGrowthSup_mul' (u := u) (v := v)

/-- **A factor of exponential rate `0` does not change an exponential rate**, finite or
infinite. -/
lemma tendsto_log_mul_div_iff (hu : Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ log (u n * v n) / n) atTop (𝓝 a) ↔
      Tendsto (fun n : ℕ ↦ log (v n) / n) atTop (𝓝 a) := by
  simp only [← Pi.mul_apply, tendsto_log_div_iff_expGrowth, expGrowthInf_mul_of_tendsto_zero hu,
    expGrowthSup_mul_of_tendsto_zero hu]

/-- A constant factor in `(0, ∞)` does not change an exponential rate, finite or infinite. -/
lemma tendsto_log_const_mul_div_iff {c : ℝ≥0∞} (h0 : c ≠ 0) (htop : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ log (c * u n) / n) atTop (𝓝 a) ↔
      Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 a) :=
  tendsto_log_mul_div_iff (EReal.tendsto_const_div_atTop_nhds_zero_nat (by simpa) (by simpa))

end ExpGrowth
