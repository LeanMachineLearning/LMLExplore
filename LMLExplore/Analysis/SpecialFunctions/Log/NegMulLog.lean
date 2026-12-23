/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The log-sum inequality and the entropy of counts

For nonnegative numbers `x i` and `z i` indexed by a finite set `s`, with `x i = 0` whenever
`z i = 0`, the **log-sum inequality** states
`(∑ i ∈ s, x i) * log ((∑ i ∈ s, x i) / ∑ i ∈ s, z i) ≤ ∑ i ∈ s, x i * log (x i / z i)`.
It is Jensen's inequality for the convex function `t ↦ t log t` (`Real.convexOn_mul_log`), with
the weights `z i / ∑ j ∈ s, z j` at the points `x i / z i`. Applied to the whole index set, it
gives Gibbs' inequality `LMLExplore.sum_mul_log_div_nonneg`: the relative entropy of `x` with
respect to `z` is nonnegative as soon as `∑ i, z i ≤ ∑ i, x i`.

For counts `k i ∈ ℕ`, `i ∈ s`, of sum `K`, the product `∏ i ∈ s, (k i / K) ^ k i` is the largest
probability that independent draws from one law give to a word in which each letter `i` occurs `k i`
times. Its logarithm is expressed with the entropy function `negMulLog`, which gives its exponential
growth rate along counts whose frequencies converge.

## Main statements

* `Real.sum_mul_log_div_sum_le_sum_mul_log_div`: the log-sum inequality.
* `Real.log_prod_natCast_div_sum_pow_div`: `log (∏ i ∈ s, (k i / K) ^ k i) / n` is
  `negMulLog (K / n) - ∑ i ∈ s, negMulLog (k i / n)`, for `n ≠ 0`.
* `Real.tendsto_log_prod_natCast_div_sum_pow_div`: if the frequencies `k n i / n` converge to `x i`,
  this quantity converges to `negMulLog (∑ i ∈ s, x i) - ∑ i ∈ s, negMulLog (x i)`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 2.7.1.
-/

public section

open Finset Filter Topology

namespace Real

/-- **Log-sum inequality.** For `x i ≥ 0` and `z i ≥ 0` on a finite set `s`, with `x i = 0`
whenever `z i = 0`,
`(∑ i ∈ s, x i) * log ((∑ i ∈ s, x i) / ∑ i ∈ s, z i) ≤ ∑ i ∈ s, x i * log (x i / z i)`. -/
theorem sum_mul_log_div_sum_le_sum_mul_log_div {ι : Type*} (s : Finset ι) {x z : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i) (hxz : ∀ i ∈ s, z i = 0 → x i = 0) :
    (∑ i ∈ s, x i) * log ((∑ i ∈ s, x i) / ∑ i ∈ s, z i) ≤
      ∑ i ∈ s, x i * log (x i / z i) := by
  set X := ∑ i ∈ s, x i
  set Z := ∑ i ∈ s, z i
  rcases (sum_nonneg hz).eq_or_lt with hZ | hZ
  · -- all `z i`, hence all `x i`, vanish
    have hx0 : ∀ i ∈ s, x i = 0 :=
      fun i hi ↦ hxz i hi ((sum_eq_zero_iff_of_nonneg hz).1 hZ.symm i hi)
    have hX : X = 0 := sum_eq_zero hx0
    rw [hX, zero_mul, sum_eq_zero fun i hi ↦ by rw [hx0 i hi, zero_mul]]
  have hzx (i : ι) (hi : i ∈ s) : z i * (x i / z i) = x i := by
    rcases eq_or_ne (z i) 0 with h | h
    · rw [h, hxz i hi h, zero_mul]
    · exact mul_div_cancel₀ (x i) h
  -- Jensen's inequality for `t ↦ t log t`, with the weights `z i / Z` at the points `x i / z i`
  have h := convexOn_mul_log.map_sum_le (t := s) (w := fun i ↦ z i / Z)
    (p := fun i ↦ x i / z i) (fun i hi ↦ div_nonneg (hz i hi) hZ.le)
    (by rw [← sum_div, div_self hZ.ne'])
    (fun i hi ↦ Set.mem_Ici.2 (div_nonneg (hx i hi) (hz i hi)))
  have h_pt : ∑ i ∈ s, (z i / Z) • (x i / z i) = X / Z := by
    rw [sum_div]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [smul_eq_mul, div_mul_eq_mul_div, hzx i hi]
  have h_val : ∑ i ∈ s, (z i / Z) • (x i / z i * log (x i / z i)) =
      (∑ i ∈ s, x i * log (x i / z i)) / Z := by
    rw [sum_div]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [smul_eq_mul, div_mul_eq_mul_div, ← mul_assoc, hzx i hi]
  rw [h_pt, h_val, le_div_iff₀ hZ] at h
  have hZ' : Z ≠ 0 := hZ.ne'
  calc X * log (X / Z) = X / Z * log (X / Z) * Z := by field_simp
    _ ≤ _ := h

section Counts

variable {ι : Type*} (s : Finset ι)

/-- The product `∏ i ∈ s, (k i / K) ^ k i`, where `K` is the sum over `s` of the counts `k i`, is
positive. -/
lemma prod_natCast_div_sum_pow_pos (k : ι → ℕ) :
    0 < ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i := by
  refine prod_pos fun i hi ↦ ?_
  rcases Nat.eq_zero_or_pos (k i) with h | h
  · simp [h]
  · have : 0 < ∑ j ∈ s, k j := h.trans_le (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    positivity

/-- For `n ≠ 0` and counts `k i`, `i ∈ s`, of sum `K`, the logarithm of `∏ i ∈ s, (k i / K) ^ k i`
divided by `n` is `negMulLog (K / n) - ∑ i ∈ s, negMulLog (k i / n)`. -/
theorem log_prod_natCast_div_sum_pow_div (k : ι → ℕ) {n : ℕ} (hn : n ≠ 0) :
    log (∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i) / n =
      negMulLog ((∑ j ∈ s, k j : ℕ) / n) - ∑ i ∈ s, negMulLog (k i / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ i ∈ s, log (((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i) =
      (k i : ℝ) * log (k i / n) - k i * log ((∑ j ∈ s, k j : ℕ) / n) := fun i hi ↦ by
    rcases eq_or_ne (k i) 0 with h | h
    · simp [h]
    have hk : (k i : ℝ) ≠ 0 := by positivity
    have hK : ((∑ j ∈ s, k j : ℕ) : ℝ) ≠ 0 := by
      have := single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) hi
      exact_mod_cast (h.bot_lt.trans_le this).ne'
    rw [log_pow, log_div hk hK, log_div hk hn', log_div hK hn']
    ring
  rw [log_prod fun i hi ↦ prod_ne_zero_iff.1 (prod_natCast_div_sum_pow_pos s k).ne' i hi,
    sum_congr rfl hterm]
  simp_rw [sum_sub_distrib, ← sum_mul, negMulLog, neg_mul, sum_neg_distrib,
    div_mul_eq_mul_div, ← sum_div, ← Nat.cast_sum]
  ring

/-- **The growth rate of the maximum likelihood of counts**: if the frequencies `k n i / n` converge
to `x i` for `i ∈ s`, then `log (∏ i ∈ s, (k n i / K n) ^ k n i) / n`, where `K n` is the sum over
`s` of the counts `k n i`, converges to `negMulLog (∑ i ∈ s, x i) - ∑ i ∈ s, negMulLog (x i)`. -/
theorem tendsto_log_prod_natCast_div_sum_pow_div {k : ℕ → ι → ℕ} {x : ι → ℝ}
    (hk : ∀ i ∈ s, Tendsto (fun n : ℕ ↦ (k n i : ℝ) / n) atTop (𝓝 (x i))) :
    Tendsto (fun n : ℕ ↦ log (∏ i ∈ s, ((k n i : ℝ) / (∑ j ∈ s, k n j : ℕ)) ^ k n i) / n) atTop
      (𝓝 (negMulLog (∑ i ∈ s, x i) - ∑ i ∈ s, negMulLog (x i))) := by
  have hK : Tendsto (fun n : ℕ ↦ ((∑ i ∈ s, k n i : ℕ) : ℝ) / n) atTop (𝓝 (∑ i ∈ s, x i)) := by
    simp_rw [Nat.cast_sum, sum_div]
    exact tendsto_finsetSum _ hk
  refine Tendsto.congr' ?_ (((continuous_negMulLog.tendsto _).comp hK).sub
    (tendsto_finsetSum _ fun i hi ↦ (continuous_negMulLog.tendsto _).comp (hk i hi)))
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (log_prod_natCast_div_sum_pow_div s (k n) hn).symm

end Counts

end Real
