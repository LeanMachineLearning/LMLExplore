/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MixtureEstimate.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# The expansion of the wealth of a small bet, and pairs of opposite bets

The logarithm of the wealth `∏ i < n, (1 + l * (x i - θ))` of a small constant bet `l` against the
mean `θ` has an expansion in the powers of `l`, whose coefficients are multiples of the sums of the
powers of the gains `x i - θ`. For the order three, let `m`, `m₂` and `m₃` be the empirical mean,
the empirical variance and the third empirical central moment of the first `n` observations, and let
`δ = m - θ`. For `|l| ≤ 1 / 2` and for observations and a mean `θ` in `[0, 1]`, the logarithm of the
wealth is `n * (l * δ - l ^ 2 * (m₂ + δ ^ 2) / 2 + l ^ 3 * (m₃ + 3 * δ * m₂ + δ ^ 3) / 3)`, up to an
error of at most `2 * n * l ^ 4`.

If `m₃ > 0`, the wealth of the two opposite bets `l` and `-l` together can still decrease above the
empirical mean. For observations in `[0, 1]` and for `s` between `16 * |l| ^ 3` and
`l ^ 2 * m₃ / 6`, the sum of the two wealths against `m + 2 * s` is at most
`2 * exp (-(n * (|l| * s / 2)))` times their sum against `m + s`. For a symmetric mixing measure,
the wealth of the mixture is an average of the wealths of pairs of opposite bets, and this is how a
mixture estimate can be far above the empirical mean [EVR26, Note 65, proof of Theorem 3.3].

## Main statements

* `ProbabilityTheory.abs_log_constBetWealth_add_sum_le`: the expansion of the logarithm of the
  wealth at every order, for a bet `l` with `|l * (x i - θ)| ≤ 1 / 2` for every `i < n`.
* `ProbabilityTheory.abs_log_constBetWealth_sub_cubic_le`: the expansion of order three, with the
  empirical central moments, under the same condition, and
  `ProbabilityTheory.abs_log_constBetWealth_sub_cubic_le_of_mem_Icc` for `|l| ≤ 1 / 2` and for
  observations and a mean in `[0, 1]`.
* `ProbabilityTheory.constBetWealth_empiricalMean_add_two_mul_le`: the comparison of the wealth of
  the bet `l` against `m + 2 * s` and of the bet `|l|` against `m + s`, for observations in
  `[0, 1]`, when `16 * |l| ^ 3 ≤ s` and `6 * s ≤ l ^ 2 * m₃`.
* `ProbabilityTheory.constBetWealth_add_constBetWealth_neg_le`: under the same conditions, the
  comparison of the sums of the wealths of the opposite bets `l` and `-l` against `m + 2 * s` and
  against `m + s`.
* `ProbabilityTheory.mixtureBetWealth_eq_integral_add_neg_div_two`: for a finite mixing measure
  carried by `[-1, 1]` that is invariant under `l ↦ -l`, the wealth of the mixture is the integral
  of the mean of the wealths of the opposite bets `l` and `-l`.

## Implementation notes

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/CubicBias.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open MeasureTheory Set
open Finset (range)

namespace ProbabilityTheory

variable {π : Measure ℝ} {x : ℕ → ℝ} {n : ℕ} {l s θ : ℝ}

/-! ### The logarithm of the wealth -/

/-- **The expansion of the logarithm of the wealth of a constant bet.** If the products
`l * (x i - θ)`, `i < n`, are in `[-1 / 2, 1 / 2]`, then for every order `K` the logarithm of the
wealth of the bet `l` against `θ` differs from
`-∑ k ∈ Finset.Icc 1 K, (-l) ^ k / k * ∑ i < n, (x i - θ) ^ k` by at most
`2 * |l| ^ (K + 1) * ∑ i < n, |x i - θ| ^ (K + 1)`. -/
theorem abs_log_constBetWealth_add_sum_le (h : ∀ i < n, |l * (x i - θ)| ≤ 1 / 2) (K : ℕ) :
    |Real.log (constBetWealth x n l θ) +
        ∑ k ∈ Finset.Icc 1 K, (-l) ^ k / k * ∑ i ∈ range n, (x i - θ) ^ k| ≤
      2 * |l| ^ (K + 1) * ∑ i ∈ range n, |x i - θ| ^ (K + 1) := by
  have h' (i : ℕ) (hi : i ∈ range n) : |-l * (x i - θ)| ≤ 1 / 2 := by
    rw [neg_mul, abs_neg]
    exact h i (Finset.mem_range.1 hi)
  have hlog : Real.log (constBetWealth x n l θ) =
      ∑ i ∈ range n, Real.log (1 - -l * (x i - θ)) := by
    rw [constBetWealth_def, Real.log_prod fun i hi ↦ by
      linarith [neg_le_of_abs_le (h i (Finset.mem_range.1 hi))]]
    simp only [neg_mul, sub_neg_eq_add]
  have hsum : ∑ k ∈ Finset.Icc 1 K, (-l) ^ k / k * ∑ i ∈ range n, (x i - θ) ^ k =
      ∑ i ∈ range n, ∑ k ∈ Finset.Icc 1 K, (-l * (x i - θ)) ^ k / k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_div_right_comm]
  rw [hlog, hsum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' := Real.abs_neg_log_one_sub_sub_sum_Icc_le (h' i hi) K
  rw [abs_mul, abs_neg, mul_pow, ← mul_assoc] at hi'
  rwa [← abs_neg, neg_add, ← sub_eq_add_neg]

/-- **The expansion of order three of the logarithm of the wealth.** If the products
`l * (x i - θ)`, `i < n`, are in `[-1 / 2, 1 / 2]`, then the logarithm of the wealth of the bet `l`
against `θ` differs from
`n * (l * δ - l ^ 2 * (m₂ + δ ^ 2) / 2 + l ^ 3 * (m₃ + 3 * δ * m₂ + δ ^ 3) / 3)` by at most
`2 * l ^ 4 * ∑ i < n, (x i - θ) ^ 4`. Here `δ` is the empirical mean minus `θ`, and `m₂` and `m₃`
are the empirical variance and the third empirical central moment. -/
theorem abs_log_constBetWealth_sub_cubic_le (h : ∀ i < n, |l * (x i - θ)| ≤ 1 / 2) :
    |Real.log (constBetWealth x n l θ) - n * (l * (empiricalMean x n - θ) -
        l ^ 2 * (empiricalCentralMoment x 2 n + (empiricalMean x n - θ) ^ 2) / 2 +
        l ^ 3 * (empiricalCentralMoment x 3 n +
          3 * (empiricalMean x n - θ) * empiricalCentralMoment x 2 n +
            (empiricalMean x n - θ) ^ 3) / 3)| ≤
      2 * l ^ 4 * ∑ i ∈ range n, (x i - θ) ^ 4 := by
  have h3 := abs_log_constBetWealth_add_sum_le h 3
  simp only [(show Even (3 + 1) by decide).pow_abs] at h3
  convert h3 using 2
  simp only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _), Finset.Icc_self, Finset.sum_singleton,
    pow_one, sum_sub_eq_mul_empiricalMean_sub, sum_sub_sq_eq_mul_empiricalCentralMoment_add,
    sum_sub_pow_three_eq_mul_empiricalCentralMoment_add]
  push_cast
  ring

/-- For observations and a mean `θ` in `[0, 1]` and a bet `|l| ≤ 1 / 2`, the logarithm of the wealth
differs from its expansion of order three by at most `2 * n * l ^ 4`. Here `δ`, in the expansion
`n * (l * δ - l ^ 2 * (m₂ + δ ^ 2) / 2 + l ^ 3 * (m₃ + 3 * δ * m₂ + δ ^ 3) / 3)`, is the empirical
mean minus `θ`, and `m₂` and `m₃` are the empirical variance and the third empirical central
moment. -/
theorem abs_log_constBetWealth_sub_cubic_le_of_mem_Icc (hx : ∀ i < n, x i ∈ Icc 0 1)
    (hθ : θ ∈ Icc 0 1) (hl : |l| ≤ 1 / 2) :
    |Real.log (constBetWealth x n l θ) - n * (l * (empiricalMean x n - θ) -
        l ^ 2 * (empiricalCentralMoment x 2 n + (empiricalMean x n - θ) ^ 2) / 2 +
        l ^ 3 * (empiricalCentralMoment x 3 n +
          3 * (empiricalMean x n - θ) * empiricalCentralMoment x 2 n +
            (empiricalMean x n - θ) ^ 3) / 3)| ≤ 2 * n * l ^ 4 := by
  have h1 (i : ℕ) (hi : i < n) : |x i - θ| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hx i hi).1, hθ.2], by linarith [(hx i hi).2, hθ.1]⟩
  have h4 : ∑ i ∈ range n, (x i - θ) ^ 4 ≤ n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i hi ↦ ?_).trans_eq (by simp)
    rw [← (show Even 4 by decide).pow_abs]
    exact pow_le_one₀ (abs_nonneg _) (h1 i (Finset.mem_range.1 hi))
  refine (abs_log_constBetWealth_sub_cubic_le fun i hi ↦ ?_).trans ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg l) (h1 i hi)).trans hl
  · calc 2 * l ^ 4 * ∑ i ∈ range n, (x i - θ) ^ 4 ≤ 2 * l ^ 4 * n := by gcongr
      _ = 2 * n * l ^ 4 := by ring

/-! ### Two opposite bets -/

/-- The comparison of the expansions of order three for the bet `l` at the distance `2 * s` above
the empirical mean and for the bet `|l|` at the distance `s`, where `V` and `q` are the empirical
variance and the third empirical central moment. -/
private lemma cubic_add_le_cubic {V q : ℝ} (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hs1 : s ≤ 1)
    (hl : 96 * |l| ≤ 1) (hs : 16 * |l| ^ 3 ≤ s) (hs' : 6 * s ≤ l ^ 2 * q) :
    l * -(2 * s) - l ^ 2 * (V + (-(2 * s)) ^ 2) / 2 +
        l ^ 3 * (q + 3 * -(2 * s) * V + (-(2 * s)) ^ 3) / 3 + (|l| * s / 2 + 4 * l ^ 4) ≤
      |l| * -s - |l| ^ 2 * (V + (-s) ^ 2) / 2 + |l| ^ 3 * (q + 3 * -s * V + (-s) ^ 3) / 3 := by
  have ha := abs_nonneg l
  rw [← sq_abs l] at hs'
  rw [← (show Even 4 by decide).pow_abs l]
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h4 : 16 * |l| ^ 4 ≤ |l| * s := by
    calc 16 * |l| ^ 4 = |l| * (16 * |l| ^ 3) := by ring
      _ ≤ |l| * s := by gcongr
  have h1 : 0 ≤ |l| ^ 2 * s ^ 2 := by positivity
  rcases abs_choice l with h | h
  · -- the same bet, at two points
    rw [h] at h1 h4 ha ⊢
    have h2 : 0 ≤ l ^ 3 * (s * V) := by positivity
    have h3 : 0 ≤ l ^ 3 * s ^ 3 := by positivity
    linarith [mul_nonneg ha hs0]
  · -- two opposite bets: here the term of order three in `l` is used
    obtain ⟨a, ha', rfl⟩ : ∃ a, 0 ≤ a ∧ l = -a := ⟨|l|, ha, by rw [h, neg_neg]⟩
    simp only [abs_neg, abs_of_nonneg ha'] at *
    have h2 : 6 * (a * s) ≤ a ^ 3 * q := by
      calc 6 * (a * s) = a * (6 * s) := by ring
        _ ≤ a * (a ^ 2 * q) := by gcongr
        _ = a ^ 3 * q := by ring
    have h3 : a ^ 3 * (s * (V + s ^ 2)) ≤ a * s / 12 := by
      calc a ^ 3 * (s * (V + s ^ 2)) = a * s * (a ^ 2 * (V + s ^ 2)) := by ring
        _ ≤ a * s * ((1 / 96) ^ 2 * (1 + 1 ^ 2)) := by gcongr; linarith
        _ ≤ a * s / 12 := by linarith [mul_nonneg ha hs0]
    linarith

/-- The empirical variance of `n ≠ 0` observations in `[0, 1]` is at most `1`. -/
private lemma empiricalCentralMoment_two_le_one (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1) :
    empiricalCentralMoment x 2 n ≤ 1 := by
  obtain ⟨hm0, hm1⟩ := empiricalMean_mem_Icc hn hx
  exact (empiricalCentralMoment_two_le_sub_mul_sub hn hx).trans (by nlinarith)

/-- Under the conditions of `constBetWealth_empiricalMean_add_two_mul_le`, for `n ≠ 0`, the bet is
small and the point `empiricalMean x n + 6 * s` is at most `1`. -/
private lemma mul_abs_le_one_and_mul_le_one_sub (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1)
    (hs : 16 * |l| ^ 3 ≤ s) (hs' : 6 * s ≤ l ^ 2 * empiricalCentralMoment x 3 n) :
    96 * |l| ≤ 1 ∧ 6 * s ≤ 1 - empiricalMean x n := by
  obtain ⟨hm0, hm1⟩ := empiricalMean_mem_Icc hn hx
  have hV1 := empiricalCentralMoment_two_le_one hn hx
  have hq : empiricalCentralMoment x 3 n ≤ 1 - empiricalMean x n :=
    (empiricalCentralMoment_succ_le_mul even_two fun i hi ↦ (hx i hi).2).trans
      (mul_le_of_le_one_right (by linarith) hV1)
  have hsq := mul_le_mul_of_nonneg_left hq (sq_nonneg l)
  rw [← sq_abs l] at hsq hs'
  have hl : 96 * |l| ≤ 1 := by
    by_contra! h
    have h2 : 0 < |l| ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h h2, mul_nonneg h2.le hm0]
  refine ⟨hl, hs'.trans (hsq.trans (mul_le_of_le_one_left (by linarith) ?_))⟩
  exact pow_le_one₀ (abs_nonneg l) (by linarith [abs_nonneg l])

/-- For observations in `[0, 1]` with empirical mean `m` and third empirical central moment `m₃`,
and for `s` with `16 * |l| ^ 3 ≤ s` and `6 * s ≤ l ^ 2 * m₃`, the wealth of the bet `l` against
`m + 2 * s` is at most `exp (-(n * (|l| * s / 2)))` times the wealth of the bet `|l|` against
`m + s`. -/
theorem constBetWealth_empiricalMean_add_two_mul_le (hx : ∀ i < n, x i ∈ Icc 0 1)
    (hs : 16 * |l| ^ 3 ≤ s) (hs' : 6 * s ≤ l ^ 2 * empiricalCentralMoment x 3 n) :
    constBetWealth x n l (empiricalMean x n + 2 * s) ≤
      Real.exp (-(n * (|l| * s / 2))) * constBetWealth x n |l| (empiricalMean x n + s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨hm0, hm1⟩ := empiricalMean_mem_Icc hn hx
  obtain ⟨hl, hs2⟩ := mul_abs_le_one_and_mul_le_one_sub hn hx hs hs'
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hV0 := empiricalCentralMoment_nonneg even_two x n
  have hV1 := empiricalCentralMoment_two_le_one hn hx
  have h2 : empiricalMean x n + 2 * s ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
  have h1 : empiricalMean x n + s ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
  have hl2 : |l| ≤ 1 / 2 := by linarith [abs_nonneg l]
  have hl1 : |(|l|)| ≤ 1 / 2 := by rwa [abs_abs]
  have hW2 := (Real.exp_pos _).trans_le (exp_le_constBetWealth hx h2 hl2)
  have hW1 := (Real.exp_pos _).trans_le (exp_le_constBetWealth hx h1 hl1)
  have hlog2 := (abs_le.1 (abs_log_constBetWealth_sub_cubic_le_of_mem_Icc hx h2 hl2)).2
  have hlog1 := (abs_le.1 (abs_log_constBetWealth_sub_cubic_le_of_mem_Icc hx h1 hl1)).1
  rw [sub_add_cancel_left] at hlog1 hlog2
  rw [(show Even 4 by decide).pow_abs] at hlog1
  have h := mul_le_mul_of_nonneg_left (cubic_add_le_cubic hV0 hV1 (by linarith) hl hs hs')
    (Nat.cast_nonneg (α := ℝ) n)
  rw [← Real.exp_log hW1, ← Real.exp_add, ← Real.log_le_iff_le_exp hW2]
  linarith

/-- **Two opposite bets above the empirical mean.** For observations in `[0, 1]` with empirical mean
`m` and third empirical central moment `m₃`, and for `s` with `16 * |l| ^ 3 ≤ s` and
`6 * s ≤ l ^ 2 * m₃`, the sum of the wealths of the bets `l` and `-l` against `m + 2 * s` is at most
`2 * exp (-(n * (|l| * s / 2)))` times their sum against `m + s`. -/
theorem constBetWealth_add_constBetWealth_neg_le (hx : ∀ i < n, x i ∈ Icc 0 1)
    (hs : 16 * |l| ^ 3 ≤ s) (hs' : 6 * s ≤ l ^ 2 * empiricalCentralMoment x 3 n) :
    constBetWealth x n l (empiricalMean x n + 2 * s) +
        constBetWealth x n (-l) (empiricalMean x n + 2 * s) ≤
      2 * Real.exp (-(n * (|l| * s / 2))) *
        (constBetWealth x n l (empiricalMean x n + s) +
          constBetWealth x n (-l) (empiricalMean x n + s)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h1 := constBetWealth_empiricalMean_add_two_mul_le hx hs hs'
  have h2 := constBetWealth_empiricalMean_add_two_mul_le (l := -l) (s := s) hx (by rwa [abs_neg])
    (by rwa [neg_sq])
  rw [abs_neg] at h2
  -- the wealth of the bet `|l|` against `m + s` is one of the two terms of the sum
  have h3 : constBetWealth x n |l| (empiricalMean x n + s) ≤
      constBetWealth x n l (empiricalMean x n + s) +
        constBetWealth x n (-l) (empiricalMean x n + s) := by
    obtain ⟨hl, hs2⟩ := mul_abs_le_one_and_mul_le_one_sub hn hx hs hs'
    have hs0 : 0 ≤ s := le_trans (by positivity) hs
    have hm : empiricalMean x n + s ∈ Icc 0 1 :=
      ⟨by linarith [(empiricalMean_mem_Icc hn hx).1], by linarith⟩
    have hl1 : |l| ≤ 1 := by linarith [abs_nonneg l]
    have hW := constBetWealth_nonneg hx hm (abs_le.1 hl1)
    have hW' := constBetWealth_nonneg hx hm (abs_le.1 ((abs_neg l).trans_le hl1))
    rcases abs_choice l with h | h <;> rw [h] <;> linarith
  linarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(n * (|l| * s / 2)))).le]

/-- For a finite mixing measure carried by `[-1, 1]` that is invariant under `l ↦ -l`, the wealth of
the mixture is the integral of the mean of the wealths of the two opposite bets `l` and `-l`. -/
lemma mixtureBetWealth_eq_integral_add_neg_div_two [IsFiniteMeasure π] [π.IsNegInvariant]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (x : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    mixtureBetWealth π x n θ =
      ∫ l, (constBetWealth x n l θ + constBetWealth x n (-l) θ) / 2 ∂π := by
  have h := integrable_constBetWealth hπ x n θ
  have hneg := integral_neg_eq_self (fun l ↦ constBetWealth x n l θ) π
  rw [integral_div, integral_add h h.comp_neg, hneg, add_self_div_two, mixtureBetWealth_def]

end ProbabilityTheory
