/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Complexity
public import LMLExplore.Identification.LUCB.Greedy
public import LMLExplore.Identification.SampleComplexity
import LMLExplore.Algebra.BigOperators.Intervals
import LMLExplore.Bandits.Concentration
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The sample complexity of LUCB1

LUCB1 [KTAS12, Section 3.3] identifies `m` arms with the largest means up to a tolerance `ε ≥ 0`. It
is LUCB with its greedy sampling rule and the confidence bounds `μ̂_a ∓ β(N_a, n)` (`lucb1 β ε m`).
This file bounds its expected stopping time for the exploration rate
`β(u, n) = √(2 σ² log (5 K n⁴ / (4 δ)) / u)` (`lucb1Rate σ2 K δ`), which for `σ² = 1 / 4` is the
rate of [KTAS12]. Let `0 < m < K`, let the arms be σ²-sub-Gaussian, let `Δ_a` be their gaps in
top-`m` identification (`topMGap`), and let `H^{ε/2} = ∑_a max(Δ_a, ε / 2)⁻²` (`topMComplexity`).
Then `𝔼[τ] ≤ 292 H log (H / δ)` for every `H` with `K ≤ H` and `4 σ² H^{ε/2} ≤ H`. For rewards in
`[0, 1]`, `H = H^{ε/2}` is such a number when `ε ≤ 2`, which gives [KTAS12, Theorem 6].

## Main definitions

In the namespace `LMLExplore.Identification`:

* `lucb1Rate σ2 K δ u n`: the exploration rate of LUCB1 after `u` pulls of an arm among `n` rounds.

## Main statements

In the namespace `LMLExplore.Identification`, for `0 < m < K`, `ε ≥ 0`, `0 < δ ≤ 1` and
`max(Δ_a, ε / 2) > 0` for every arm `a` (which holds if `ε > 0`):

* `expectedStoppingTime_lucb1_le`: `𝔼[τ] ≤ 292 H log (H / δ)` for σ²-sub-Gaussian arms with
  `σ² ≠ 0` and every `H` with `K ≤ H` and `4 σ² H^{ε/2} ≤ H`.
* `expectedStoppingTime_lucb1_le_of_mem_Icc`: `𝔼[τ] ≤ 292 H^{ε/2} log (H^{ε/2} / δ)` for rewards in
  `[0, 1]` and `ε ≤ 2`. This is the bound of [KTAS12, Theorem 6], stated there for Bernoulli
  rewards, without its additive constant `16`.

## Implementation notes

The start of the proof is that of [KTAS12]: unless an arm crosses the midpoint `c` of the `m`-th and
`(m + 1)`-th largest means, every pair of rounds in which LUCB1 does not stop pulls a needy arm, an
arm whose confidence interval contains `c` and has width at least `ε`. The rest is different. The
proof of [KTAS12, Lemma 4] bounds the probability that an arm with many pulls is needy, and its
inequality (9) replaces `√u Δ_a / 2` by `√u Δ_a`, which is not justified. We do not use this lemma.
Instead, let `x = log (H / δ)`.

* Over the first `T = ⌈1024 H x⌉` pairs of rounds, the expected number of pulls of needy arms is
  bounded by [LS, Lemma 8.2], arm by arm, at the level `L = log (5 K (K + 2 T)⁴ / (4 δ))`. The sum
  over the arms is at most `K + 2 H (L + √(π L) + 1)`.
* After more than `1024 H x` pairs of rounds, an arm with at least
  `32 σ² log (5 K n⁴ / (4 δ)) / max(Δ_a, ε / 2)²` pulls is needy only if its confidence interval
  lies on the wrong side of its mean, as for an arm that crosses `c`. By Hoeffding's inequality
  some arm does so after `n` rounds with probability at most `4 δ / (5 n³)`. The counting argument
  of [KTAS12, Lemma 5] over the last three quarters of the first `r` pairs of rounds bounds the
  probability that LUCB1 has not stopped before the pair `r` by `32 / (5 r²)`.

The rate of [KTAS12] is a function of the round `t` of LUCB1, which pulls two arms, while
`lucb1Rate` is a function of the number `n` of arms pulled, which is larger: our confidence
intervals are wider.

## References

* [KTAS12] S. Kalyanakrishnan, A. Tewari, P. Auer and P. Stone, *PAC subset selection in
  stochastic multi-armed bandits*, ICML 2012, Section 3.3 and Theorem 6.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Lemma 8.2.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real

open scoped ENNReal NNReal

namespace LMLExplore.Identification

/-! ### The exploration rate -/

/-- The exploration rate `√(2 σ² log (5 K n⁴ / (4 δ)) / u)` of LUCB1 for `K` arms and the confidence
parameter `δ`, after `u` pulls of an arm among `n` rounds. For `σ² = 1 / 4`, this is the rate
`√(log (5 K n⁴ / (4 δ)) / (2 u))` of [KTAS12, Section 3.3] for rewards in `[0, 1]`. -/
noncomputable def lucb1Rate (σ2 : ℝ≥0) (K : ℕ) (δ : ℝ) (u n : ℕ) : ℝ :=
  √(2 * σ2 * log (5 * K * n ^ 4 / (4 * δ)) / u)

section Rate

variable {σ2 : ℝ≥0} {K : ℕ} {δ : ℝ}

lemma lucb1Rate_def (σ2 : ℝ≥0) (K : ℕ) (δ : ℝ) (u n : ℕ) :
    lucb1Rate σ2 K δ u n = √(2 * σ2 * log (5 * K * n ^ 4 / (4 * δ)) / u) := (rfl)

lemma lucb1Rate_nonneg (σ2 : ℝ≥0) (K : ℕ) (δ : ℝ) (u n : ℕ) : 0 ≤ lucb1Rate σ2 K δ u n :=
  sqrt_nonneg _

/-- The logarithmic factor of the exploration rate is monotone in the number `n ≠ 0` of rounds. -/
private lemma log_level_mono (hK : K ≠ 0) (hδ : 0 < δ) {n n' : ℕ} (hn : n ≠ 0) (h : n ≤ n') :
    log (5 * K * n ^ 4 / (4 * δ)) ≤ log (5 * K * n' ^ 4 / (4 * δ)) := by
  gcongr

/-- For `δ ≥ 0`, the exploration rate of LUCB1 is monotone in the number of rounds. -/
lemma lucb1Rate_mono_right (σ2 : ℝ≥0) (K : ℕ) (hδ : 0 ≤ δ) (u : ℕ) :
    Monotone (lucb1Rate σ2 K δ u) := by
  intro n n' h
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [lucb1Rate_def] using lucb1Rate_nonneg σ2 K δ u n'
  rcases eq_or_ne K 0 with rfl | hK
  · simp [lucb1Rate_def]
  rcases hδ.eq_or_lt with rfl | hδ
  · simp [lucb1Rate_def]
  rw [lucb1Rate_def, lucb1Rate_def]
  gcongr

end Rate

/-! ### Numerical bounds -/

section Numeric

variable {K : ℕ} {δ H : ℝ}

/-- The logarithmic factor of the exploration rate, in terms of `log (H / δ)` for `K ≤ H` and of an
upper bound `y` on the number `n` of rounds. -/
private lemma log_level_le (hK : K ≠ 0) (hKH : K ≤ H) (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0) {y : ℝ}
    (hny : n ≤ y) : log (5 * K * n ^ 4 / (4 * δ)) ≤ 1 / 4 + log (H / δ) + 4 * log y := by
  have hK0 : (0 : ℝ) < K := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hy : 0 < y := hn0.trans_le hny
  calc log (5 * K * n ^ 4 / (4 * δ))
  _ = log (5 / 4) + log (K / δ) + 4 * log n := by
    rw [show 5 * (K : ℝ) * n ^ 4 / (4 * δ) = 5 / 4 * (K / δ) * n ^ 4 by field_simp,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
    norm_num
  _ ≤ 1 / 4 + log (H / δ) + 4 * log y := by
    have h54 : log (5 / 4) ≤ 1 / 4 := (log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    gcongr

/-- The logarithmic factor of the exploration rate is nonnegative for `δ ≤ 1`. -/
private lemma log_level_nonneg (hK : K ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ log (5 * K * n ^ 4 / (4 * δ)) := by
  have hK1 : (1 : ℝ) ≤ K := mod_cast Nat.one_le_iff_ne_zero.2 hK
  have hn1 : (1 : ℝ) ≤ n ^ 4 := one_le_pow₀ (mod_cast Nat.one_le_iff_ne_zero.2 hn)
  refine log_nonneg ((one_le_div (by positivity)).2 ?_)
  nlinarith

/-- The logarithmic factor of the exploration rate after `n ≤ 4096 H log (H / δ)` rounds is at most
`9 log (H / δ) + 29.6`. -/
private lemma log_level_le_of_le (hK : 2 ≤ K) (hKH : K ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {n : ℕ} (hn : n ≠ 0) (hnH : n ≤ 2 ^ 12 * (H * log (H / δ))) :
    log (5 * K * n ^ 4 / (4 * δ)) ≤ 9 * log (H / δ) + 29.6 := by
  have hK2 : (2 : ℝ) ≤ K := mod_cast hK
  have hH : 0 < H := by linarith
  have hHδ : H ≤ H / δ := le_div_self hH.le hδ hδ1
  have hx : 0 < log (H / δ) := log_pos (by linarith)
  have hlogH : log H ≤ log (H / δ) := log_le_log hH hHδ
  refine (log_level_le (by omega) hKH hδ hn hnH).trans ?_
  rw [log_mul (by positivity) (by positivity), log_mul hH.ne' hx.ne', log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos hx, log_two_lt_d9]

/-- For `r ≥ 1024 H log (H / δ)`, the number `8 L H + K` of pulls of needy arms allowed by the
logarithmic factor `L` of the exploration rate after `K + 2 r` rounds is less than `3 r / 4 - 1`. -/
private lemma log_level_le_of_ge (hK : 2 ≤ K) (hKH : K ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {r : ℕ} (hr : 2 ^ 10 * (H * log (H / δ)) ≤ r) :
    32 / 4 * log (5 * K * (K + 2 * r : ℕ) ^ 4 / (4 * δ)) * H + K + 1 < r - r / 4 := by
  have hK2 : (2 : ℝ) ≤ K := mod_cast hK
  have hH : 0 < H := by linarith
  have hHδ : H ≤ H / δ := le_div_self hH.le hδ hδ1
  have hx : log 2 ≤ log (H / δ) := log_le_log two_pos (by linarith)
  have hx0 : 0 < log (H / δ) := (log_pos one_lt_two).trans_le hx
  have hlogH : log H ≤ log (H / δ) := log_le_log hH hHδ
  have hHr : 709 * H ≤ r := by nlinarith [log_two_gt_d9]
  have hr0 : (0 : ℝ) < r := by linarith
  have hlogr : log r ≤ log H + 7 * log 2 + r / (2 ^ 7 * H) - 1 := by
    have h := log_le_sub_one_of_pos (show 0 < r / (2 ^ 7 * H) by positivity)
    rw [log_div hr0.ne' (by positivity), log_mul (by positivity) hH.ne', log_pow] at h
    push_cast at h
    linarith
  have hL := log_level_le (K := K) (by omega) hKH hδ (n := K + 2 * r) (by omega)
    (y := 2 ^ 2 * r) (by push_cast; linarith)
  rw [log_mul (by positivity) hr0.ne', log_pow] at hL
  have hL' : log (5 * K * (K + 2 * r : ℕ) ^ 4 / (4 * δ)) ≤
      5 * log (H / δ) + 21.3 + r / (2 ^ 5 * H) := by
    have h4 : r / (2 ^ 5 * H) = 4 * (r / (2 ^ 7 * H)) := by field_simp; norm_num
    rw [h4]
    push_cast at hL ⊢
    linarith [log_two_lt_d9]
  have hLH := mul_le_mul_of_nonneg_right hL' hH.le
  have h32 : r / (2 ^ 5 * H) * H = r / 2 ^ 5 := by field_simp
  rw [add_mul, h32] at hLH
  linarith

/-- The numerical bound behind the constant `292`: the expected number of rounds of LUCB1 in terms
of the level `L ≤ 9 log (H / δ) + 29.6`. -/
private lemma main_budget_le (hK : 2 ≤ K) (hKH : K ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : L ≤ 9 * log (H / δ) + 29.6) :
    3 * K + 4 * H * (L + √(π * L) + 1) + 1 ≤ 292 * H * log (H / δ) := by
  have hK2 : (2 : ℝ) ≤ K := mod_cast hK
  have hH : 0 < H := by linarith
  have hx : log 2 ≤ log (H / δ) := log_le_log two_pos (by linarith [le_div_self hH.le hδ hδ1])
  have hsqrt : √(π * L) ≤ 0.16 * L + 5 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right pi_lt_d2.le hL0, sq_nonneg (0.16 * L - 5)]
  have h : 4 * (L + √(π * L) + 1) + 3.5 ≤ 292 * log (H / δ) := by linarith [log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h hH.le]

/-- The probabilities `4 δ / (5 n³)` of the deviations after `n = K + 2 r` rounds sum to at most
`1 / 5` over `r`. -/
private lemma sum_range_deviation_le (hK : 2 ≤ K) (hδ1 : δ ≤ 1) (T : ℕ) :
    ∑ r ∈ range T, 4 * δ / (5 * ((K + 2 * r : ℕ) : ℝ) ^ 3) ≤ 1 / 5 := by
  have hK2 : (2 : ℝ) ≤ K := mod_cast hK
  calc ∑ r ∈ range T, 4 * δ / (5 * ((K + 2 * r : ℕ) : ℝ) ^ 3)
  _ ≤ ∑ r ∈ range T, 1 / 10 * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine sum_le_sum fun r _ ↦ ?_
    have h2 : 2 * ((r : ℝ) + 1) ≤ K + 2 * r := by linarith
    push_cast
    calc 4 * δ / (5 * ((K : ℝ) + 2 * r) ^ 3)
    _ ≤ 4 * 1 / (5 * (2 * ((r : ℝ) + 1)) ^ 3) := by gcongr
    _ = 1 / 10 * (((r : ℝ) + 1) ^ 3)⁻¹ := by field_simp; norm_num
    _ ≤ 1 / 10 * (((r : ℝ) + 1) ^ 2)⁻¹ := by
      gcongr
      · linarith [r.cast_nonneg (α := ℝ)]
      · norm_num
  _ = 1 / 10 * ∑ i ∈ Ioo 0 (T + 1), ((i : ℝ) ^ 2)⁻¹ := by
    rw [← mul_sum, ← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range]
    simp [add_comm]
  _ ≤ 1 / 10 * 2 := by
    gcongr
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (T + 1)
  _ = 1 / 5 := by norm_num

/-- The probabilities `4 δ / (5 n³)` of the deviations after `n = K + 2 i` rounds sum to at most
`32 / (5 r²)` over `r / 4 ≤ i < r`. -/
private lemma sum_Ico_deviation_le (hK : 2 ≤ K) (hδ1 : δ ≤ 1) {r : ℕ} (hr : r ≠ 0) :
    ∑ i ∈ Ico (r / 4) r, 4 * δ / (5 * ((K + 2 * i : ℕ) : ℝ) ^ 3) ≤ 32 / 5 * ((r : ℝ) ^ 2)⁻¹ := by
  have hr0 : (0 : ℝ) < r := by positivity
  calc ∑ i ∈ Ico (r / 4) r, 4 * δ / (5 * ((K + 2 * i : ℕ) : ℝ) ^ 3)
  _ ≤ ∑ i ∈ Ico (r / 4) r, 4 * 1 / (5 * ((r : ℝ) / 2) ^ 3) := by
    refine sum_le_sum fun i hi ↦ ?_
    have h : r ≤ 2 * (K + 2 * i) := by have := (mem_Ico.1 hi).1; omega
    have h' : (r : ℝ) / 2 ≤ (K + 2 * i : ℕ) := by
      rw [div_le_iff₀' two_pos]
      exact_mod_cast h
    gcongr
  _ ≤ r * (4 * 1 / (5 * ((r : ℝ) / 2) ^ 3)) := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    gcongr
    exact Nat.sub_le _ _
  _ = 32 / 5 * ((r : ℝ) ^ 2)⁻¹ := by field_simp; norm_num

/-- The bounds `32 / (5 r²)` sum to at most `16 / 125` over `r ≥ T`, for `T ≥ 100`. -/
private lemma sum_Ico_inv_sq_le {T : ℕ} (hT : 100 ≤ T) (R : ℕ) :
    ∑ r ∈ Ico T R, 32 / 5 * ((r : ℝ) ^ 2)⁻¹ ≤ 16 / 125 := by
  have hT' : (100 : ℝ) ≤ T := mod_cast hT
  calc ∑ r ∈ Ico T R, 32 / 5 * ((r : ℝ) ^ 2)⁻¹
  _ = 32 / 5 * ∑ r ∈ Ioo (T - 1) R, ((r : ℝ) ^ 2)⁻¹ := by
    rw [← mul_sum, ← Ico_add_one_left_eq_Ioo, Nat.sub_add_cancel (by omega)]
  _ ≤ 32 / 5 * (2 / T) := by
    grw [sum_Ioo_inv_sq_le]
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  _ ≤ 32 / 5 * (2 / 100) := by gcongr
  _ = 16 / 125 := by norm_num

end Numeric

/-! ### Deviations and needy arms along a run -/

section Run

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {σ2 : ℝ≥0} {δ ε c L : ℝ} {m : ℕ} {t : Finset α} {Δ : α → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}

/-- The event that after `n` rounds the confidence interval of exploration rate `β` of some pulled
arm lies on the wrong side of its mean: below the mean for an arm of `t`, above the mean for an arm
outside `t`. -/
private def deviationSet (ν : Kernel α ℝ) (β : ℕ → ℕ → ℝ) (t : Finset α) (X : ℕ → Ω → α)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ a, pullCount X a n ω ≠ 0 ∧
    (a ∈ t ∧ empMean X Y a n ω + β (pullCount X a n ω) n ≤ (ν a)[id] ∨
      a ∉ t ∧ (ν a)[id] ≤ empMean X Y a n ω - β (pullCount X a n ω) n)}

/-- For the rate of LUCB1, the probability of `deviationSet` after `n ≠ 0` rounds is at most
`4 δ / (5 n³)`. -/
private lemma measureReal_deviationSet_le {alg : Algorithm Unit α ℝ}
    (h : IsAlgEnvSeq O X Y alg (Environment.bandit ν) P)
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - (ν a)[id]) σ2 (ν a)) (hσ2 : σ2 ≠ 0) (hδ : 0 < δ)
    (t : Finset α) {n : ℕ} (hn : n ≠ 0) :
    P.real (deviationSet ν (lucb1Rate σ2 (Fintype.card α) δ) t X Y n) ≤
      4 * δ / (5 * n ^ 3) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp only [deviationSet, IsEmpty.exists_iff, Set.ofPred_false, measureReal_empty]
    positivity
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hn' : (0 : ℝ) < n := by positivity
  simp only [deviationSet, lucb1Rate_def]
  refine (measureReal_exists_empMean_add_sqrt_le_or_le_empMean_sub_sqrt_le h hν hσ2 t _ n).trans_eq
    ?_
  rw [exp_neg, exp_log (by positivity)]
  field_simp

variable [Nonempty α]

omit [IsMarkovKernel ν] in
/-- Let `t` be a set of `m` arms, and let the level `c` separate the means of the arms of `t` from
those of the other arms. Along a sequence of arms chosen by LUCB1, if LUCB1 has not stopped at the
start `K + 2 r` of a pair of rounds and no arm deviates then, one of the two rounds pulls an arm `b`
whose interval `μ̂_b ∓ √(2 σ² L / N_b)` contains `c` and has width at least `ε`, for every upper
bound `L` on the logarithmic factor of the rate. -/
private lemma exists_action_eq_and_abs_empMean_sub_le {ω : Ω}
    (hX : ∀ n, X n ω = LUCB.greedyArm (lowerBound (lucb1Rate σ2 (Fintype.card α) δ))
      (upperBound (lucb1Rate σ2 (Fintype.card α) δ)) m n (history O X Y n ω))
    (hε : 0 ≤ ε) (ht : #t = m) (hc : ∀ a ∈ t, c ≤ (ν a)[id]) (hc' : ∀ a ∉ t, (ν a)[id] ≤ c) {r : ℕ}
    (hL : log (5 * Fintype.card α * (Fintype.card α + 2 * r : ℕ) ^ 4 / (4 * δ)) ≤ L)
    (hdev : ω ∉ deviationSet ν (lucb1Rate σ2 (Fintype.card α) δ) t X Y (Fintype.card α + 2 * r))
    (hstop : ((Fintype.card α + 2 * r : ℕ) : WithTop ℕ) <
      (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).stoppingTime O X Y ω) :
    ∃ b, ∃ s ∈ Ico (Fintype.card α + 2 * r) (Fintype.card α + 2 * r + 2), X s ω = b ∧
      |empMean X Y b s ω - c| ≤ √(2 * σ2 * L / pullCount X b s ω) ∧
      ε ≤ 2 * √(2 * σ2 * L / pullCount X b s ω) := by
  set β := lucb1Rate σ2 (Fintype.card α) δ
  set n := Fintype.card α + 2 * r
  have hrule : ¬ LUCB.StopRule (lowerBound β) (upperBound β) ε m n (history O X Y n ω) :=
    fun h ↦ hstop.not_ge (stoppingTime_lucb1_le β ε m h)
  obtain ⟨hm, hmK, hterm⟩ :=
    LUCB.lcb_highArm_add_le_of_not_stopRule hX (ht ▸ card_le_univ t) hrule
  -- no arm crosses `c`
  have hcross (a : α) : (a ∈ t → c ≤ upperBound β n (history O X Y n ω) a) ∧
      (a ∉ t → lowerBound β n (history O X Y n ω) a ≤ c) := by
    have h0 : pullCount X a n ω ≠ 0 := LUCB.pullCount_ne_zero_of_card_le hX (by omega) a
    rw [upperBound_history, lowerBound_history]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩ <;> by_contra! hlt
    · exact hdev ⟨a, h0, Or.inl ⟨ha, (hlt.trans_le (hc a ha)).le⟩⟩
    · exact hdev ⟨a, h0, Or.inr ⟨ha, ((hc' a ha).trans_lt hlt).le⟩⟩
  -- a needy arm `b` is pulled by the pair of rounds
  obtain ⟨b, hb, hneedy⟩ : ∃ b, (b = LUCB.highArm (lowerBound β) m n (history O X Y n ω) ∨
      b = LUCB.lowArm (upperBound β) m n (history O X Y n ω)) ∧
        LUCB.IsNeedy β ε c n (history O X Y n ω) b := by
    rcases LUCB.isNeedy_highArm_or_isNeedy_lowArm hε hm hmK ht hcross hterm with h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
  obtain ⟨s, hs, hsb, hcount⟩ := LUCB.exists_mem_Ico_action_eq hX hm hmK hb
  refine ⟨b, s, hs, hsb, ?_⟩
  rw [LUCB.isNeedy_iff, lowerBound_history, upperBound_history, ← pullCount_eq_pullCount'] at hneedy
  obtain ⟨h1, h2, h3⟩ := hneedy
  have hle : β (pullCount X b n ω) n ≤ √(2 * σ2 * L / pullCount X b n ω) := by
    simp only [β, lucb1Rate_def]
    gcongr
  rw [empMean, sumRewards_eq_of_pullCount_eq hcount, hcount, ← empMean]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- The expected number of pairs of rounds `r < T` at which LUCB1 has not stopped is at most the sum
of the probabilities of the deviations plus the expected numbers of pulls of the arms while their
interval is wide and contains a separating level `c`. Here `L ≥ 0` is an upper bound on the
logarithmic factor of the rate, and `D_a / 2` is at most `|μ_a - c|` or `ε / 2`. -/
private lemma sum_measureReal_lt_stoppingTime_lucb1_le
    (h : IsAlgEnvSeq O X Y (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).alg
      (Environment.bandit ν) P)
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - (ν a)[id]) σ2 (ν a)) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (ht : #t = m) (hc : ∀ a ∈ t, c ≤ (ν a)[id]) (hc' : ∀ a ∉ t, (ν a)[id] ≤ c)
    {D : α → ℝ} (hD : ∀ a, 0 < D a) (hD' : ∀ a, D a / 2 ≤ |(ν a)[id] - c| ∨ D a / 2 ≤ ε / 2)
    (hL0 : 0 ≤ L) {T : ℕ}
    (hL : log (5 * Fintype.card α * (Fintype.card α + 2 * T : ℕ) ^ 4 / (4 * δ)) ≤ L) :
    ∑ r ∈ range T, P.real {ω | ((Fintype.card α + 2 * r : ℕ) : WithTop ℕ) <
        (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).stoppingTime O X Y ω} ≤
      ∑ r ∈ range T, P.real (deviationSet ν (lucb1Rate σ2 (Fintype.card α) δ) t X Y
        (Fintype.card α + 2 * r)) +
      (Fintype.card α + 8 * σ2 * (L + √(π * L) + 1) * ∑ a, (D a ^ 2)⁻¹) := by
  set β := lucb1Rate σ2 (Fintype.card α) δ
  set K := Fintype.card α
  set dev : ℕ → Set Ω := fun r ↦ deviationSet ν β t X Y (K + 2 * r)
  -- `G b s`: the round `s` pulls the arm `b` while its interval of level `L` is wide, contains `c`
  set G : α → ℕ → Set Ω := fun b s ↦ {ω | X s ω = b ∧
    |empMean X Y b s ω - c| ≤ √(2 * σ2 * L / pullCount X b s ω) ∧
      ε ≤ 2 * √(2 * σ2 * L / pullCount X b s ω)}
  have hX := LUCB.action_ae_all_eq_greedyArm (alg_lucb1 (α := α) β ε m ▸ h)
  -- Step 1: each pair of rounds without deviation at which LUCB1 has not stopped pulls such an arm.
  have h_round {r : ℕ} (hr : r ∈ range T) : P.real {ω | ((K + 2 * r : ℕ) : WithTop ℕ) <
      (lucb1 β ε m).stoppingTime O X Y ω} ≤
        P.real (dev r) + ∑ b, ∑ s ∈ Ico (K + 2 * r) (K + 2 * r + 2), P.real (G b s) := by
    calc P.real {ω | ((K + 2 * r : ℕ) : WithTop ℕ) < (lucb1 β ε m).stoppingTime O X Y ω}
    _ ≤ P.real (dev r ∪ ⋃ b, ⋃ s ∈ Ico (K + 2 * r) (K + 2 * r + 2), G b s) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hX] with ω hω hstop
      refine or_iff_not_imp_left.2 fun hdev ↦ ?_
      obtain ⟨b, s, hs, hG⟩ := exists_action_eq_and_abs_empMean_sub_le hω hε ht hc hc'
        ((log_level_mono Fintype.card_ne_zero hδ (by positivity)
          (by have := mem_range.1 hr; omega)).trans hL) hdev hstop
      exact Set.mem_iUnion.2 ⟨b, Set.mem_biUnion hs hG⟩
    _ ≤ P.real (dev r) + ∑ b, ∑ s ∈ Ico (K + 2 * r) (K + 2 * r + 2), P.real (G b s) :=
      (measureReal_union_le _ _).trans <| add_le_add_right ((measureReal_iUnion_fintype_le _).trans
        (sum_le_sum fun b _ ↦ measureReal_biUnion_finset_le _ _)) _
  -- Step 2: the expected number of pulls of each arm of this kind.
  have h_arm (b : α) : ∑ r ∈ range T, ∑ s ∈ Ico (K + 2 * r) (K + 2 * r + 2), P.real (G b s) ≤
      1 + 8 * σ2 * (L + √(π * L) + 1) * (D b ^ 2)⁻¹ := by
    rw [sum_range_sum_Ico_add_mul]
    refine (sum_le_sum_of_subset_of_nonneg (fun s hs ↦ mem_range.2 (mem_Ico.1 hs).2)
      fun _ _ _ ↦ measureReal_nonneg).trans
      ((Bandits.sum_measureReal_action_eq_and_abs_empMean_sub_le_sqrt_le h b (hν b) hL0
        (half_pos (hD b)) (hD' b) _).trans_eq ?_)
    have := (hD b).ne'
    field_simp
    ring
  calc ∑ r ∈ range T, P.real {ω | ((K + 2 * r : ℕ) : WithTop ℕ) <
      (lucb1 β ε m).stoppingTime O X Y ω}
  _ ≤ ∑ r ∈ range T, (P.real (dev r) +
      ∑ b, ∑ s ∈ Ico (K + 2 * r) (K + 2 * r + 2), P.real (G b s)) :=
    sum_le_sum fun r hr ↦ h_round hr
  _ ≤ ∑ r ∈ range T, P.real (dev r) + ∑ b, (1 + 8 * σ2 * (L + √(π * L) + 1) * (D b ^ 2)⁻¹) := by
    rw [sum_add_distrib, sum_comm]
    gcongr with b
    exact h_arm b
  _ = ∑ r ∈ range T, P.real (dev r) + (K + 8 * σ2 * (L + √(π * L) + 1) * ∑ a, (D a ^ 2)⁻¹) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_one]

/-- Let `c` separate the means of the arms of `t` from those of the other arms by half of `Δ_a ≥ 0`.
If LUCB1 has not stopped after `K + 2 r₁` rounds, and the pairs of rounds `r₀ ≤ r < r₁` are more
than the numbers of pulls after which the confidence widths are at most `max(Δ_a, ε / 2) / 4`, then
some arm deviates at the start of one of them: in probability, by a union bound. -/
private lemma measureReal_le_stoppingTime_lucb1_le_sum
    (h : IsAlgEnvSeq O X Y (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).alg
      (Environment.bandit ν) P) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (ht : #t = m) (hΔ : ∀ a ∈ t, c + Δ a / 2 ≤ (ν a)[id])
    (hΔ' : ∀ a ∉ t, (ν a)[id] ≤ c - Δ a / 2) (hΔ0 : ∀ a, 0 ≤ Δ a)
    (hD : ∀ a, 0 < max (Δ a) (ε / 2)) {r₀ r₁ : ℕ}
    (hL : log (5 * Fintype.card α * (Fintype.card α + 2 * r₁ : ℕ) ^ 4 / (4 * δ)) ≤ L)
    (hr : ∑ a, ⌈32 * σ2 * L / max (Δ a) (ε / 2) ^ 2⌉₊ < r₁ - r₀) :
    P.real {ω | ((Fintype.card α + 2 * r₁ : ℕ) : WithTop ℕ) ≤
        (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).stoppingTime O X Y ω} ≤
      ∑ r ∈ Ico r₀ r₁, P.real (deviationSet ν (lucb1Rate σ2 (Fintype.card α) δ) t X Y
        (Fintype.card α + 2 * r)) := by
  set β := lucb1Rate σ2 (Fintype.card α) δ
  set K := Fintype.card α
  have hX := LUCB.action_ae_all_eq_greedyArm (alg_lucb1 (α := α) β ε m ▸ h)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
    ((measure_le_stoppingTime_lucb1_le h hε ht hr (c := c)).trans (measure_mono_ae ?_)))
    (measureReal_biUnion_finset_le (Ico r₀ r₁) fun r ↦ deviationSet ν β t X Y (K + 2 * r))
  filter_upwards [hX] with ω hω
  rintro ⟨r, hr, hbad⟩
  refine Set.mem_biUnion hr ?_
  have h0 (a : α) : pullCount X a (K + 2 * r) ω ≠ 0 :=
    LUCB.pullCount_ne_zero_of_card_le hω (by omega) a
  rcases hbad with ⟨a, ⟨ha, hlt⟩ | ⟨ha, hlt⟩⟩ | ⟨b, hU, hneedy⟩
  · -- an arm of `t` crosses `c`
    rw [upperBound_history] at hlt
    exact ⟨a, h0 a, Or.inl ⟨ha, by linarith [hΔ a ha, hΔ0 a]⟩⟩
  · -- an arm outside `t` crosses `c`
    rw [lowerBound_history] at hlt
    exact ⟨a, h0 a, Or.inr ⟨ha, by linarith [hΔ' a ha, hΔ0 a]⟩⟩
  -- an arm with many pulls is needy: its confidence width is at most a quarter of `max Δ (ε / 2)`
  have hwidth : β (pullCount X b (K + 2 * r) ω) (K + 2 * r) ≤ max (Δ b) (ε / 2) / 4 := by
    have hN : (0 : ℝ) < pullCount X b (K + 2 * r) ω := by
      exact_mod_cast Nat.pos_of_ne_zero (h0 b)
    have hlevel := (log_level_mono (Fintype.card_ne_zero (α := α)) hδ
      (show K + 2 * r ≠ 0 by positivity)
      (show K + 2 * r ≤ K + 2 * r₁ by have := (mem_Ico.1 hr).2; omega)).trans hL
    have hUN := (Nat.le_ceil _).trans (Nat.cast_le.2 hU)
    rw [div_le_iff₀ (pow_pos (hD b) 2)] at hUN
    simp only [β, lucb1Rate_def]
    refine sqrt_le_iff.2 ⟨by have := hD b; positivity, ?_⟩
    rw [div_le_iff₀ hN]
    have := mul_le_mul_of_nonneg_left hlevel (show (0 : ℝ) ≤ 2 * σ2 by positivity)
    linarith
  rw [LUCB.isNeedy_iff, lowerBound_history, upperBound_history, ← pullCount_eq_pullCount'] at hneedy
  obtain ⟨h1, h2, h3⟩ := hneedy
  have hmax : max (Δ b) (ε / 2) = Δ b := by
    refine max_eq_left (le_of_not_gt fun hlt ↦ ?_)
    have := hD b
    rw [max_eq_right hlt.le] at hwidth this
    linarith
  rw [hmax] at hwidth
  by_cases hb : b ∈ t
  · exact ⟨b, h0 b, Or.inl ⟨hb, by linarith [hΔ b hb]⟩⟩
  · exact ⟨b, h0 b, Or.inr ⟨hb, by linarith [hΔ' b hb]⟩⟩

/-- The expected number of pairs of rounds `r < T` at which LUCB1 has not stopped, in terms of the
complexity `H^{ε/2}` and of an upper bound `L ≥ 0` on the logarithmic factor of the rate. -/
private lemma sum_measureReal_lt_stoppingTime_lucb1_le_of_topMComplexity_le
    (h : IsAlgEnvSeq O X Y (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).alg
      (Environment.bandit ν) P)
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - (ν a)[id]) σ2 (ν a)) (hσ2 : σ2 ≠ 0) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hm : m ≠ 0) (hmK : m < Fintype.card α)
    (hgap : ∀ a, 0 < max (topMGap (fun a ↦ (ν a)[id]) m a) (ε / 2)) {H : ℝ}
    (hH : 4 * σ2 * topMComplexity (fun a ↦ (ν a)[id]) m (ε / 2) ≤ H) (hL0 : 0 ≤ L) {T : ℕ}
    (hL : log (5 * Fintype.card α * (Fintype.card α + 2 * T : ℕ) ^ 4 / (4 * δ)) ≤ L) :
    ∑ r ∈ range T, P.real {ω | ((Fintype.card α + 2 * r : ℕ) : WithTop ℕ) <
        (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).stoppingTime O X Y ω} ≤
      1 / 5 + (Fintype.card α + 2 * H * (L + √(π * L) + 1)) := by
  obtain ⟨c, hc, hc'⟩ := exists_forall_add_topMGap_div_two_le (fun a ↦ (ν a)[id]) hm hmK
  have hΔ0 := topMGap_nonneg (fun a ↦ (ν a)[id]) m
  refine (sum_measureReal_lt_stoppingTime_lucb1_le h hν hδ hε (card_topArms _ hmK.le)
    (fun a ha ↦ (le_add_of_nonneg_right (div_nonneg (hΔ0 a) zero_le_two)).trans (hc a ha))
    (fun a ha ↦ (hc' a ha).trans (sub_le_self _ (div_nonneg (hΔ0 a) zero_le_two)))
    hgap (fun a ↦ ?_) hL0 hL).trans ?_
  · rcases le_total (topMGap (fun a ↦ (ν a)[id]) m a) (ε / 2) with hle | hle
    · rw [max_eq_right hle]
      exact Or.inr (half_le_self (by positivity))
    rw [max_eq_left hle]
    refine Or.inl (le_abs.2 ?_)
    by_cases ha : a ∈ topArms (fun a ↦ (ν a)[id]) m
    · exact Or.inl (le_sub_iff_add_le'.2 (hc a ha))
    · exact Or.inr (by linarith only [hc' a ha])
  · gcongr ?_ + (_ + ?_)
    · refine (sum_le_sum fun r _ ↦ measureReal_deviationSet_le h hν hσ2 hδ _ (by omega)).trans
        (sum_range_deviation_le (by omega) hδ1 T)
    · rw [← topMComplexity_def]
      have h0 : 0 ≤ 2 * (L + √(π * L) + 1) := by positivity
      linarith only [mul_le_mul_of_nonneg_left hH h0]

/-- For `r ≥ 1024 H log (H / δ)`, the probability that LUCB1 has not stopped before round `K + 2 r`
is at most `32 / (5 r²)`. -/
private lemma measureReal_le_stoppingTime_lucb1_le
    (h : IsAlgEnvSeq O X Y (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).alg
      (Environment.bandit ν) P)
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - (ν a)[id]) σ2 (ν a)) (hσ2 : σ2 ≠ 0) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hm : m ≠ 0) (hmK : m < Fintype.card α)
    (hgap : ∀ a, 0 < max (topMGap (fun a ↦ (ν a)[id]) m a) (ε / 2)) {H : ℝ}
    (hKH : Fintype.card α ≤ H)
    (hH : 4 * σ2 * topMComplexity (fun a ↦ (ν a)[id]) m (ε / 2) ≤ H) {r : ℕ} (hr0 : r ≠ 0)
    (hr : 2 ^ 10 * (H * log (H / δ)) ≤ r) :
    P.real {ω | ((Fintype.card α + 2 * r : ℕ) : WithTop ℕ) ≤
        (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m).stoppingTime O X Y ω} ≤
      32 / 5 * ((r : ℝ) ^ 2)⁻¹ := by
  obtain ⟨c, hc, hc'⟩ := exists_forall_add_topMGap_div_two_le (fun a ↦ (ν a)[id]) hm hmK
  have hnum := log_level_le_of_ge (K := Fintype.card α) (by omega) hKH hδ hδ1 hr
  have hL := log_level_nonneg (K := Fintype.card α) (by omega) hδ hδ1
    (n := Fintype.card α + 2 * r) (by omega)
  set L := log (5 * Fintype.card α * (Fintype.card α + 2 * r : ℕ) ^ 4 / (4 * δ))
  refine (measureReal_le_stoppingTime_lucb1_le_sum h hδ hε (card_topArms _ hmK.le) hc hc'
    (topMGap_nonneg _ m) hgap (r₀ := r / 4) le_rfl ?_).trans
      ((sum_le_sum fun i _ ↦ measureReal_deviationSet_le h hν hσ2 hδ _ (by omega)).trans
        (sum_Ico_deviation_le (by omega) hδ1 hr0))
  have h4 : ((r / 4 : ℕ) : ℝ) ≤ r / 4 := Nat.cast_div_le
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (Nat.div_le_self r 4), Nat.cast_sum]
  refine lt_of_le_of_lt ?_ (hnum.trans_le (sub_le_sub_left h4 _))
  calc ∑ a, (⌈32 * σ2 * L / max (topMGap (fun a ↦ (ν a)[id]) m a) (ε / 2) ^ 2⌉₊ : ℝ)
  _ ≤ ∑ a, (32 * σ2 * L * (max (topMGap (fun a ↦ (ν a)[id]) m a) (ε / 2) ^ 2)⁻¹ + 1) :=
    sum_le_sum fun a _ ↦ (Nat.ceil_lt_add_one (by positivity)).le
  _ = 32 / 4 * L * (4 * σ2 * topMComplexity (fun a ↦ (ν a)[id]) m (ε / 2)) + Fintype.card α := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_one, topMComplexity_def]
    ring
  _ ≤ 32 / 4 * L * H + Fintype.card α + 1 := by
    grw [hH]
    exact le_add_of_nonneg_right zero_le_one

/-! ### The sample complexity -/

/-- **Sample complexity of LUCB1 for sub-Gaussian arms.** Let the `K` arms of `ν` be
σ²-sub-Gaussian with means `μ` and `σ² ≠ 0`, let `0 < m < K`, `ε ≥ 0` and `0 < δ ≤ 1`, and let the
gaps `Δ_a = topMGap μ m a` of top-`m` identification satisfy `max(Δ_a, ε / 2) > 0` for every arm
`a`. If `H ≥ K` and `H ≥ 4 σ² ∑_a max(Δ_a, ε / 2)⁻²`, then the expected stopping time of LUCB1 with
the exploration rate `√(2 σ² log (5 K n⁴ / (4 δ)) / u)` is at most `292 H log (H / δ)`. -/
theorem expectedStoppingTime_lucb1_le
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - (ν a)[id]) σ2 (ν a)) (hσ2 : σ2 ≠ 0) (hε : 0 ≤ ε)
    (hm : m ≠ 0) (hmK : m < Fintype.card α)
    (hgap : ∀ a, 0 < max (topMGap (fun a ↦ (ν a)[id]) m a) (ε / 2)) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {H : ℝ} (hKH : Fintype.card α ≤ H)
    (hH : 4 * σ2 * topMComplexity (fun a ↦ (ν a)[id]) m (ε / 2) ≤ H) :
    expectedStoppingTime (lucb1 (lucb1Rate σ2 (Fintype.card α) δ) ε m) (Environment.bandit ν) ≤
      ENNReal.ofReal (292 * H * log (H / δ)) := by
  set A := lucb1 (α := α) (lucb1Rate σ2 (Fintype.card α) δ) ε m
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg (Environment.bandit ν)
  have hP : IsProbabilityMeasure (trajMeasure A.alg (Environment.bandit ν)) :=
    inferInstanceAs (IsProbabilityMeasure (trajMeasure A.alg (Environment.bandit ν)))
  have hK2 : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast (by omega : 2 ≤ Fintype.card α)
  have hHx : 1.3 ≤ H * log (H / δ) ∧ 0.69 * H ≤ H * log (H / δ) := by
    have hx : log 2 ≤ log (H / δ) :=
      log_le_log two_pos (by linarith [le_div_self (by linarith : 0 ≤ H) hδ hδ1])
    constructor <;> nlinarith [log_two_gt_d9]
  -- Step 1: the number `T` of pairs of rounds, and the level of the confidence bounds after them.
  set T := ⌈2 ^ 10 * (H * log (H / δ))⌉₊
  have hT : 2 ^ 10 * (H * log (H / δ)) ≤ T := Nat.le_ceil _
  have hT' : (T : ℝ) < 2 ^ 10 * (H * log (H / δ)) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hT1 : (100 : ℝ) ≤ T := by linarith
  have hT0 : T ≠ 0 := by rintro h; norm_num [h] at hT1
  have hL0 := log_level_nonneg (K := Fintype.card α) (by omega) hδ hδ1
    (n := Fintype.card α + 2 * T) (by omega)
  have hL := log_level_le_of_le (K := Fintype.card α) (by omega) hKH hδ hδ1
    (n := Fintype.card α + 2 * T) (by omega) (by push_cast; linarith)
  -- Step 2: the first `T` pairs of rounds.
  have hmain := sum_measureReal_lt_stoppingTime_lucb1_le_of_topMComplexity_le hseq hν hσ2 hδ hδ1 hε
    hm hmK hgap hH hL0 le_rfl
  have hbudget := main_budget_le (by omega) hKH hδ hδ1 hL0 hL
  -- Step 3: the sum over all the pairs of rounds.
  set p : ℕ → ℝ := fun r ↦ (trajMeasure A.alg (Environment.bandit ν)).real
    {ω | ((Fintype.card α + 2 * r : ℕ) : WithTop ℕ) <
      A.stoppingTime IT.obs IT.action IT.feedback ω}
  have htail (R : ℕ) : ∑ r ∈ Ico T R, p r ≤ 16 / 125 := by
    refine (sum_le_sum fun r hr ↦ ?_).trans (sum_Ico_inv_sq_le (mod_cast hT1) R)
    have hTr : T ≤ r := (mem_Ico.1 hr).1
    exact (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ hω ↦ hω.le)).trans
      (measureReal_le_stoppingTime_lucb1_le hseq hν hσ2 hδ hδ1 hε hm hmK hgap hKH hH (by omega)
        (hT.trans (Nat.cast_le.2 hTr)))
  rw [expectedStoppingTime_def]
  refine (lintegral_toENNReal_le_ofReal_add_mul (A.measurable_stoppingTime IT.measurable_obs
    IT.measurable_action IT.measurable_feedback).aemeasurable (Fintype.card α) two_ne_zero
    (B := ∑ r ∈ range T, p r + 16 / 125) fun R ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · refine (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right T R))
      fun _ _ _ ↦ measureReal_nonneg).trans ?_
    rw [← sum_range_add_sum_Ico _ (le_max_left T R)]
    grw [htail]
  · push_cast
    linarith

/-- **Sample complexity of LUCB1 for rewards in `[0, 1]`** [KTAS12, Theorem 6]. Let the rewards of
the `K` arms of `ν` be in `[0, 1]`, with means `μ`, let `0 < m < K`, `0 ≤ ε ≤ 2` and `0 < δ ≤ 1`,
and let the gaps `Δ_a = topMGap μ m a` of top-`m` identification satisfy `max(Δ_a, ε / 2) > 0` for
every arm `a`. With `H^{ε/2} = ∑_a max(Δ_a, ε / 2)⁻²`, the expected stopping time of LUCB1 with the
exploration rate `√(log (5 K n⁴ / (4 δ)) / (2 u))` is at most `292 H^{ε/2} log (H^{ε/2} / δ)`. The
bound of [KTAS12, Theorem 6], for Bernoulli rewards, is this one plus `16`. -/
theorem expectedStoppingTime_lucb1_le_of_mem_Icc
    (hν : ∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1) (hε : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hm : m ≠ 0) (hmK : m < Fintype.card α)
    (hgap : ∀ a, 0 < max (topMGap (fun a ↦ (ν a)[id]) m a) (ε / 2)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    expectedStoppingTime (lucb1 (lucb1Rate (1 / 4) (Fintype.card α) δ) ε m)
        (Environment.bandit ν) ≤
      ENNReal.ofReal (292 * topMComplexity (fun a ↦ (ν a)[id]) m (ε / 2) *
        log (topMComplexity (fun a ↦ (ν a)[id]) m (ε / 2) / δ)) := by
  refine expectedStoppingTime_lucb1_le
    (fun a ↦ hasSubgaussianMGF_of_mem_Icc_zero_one aemeasurable_id (hν a)) (by simp) hε hm hmK hgap
    hδ hδ1 (card_le_topMComplexity hgap fun a ↦ max_le (topMGap_le_one hm hmK
      (fun b ↦ integral_id_mem_Icc_of_ae_mem_Icc (hν b)) a) (by linarith)) (le_of_eq ?_)
  push_cast
  ring

end Run

end LMLExplore.Identification
