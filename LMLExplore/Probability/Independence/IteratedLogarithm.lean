/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Probability.BorelCantelli
import LMLExplore.Probability.CentralLimitTheorem.Basic
import LMLExplore.Probability.Distributions.Gaussian.Tail
import LMLExplore.Probability.Independence.DisjointBlocks
import LMLExplore.Probability.StrongLaw
import Mathlib.Analysis.PSeries
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Probability.LawOfTheIteratedLogarithm.UpperHalf

/-!
# The law of the iterated logarithm

Let `X 0, X 1, …` be independent and identically distributed square integrable real random
variables of standard deviation `σ`. The law of the iterated logarithm of Hartman and Wintner
[HW41] states that, almost surely, the upper limit of
`(∑ i < n, (X i - E[X 0])) / √(2 n log log n)` is `σ`. Equivalently, the sums
`∑ i < n, (X i - E[X 0])` exceed `c √(2 n log log n)` for infinitely many `n` if `c < σ`, and for
finitely many `n` only if `c > σ`. By symmetry, the lower limit is `-σ`.

## Main statements

For independent, identically distributed and square integrable `X i`:

* `ProbabilityTheory.iIndepFun.ae_frequently_mul_sqrt_log_log_lt_sum_sub`: the lower half. For every
  real `c < σ`, almost surely, `c √(2 n log log n) < ∑ i < n, (X i - E[X 0])` for infinitely
  many `n`.
* `ProbabilityTheory.iIndepFun.ae_limsup_sum_div_sqrt_eq`: **the law of the iterated logarithm**.
  Almost surely, the upper limit of `(∑ i < n, (X i - E[X 0])) / √(2 n log log n)` in `EReal`
  is `σ`.
* `ProbabilityTheory.iIndepFun.ae_liminf_sum_div_sqrt_eq`: almost surely, the lower limit of the
  same ratios in `EReal` is `-σ`.
* `ProbabilityTheory.iIndepFun.ae_eventually_sum_sub_lt_mul_sqrt_log_log`: the upper half. For every
  real `c > σ`, almost surely, `∑ i < n, (X i - E[X 0]) < c √(2 n log log n)` for all large `n`.

## Implementation notes

The upper half of the law is Tau Ceti's
`TauCeti.Probability.ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib`, for centered
variables. This file proves the lower half, and combines the two.

The proof of the lower half uses the central limit theorem and no estimate of large deviations, so
that it needs only two moments. Let `0 < c < c₂ < σ` and let the variables be centered. The stage
`k` consists of `blockNum D k` consecutive blocks of `blockLen k = (k + 1) ^ (3 (k + 1))` terms,
after the first `stageStart k = k ^ (3 k) (k + 1)` terms; the number of blocks is of the order of
`D log (k + 1)`, with `D = 2 c₂² / u²` for a large `u`.
* By the central limit theorem and the lower bound on the Gaussian tail, the sum over one block
  exceeds `u √(blockLen k)` with a probability at least `exp (-u² / (2 c₂²))` for a large `k`. So
  the sum over the stage exceeds `blockNum D k * u √(blockLen k)` with a probability at least of the
  order of `1 / (k + 1)`. These events are independent and the sum of their probabilities is
  infinite: by the second Borel–Cantelli lemma, infinitely many of them occur.
* The sum of the terms before the stage `k` is negligible with respect to `√(blockLen k)`: the
  variances of the ratios are summable.

The lower half is adapted from
`EValuesResearch/ForLMLExplore/Probability/Independence/IteratedLogarithm.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [HW41] P. Hartman and A. Wintner, *On the law of the iterated logarithm*, Amer. J. Math. 63
  (1941).
-/

public section

open MeasureTheory Filter Real Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### The stages -/

/-- The number of terms before the stage `k`. -/
private def stageStart (k : ℕ) : ℕ := k ^ (3 * k) * (k + 1)

/-- The length of the blocks of the stage `k`. -/
private def blockLen (k : ℕ) : ℕ := (k + 1) ^ (3 * (k + 1))

/-- The number of blocks of the stage `k`. It is `⌈D log (k + 1)⌉ + 1` for a large `k`, and the
minimum with `k + 1` ensures that the stage ends before the next one starts. -/
private noncomputable def blockNum (D : ℝ) (k : ℕ) : ℕ := min (k + 1) (⌈D * log (k + 1)⌉₊ + 1)

/-- A stage has at least one block. -/
private lemma blockNum_pos (D : ℝ) (k : ℕ) : 0 < blockNum D k := by simp [blockNum]

/-- The blocks are not empty. -/
private lemma blockLen_pos (k : ℕ) : 0 < blockLen k := by rw [blockLen]; positivity

/-- The blocks of the stage `k` have at least `k` terms. -/
private lemma le_blockLen (k : ℕ) : k ≤ blockLen k :=
  k.le_succ.trans (Nat.le_self_pow (by omega) _)

/-- The length of the blocks tends to infinity. -/
private lemma tendsto_blockLen : Tendsto blockLen atTop atTop :=
  tendsto_atTop_mono le_blockLen tendsto_id

/-- The terms before the stage `k` are fewer than those of one of its blocks by a factor of
at least `(k + 1) ^ 2`. -/
private lemma sq_mul_stageStart_le (k : ℕ) : (k + 1) ^ 2 * stageStart k ≤ blockLen k := by
  calc (k + 1) ^ 2 * (k ^ (3 * k) * (k + 1))
      ≤ (k + 1) ^ 2 * ((k + 1) ^ (3 * k) * (k + 1)) := by gcongr; omega
    _ = (k + 1) ^ (3 * (k + 1)) := by ring

/-- The stage `k` ends after at least `blockLen k` terms. -/
private lemma blockLen_le_add (D : ℝ) (k : ℕ) :
    blockLen k ≤ stageStart k + blockNum D k * blockLen k :=
  (Nat.le_mul_of_pos_left _ (blockNum_pos D k)).trans (Nat.le_add_left _ _)

/-- The stage `k` ends before the stage `k + 1` starts. -/
private lemma stageStart_add_le (D : ℝ) (k : ℕ) :
    stageStart k + blockNum D k * blockLen k ≤ stageStart (k + 1) := by
  have h1 : stageStart k ≤ blockLen k :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (sq_mul_stageStart_le k)
  have h2 : blockNum D k ≤ k + 1 := min_le_left _ _
  calc stageStart k + blockNum D k * blockLen k ≤ blockLen k + (k + 1) * blockLen k := by gcongr
    _ = stageStart (k + 1) := by rw [stageStart, blockLen]; ring

/-- The ratios of the number of terms before a stage to the length of its blocks are summable. -/
private lemma summable_stageStart_div : Summable fun k ↦ (stageStart k / blockLen k : ℝ) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two))
  have hL : (0 : ℝ) < blockLen k := Nat.cast_pos.2 (blockLen_pos k)
  rw [div_le_div_iff₀ hL (by positivity), one_mul, mul_comm]
  exact_mod_cast sq_mul_stageStart_le k

/-- `k + 1` tends to infinity with the natural number `k`, in `ℝ`. -/
private lemma tendsto_natCast_add_one : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The stage `k` has at most `D log (k + 1) + 2` blocks, for `D ≥ 0`. -/
private lemma blockNum_le {D : ℝ} (hD : 0 ≤ D) (k : ℕ) : blockNum D k ≤ D * log (k + 1) + 2 := by
  have h0 : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
  have h1 : (blockNum D k : ℝ) ≤ (⌈D * log (k + 1)⌉₊ + 1 : ℕ) := Nat.cast_le.2 (min_le_right _ _)
  push_cast at h1
  linarith [Nat.ceil_lt_add_one (mul_nonneg hD h0)]

/-- The stage `k` has at least `D log (k + 1)` blocks for a large `k`. -/
private lemma eventually_le_blockNum (D : ℝ) :
    ∀ᶠ k : ℕ in atTop, D * log (k + 1) ≤ blockNum D k := by
  have h : ∀ᶠ x : ℝ in atTop, D * log x ≤ x := by
    filter_upwards [(isLittleO_log_id_atTop.const_mul_left D).bound one_pos, eventually_ge_atTop 0]
      with x hx hx0
    rw [one_mul, id, norm_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [tendsto_natCast_add_one.eventually h] with k hk
  rw [blockNum]
  push_cast
  exact le_min hk ((Nat.le_ceil _).trans (by linarith))

/-- The powers `exp (-r) ^ blockNum D k` are not summable when `r D = 1`, for `r, D ≥ 0`. -/
private lemma not_summable_exp_pow_blockNum {D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) (hrD : r * D = 1) :
    ¬ Summable fun k ↦ exp (-r) ^ blockNum D k := by
  intro hs
  have h : Summable fun k : ℕ ↦ exp (-(2 * r)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    refine hs.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have h1 : 1 / ((k + 1 : ℕ) : ℝ) = exp (-log (k + 1 : ℕ)) := by
      rw [exp_neg, exp_log hk, one_div]
    rw [h1, ← exp_add, ← exp_natCast_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linear_combination r * blockNum_le hD k + log (k + 1) * hrD
  rw [summable_mul_left_iff (exp_pos _).ne',
    summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ)) 1] at h
  exact not_summable_one_div_natCast h

/-- The iterated logarithm of the end of the stage `k` is at most `(1 + δ) log (k + 1)` for a large
`k`. -/
private lemma eventually_log_log_le (D : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
    log (log (stageStart k + blockNum D k * blockLen k : ℕ)) ≤ (1 + δ) * log (k + 1) := by
  have h1 : ∀ᶠ x : ℝ in atTop, log (1 + x * log x ^ 2) / log x < 1 + δ :=
    tendsto_log_one_add_mul_log_sq_div_log_atTop.eventually (gt_mem_nhds (by linarith))
  filter_upwards [tendsto_natCast_add_one.eventually h1, eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_add_one).eventually_ge_atTop 5] with k hk hk2 hlog
  rw [Function.comp_apply] at hlog
  set n := stageStart k + blockNum D k * blockLen k
  have hn : 2 ≤ n := hk2.trans ((le_blockLen k).trans (blockLen_le_add D k))
  have hn0 : (0 : ℝ) < n := by positivity
  have hle : n ≤ (k + 1) ^ (3 * (k + 1) + 2) := by
    refine (stageStart_add_le D k).trans ?_
    rw [stageStart, pow_add]
    gcongr
    nlinarith
  have hx : (3 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk2
  have hlogn : log n ≤ 1 + (k + 1) * log (k + 1) ^ 2 := by
    calc log n ≤ log (((k : ℝ) + 1) ^ (3 * (k + 1) + 2)) :=
          log_le_log hn0 (by exact_mod_cast hle)
      _ = (3 * (k + 1) + 2) * log (k + 1) := by rw [log_pow]; push_cast; ring
      _ ≤ ((k + 1) * 5) * log (k + 1) := by gcongr; linarith
      _ ≤ ((k + 1) * log (k + 1)) * log (k + 1) := by gcongr
      _ ≤ 1 + (k + 1) * log (k + 1) ^ 2 := by linarith
  rw [div_lt_iff₀ (by linarith)] at hk
  exact (log_le_log (log_pos (by exact_mod_cast hn)) hlogn).trans hk.le

/-- For a stage of `M` blocks of `L` terms that ends at `n`, the boundary `c √(2 n log log n)` is
smaller by `√L` than the sum of the levels `u √L` of the blocks, if `n` is at most `M L` and
`log log n` at most `ℓ` up to a factor `c₁ / c`, and `M` is at least `D ℓ = 2 c₂² ℓ / u²`. -/
private lemma mul_sqrt_add_sqrt_le {c c₁ c₂ u D L M ℓ n : ℝ} (hc : 0 < c) (hc₁ : c < c₁)
    (hc₂ : c₁ < c₂) (hu : 0 < u) (hD : u ^ 2 * D = 2 * c₂ ^ 2) (hL : 0 < L) (hM : 1 ≤ M)
    (hn0 : 0 ≤ n) (hn : n ≤ c₁ / c * (M * L)) (hlog : log (log n) ≤ c₁ / c * ℓ)
    (hDM : D * ℓ ≤ M) (hℓ : 1 ≤ ℓ * (c₂ - c₁) ^ 2) :
    c * √(2 * n * log (log n)) + √L ≤ M * (u * √L) := by
  have hc₁0 : 0 < c₁ := hc.trans hc₁
  have hℓ0 : 0 < ℓ := pos_of_mul_pos_left (one_pos.trans_le hℓ) (by positivity)
  have hLM : L ≤ M * L := le_mul_of_one_le_left hL.le hM
  -- the boundary
  have h1 : c * √(2 * n * log (log n)) ≤ c₁ * √(2 * (M * L) * ℓ) := by
    calc c * √(2 * n * log (log n)) ≤ c * √((c₁ / c) ^ 2 * (2 * (M * L) * ℓ)) := by
          refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hc.le
          calc 2 * n * log (log n) ≤ 2 * n * (c₁ / c * ℓ) := by gcongr
            _ ≤ 2 * (c₁ / c * (M * L)) * (c₁ / c * ℓ) := by gcongr
            _ = (c₁ / c) ^ 2 * (2 * (M * L) * ℓ) := by ring
      _ = c₁ * √(2 * (M * L) * ℓ) := by
          rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
          field_simp
  -- the terms before the stage
  have h2 : √L ≤ (c₂ - c₁) * √(2 * (M * L) * ℓ) := by
    rw [← sqrt_sq (sub_pos.2 hc₂).le, ← sqrt_mul (by positivity)]
    refine sqrt_le_sqrt ?_
    calc L ≤ M * L * (ℓ * (c₂ - c₁) ^ 2) := by
          simpa using mul_le_mul hLM hℓ zero_le_one (by positivity)
      _ ≤ 2 * (M * L * (ℓ * (c₂ - c₁) ^ 2)) := le_mul_of_one_le_left (by positivity) one_le_two
      _ = (c₂ - c₁) ^ 2 * (2 * (M * L) * ℓ) := by ring
  -- the levels of the blocks
  have h3 : c₂ * √(2 * (M * L) * ℓ) ≤ M * (u * √L) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    simp only [mul_pow]
    rw [sq_sqrt (by positivity), sq_sqrt hL.le]
    calc c₂ ^ 2 * (2 * (M * L) * ℓ) = M * L * u ^ 2 * (D * ℓ) := by
          linear_combination -M * L * ℓ * hD
      _ ≤ M * L * u ^ 2 * M := by gcongr
      _ = M ^ 2 * (u ^ 2 * L) := by ring
  linarith

/-- For a large `k`, the boundary `c √(2 n log log n)` at the end `n` of the stage `k` is smaller by
`√(blockLen k)` than the sum of the levels `u √(blockLen k)` of the blocks of the stage. -/
private lemma eventually_boundary_le {c c₂ u D : ℝ} (hc : 0 < c) (hc₂ : c < c₂) (hu : 0 < u)
    (hD : u ^ 2 * D = 2 * c₂ ^ 2) :
    ∀ᶠ k : ℕ in atTop, c * √(2 * (stageStart k + blockNum D k * blockLen k : ℕ) *
      log (log (stageStart k + blockNum D k * blockLen k : ℕ))) + √(blockLen k) ≤
        blockNum D k * (u * √(blockLen k)) := by
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hc₂
  have hδ : 0 < c₁ / c - 1 := by rwa [sub_pos, one_lt_div hc]
  filter_upwards [summable_stageStart_div.tendsto_atTop_zero.eventually (gt_mem_nhds hδ),
    eventually_log_log_le D hδ, eventually_le_blockNum D,
    (tendsto_log_atTop.comp tendsto_natCast_add_one).eventually_ge_atTop (1 / (c₂ - c₁) ^ 2)]
    with k hstart hlog hnum hℓ
  have hL : (0 : ℝ) < blockLen k := Nat.cast_pos.2 (blockLen_pos k)
  have hM : (1 : ℝ) ≤ blockNum D k := Nat.one_le_cast.2 (blockNum_pos D k)
  rw [Function.comp_apply, div_le_iff₀ (pow_pos (sub_pos.2 hc₁') 2)] at hℓ
  rw [add_sub_cancel] at hlog
  refine mul_sqrt_add_sqrt_le hc hc₁ hc₁' hu hD hL hM (Nat.cast_nonneg _) ?_ hlog hnum hℓ
  rw [div_lt_iff₀ hL] at hstart
  push_cast
  linear_combination hstart + (c₁ / c - 1) * blockLen k * hM

/-! ### The sums over the stages -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The probabilities that the sums over the stages exceed `M k * (u √(L k))` have an infinite sum,
for i.i.d. variables of mean `0` and variance `v ≠ 0`, if `q < P(N(0, v) > u)` and
`∑ k, q ^ M k = ∞`. -/
private lemma tsum_measure_stage_eq_top (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hv : Var[X 0; P] ≠ 0) (hm : P[X 0] = 0)
    {M L : ℕ → ℕ} (hM : ∀ k, M k ≠ 0) (hL : Tendsto L atTop atTop) {u q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < (gaussianReal 0 Var[X 0; P].toNNReal).real (Ioi u))
    (hqM : ¬ Summable fun k ↦ q ^ M k) :
    ∑' k, P {ω | M k * (u * √(L k)) < ∑ i ∈ Finset.range (M k * L k), X i ω} = ∞ := by
  have := hX.isProbabilityMeasure
  by_contra htop
  refine hqM (Summable.of_norm_bounded_eventually_nat (ENNReal.summable_toReal htop) ?_)
  have hlim := (hX.tendsto_measure_mul_sqrt_lt_sum_sub hid hv u).eventually_const_lt
    ((ENNReal.ofReal_lt_iff_lt_toReal hq0 (measure_ne_top _ _)).2 hq)
  filter_upwards [hL.eventually hlim] with k hk
  simp only [hm, mul_zero, sub_zero] at hk
  rw [norm_of_nonneg (by positivity), ← ENNReal.toReal_ofReal (pow_nonneg hq0 _),
    ENNReal.ofReal_pow hq0]
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((pow_le_pow_left hk.le _).trans
    (hX.measure_lt_sum_range_pow_le hid (L k) _ (hM k)))

/-- For i.i.d. variables of mean `0` and variance `v ≠ 0`, let the stage `k` consist of `M k` blocks
of `L k` terms after the first `N k` terms. If the ratios `N k / L k` are summable,
`q < P(N(0, v) > u)` and `∑ k, q ^ M k = ∞`, then almost surely the sum of the variables up to the
end of the stage `k` exceeds `M k * (u √(L k)) - √(L k)` for infinitely many `k`. -/
private lemma ae_frequently_lt_sum_stage (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hv : Var[X 0; P] ≠ 0) (hm : P[X 0] = 0)
    {N M L : ℕ → ℕ} (hN : ∀ k, N k + M k * L k ≤ N (k + 1)) (hM : ∀ k, M k ≠ 0)
    (hL : Tendsto L atTop atTop) (hNL : Summable fun k ↦ (N k / L k : ℝ)) {u q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < (gaussianReal 0 Var[X 0; P].toNNReal).real (Ioi u))
    (hqM : ¬ Summable fun k ↦ q ^ M k) :
    ∀ᵐ ω ∂P, ∃ᶠ k in atTop,
      M k * (u * √(L k)) - √(L k) < ∑ i ∈ Finset.range (N k + M k * L k), X i ω := by
  have := hX.isProbabilityMeasure
  have hmX (i : ℕ) : AEMeasurable (X i) P := (hid i).aemeasurable_fst
  set S : ℕ → Finset ℕ := fun k ↦ Finset.Ico (N k) (N k + M k * L k)
  have hS : Pairwise (Function.onFun Disjoint S) := by
    have hmono : Monotone N := monotone_nat_of_le_succ fun k ↦ (Nat.le_add_right _ _).trans (hN k)
    refine fun j k hjk ↦ (Finset.disjoint_coe.1 ?_).mono (Finset.Ico_subset_Ico_right (hN j))
      (Finset.Ico_subset_Ico_right (hN k))
    simpa using hmono.pairwise_disjoint_on_Ico_succ hjk
  have hsum : ∑' k, P ((fun ω ↦ ∑ i ∈ S k, X i ω) ⁻¹' Ioi (M k * (u * √(L k)))) = ∞ := by
    rw [← tsum_measure_stage_eq_top hX hid hv hm hM hL hq0 hq hqM]
    exact tsum_congr fun k ↦
      (hX.identDistrib_finsetSum_of_card_eq hid (by simp [S])).measure_mem_eq measurableSet_Ioi
  -- the sum of the terms before the stage `k`, divided by `√(L k)`, tends to `0`
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_variance_ne_zero (hmX 0).aestronglyMeasurable hv
  have hstart := ae_tendsto_inv_mul_sum_sub_of_summable_variance (s := fun k ↦ Finset.range (N k))
    (b := fun k ↦ √(L k)) (fun i ↦ (hid i).memLp_iff.2 hL2) (fun i j hij ↦ hX.indepFun hij) (by
      simpa [(hid _).variance_eq, mul_div_right_comm] using hNL.mul_right Var[X 0; P])
  filter_upwards [(hX.iIndepFun_finsetSum₀ hS hmX).ae_frequently_mem_of_tsum_eq_top
      (fun k ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ hmX i) (fun _ ↦ measurableSet_Ioi) hsum,
    hstart] with ω hω1 hω2
  refine (hω1.and_eventually ((hω2.eventually (lt_mem_nhds neg_one_lt_zero)).and
    (hL.eventually_gt_atTop 0))).mono fun k ⟨h1, h2, hLk⟩ ↦ ?_
  have hs : 0 < √(L k : ℝ) := by positivity
  simp only [(hid _).integral_eq, hm, sub_zero] at h2
  rw [inv_mul_eq_div, lt_div_iff₀ hs] at h2
  rw [mem_Ioi] at h1
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (N k) (M k * L k))]
  linarith

/-! ### The lower half -/

/-- The lower half of the law of the iterated logarithm for centered variables of nonzero variance
and a positive constant `c`. -/
private lemma ae_frequently_lt_sum_of_integral_eq_zero (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hm : P[X 0] = 0) {c : ℝ} (hc0 : 0 < c)
    (hc : c < √Var[X 0; P]) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, c * √(2 * n * log (log n)) < ∑ i ∈ Finset.range n, X i ω := by
  have hv : 0 < Var[X 0; P] := sqrt_pos.1 (hc0.trans hc)
  obtain ⟨c₂, hc₂, hc₂σ⟩ := exists_between hc
  have hc₂0 : 0 < c₂ := hc0.trans hc₂
  -- a level `u` with `exp (-u² / (2 c₂²)) < P(N(0, v) > u)`
  have ha : 1 / (2 * (Var[X 0; P].toNNReal : ℝ)) < 1 / (2 * c₂ ^ 2) := by
    rw [coe_toNNReal _ hv.le]
    gcongr
    exact (lt_sqrt hc₂0.le).1 hc₂σ
  obtain ⟨u, hu, hu0⟩ :=
    ((LMLExplore.eventually_exp_neg_mul_sq_lt_measureReal_Ioi_gaussianReal 0
      (toNNReal_pos.2 hv).ne' ha).and (eventually_gt_atTop 0)).exists
  set D := 2 * c₂ ^ 2 / u ^ 2 with hD
  have hdiv := not_summable_exp_pow_blockNum (D := D) (r := 1 / (2 * c₂ ^ 2) * u ^ 2)
    (by positivity) (by positivity) (by rw [hD]; field_simp)
  have hend : Tendsto (fun k ↦ stageStart k + blockNum D k * blockLen k) atTop atTop :=
    tendsto_atTop_mono (blockLen_le_add D) tendsto_blockLen
  have hbound := eventually_boundary_le hc0 hc₂ hu0 (D := D) (by rw [hD]; field_simp)
  filter_upwards [ae_frequently_lt_sum_stage hX hid hv.ne' hm (stageStart_add_le D)
    (fun k ↦ (blockNum_pos D k).ne') tendsto_blockLen summable_stageStart_div (exp_pos _).le hu
    hdiv] with ω hω
  refine hend.frequently ((hω.and_eventually hbound).mono ?_)
  rintro k ⟨h1, h2⟩
  linarith

/-- `√(2 n log log n)` is positive for a large `n`. -/
private lemma eventually_sqrt_log_log_pos : ∀ᶠ n : ℕ in atTop, 0 < √(2 * n * log (log n)) := by
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
  simp only [Function.comp_apply] at hn
  positivity

/-- **The law of the iterated logarithm, lower half** [HW41]. Let the real random variables `X i` be
independent, identically distributed and square integrable, of standard deviation `σ`. For every
real `c < σ`, almost surely, `c √(2 n log log n) < ∑ i < n, (X i - E[X 0])` for infinitely
many `n`. -/
theorem iIndepFun.ae_frequently_mul_sqrt_log_log_lt_sum_sub (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P) {c : ℝ}
    (hc : c < √Var[X 0; P]) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      c * √(2 * n * log (log n)) < ∑ i ∈ Finset.range n, (X i ω - P[X 0]) := by
  have := hX.isProbabilityMeasure
  rcases (variance_nonneg (X 0) P).eq_or_lt with hv | hv
  · -- the variables are almost surely constant, and `c < 0`
    rw [← hv, sqrt_zero] at hc
    have h (i : ℕ) : ∀ᵐ ω ∂P, X i ω = P[X 0] := by
      rw [← (hid i).integral_eq]
      exact ae_eq_integral_of_variance_eq_zero ((hid i).memLp_iff.2 hL2)
        ((hid i).variance_eq.trans hv.symm)
    filter_upwards [ae_all_iff.2 h] with ω hω
    refine (eventually_sqrt_log_log_pos.mono fun n hn ↦ ?_).frequently
    simpa [hω] using mul_neg_of_neg_of_pos hc hn
  · -- the centered variables, and a positive constant `c'` between `c` and the standard deviation
    obtain ⟨c', hc', hc'σ⟩ := exists_between (max_lt hc (sqrt_pos.2 hv))
    have hsub : Measurable fun x : ℝ ↦ x - P[X 0] := by fun_prop
    have hvar : Var[fun ω ↦ X 0 ω - P[X 0]; P] = Var[X 0; P] :=
      variance_sub_const hL2.aestronglyMeasurable _
    filter_upwards [ae_frequently_lt_sum_of_integral_eq_zero (hX.comp (fun _ x ↦ x - P[X 0])
      fun _ ↦ hsub) (fun i ↦ (hid i).comp hsub)
      (by simp [integral_sub (hL2.integrable one_le_two)])
      ((le_max_right _ _).trans_lt hc') (hc'σ.trans_eq (by rw [Function.comp_def, hvar]))] with ω hω
    refine hω.mono fun n hn ↦ lt_of_le_of_lt ?_ hn
    gcongr
    exact (le_max_left _ _).trans hc'.le

/-! ### The law of the iterated logarithm -/

/-- **The law of the iterated logarithm** of Hartman and Wintner [HW41]. Let the real random
variables `X i` be independent, identically distributed and square integrable, of standard deviation
`σ`. Almost surely, the upper limit in `EReal` of `(∑ i < n, (X i - E[X 0])) / √(2 n log log n)` is
`σ`. -/
theorem iIndepFun.ae_limsup_sum_div_sqrt_eq (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      (((∑ i ∈ Finset.range n, (X i ω - P[X 0])) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop =
        (√Var[X 0; P] : ℝ) := by
  have := hX.isProbabilityMeasure
  -- the upper half, for the centered variables
  have hsub : Measurable fun x : ℝ ↦ x - P[X 0] := by fun_prop
  have hupper := TauCeti.Probability.ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib
    (fun i ↦ (hid i).comp hsub) (hL2.sub (memLp_const _))
    (by simp [integral_sub (hL2.integrable one_le_two)]) (hX.comp (fun _ x ↦ x - P[X 0])
      fun _ ↦ hsub)
  simp only [Function.comp_apply, ← variance_eq_integral (hid 0).aemeasurable_fst] at hupper
  -- the lower half, for all the rational constants at once
  have hlower : ∀ᵐ ω ∂P, ∀ c : ℚ, (c : ℝ) < √Var[X 0; P] → ∃ᶠ n : ℕ in atTop,
      c * √(2 * n * log (log n)) < ∑ i ∈ Finset.range n, (X i ω - P[X 0]) :=
    ae_all_iff.2 fun c ↦ eventually_imp_distrib_left.2 fun hc ↦
      hX.ae_frequently_mul_sqrt_log_log_lt_sum_sub hid hL2 hc
  filter_upwards [hupper, hlower] with ω hω hω'
  refine le_antisymm hω (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)
  obtain ⟨c, hbc, hc⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
  refine hbc.le.trans (le_limsup_of_frequently_le ?_)
  refine ((hω' c (EReal.coe_lt_coe_iff.1 hc)).and_eventually eventually_sqrt_log_log_pos).mono ?_
  rintro n ⟨hn, hn0⟩
  exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ hn0).2 hn.le)

/-- **The law of the iterated logarithm** [HW41], for the lower limit. Let the real random variables
`X i` be independent, identically distributed and square integrable, of standard deviation `σ`.
Almost surely, the lower limit in `EReal` of `(∑ i < n, (X i - E[X 0])) / √(2 n log log n)` is
`-σ`. -/
theorem iIndepFun.ae_liminf_sum_div_sqrt_eq (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, liminf (fun n : ℕ ↦
      (((∑ i ∈ Finset.range n, (X i ω - P[X 0])) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop =
        (-√Var[X 0; P] : ℝ) := by
  filter_upwards [(hX.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg).ae_limsup_sum_div_sqrt_eq
    (fun i ↦ (hid i).comp measurable_neg) hL2.neg] with ω hω
  have h (n : ℕ) : ∑ i ∈ Finset.range n, (-X i ω - ∫ ω, -X 0 ω ∂P) =
      -∑ i ∈ Finset.range n, (X i ω - P[X 0]) := by
    simp [integral_neg, neg_add_eq_sub]
  rw [EReal.coe_neg, ← neg_eq_iff_eq_neg, ← EReal.limsup_neg]
  simpa only [Function.comp_def, h, neg_div, EReal.coe_neg, variance_fun_neg, Pi.neg_def] using hω

/-- **The law of the iterated logarithm, upper half** [HW41]. Let the real random variables `X i` be
independent, identically distributed and square integrable, of standard deviation `σ`. For every
real `c > σ`, almost surely, `∑ i < n, (X i - E[X 0]) < c √(2 n log log n)` for all large `n`. -/
theorem iIndepFun.ae_eventually_sum_sub_lt_mul_sqrt_log_log (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P) {c : ℝ}
    (hc : √Var[X 0; P] < c) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ Finset.range n, (X i ω - P[X 0]) < c * √(2 * n * log (log n)) := by
  filter_upwards [hX.ae_limsup_sum_div_sqrt_eq hid hL2] with ω hω
  filter_upwards [eventually_lt_of_limsup_lt (hω.trans_lt (EReal.coe_lt_coe_iff.2 hc)),
    eventually_sqrt_log_log_pos] with n hn hn0
  exact (div_lt_iff₀ hn0).1 (EReal.coe_lt_coe_iff.1 hn)

end ProbabilityTheory
