/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Log.SubLogInv
public import LMLExplore.SequentialLearning.RateFunctionDeviation
import LMLExplore.Analysis.PSeries

/-!
# Self-normalized deviations of the empirical means along a run, up to a horizon

Let the rewards of each arm `a` of the stochastic environment `Environment.bandit ν` be integrable,
with Cramér rate function `I_a = rateFunction id (ν a)`. After `N_a(t)` pulls with empirical mean
`μ̂_a(t)`, the statistic `N_a(t) I_a(μ̂_a(t))` measures how far `μ̂_a(t)` lies from the mean of `a`.
This file bounds the probability that this statistic exceeds a level `x > 0` at some round
`t ≤ n`, along a run of any algorithm, by `2 e (x log n + 1) exp (-x)`. The bound grows only
logarithmically with the horizon `n`, and needs no union bound over the numbers of pulls: in LML's
i.i.d. reward stream model, the self-normalized deviation inequality of Garivier and Cappé
[GC11, Theorem 10] (`ProbabilityTheory.iIndepFun.measure_exists_gt_and_le_mul_rateFunction_le` and
its lower-tail form) bounds each side of the mean by `e ⌈x log n⌉ exp (-x)` for all the numbers of
rewards `s ≤ n` at once, and the transfer of `SequentialLearning/SumRewards.lean` turns the bound
in the stream into a bound along the run, since an arm has at most `n` pulls before round `n`.
This is [DKM19, Lemma 5], there for arms in a canonical one-parameter exponential family.

The level `x_n = h⁻¹((1 + c) log n)`, with `h(u) = u - log u` and `h⁻¹ = Real.subLogInv`, makes
the bound summable over the horizons: from `x_n - log x_n ≥ (1 + c) log n` and `x_n ≥ 1`,
`(x_n log n + 1) exp (-x_n) ≤ (log n + 1) / n ^ (1 + c)`. For a finite set `S` of `k` arms, the
probability that some arm of `S` has `x_n ≤ N_a(t) I_a(μ̂_a(t))` at some round `t ≤ n` is
therefore at most `2 e k (log n + 1) / n ^ (1 + c)`, and these probabilities sum over `n` to at
most `2 e k (2 + 1 / c + 1 / c²)`. These are the concentration events `E_n` of the analysis of the
pure exploration algorithms of [DKM19] (Appendix B.2, Lemma 6): the sum of the probabilities of
their complements is the second term of the non-asymptotic sample-complexity bound
`𝔼[τ] ≤ T₀ + ∑_n P(E_nᶜ)` of the generalized likelihood ratio stopping rule
(`LMLExplore.Identification.IdentTask.expectedStoppingTime_glrt_le_add_tsum`). [DKM19, Lemma 6]
states the constant `2 e k / c²`, from a comparison of the sum with an integral and without the
`+ 1` of the ceiling of [GC11, Theorem 10]; the constant here comes from the explicit bounds
`∑ log n / n ^ p ≤ 1 + 1 / (p - 1) ^ 2` and `∑ 1 / n ^ p ≤ 1 + 1 / (p - 1)` of
`LMLExplore/Analysis/PSeries.lean`.

For rewards dominated by exponential families, the rate function of each arm is at least the
extended divergence `dbar_a(·, μ_a)` of its family, so the same bounds hold for the generalized
likelihood ratio statistic `N_a(t) dbar_a(μ̂_a(t), μ_a)`, which is the form of [DKM19]; these
forms are in `SequentialLearning/ExpFamilyDeviation.lean`.

Magureanu, Combes and Proutière [MCP14, Theorem 2] bound the deviations of several arms at once,
on one side of their means. Write `I_a⁻(y) = I_a(y) 𝟙{y < μ_a}` for the rate function of the arm
`a` below its mean `μ_a`. For a finite set `S` of arms and `δ ≥ #S + 1`, the probability that
`δ ≤ ∑ a ∈ S, N_a(t) I_a⁻(μ̂_a(t))` at some round `t < n` is at most
`exp (#S + 1) (⌈δ log n⌉₊ δ / #S) ^ #S exp (-δ)`, and the same holds above the means. The proof
peels the number of rewards of each arm along a geometric grid of ratio `c = δ / (δ - 1)`. On the
slice `c ^ k ≤ s < c ^ (k + 1)`, the statistic `s I_a⁻(μ̂_s) / c` is at most `c ^ k I_a⁻(μ̂_s)`,
which has an exponential tail by the Chernoff bound on a slice
(`ProbabilityTheory.iIndepFun.measure_exists_le_and_lt_and_lt_rateFunction_le`). In the stream
model the arms are independent, so on each of the `D ^ #S` cells of slices, with
`D = ⌊log n / log c⌋₊ + 1 ≤ ⌈δ log n⌉₊`, the Chernoff bound for sums of variables with exponential
tails (`LMLExplore.measure_exists_card_mul_add_le_sum_le`) bounds the deviation by
`((δ - 1) / #S) ^ #S exp (#S + 1 - δ)`, and a union bound over the cells gives the result. This is
the argument of [MCP14], stated there for Bernoulli rewards at one round `n`; here the rewards are
any integrable rewards, the deviation is measured by their rate functions, and the bound holds at
all the rounds `t < n` at once.

## Main statements

* `LMLExplore.streamMeasure_exists_le_mul_rateFunction_le`: in the reward stream model, the
  probability that `x ≤ s I_a(μ̂_s)` for some number `s ≤ n` of rewards is at most
  `2 e (x log n + 1) exp (-x)`.
* `LMLExplore.measure_exists_le_pullCount_mul_rateFunction_le` [DKM19, Lemma 5]: along a run of
  any algorithm, the probability that `x ≤ N_a(t) I_a(μ̂_a(t))` at some round `t ≤ n` is at most
  `2 e (x log n + 1) exp (-x)`.
* `LMLExplore.measure_exists_mem_exists_le_pullCount_mul_rateFunction_le`: the same for some arm
  of a set `S`, with the factor `#S`.
* `LMLExplore.measure_exists_mem_exists_subLogInv_le_pullCount_mul_rateFunction_le`
  [DKM19, Lemma 6]: at the level `h⁻¹((1 + c) log n)`, the bound
  `2 e #S (log n / n ^ (1 + c) + 1 / n ^ (1 + c))`.
* `LMLExplore.tsum_measure_exists_mem_exists_subLogInv_le_pullCount_mul_rateFunction_le`
  [DKM19, Lemma 6]: these probabilities sum to at most `2 e #S (2 + 1 / c + 1 / c²)`.
* `LMLExplore.streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_Iio_rateFunction_le`,
  `LMLExplore.streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_Ioi_rateFunction_le`
  [MCP14, Theorem 2]: in the reward stream model, for `δ ≥ #S + 1`, the probability that
  `δ ≤ ∑ a ∈ S, s a I_a(μ̂_{a, s a})`, the rate functions restricted below (above) the means, for
  some numbers of rewards `s a < n` is at most `exp (#S + 1) (⌈δ log n⌉₊ δ / #S) ^ #S exp (-δ)`.
* `LMLExplore.measure_exists_lt_and_le_sum_pullCount_mul_indicator_Iio_rateFunction_le`,
  `LMLExplore.measure_exists_lt_and_le_sum_pullCount_mul_indicator_Ioi_rateFunction_le`
  [MCP14, Theorem 2]: the same bound along a run of any algorithm, for
  `δ ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t))` at some round `t < n`.

## References

* [GC11] A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and
  beyond*, COLT 2011, Theorem 10.
* [DKM19] R. Degenne, W. M. Koolen and P. Ménard, *Non-asymptotic pure exploration by solving
  games*, NeurIPS 2019, Appendix B (Lemmas 5 and 6), arXiv:1906.10431.
* [MCP14] S. Magureanu, R. Combes and A. Proutière, *Lipschitz bandits: regret lower bounds and
  optimal algorithms*, COLT 2014, arXiv:1405.4758, Theorem 2 (for Bernoulli rewards).
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Learning Bandits

open scoped ENNReal

namespace LMLExplore

variable {α : Type*} [MeasurableSpace α] [Countable α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {x : ℝ}

/-! ### The reward stream model -/

/-- **Self-normalized deviations of one arm up to a horizon, in the stream model**
[GC11, Theorem 10]. If the rewards of the arm `a` are integrable, with rate function `I_a`, then
for `x > 0` and every horizon `n`, the probability that `x ≤ s I_a(μ̂_s)` for some number `s ≤ n`
of rewards, where `μ̂_s = (∑ i < s, X_i) / s`, is at most `2 e (x log n + 1) exp (-x)`. -/
theorem streamMeasure_exists_le_mul_rateFunction_le {a : α} (hν : Integrable id (ν a))
    (hx : 0 < x) (n : ℕ) :
    streamMeasure ν {ω | ∃ s ≤ n, ENNReal.ofReal x ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤
      ENNReal.ofReal (2 * exp 1 * (x * log n + 1) * exp (-x)) := by
  -- no deviation is possible with no reward
  have h_zero : ¬ ENNReal.ofReal x ≤ ((0 : ℕ) : ENNReal) * rateFunction id (ν a) 0 := by
    simpa using hx
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- with at most one reward, the Cramér–Chernoff bound for one reward applies
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((streamMeasure_le_mul_rateFunction_le hν 1 x).trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨s, hs, hle⟩ := hω
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · exact absurd (by simpa using hle) h_zero
      · exact hle
    · have h_log : log n = 0 := by interval_cases n <;> simp
      rw [h_log, mul_zero, zero_add, mul_one]
      gcongr
      exact le_mul_of_one_le_right zero_le_two (one_le_exp zero_le_one)
  -- for `n ≥ 2`, each side of the mean has the bound of [GC11, Theorem 10]
  have h_indep := iIndepFun_eval_streamMeasure'' ν a
  have hZ (i : ℕ) := (identDistrib_eval_eval_id_streamMeasure ν i a).mgfDominatedOn (Λ := Set.univ)
  have h_up := h_indep.measure_exists_gt_and_le_mul_rateFunction_le (fun i ↦ by fun_prop)
    (fun i ↦ (hZ i).mono (Set.subset_univ _)) hν hx hn
  have h_low := h_indep.measure_exists_lt_and_le_mul_rateFunction_le (fun i ↦ by fun_prop)
    (fun i ↦ (hZ i).mono (Set.subset_univ _)) hν hx hn
  refine le_trans (measure_mono fun ω hω ↦ ?_)
    ((measure_union_le _ _).trans ((add_le_add h_up h_low).trans ?_))
  · obtain ⟨s, hs, hle⟩ := hω
    have hs1 : 1 ≤ s := by
      by_contra! h0
      obtain rfl : s = 0 := by omega
      exact h_zero (by simpa using hle)
    -- the rate function vanishes at the mean
    rcases lt_trichotomy (ν a)[id] ((∑ i ∈ range s, ω i a) / s) with h | h | h
    · exact Or.inl ⟨s, hs1, hs, h, hle⟩
    · rw [← h, rateFunction_integral hν, mul_zero] at hle
      exact absurd (by simpa using hle) h_zero
    · exact Or.inr ⟨s, hs1, hs, h, hle⟩
  · have h_ceil := Nat.ceil_lt_add_one (mul_nonneg hx.le (log_natCast_nonneg n))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ exp 1 * exp (-x) := by positivity
    nlinarith

/-! ### Joint deviations of several arms on one side of their means -/

omit [Countable α] in
/-- **Joint deviations of the arms on one side of their means, on one cell of slices**, in the
reward stream model, for the arms of a finite set `S`. Let `B a` be measurable sets of means and
`I_a` the rate function of the arm `a`, restricted to `B a` (zero outside), and suppose that, for
each arm `a ∈ S`, `P(∃ s ≥ b, μ̂_s ∈ B a, r < I_a(μ̂_s)) ≤ exp (-(b r))` for all `b > 0` and
`r ≥ 0`. Then for a ratio `c > 1`, slice indices `e : α → ℕ` and `x ≥ #S`, the probability that
`c x ≤ ∑ a ∈ S, s a I_a(μ̂_{s a})` for some numbers of rewards `s` with
`c ^ e a ≤ s a < c ^ (e a + 1)` (the terms of the other arms counting zero) is at most
`(x / #S) ^ #S exp (#S - x)`. -/
private lemma streamMeasure_exists_mul_le_sum_ite_mul_indicator_rateFunction_le
    (S : Finset α) (hν : ∀ a ∈ S, Integrable id (ν a)) {B : α → Set ℝ}
    (hB : ∀ a, MeasurableSet (B a))
    (h_slice : ∀ a ∈ S, ∀ b r : ℝ, 0 < b → 0 ≤ r → streamMeasure ν {ω | ∃ s : ℕ, b ≤ s ∧
      (∑ i ∈ range s, ω i a) / s ∈ B a ∧
        ENNReal.ofReal r < rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤
        ENNReal.ofReal (exp (-(b * r))))
    {c : ℝ} (hc : 1 < c) (e : α → ℕ) {x : ℝ} (hx : #S ≤ x) :
    streamMeasure ν {ω | ∃ s : α → ℕ, ENNReal.ofReal (c * x) ≤
        ∑ a ∈ S, if c ^ e a ≤ s a ∧ (s a : ℝ) < c ^ (e a + 1) then
          s a * (B a).indicator (rateFunction id (ν a)) ((∑ i ∈ range (s a), ω i a) / s a)
        else 0} ≤
      ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := by
  have hc0 : 0 < c := one_pos.trans hc
  -- the statistic of the arm `a` on its slice, zero elsewhere
  set F : α → (ℕ → ℝ) → ℕ → ℝ≥0∞ := fun a f s ↦
    if c ^ e a ≤ s ∧ (s : ℝ) < c ^ (e a + 1) then
      s * (B a).indicator (rateFunction id (ν a)) ((∑ i ∈ range s, f i) / s)
    else 0
    with hF
  have h := streamMeasure_exists_mul_card_mul_add_le_sum_of (ν := ν) S (F := F)
    (g := fun _ ↦ 0) (fun a s ↦ ?_) (fun a ha ↦ ?_) hc0 0 x (fun a ha y hy ↦ ?_)
    fun T hT hTm hTS ↦ by
      simpa only [Fintype.card_coe] using measure_exists_card_mul_add_le_sum_le hT hTm
        monotone_const hTS (x := x) (by rwa [Fintype.card_coe])
  · simpa only [mul_zero, add_zero, zero_add] using h
  · -- the statistics are measurable functions of the rewards
    simp only [hF]
    split_ifs
    · exact measurable_const.mul ((((lowerSemicontinuous_rateFunction _ _).measurable).indicator
        (hB a)).comp (by fun_prop))
    · exact measurable_const
  · -- the statistics are almost surely finite, as `s I_a(μ̂_s)` is
    refine measure_mono_null (fun ω hω ↦ ?_)
      (streamMeasure_exists_mul_rateFunction_eq_top (hν a ha))
    obtain ⟨s, hs⟩ := hω
    refine ⟨s, ?_⟩
    simp only [hF] at hs
    split_ifs at hs
    · exact top_unique (hs ▸ mul_le_mul_right (Set.indicator_le_self _ _ _) _)
    · exact absurd hs ENNReal.zero_ne_top
  · -- on its slice, the statistic of the arm `a` has an exponential tail
    rcases hy.eq_or_lt with rfl | hy
    · simpa using prob_le_one
    have hb : 0 < c ^ e a := pow_pos hc0 _
    refine le_trans (measure_mono fun ω hω ↦ ?_)
      ((h_slice a ha (c ^ e a) (y / c ^ e a) hb (by positivity)).trans_eq ?_)
    · obtain ⟨s, hs⟩ := hω
      refine ⟨s, ?_⟩
      simp only [zero_add, sub_zero, hF] at hs
      split_ifs at hs with h_slice_s
      · -- `c y ≤ s I_a(μ̂_s)` with `s < c ^ (e a + 1)` forces `y / c ^ e a < I_a(μ̂_s)`
        obtain ⟨hlo, hhi⟩ := h_slice_s
        refine ⟨hlo, ?_⟩
        have h_le : ENNReal.ofReal (c * y) ≤ ENNReal.ofReal s *
            (B a).indicator (rateFunction id (ν a)) ((∑ i ∈ range s, ω i a) / s) := by
          rw [ENNReal.ofReal_natCast]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
          rwa [le_div_iff₀ hc0, mul_comm] at hs
        have h_lt := ENNReal.ofReal_div_lt_of_ofReal_le_ofReal_mul (Nat.cast_nonneg s)
          (by positivity) hhi h_le
        rw [pow_succ, mul_comm _ c, mul_div_mul_left _ _ hc0.ne'] at h_lt
        -- the rate function is restricted to `B a`
        have h_mem := Set.mem_of_indicator_ne_zero (zero_le.trans_lt h_lt).ne'
        exact ⟨h_mem, by rwa [Set.indicator_of_mem h_mem] at h_lt⟩
      · simp only [ENNReal.toReal_zero, zero_div] at hs
        linarith
    · rw [mul_div_cancel₀ _ hb.ne']

omit [Countable α] in
/-- **Peeled joint deviations of the arms on one side of their means, up to a horizon**, in the
reward stream model, for the arms of a finite set `S`. Let `B a` be measurable sets of means and
`I_a` the rate function of the arm `a`, restricted to `B a` (zero outside), and suppose that, for
each arm `a ∈ S`, `P(∃ s ≥ b, μ̂_s ∈ B a, r < I_a(μ̂_s)) ≤ exp (-(b r))` for all `b > 0` and
`r ≥ 0`. Then for a ratio `c > 1`, `x ≥ #S` and every horizon `n`, the probability that
`c x ≤ ∑ a ∈ S, s a I_a(μ̂_{s a})` for some numbers of rewards `s a < n` is at most
`(⌊log n / log c⌋₊ + 1) ^ #S (x / #S) ^ #S exp (#S - x)`. -/
private lemma streamMeasure_exists_forall_lt_and_mul_le_sum_mul_indicator_rateFunction_le
    (S : Finset α) (hν : ∀ a ∈ S, Integrable id (ν a)) {B : α → Set ℝ}
    (hB : ∀ a, MeasurableSet (B a))
    (h_slice : ∀ a ∈ S, ∀ b r : ℝ, 0 < b → 0 ≤ r → streamMeasure ν {ω | ∃ s : ℕ, b ≤ s ∧
      (∑ i ∈ range s, ω i a) / s ∈ B a ∧
        ENNReal.ofReal r < rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤
        ENNReal.ofReal (exp (-(b * r))))
    {c : ℝ} (hc : 1 < c) {x : ℝ} (hx : #S ≤ x) (n : ℕ) :
    streamMeasure ν {ω | ∃ s : α → ℕ, (∀ a ∈ S, s a < n) ∧ ENNReal.ofReal (c * x) ≤
        ∑ a ∈ S, s a * (B a).indicator (rateFunction id (ν a))
          ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ((⌊log n / log c⌋₊ + 1) ^ #S : ℕ) * ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := by
  classical
  have hc0 : 0 < c := one_pos.trans hc
  set D := ⌊log n / log c⌋₊ + 1 with hD
  -- the slice indices `k a` of the arms of `S`, extended by `0` outside `S`, and the event of
  -- the cell `k`
  let idx (k : S → ℕ) (a : α) : ℕ := if h : a ∈ S then k ⟨a, h⟩ else 0
  let E (k : S → ℕ) : Set (ℕ → α → ℝ) := {ω | ∃ s : α → ℕ, ENNReal.ofReal (c * x) ≤
    ∑ a ∈ S, if c ^ idx k a ≤ s a ∧ (s a : ℝ) < c ^ (idx k a + 1) then
      s a * (B a).indicator (rateFunction id (ν a)) ((∑ i ∈ range (s a), ω i a) / s a) else 0}
  -- Step 1: the event is covered by the events of the `D ^ #S` cells of slice indices below `D`
  have h_cover : {ω : ℕ → α → ℝ | ∃ s : α → ℕ, (∀ a ∈ S, s a < n) ∧ ENNReal.ofReal (c * x) ≤
      ∑ a ∈ S, s a * (B a).indicator (rateFunction id (ν a))
        ((∑ i ∈ range (s a), ω i a) / s a)} ⊆ ⋃ k ∈ Fintype.piFinset fun _ : S ↦ range D, E k := by
    rintro ω ⟨s, hsn, hω⟩
    have h_idx (a : S) : ∃ k < D, 1 ≤ s a → c ^ k ≤ s a ∧ (s a : ℝ) < c ^ (k + 1) := by
      by_cases hs : 1 ≤ s a
      · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (Nat.one_le_cast.2 hs) hc
        refine ⟨k, ?_, fun _ ↦ ⟨hk, hk'⟩⟩
        -- the slices meeting `s a < n` are those with `c ^ k ≤ n`
        rw [hD, Nat.lt_succ_iff]
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (log_pos hc), ← log_pow]
        exact log_le_log (pow_pos hc0 k) (hk.trans (Nat.cast_le.2 (hsn a a.property).le))
      · exact ⟨0, Nat.succ_pos _, fun h ↦ absurd h hs⟩
    choose k hkD hk using h_idx
    refine Set.mem_biUnion (x := k) (Fintype.mem_piFinset.2 fun a ↦ mem_range.2 (hkD a))
      ⟨s, hω.trans_eq (sum_congr rfl fun a ha ↦ ?_)⟩
    have h_idx : idx k a = k ⟨a, ha⟩ := by simp [idx, ha]
    rcases Nat.eq_zero_or_pos (s a) with h0 | hpos
    · simp [h0]
    · simp only [h_idx, hk ⟨a, ha⟩ hpos, and_self, ↓reduceIte]
  -- Step 2: a union bound over the cells, each bounded by
  -- `streamMeasure_exists_mul_le_sum_ite_mul_indicator_rateFunction_le`
  calc _ ≤ _ := measure_mono h_cover
  _ ≤ ∑ k ∈ Fintype.piFinset fun _ : S ↦ range D, streamMeasure ν (E k) :=
    measure_biUnion_finset_le _ _
  _ ≤ ∑ k ∈ Fintype.piFinset fun _ : S ↦ range D,
        ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := sum_le_sum fun k _ ↦
    streamMeasure_exists_mul_le_sum_ite_mul_indicator_rateFunction_le S hν hB h_slice hc
      (idx k) hx
  _ = ((D ^ #S : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := by
    rw [sum_const, Fintype.card_piFinset, nsmul_eq_mul]
    simp

/-- For `δ > 1` and `n ≥ 2`, the number `⌊log n / log c⌋₊ + 1` of slices of ratio
`c = δ / (δ - 1)` is at most `⌈δ log n⌉₊`, as `log c > 1 / δ`. -/
private lemma floor_log_div_log_div_sub_one_add_one_le_ceil {δ : ℝ} (hδ : 1 < δ) {n : ℕ}
    (hn : 2 ≤ n) :
    ⌊log n / log (δ / (δ - 1))⌋₊ + 1 ≤ ⌈δ * log n⌉₊ := by
  have hδ0 : 0 < δ := one_pos.trans hδ
  have hδ1 : 0 < δ - 1 := sub_pos.2 hδ
  -- `log (δ / (δ - 1)) = -log (1 - 1 / δ) > 1 / δ`
  have h_logc : 1 / δ < log (δ / (δ - 1)) := by
    have h_ne : (δ - 1) / δ ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hδ0.ne']
      linarith
    have h := log_lt_sub_one_of_pos (div_pos hδ1 hδ0) h_ne
    have h_eq : (δ - 1) / δ - 1 = -(1 / δ) := by field_simp; ring
    rw [show δ / (δ - 1) = ((δ - 1) / δ)⁻¹ from (inv_div _ _).symm, log_inv]
    linarith
  have h_logc0 : 0 < log (δ / (δ - 1)) := (one_div_pos.2 hδ0).trans h_logc
  have h_logn : 0 < log n := log_pos (by exact_mod_cast hn)
  -- `log n / log c < δ log n`
  have h_lt : log n / log (δ / (δ - 1)) < δ * log n := by
    rw [div_lt_iff₀ h_logc0]
    have h1 : 1 < δ * log (δ / (δ - 1)) := by
      calc (1 : ℝ) = δ * (1 / δ) := by field_simp
      _ < δ * log (δ / (δ - 1)) := mul_lt_mul_of_pos_left h_logc hδ0
    nlinarith
  have h_floor := Nat.floor_le (div_nonneg h_logn.le h_logc0.le)
  have h_ceil := Nat.le_ceil (δ * log n)
  have h_cast : (⌊log n / log (δ / (δ - 1))⌋₊ : ℝ) < ⌈δ * log n⌉₊ := by linarith
  exact Nat.cast_lt.1 h_cast

omit [Countable α] in
/-- **Joint deviations of the arms on one side of their means, up to a horizon**, in the reward
stream model, for the arms of a finite set `S`, from the slice bounds of the rate functions `I_a`
restricted to measurable sets `B a`: the bound of [MCP14, Theorem 2] for every family of sets `B`
with these slice bounds. -/
private lemma streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_rateFunction_le_of
    (S : Finset α) (hν : ∀ a ∈ S, Integrable id (ν a)) {B : α → Set ℝ}
    (hB : ∀ a, MeasurableSet (B a))
    (h_slice : ∀ a ∈ S, ∀ b r : ℝ, 0 < b → 0 ≤ r → streamMeasure ν {ω | ∃ s : ℕ, b ≤ s ∧
      (∑ i ∈ range s, ω i a) / s ∈ B a ∧
        ENNReal.ofReal r < rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤
        ENNReal.ofReal (exp (-(b * r))))
    {δ : ℝ} (hδ : #S + 1 ≤ δ) (n : ℕ) :
    streamMeasure ν {ω | ∃ s : α → ℕ, (∀ a ∈ S, s a < n) ∧ ENNReal.ofReal δ ≤
        ∑ a ∈ S, s a * (B a).indicator (rateFunction id (ν a))
          ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ENNReal.ofReal (exp (#S + 1) * (⌈δ * log n⌉₊ * δ / #S) ^ #S * exp (-δ)) := by
  have hK : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  by_cases h_triv : S = ∅ ∨ n < 2
  · -- with no arm, or with no reward (`s a < n ≤ 1`), the sum is zero and the event is empty
    refine (measure_mono_null (fun ω hω ↦ ?_) measure_empty).trans_le zero_le
    obtain ⟨s, hsn, hω⟩ := hω
    have h0 : ∑ a ∈ S, (s a : ℝ≥0∞) * (B a).indicator (rateFunction id (ν a))
        ((∑ i ∈ range (s a), ω i a) / s a) = 0 := by
      rcases h_triv with rfl | hn
      · exact sum_empty
      · exact sum_eq_zero fun a ha ↦ by simp [show s a = 0 by have := hsn a ha; omega]
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hω
    linarith
  push Not at h_triv
  obtain ⟨hS, hn⟩ := h_triv
  have hK1 : (1 : ℝ) ≤ #S := Nat.one_le_cast.2 (card_pos.2 hS)
  have hδ1 : 0 < δ - 1 := by linarith
  set c := δ / (δ - 1) with hc_def
  have hc : 1 < c := (one_lt_div hδ1).2 (by linarith)
  have h := streamMeasure_exists_forall_lt_and_mul_le_sum_mul_indicator_rateFunction_le S hν hB
    h_slice hc (x := δ - 1) (by linarith) n
  rw [hc_def, div_mul_cancel₀ _ hδ1.ne'] at h
  refine h.trans ?_
  -- `D ^ K ((δ - 1) / K) ^ K exp (K - (δ - 1)) ≤ exp (K + 1) (⌈δ log n⌉₊ δ / K) ^ K exp (-δ)`
  have hD := floor_log_div_log_div_sub_one_add_one_le_ceil (by linarith : 1 < δ) hn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD' : ((⌊log n / log (δ / (δ - 1))⌋₊ + 1 : ℕ) : ℝ) ≤ ⌈δ * log n⌉₊ := Nat.cast_le.2 hD
  have h_exp : exp (#S - (δ - 1)) = exp (#S + 1) * exp (-δ) := by rw [← exp_add]; ring_nf
  have h_pow : ((⌊log n / log (δ / (δ - 1))⌋₊ + 1 : ℕ) : ℝ) ^ #S * ((δ - 1) / #S) ^ #S ≤
      (⌈δ * log n⌉₊ * δ / #S) ^ #S := by
    rw [← mul_pow, ← mul_div_assoc]
    refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hK) _
    exact mul_le_mul hD' (by linarith) hδ1.le (Nat.cast_nonneg _)
  push_cast at h_pow ⊢
  rw [h_exp]
  calc _ = (((⌊log n / log (δ / (δ - 1))⌋₊ : ℝ) + 1) ^ #S * ((δ - 1) / #S) ^ #S) *
        (exp (#S + 1) * exp (-δ)) := by ring
  _ ≤ (⌈δ * log n⌉₊ * δ / #S) ^ #S * (exp (#S + 1) * exp (-δ)) := by gcongr
  _ = _ := by ring

/-- **Joint self-normalized deviations below the means, up to a horizon** [MCP14, Theorem 2], in
the reward stream model, for the arms of a finite set `S`. If the rewards of each arm `a ∈ S` are
integrable, with mean `μ_a` and rate function `I_a`, then for `δ ≥ #S + 1` and every horizon `n`,
the probability that some numbers of rewards `s a < n` have
`δ ≤ ∑ a ∈ S, s a I_a(μ̂_{a, s a}) 𝟙{μ̂_{a, s a} < μ_a}`, where `μ̂_{a, s}` is the mean of the
first `s` rewards of `a`, is at most `exp (#S + 1) (⌈δ log n⌉₊ δ / #S) ^ #S exp (-δ)`. -/
theorem streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_Iio_rateFunction_le
    (S : Finset α) (hν : ∀ a ∈ S, Integrable id (ν a)) {δ : ℝ} (hδ : #S + 1 ≤ δ) (n : ℕ) :
    streamMeasure ν {ω | ∃ s : α → ℕ, (∀ a ∈ S, s a < n) ∧ ENNReal.ofReal δ ≤
        ∑ a ∈ S, s a * (Set.Iio (ν a)[id]).indicator (rateFunction id (ν a))
          ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ENNReal.ofReal (exp (#S + 1) * (⌈δ * log n⌉₊ * δ / #S) ^ #S * exp (-δ)) := by
  -- the rewards of the arm `a` are independent with the law `ν a`
  refine streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_rateFunction_le_of S hν
    (fun _ ↦ measurableSet_Iio) (fun a ha b r hb hr ↦ ?_) hδ n
  simpa only [Set.mem_Iio] using
    (iIndepFun_eval_streamMeasure'' ν a).measure_exists_le_and_lt_and_lt_rateFunction_le
      (fun i ↦ by fun_prop)
      (fun i ↦ (identDistrib_eval_eval_id_streamMeasure ν i a).mgfDominatedOn) (hν a ha) hb hr

/-- **Joint self-normalized deviations above the means, up to a horizon**, in the reward stream
model, for the arms of a finite set `S`: the bound of [MCP14, Theorem 2] above the means. If the
rewards of each arm `a ∈ S` are integrable, with mean `μ_a` and rate function `I_a`, then for
`δ ≥ #S + 1` and every horizon `n`, the probability that some numbers of rewards `s a < n` have
`δ ≤ ∑ a ∈ S, s a I_a(μ̂_{a, s a}) 𝟙{μ_a < μ̂_{a, s a}}`, where `μ̂_{a, s}` is the mean of the
first `s` rewards of `a`, is at most `exp (#S + 1) (⌈δ log n⌉₊ δ / #S) ^ #S exp (-δ)`. -/
theorem streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_Ioi_rateFunction_le
    (S : Finset α) (hν : ∀ a ∈ S, Integrable id (ν a)) {δ : ℝ} (hδ : #S + 1 ≤ δ) (n : ℕ) :
    streamMeasure ν {ω | ∃ s : α → ℕ, (∀ a ∈ S, s a < n) ∧ ENNReal.ofReal δ ≤
        ∑ a ∈ S, s a * (Set.Ioi (ν a)[id]).indicator (rateFunction id (ν a))
          ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ENNReal.ofReal (exp (#S + 1) * (⌈δ * log n⌉₊ * δ / #S) ^ #S * exp (-δ)) := by
  -- the rewards of the arm `a` are independent with the law `ν a`
  refine streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_rateFunction_le_of S hν
    (fun _ ↦ measurableSet_Ioi) (fun a ha b r hb hr ↦ ?_) hδ n
  simpa only [Set.mem_Ioi] using
    (iIndepFun_eval_streamMeasure'' ν a).measure_exists_le_and_gt_and_lt_rateFunction_le
      (fun i ↦ by fun_prop)
      (fun i ↦ (identDistrib_eval_eval_id_streamMeasure ν i a).mgfDominatedOn) (hν a ha) hb hr

/-! ### Runs of an algorithm -/

variable [DecidableEq α] [MeasurableSingletonClass α] {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {alg : Algorithm Unit α ℝ}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}

/-- **Self-normalized deviations of one arm along a run, up to a horizon** [DKM19, Lemma 5]. In a
run of any algorithm against `Environment.bandit ν`, if the rewards of the arm `a` are integrable,
with rate function `I_a`, then for `x > 0` and every horizon `n`, the probability that
`x ≤ N_a(t) I_a(μ̂_a(t))` at some round `t ≤ n` is at most `2 e (x log n + 1) exp (-x)`. -/
theorem measure_exists_le_pullCount_mul_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (a : α) (hν : Integrable id (ν a))
    (hx : 0 < x) (n : ℕ) :
    P {ω | ∃ t ≤ n, ENNReal.ofReal x ≤
        pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal (2 * exp 1 * (x * log n + 1) * exp (-x)) := by
  -- the arm has at most `n` pulls before round `n + 1`, so the event transfers to the stream
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_exists_lt_pullCount_sumRewards_le h a
    (n + 1) fun s y ↦ ENNReal.ofReal x ≤ s * rateFunction id (ν a) (y / s)).trans
    (le_trans (measure_mono fun ω hω ↦ ?_) (streamMeasure_exists_le_mul_rateFunction_le hν hx n)))
  · obtain ⟨t, ht, hle⟩ := hω
    exact ⟨t, Nat.lt_succ_of_le ht, by simpa only [empMean] using hle⟩
  · obtain ⟨s, hs, hle⟩ := hω
    exact ⟨s, Nat.lt_succ_iff.1 hs, hle⟩

/-- **Self-normalized deviations of the arms of a set along a run, up to a horizon.** In a run of
any algorithm against `Environment.bandit ν`, if the rewards of each arm `a ∈ S` are integrable,
with rate function `I_a`, then for `x > 0` and every horizon `n`, the probability that some arm
`a ∈ S` has `x ≤ N_a(t) I_a(μ̂_a(t))` at some round `t ≤ n` is at most
`2 e #S (x log n + 1) exp (-x)`. -/
theorem measure_exists_mem_exists_le_pullCount_mul_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) (hx : 0 < x) (n : ℕ) :
    P {ω | ∃ a ∈ S, ∃ t ≤ n, ENNReal.ofReal x ≤
        pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal (2 * exp 1 * #S * (x * log n + 1) * exp (-x)) := by
  have h_eq : {ω | ∃ a ∈ S, ∃ t ≤ n, ENNReal.ofReal x ≤
      pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} = ⋃ a ∈ S, {ω | ∃ t ≤ n,
        ENNReal.ofReal x ≤ pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} := by
    ext ω
    simp
  -- a union bound over the arms of `S`
  rw [h_eq]
  refine (measure_biUnion_finset_le S _).trans ?_
  refine (sum_le_sum fun a ha ↦
    measure_exists_le_pullCount_mul_rateFunction_le h a (hν a ha) hx n).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-- At the level `x = h⁻¹((1 + c) log n)`, with `h(u) = u - log u`, the factor
`(x log n + 1) exp (-x)` of the self-normalized deviation bounds is at most
`log n / n ^ (1 + c) + 1 / n ^ (1 + c)`. -/
private lemma mul_log_add_one_mul_exp_neg_subLogInv_le {c : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (subLogInv ((1 + c) * log n) * log n + 1) * exp (-subLogInv ((1 + c) * log n)) ≤
      log n / (n : ℝ) ^ (1 + c) + 1 / (n : ℝ) ^ (1 + c) := by
  set y := subLogInv ((1 + c) * log n)
  have hy1 : 1 ≤ y := one_le_subLogInv _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `y exp (-y) ≤ exp (-(1 + c) log n) = 1 / n ^ (1 + c)`
  have h_mul : y * exp (-y) ≤ 1 / (n : ℝ) ^ (1 + c) := by
    refine (subLogInv_mul_exp_neg_subLogInv_le _).trans_eq ?_
    rw [rpow_def_of_pos hn0, one_div, ← exp_neg, mul_comm (log _)]
  have h_exp : exp (-y) ≤ y * exp (-y) := le_mul_of_one_le_left (exp_pos _).le hy1
  have h_log := log_natCast_nonneg n
  calc (y * log n + 1) * exp (-y) = log n * (y * exp (-y)) + exp (-y) := by ring
  _ ≤ log n * (1 / (n : ℝ) ^ (1 + c)) + 1 / (n : ℝ) ^ (1 + c) := by gcongr; linarith
  _ = log n / (n : ℝ) ^ (1 + c) + 1 / (n : ℝ) ^ (1 + c) := by rw [mul_one_div]

/-- **The concentration events of [DKM19, Lemma 6], at one horizon.** In a run of any algorithm
against `Environment.bandit ν`, if the rewards of each arm `a ∈ S` are integrable, with rate
function `I_a`, then for every real `c` and every horizon `n`, the probability that some arm
`a ∈ S` has `h⁻¹((1 + c) log n) ≤ N_a(t) I_a(μ̂_a(t))` at some round `t ≤ n`, with
`h(u) = u - log u`, is at most `2 e #S (log n / n ^ (1 + c) + 1 / n ^ (1 + c))`. For `c > 0` these
bounds are summable over `n`. -/
theorem measure_exists_mem_exists_subLogInv_le_pullCount_mul_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) (c : ℝ) (n : ℕ) :
    P {ω | ∃ a ∈ S, ∃ t ≤ n, ENNReal.ofReal (subLogInv ((1 + c) * log n)) ≤
        pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal (2 * exp 1 * #S * (log n / (n : ℝ) ^ (1 + c) + 1 / (n : ℝ) ^ (1 + c))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no arm has been pulled before the first round
    refine (measure_mono_null (fun ω hω ↦ (?_ : ω ∈ (∅ : Set Ω))) measure_empty).trans_le
      zero_le
    obtain ⟨a, _, t, ht, hle⟩ := hω
    obtain rfl : t = 0 := by omega
    simp only [pullCount_zero, CharP.cast_eq_zero, zero_mul, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hle
    exact absurd hle (not_le.2 (subLogInv_pos _))
  refine (measure_exists_mem_exists_le_pullCount_mul_rateFunction_le h S hν
    (subLogInv_pos _) n).trans (ENNReal.ofReal_le_ofReal ?_)
  have h_le := mul_log_add_one_mul_exp_neg_subLogInv_le (c := c) hn
  calc 2 * exp 1 * #S * (subLogInv ((1 + c) * log n) * log n + 1) *
        exp (-subLogInv ((1 + c) * log n))
  _ = 2 * exp 1 * #S * ((subLogInv ((1 + c) * log n) * log n + 1) *
        exp (-subLogInv ((1 + c) * log n))) := by ring
  _ ≤ 2 * exp 1 * #S * (log n / (n : ℝ) ^ (1 + c) + 1 / (n : ℝ) ^ (1 + c)) := by gcongr

/-- For `c > 0`, the bounds `2 e k (log n / n ^ (1 + c) + 1 / n ^ (1 + c))` of the concentration
events of [DKM19, Lemma 6] sum over `n` to at most `2 e k (2 + 1 / c + 1 / c²)`. -/
private lemma tsum_ofReal_mul_log_div_rpow_add_one_div_rpow_le {c k : ℝ} (hc : 0 < c)
    (hk : 0 ≤ k) :
    ∑' n : ℕ, ENNReal.ofReal (2 * exp 1 * k * (log n / (n : ℝ) ^ (1 + c) + 1 / (n : ℝ) ^ (1 + c)))
      ≤ ENNReal.ofReal (2 * exp 1 * k * (2 + 1 / c + 1 / c ^ 2)) := by
  have hp : 1 < 1 + c := by linarith
  have h_log := summable_log_div_nat_rpow hp
  have h_one := summable_one_div_nat_rpow.2 hp
  have h0 : 0 ≤ 2 * exp 1 * k := by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) ((h_log.add h_one).mul_left _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, h_log.tsum_add h_one]
  have h1 := tsum_log_div_nat_rpow_le hp
  have h2 := tsum_one_div_nat_rpow_le hp
  rw [add_sub_cancel_left] at h1 h2
  calc 2 * exp 1 * k * (∑' n : ℕ, log n / (n : ℝ) ^ (1 + c) + ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + c))
  _ ≤ 2 * exp 1 * k * ((1 + 1 / c ^ 2) + (1 + 1 / c)) := by gcongr
  _ = 2 * exp 1 * k * (2 + 1 / c + 1 / c ^ 2) := by ring

/-- **The concentration events of [DKM19, Lemma 6] are summable.** In a run of any algorithm
against `Environment.bandit ν`, if the rewards of each arm `a ∈ S` are integrable, with rate
function `I_a`, then for `c > 0`, the probabilities, over the horizons `n`, that some arm `a ∈ S`
has `h⁻¹((1 + c) log n) ≤ N_a(t) I_a(μ̂_a(t))` at some round `t ≤ n`, with `h(u) = u - log u`,
sum to at most `2 e #S (2 + 1 / c + 1 / c²)`. -/
theorem tsum_measure_exists_mem_exists_subLogInv_le_pullCount_mul_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, P {ω | ∃ a ∈ S, ∃ t ≤ n, ENNReal.ofReal (subLogInv ((1 + c) * log n)) ≤
        pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal (2 * exp 1 * #S * (2 + 1 / c + 1 / c ^ 2)) :=
  (tsum_le_tsum fun n ↦
    measure_exists_mem_exists_subLogInv_le_pullCount_mul_rateFunction_le h S hν c n).trans
    (tsum_ofReal_mul_log_div_rpow_add_one_div_rpow_le hc (Nat.cast_nonneg _))

/-- **Joint self-normalized deviations below the means along a run, up to a horizon**
[MCP14, Theorem 2], for the arms of a finite set `S`. In a run of any algorithm against
`Environment.bandit ν`, if the rewards of each arm `a ∈ S` are integrable, with mean `μ_a` and rate
function `I_a`, then for `δ ≥ #S + 1` and every horizon `n`, the probability that at some round
`t < n`, the pull counts `N_a(t)` and the empirical means `μ̂_a(t)` satisfy
`δ ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t)) 𝟙{μ̂_a(t) < μ_a}` is at most
`exp (#S + 1) (⌈δ log n⌉₊ δ / #S) ^ #S exp (-δ)`. -/
theorem measure_exists_lt_and_le_sum_pullCount_mul_indicator_Iio_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) {δ : ℝ} (hδ : #S + 1 ≤ δ) (n : ℕ) :
    P {ω | ∃ t < n, ENNReal.ofReal δ ≤ ∑ a ∈ S, pullCount A a t ω *
        (Set.Iio (ν a)[id]).indicator (rateFunction id (ν a)) (empMean A R a t ω)} ≤
      ENNReal.ofReal (exp (#S + 1) * (⌈δ * log n⌉₊ * δ / #S) ^ #S * exp (-δ)) := by
  -- the arms have been pulled fewer than `n` times before the round `t < n`
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_exists_pullCount_sumRewards_pi_le h
    fun s y ↦ (∀ a ∈ S, s a < n) ∧ ENNReal.ofReal δ ≤ ∑ a ∈ S, s a *
      (Set.Iio (ν a)[id]).indicator (rateFunction id (ν a)) (y a / s a)).trans
    (streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_Iio_rateFunction_le S hν hδ n))
  obtain ⟨t, ht, hle⟩ := hω
  exact ⟨t, fun a _ ↦ (pullCount_le a t ω).trans_lt ht, by simpa only [empMean] using hle⟩

/-- **Joint self-normalized deviations above the means along a run, up to a horizon**, for the
arms of a finite set `S`: the bound of [MCP14, Theorem 2] above the means. In a run of any
algorithm against `Environment.bandit ν`, if the rewards of each arm `a ∈ S` are integrable, with
mean `μ_a` and rate function `I_a`, then for `δ ≥ #S + 1` and every horizon `n`, the probability
that at some round `t < n`, the pull counts `N_a(t)` and the empirical means `μ̂_a(t)` satisfy
`δ ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t)) 𝟙{μ_a < μ̂_a(t)}` is at most
`exp (#S + 1) (⌈δ log n⌉₊ δ / #S) ^ #S exp (-δ)`. -/
theorem measure_exists_lt_and_le_sum_pullCount_mul_indicator_Ioi_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) {δ : ℝ} (hδ : #S + 1 ≤ δ) (n : ℕ) :
    P {ω | ∃ t < n, ENNReal.ofReal δ ≤ ∑ a ∈ S, pullCount A a t ω *
        (Set.Ioi (ν a)[id]).indicator (rateFunction id (ν a)) (empMean A R a t ω)} ≤
      ENNReal.ofReal (exp (#S + 1) * (⌈δ * log n⌉₊ * δ / #S) ^ #S * exp (-δ)) := by
  -- the arms have been pulled fewer than `n` times before the round `t < n`
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_exists_pullCount_sumRewards_pi_le h
    fun s y ↦ (∀ a ∈ S, s a < n) ∧ ENNReal.ofReal δ ≤ ∑ a ∈ S, s a *
      (Set.Ioi (ν a)[id]).indicator (rateFunction id (ν a)) (y a / s a)).trans
    (streamMeasure_exists_forall_lt_and_le_sum_mul_indicator_Ioi_rateFunction_le S hν hδ n))
  obtain ⟨t, ht, hle⟩ := hω
  exact ⟨t, fun a _ ↦ (pullCount_le a t ω).trans_lt ht, by simpa only [empMean] using hle⟩

end LMLExplore
