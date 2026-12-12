/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.SumRewards
public import LMLExplore.Analysis.SpecialFunctions.Exp
public import LMLExplore.Analysis.SpecialFunctions.Log.Basic
public import LMLExplore.Probability.LargeDeviations.Chernoff
public import LMLExplore.Probability.Martingale.IteratedLogarithm
public import LMLExplore.Probability.Moments.ExponentialTail
public import LMLExplore.SequentialLearning.CalibrationExp
public import LMLExplore.SequentialLearning.SumRewards

/-!
# Time-uniform deviations of the empirical means, measured by the rate function

Let the rewards of each arm `a` of the stochastic environment `Environment.bandit ν` be integrable,
with Cramér rate function `I_a = rateFunction id (ν a)`. After `N_a` pulls with empirical mean
`μ̂_a`, the statistic `N_a I_a(μ̂_a)` measures how far `μ̂_a` lies from the mean of `a`. This file
proves that, along a run of any algorithm, the sum of these statistics over a set `S` of `k` arms
rarely exceeds `k log (2 t (t + 1)) + x` at any round `t`: the probability of this event is at
most `(x / k) ^ k exp (k - x)` for `x ≥ k`. For all the `K` arms, `k = K`; for pairs of arms, as in
the pairwise stopping rules of best arm identification, the threshold is `2 log (2 t (t + 1)) + x`
whatever the number of arms.

For one arm, in LML's i.i.d. reward stream model, the two-sided Cramér–Chernoff bound
`P(z ≤ s I_a(μ̂_s)) ≤ 2 exp (-z)`
(`ProbabilityTheory.iIndepFun.measureReal_le_card_mul_rateFunction_le_two_mul_exp`) and a union
bound over the number `s` of rewards (`LMLExplore.measure_iUnion_log_two_mul_mul_add_one_add_le`)
give `P(∃ s, log (2 s (s + 1)) + y ≤ s I_a(μ̂_s)) ≤ exp (-y)` [LS, Lemma 33.8]. The arms are
independent in the stream model, so [LS, Proposition 33.9]
(`LMLExplore.measure_exists_card_mul_add_le_sum_le`) bounds the joint deviation over all the
vectors of numbers of rewards, and the joint transfer of `SequentialLearning/SumRewards.lean` turns
it into a bound along the run, at all rounds simultaneously. The statistics are `ℝ≥0∞`-valued:
`I_a(μ̂_s)` is infinite for instance at empirical means beyond the essential supremum of the
rewards, and by the same Chernoff bound this happens with probability zero.

The term `#S log (2 t (t + 1))` grows like `2 #S log t`. Peeling the number of rewards of each arm
over the dyadic slices `2 ^ k ≤ s < 2 ^ (k + 1)`, as in [GC11, Theorem 10], instead of a union
bound over each number, makes it grow like `η log₂ t` per arm, for any `η > 0`, at the price of a
factor `2`. On the slice `k`, the deviation `z ≤ s I_a(μ̂_s)` has probability at most
`2 exp (-z / 2)`
(`ProbabilityTheory.iIndepFun.measure_exists_le_and_lt_and_le_mul_rateFunction_le`), and with the
level `z = 2 (η k + κ_η + y)`, where `κ_η = log (2 / (1 - exp (-η)))`, these probabilities sum
to `exp (-y)`. The same joint bound and transfer to runs give
`P(∃ t, 2 (#S (η log₂ t + κ_η) + x) ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t))) ≤ (x / #S) ^ #S exp (#S - x)`
for `x ≥ #S`, with the integer logarithm `log₂ t = Nat.log 2 t`. This is the deviation inequality
behind the thresholds `log (C t ^ p / δ)` of [GK16, Proposition 12], for every exponent `p > 0`.
The peeled bounds are adapted from the formalization in the Garivier2016Optimal project
(Rémy Degenne, <https://github.com/RemyDegenne/Garivier2016Optimal>, file
`Garivier2016Optimal/ForLMLExplore/SequentialLearning/RateFunctionDeviation.lean`).

Kaufmann and Koolen [KK21, Theorem 7] replace the union bound over the numbers of rewards by an
iterated-logarithm correction, `3 log (1 + log N_a(t))` per arm, and calibrate the joint threshold
by the function `𝒞^exp` of `SequentialLearning/CalibrationExp.lean`: for a nonempty set `S` and
every real `x`,
`P(∃ t, #S 𝒞^exp(x / #S) ≤ ∑ a ∈ S, [N_a(t) I_a(μ̂_a(t)) - 3 log (1 + log N_a(t))]⁺) ≤ exp (-x)`,
with `𝒞^exp(x) = x + O(log (1 + x))`. In the stream model, the per-arm bound of [KK21, Lemma 13]
(`ProbabilityTheory.iIndepFun.measure_exists_add_three_mul_log_le_mul_rateFunction_le`) says that,
for `c ∈ (1, 3/2]` and `C = 2 ζ(2) / log² c`, the variable
`sup_s [s I_a(μ̂_s) - 3 log (1 + log s)]⁺ / c - log C` has an exponential tail
(`LMLExplore.streamMeasure_exists_le_toReal_div_sub_log_le`). These variables are
independent across the arms, so the Chernoff bound at `t = λ c` for sums of variables with
exponential tails (`LMLExplore.measure_exists_card_mul_add_le_sum_le_exp_mul_inv_one_sub_pow`)
bounds the joint deviation by `exp (-x)` at the tuning `ξ = c - 1`, `λ` that attains `𝒞^exp(x / #S)`
(`LMLExplore.isLeast_calibrationExp`), and the joint transfer to runs gives the bound along the
run. Kaufmann and Koolen argue with mixture supermartingales along the run; the independence of
the arms in the stream model gives the same bound.

For rewards dominated by exponential families, the rate function of each arm is at least the
extended divergence of its family, and `SequentialLearning/ExpFamilyDeviation.lean` deduces the
same bound for the generalized likelihood ratio statistic of the empirical means. For
σ²-sub-Gaussian rewards, the rate function is at least `(x - μ_a)² / (2 σ²)`, with equality for
Gaussian rewards of variance `σ²`, and `SequentialLearning/SubGaussianDeviation.lean` deduces the
same bounds for that statistic.

## Main statements

* `LMLExplore.streamMeasure_le_mul_rateFunction_le`: for an integrable arm and `s` rewards in the
  stream model, `P(z ≤ s I_a(μ̂_s)) ≤ 2 exp (-z)`.
* `LMLExplore.streamMeasure_exists_mul_rateFunction_eq_top_eq_zero`: almost surely, the statistic
  `s I_a(μ̂_s)` of an integrable arm is finite for every number `s` of rewards.
* `LMLExplore.streamMeasure_exists_mul_card_mul_add_le_sum_le_of`: a joint deviation bound for
  `ℝ≥0∞`-valued statistics of the arms of `S` in the stream model, from any bound for independent
  real processes with exponential tails.
* `LMLExplore.streamMeasure_exists_log_add_le_mul_rateFunction_le`: [LS, Lemma 33.8] for the rate
  function, in the stream model.
* `LMLExplore.streamMeasure_exists_card_mul_log_add_le_sum_mul_rateFunction_le`: the joint
  deviation over the arms of a set `S` and all the vectors of numbers of rewards, in the stream
  model.
* `LMLExplore.measure_exists_card_mul_log_add_le_sum_pullCount_mul_rateFunction_le`: along a run of
  any algorithm, `P(∃ t, #S log (2 t (t + 1)) + x ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t)))` is at most
  `(x / #S) ^ #S exp (#S - x)` for `x ≥ #S`; the `_univ` forms state the case of all the arms.
* `LMLExplore.streamMeasure_exists_two_mul_add_le_mul_rateFunction_le`: the peeled bound
  `P(∃ s, 2 (η log₂ s + κ_η + y) ≤ s I_a(μ̂_s)) ≤ exp (-y)` for one arm, in the stream model.
* `LMLExplore.streamMeasure_exists_two_mul_card_mul_add_le_sum_mul_rateFunction_le`: the peeled
  joint deviation over the arms of a set `S` and all the vectors of numbers of rewards, in the
  stream model.
* `LMLExplore.measure_exists_two_mul_card_mul_add_le_sum_pullCount_mul_rateFunction_le`: along a
  run of any algorithm,
  `P(∃ t, 2 (#S (η log₂ t + κ_η) + x) ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t))) ≤ (x / #S) ^ #S exp (#S - x)`
  for `x ≥ #S`.
* `LMLExplore.streamMeasure_exists_add_three_mul_log_le_mul_rateFunction_le`: [KK21, Lemma 13] for
  one arm, in the stream model: for `c ∈ (1, 3/2]` and every real `x`,
  `P(∃ s ≥ 1, x + c log (2 ζ(2) / log² c) + 3 log (1 + log s) ≤ s I_a(μ̂_s)) ≤ exp (-x / c)`.
* `LMLExplore.streamMeasure_exists_le_toReal_div_sub_log_le`: for one arm, in the stream model,
  `c ∈ (1, 3/2]`, `C = 2 ζ(2) / log² c` and `y ≥ 0`,
  `P(∃ s, y ≤ [s I_a(μ̂_s) - 3 log (1 + log s)]⁺ / c - log C) ≤ exp (-y)`.
* `LMLExplore.streamMeasure_exists_card_mul_calibrationExp_le_sum_mul_rateFunction_sub_le`:
  [KK21, Theorem 7] for the arms of a nonempty set `S` and all the vectors of numbers of rewards,
  in the stream model.
* `LMLExplore.measure_exists_card_mul_calibrationExp_le_sum_pullCount_mul_rateFunction_sub_le`:
  [KK21, Theorem 7] along a run of any algorithm, for every real `x`,
  `P(∃ t, #S 𝒞^exp(x / #S) ≤ ∑ a ∈ S, [N_a(t) I_a(μ̂_a(t)) - 3 log (1 + log N_a(t))]⁺) ≤ exp (-x)`.

## References

* [GC11] A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and
  beyond*, COLT 2011, Theorem 10, for the peeling.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Proposition 12.
* [KK21] E. Kaufmann and W. M. Koolen, *Mixture martingales revisited with applications to
  sequential tests and confidence intervals*, JMLR 22 (2021), Lemma 13 and Theorem 7.

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Lemmas 33.7 and 33.8 and Proposition 33.9.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Learning Bandits Filter

open scoped ENNReal Topology

namespace LMLExplore

variable {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-! ### The reward stream model -/

/-- **Two-sided Cramér–Chernoff bound for one arm in the stream model.** If the rewards of the arm
`a` are integrable, then for `s` rewards with empirical mean `μ̂_s = (∑ i < s, X_i) / s` and every
real `z`, the probability that `z ≤ s I_a(μ̂_s)` is at most `2 exp (-z)`, where `I_a` is the rate
function of the law `ν a` of the rewards. -/
theorem streamMeasure_le_mul_rateFunction_le {a : α} (hν : Integrable id (ν a)) (s : ℕ) (z : ℝ) :
    streamMeasure ν {ω | ENNReal.ofReal z ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤
      ENNReal.ofReal (2 * exp (-z)) := by
  have h := (iIndepFun_eval_streamMeasure'' ν a).measureReal_le_card_mul_rateFunction_le_two_mul_exp
    (s := range s) (fun i _ ↦ (identDistrib_eval_eval_id_streamMeasure ν i a).mgfDominatedOn) hν z
  rw [card_range] at h
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

/-- **Time-uniform deviations of the empirical mean of one arm, measured by the rate function**
[LS, Lemma 33.8]. In the reward stream model, if the rewards of the arm `a` are integrable, then
for `y ≥ 0`, the probability that `log (2 s (s + 1)) + y ≤ s I_a(μ̂_s)` for some number `s` of
rewards is at most `exp (-y)`. -/
theorem streamMeasure_exists_log_add_le_mul_rateFunction_le {a : α} (hν : Integrable id (ν a))
    {y : ℝ} (hy : 0 ≤ y) :
    streamMeasure ν {ω | ∃ s : ℕ, ENNReal.ofReal (log (2 * s * (s + 1)) + y) ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤ ENNReal.ofReal (exp (-y)) := by
  -- a union bound over the number of rewards, with no deviation for `0` rewards
  rw [Set.ofPred_exists]
  refine measure_iUnion_log_two_mul_mul_add_one_add_le (fun z hz ↦ ?_)
    (fun s z _ _ ↦ streamMeasure_le_mul_rateFunction_le hν s z) hy
  ext ω
  simp [hz]

/-- **Peeled time-uniform deviations of the empirical mean of one arm, measured by the rate
function.** In the reward stream model, if the rewards of the arm `a` are integrable, with rate
function `I_a`, then for `η > 0` and `y ≥ 0`, the probability that
`2 (η log₂ s + log (2 / (1 - exp (-η))) + y) ≤ s I_a(μ̂_s)` for some number `s` of rewards, with
`log₂ s = Nat.log 2 s`, is at most `exp (-y)`. -/
theorem streamMeasure_exists_two_mul_add_le_mul_rateFunction_le [Countable α] {a : α}
    (hν : Integrable id (ν a)) {η : ℝ} (hη : 0 < η) {y : ℝ} (hy : 0 ≤ y) :
    streamMeasure ν {ω | ∃ s : ℕ, ENNReal.ofReal (2 * (η * Nat.log 2 s +
        log (2 / (1 - exp (-η))) + y)) ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤ ENNReal.ofReal (exp (-y)) := by
  set κ := log (2 / (1 - exp (-η))) with hκ
  have he : exp (-η) < 1 := (exp_lt_exp.2 (neg_lt_zero.2 hη)).trans_eq exp_zero
  have he1 : 0 < 1 - exp (-η) := by linarith
  have hκ0 : 0 < κ := log_pos (by rw [lt_div_iff₀ he1]; linarith [exp_pos (-η)])
  -- the dyadic slice of the numbers of rewards `2 ^ k ≤ s < 2 ^ (k + 1)`
  let E : ℕ → Set (ℕ → α → ℝ) := fun k ↦ {ω | ∃ s : ℕ, (2 : ℝ) ^ k ≤ s ∧ (s : ℝ) < 2 ^ k * 2 ∧
    ENNReal.ofReal (2 * (η * k + κ + y)) ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)}
  have hE (k : ℕ) : streamMeasure ν (E k) ≤ ENNReal.ofReal (2 * exp (-(η * k + κ + y))) := by
    have h_indep := iIndepFun_eval_streamMeasure'' ν a
    have h := h_indep.measure_exists_le_and_lt_and_le_mul_rateFunction_le (Y := id) (Q := ν a)
      (fun i ↦ by fun_prop) (fun i ↦ (identDistrib_eval_eval_id_streamMeasure ν i a).mgfDominatedOn)
      hν (a := 2 ^ k) (b := 2 ^ k * 2) (z := 2 * (η * k + κ + y)) (by positivity) (by positivity)
    refine h.trans_eq ?_
    congr 3
    field_simp
  -- a deviation with `s` rewards is a deviation on the slice of `s`
  have h_sub : {ω : ℕ → α → ℝ | ∃ s : ℕ, ENNReal.ofReal (2 * (η * Nat.log 2 s + κ + y)) ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ⊆ ⋃ k, E k := by
    rintro ω ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp only [Nat.log_zero_right, CharP.cast_eq_zero, mul_zero, zero_add, zero_mul,
        nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hs
      linarith
    refine Set.mem_iUnion.2 ⟨Nat.log 2 s, s, ?_, ?_, hs⟩
    · exact_mod_cast Nat.pow_log_le_self 2 hs0
    · have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) s
      rw [Nat.pow_succ] at h
      exact_mod_cast h
  -- the bounds of the slices sum to `exp (-y)`
  have h_sum : HasSum (fun k : ℕ ↦ 2 * exp (-(η * k + κ + y))) (exp (-y)) := by
    have h := (hasSum_exp_neg_add_mul hη 0).mul_left (2 * exp (-(κ + y)))
    convert h using 1
    · ext k
      rw [mul_assoc, ← exp_add]
      push_cast
      ring_nf
    · rw [hκ, neg_add, exp_add, exp_neg (log _), exp_log (by positivity)]
      simp only [CharP.cast_eq_zero, zero_mul, neg_zero, exp_zero]
      field_simp
  calc _ ≤ streamMeasure ν (⋃ k, E k) := measure_mono h_sub
  _ ≤ ∑' k, streamMeasure ν (E k) := measure_iUnion_le _
  _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * exp (-(η * k + κ + y))) := tsum_le_tsum hE
  _ = ENNReal.ofReal (exp (-y)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) h_sum.summable, h_sum.tsum_eq]

/-- In the reward stream model, if the rewards of the arm `a` are integrable, then almost surely
the statistic `s I_a(μ̂_s)` of the first `s` rewards is finite for every `s`. -/
theorem streamMeasure_exists_mul_rateFunction_eq_top_eq_zero {a : α}
    (hν : Integrable id (ν a)) : streamMeasure ν {ω | ∃ s : ℕ,
      (s : ℝ≥0∞) * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s) = ∞} = 0 := by
  rw [Set.ofPred_exists]
  refine measure_iUnion_null fun s ↦ nonpos_iff_eq_zero.1 ?_
  have h_tendsto : Tendsto (fun z : ℝ ↦ ENNReal.ofReal (2 * exp (-z))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  refine ge_of_tendsto' h_tendsto fun z ↦ (measure_mono fun ω hω ↦ ?_).trans
    (streamMeasure_le_mul_rateFunction_le hν s z)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hω]
  exact le_top

/-- In the reward stream model, if the rewards of the arm `a` are integrable, then almost surely
the statistic `s I_a(μ̂_s) - r s` of the first `s` rewards, with the truncated subtraction of
`ℝ≥0∞`, is finite for every `s`. -/
private lemma streamMeasure_exists_mul_rateFunction_sub_eq_top {a : α} (hν : Integrable id (ν a))
    (r : ℕ → ℝ≥0∞) :
    streamMeasure ν {ω | ∃ s : ℕ,
      (s : ℝ≥0∞) * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s) - r s = ∞} = 0 := by
  refine measure_mono_null ?_ (streamMeasure_exists_mul_rateFunction_eq_top_eq_zero hν)
  rintro ω ⟨s, hs⟩
  exact ⟨s, (ENNReal.sub_eq_top_iff.1 hs).1⟩

/-- **Joint time-uniform deviations of statistics of the reward sequences**, in the reward stream
model, for the arms of a finite set `S`. Let `F a f s` be a measurable `ℝ≥0∞`-valued statistic of
the first `s` rewards `f` of the arm `a`, almost surely finite for all `s` and all `a ∈ S`, let
`c > 0` and `d` be real, and suppose that for each arm `a ∈ S` and `y ≥ 0`, the probability that
`g s + y ≤ F a s / c - d` for some number `s` of rewards is at most `exp (-y)`. If `B` bounds the
probability that `#S g (∑ a, n a) + x ≤ ∑ a, T a (n a)` for some `n` for all independent real
processes `T a`, `a ∈ S`, with these tails, then the probability that
`c (#S g n + x + #S d) ≤ ∑ a ∈ S, F a (s a)` for some numbers of rewards `s : α → ℕ`, with
`n = ∑ a ∈ S, s a`, is at most `B`. -/
theorem streamMeasure_exists_mul_card_mul_add_le_sum_le_of (S : Finset α)
    {F : α → (ℕ → ℝ) → ℕ → ℝ≥0∞} (hFm : ∀ a s, Measurable fun f ↦ F a f s)
    (hF_top : ∀ a ∈ S, streamMeasure ν {ω | ∃ s : ℕ, F a (fun i ↦ ω i a) s = ∞} = 0)
    {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (d x : ℝ) {B : ℝ≥0∞}
    (h_one : ∀ a ∈ S, ∀ y, 0 ≤ y →
      streamMeasure ν {ω | ∃ s : ℕ, g s + y ≤ (F a (fun i ↦ ω i a) s).toReal / c - d} ≤
        ENNReal.ofReal (exp (-y)))
    (h_bound : ∀ T : S → ℕ → (ℕ → α → ℝ) → ℝ,
      iIndepFun (fun a ω n ↦ T a n ω) (streamMeasure ν) → (∀ a n, Measurable (T a n)) →
      (∀ a y, 0 ≤ y → streamMeasure ν {ω | ∃ n, g n + y ≤ T a n ω} ≤ ENNReal.ofReal (exp (-y))) →
      streamMeasure ν {ω | ∃ n : S → ℕ, #S * g (∑ a, n a) + x ≤ ∑ a, T a (n a) ω} ≤ B) :
    streamMeasure ν {ω | ∃ s : α → ℕ, ENNReal.ofReal (c * (#S * g (∑ a ∈ S, s a) + x + #S * d)) ≤
        ∑ a ∈ S, F a (fun i ↦ ω i a) (s a)} ≤ B := by
  -- the rescalings `G a s = F a s / c - d` of the statistics of the arms of `S` are functions of
  -- their independent reward sequences
  set G : S → ℕ → (ℕ → α → ℝ) → ℝ := fun a s ω ↦ (F a (fun i ↦ ω i a) s).toReal / c - d
    with hG_def
  have h_indep : iIndepFun (fun (a : S) ω s ↦ G a s ω) (streamMeasure ν) :=
    ((iIndepFun_arm_streamMeasure ν).comp (fun a f s ↦ (F a f s).toReal / c - d)
      fun a ↦ Measurable.of_eval fun s ↦
        ((hFm a s).ennreal_toReal.div_const c).sub_const _).precomp Subtype.val_injective
  have h_real := h_bound G h_indep
    (fun a s ↦ (((hFm a s).comp (by fun_prop)).ennreal_toReal.div_const c).sub_const _)
    fun a ↦ h_one a a.property
  -- outside a null set the statistics are finite, and the event is that of the `G a`
  have h_top : streamMeasure ν {ω | ∃ a ∈ S, ∃ s : ℕ, F a (fun i ↦ ω i a) s = ∞} = 0 :=
    measure_mono_null (t := ⋃ a : S, {ω | ∃ s : ℕ, F a (fun i ↦ ω i a) s = ∞})
      (fun _ ⟨a, ha, hω⟩ ↦ Set.mem_iUnion.2 ⟨⟨a, ha⟩, hω⟩)
      (measure_iUnion_null fun a ↦ hF_top a a.property)
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_union_le _ _).trans
    ((add_le_add h_real h_top.le).trans_eq (add_zero _)))
  obtain ⟨s, hs⟩ := hω
  by_cases hω : ∃ a ∈ S, ∃ s : ℕ, F a (fun i ↦ ω i a) s = ∞
  · exact Or.inr hω
  push Not at hω
  refine Or.inl ⟨fun a ↦ s a, ?_⟩
  have h_sum : ∑ a ∈ S, F a (fun i ↦ ω i a) (s a) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun a ha ↦ hω a ha (s a)
  have h := (ENNReal.ofReal_le_iff_le_toReal h_sum).1 hs
  rw [ENNReal.toReal_sum fun a ha ↦ hω a ha (s a)] at h
  simp only [hG_def]
  rw [Finset.sum_coe_sort S s,
    Finset.sum_coe_sort S fun a ↦ (F a (fun i ↦ ω i a) (s a)).toReal / c - d, sum_sub_distrib,
    ← sum_div]
  simp only [sum_const, nsmul_eq_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ hc]
  linarith

/-- **Joint time-uniform deviations of the empirical means above a monotone threshold**, in the
reward stream model, for the arms of a finite set `S`. Let the rewards of each arm `a ∈ S` be
integrable, with rate function `I_a`, let `g` be monotone and `c > 0`, and suppose that for each
arm `a ∈ S` and `y ≥ 0`, the probability that `c (g s + y) ≤ s I_a(μ̂_s)` for some number `s` of
rewards is at most `exp (-y)`. Then for `x ≥ #S`, the probability that
`c (#S g n + x) ≤ ∑ a ∈ S, s a I_a((∑ i < s a, X_i a) / s a)` for some numbers of rewards
`s : α → ℕ`, with `n = ∑ a ∈ S, s a`, is at most `(x / #S) ^ #S exp (#S - x)`. -/
private lemma streamMeasure_exists_mul_card_mul_add_le_sum_mul_rateFunction_le_of (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) {g : ℕ → ℝ} (hg : Monotone g) {c : ℝ} (hc : 0 < c)
    (h_one : ∀ a ∈ S, ∀ y, 0 ≤ y → streamMeasure ν {ω | ∃ s : ℕ, ENNReal.ofReal (c * (g s + y)) ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤ ENNReal.ofReal (exp (-y)))
    {x : ℝ} (hx : #S ≤ x) :
    streamMeasure ν {ω | ∃ s : α → ℕ, ENNReal.ofReal (c * (#S * g (∑ a ∈ S, s a) + x)) ≤
        ∑ a ∈ S, s a * rateFunction id (ν a) ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := by
  -- the statistics `s I_a(μ̂_s)` of the arms, with no shift
  have h := streamMeasure_exists_mul_card_mul_add_le_sum_le_of (ν := ν) S
    (F := fun a f s ↦ s * rateFunction id (ν a) ((∑ i ∈ range s, f i) / s)) (g := g)
    (fun a s ↦ measurable_const.mul ((lowerSemicontinuous_rateFunction _ _).measurable.comp
      (by fun_prop)))
    (fun a ha ↦ streamMeasure_exists_mul_rateFunction_eq_top_eq_zero (hν a ha)) hc 0 x
    (fun a ha y hy ↦ by
      refine le_trans (measure_mono fun ω hω ↦ ?_) (h_one a ha y hy)
      obtain ⟨s, hs⟩ := hω
      rw [sub_zero] at hs
      exact ⟨s, ENNReal.ofReal_le_of_le_toReal ((le_div_iff₀' hc).1 hs)⟩)
    fun T hT hTm hTS ↦ by
      simpa only [Fintype.card_coe] using
        measure_exists_card_mul_add_le_sum_le hT hTm hg hTS (x := x) (by rwa [Fintype.card_coe])
  simpa only [mul_zero, add_zero] using h

/-- **Joint time-uniform deviations of the empirical means, measured by the rate functions**, in
the reward stream model, for the arms of a finite set `S`. If the rewards of each arm `a ∈ S` are
integrable, with rate function `I_a`, then for `x ≥ #S`, the probability that
`#S log (2 n (n + 1)) + x ≤ ∑ a ∈ S, s a I_a((∑ i < s a, X_i a) / s a)` for some numbers of
rewards `s : α → ℕ`, with `n = ∑ a ∈ S, s a`, is at most `(x / #S) ^ #S exp (#S - x)`. -/
theorem streamMeasure_exists_card_mul_log_add_le_sum_mul_rateFunction_le (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) {x : ℝ} (hx : #S ≤ x) :
    streamMeasure ν {ω | ∃ s : α → ℕ, ENNReal.ofReal (#S *
        log (2 * ((∑ a ∈ S, s a : ℕ) : ℝ) * (((∑ a ∈ S, s a : ℕ) : ℝ) + 1)) + x) ≤
        ∑ a ∈ S, s a * rateFunction id (ν a) ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := by
  simpa only [one_mul] using streamMeasure_exists_mul_card_mul_add_le_sum_mul_rateFunction_le_of S
    hν monotone_log_two_mul_mul_add_one one_pos (fun a ha y hy ↦ by
      simpa only [one_mul] using streamMeasure_exists_log_add_le_mul_rateFunction_le (hν a ha) hy)
    hx

/-- **Peeled joint time-uniform deviations of the empirical means, measured by the rate
functions**, in the reward stream model, for the arms of a finite set `S`. If the rewards of each
arm `a ∈ S` are integrable, with rate function `I_a`, then for `η > 0` and `x ≥ #S`, the
probability that
`2 (#S (η log₂ n + log (2 / (1 - exp (-η)))) + x) ≤ ∑ a ∈ S, s a I_a((∑ i < s a, X_i a) / s a)`
for some numbers of rewards `s : α → ℕ`, with `n = ∑ a ∈ S, s a` and `log₂ n = Nat.log 2 n`, is
at most `(x / #S) ^ #S exp (#S - x)`. -/
theorem streamMeasure_exists_two_mul_card_mul_add_le_sum_mul_rateFunction_le [Countable α]
    (S : Finset α) (hν : ∀ a ∈ S, Integrable id (ν a)) {η : ℝ} (hη : 0 < η) {x : ℝ}
    (hx : #S ≤ x) :
    streamMeasure ν {ω | ∃ s : α → ℕ, ENNReal.ofReal (2 * (#S *
        (η * Nat.log 2 (∑ a ∈ S, s a) + log (2 / (1 - exp (-η)))) + x)) ≤
        ∑ a ∈ S, s a * rateFunction id (ν a) ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) :=
  streamMeasure_exists_mul_card_mul_add_le_sum_mul_rateFunction_le_of S hν
    (g := fun n ↦ η * Nat.log 2 n + log (2 / (1 - exp (-η)))) (fun _ _ h ↦ by dsimp only; gcongr)
    two_pos (fun a ha _ hy ↦
      streamMeasure_exists_two_mul_add_le_mul_rateFunction_le (hν a ha) hη hy) hx

/-- **Joint time-uniform deviations of the empirical means, measured by the rate functions**, in
the reward stream model, for all the `K` arms: the case `S = univ` of
`streamMeasure_exists_card_mul_log_add_le_sum_mul_rateFunction_le`. If the rewards of each arm
`a` are integrable, with rate function `I_a`, then for `x ≥ K`, the probability that
`K log (2 n (n + 1)) + x ≤ ∑ a, s a I_a((∑ i < s a, X_i a) / s a)` for some numbers of rewards
`s : α → ℕ`, with `n = ∑ a, s a`, is at most `(x / K) ^ K exp (K - x)`. -/
theorem streamMeasure_exists_card_mul_log_add_le_sum_mul_rateFunction_le_univ [Fintype α]
    (hν : ∀ a, Integrable id (ν a)) {x : ℝ} (hx : Fintype.card α ≤ x) :
    streamMeasure ν {ω | ∃ s : α → ℕ, ENNReal.ofReal (Fintype.card α *
        log (2 * ((∑ a, s a : ℕ) : ℝ) * (((∑ a, s a : ℕ) : ℝ) + 1)) + x) ≤
        ∑ a, s a * rateFunction id (ν a) ((∑ i ∈ range (s a), ω i a) / s a)} ≤
      ENNReal.ofReal ((x / Fintype.card α) ^ Fintype.card α * exp (Fintype.card α - x)) := by
  have h := streamMeasure_exists_card_mul_log_add_le_sum_mul_rateFunction_le univ
    (fun a _ ↦ hν a) (x := x) (by rwa [card_univ])
  rwa [card_univ] at h

/-- **Time-uniform deviations of the empirical mean of one arm with an iterated-logarithm
correction** [KK21, Lemma 13], in the reward stream model. If the rewards of the arm `a` are
integrable, with rate function `I_a`, then for `c ∈ (1, 3/2]` and every real `x`, the probability
that `x + c log (2 ζ(2) / log² c) + 3 log (1 + log s) ≤ s I_a(μ̂_s)` for some number `s ≥ 1` of
rewards is at most `exp (-x / c)`, where `2 ζ(2) = π² / 3`. -/
theorem streamMeasure_exists_add_three_mul_log_le_mul_rateFunction_le [Countable α] {a : α}
    (hν : Integrable id (ν a)) {c : ℝ} (hc : 1 < c) (hc' : c ≤ 3 / 2) (x : ℝ) :
    streamMeasure ν {ω | ∃ s : ℕ, 1 ≤ s ∧ ENNReal.ofReal (x + c * log (π ^ 2 / 3 / log c ^ 2) +
        3 * log (1 + log s)) ≤ s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤
      ENNReal.ofReal (exp (-(x / c))) :=
  (iIndepFun_eval_streamMeasure'' ν a).measure_exists_add_three_mul_log_le_mul_rateFunction_le
    (fun i ↦ by fun_prop) (fun i ↦ (identDistrib_eval_eval_id_streamMeasure ν i a).mgfDominatedOn)
    hν hc hc'

/-- **Exponential tail of the iterated-logarithm statistic of one arm**, the form of
[KK21, Lemma 13] used in the proof of [KK21, Theorem 7], in the reward stream model. If the rewards
of the arm `a` are integrable, with rate function `I_a`, then for `c ∈ (1, 3/2]`,
`C = 2 ζ(2) / log² c = π² / (3 log² c)` and `y ≥ 0`, the probability that
`y ≤ [s I_a(μ̂_s) - 3 log (1 + log s)]⁺ / c - log C` for some number `s` of rewards is at most
`exp (-y)`. The positive part is that of the truncated subtraction of `ℝ≥0∞`. -/
theorem streamMeasure_exists_le_toReal_div_sub_log_le [Countable α] {a : α}
    (hν : Integrable id (ν a)) {c : ℝ} (hc : 1 < c) (hc' : c ≤ 3 / 2) {y : ℝ} (hy : 0 ≤ y) :
    streamMeasure ν {ω | ∃ s : ℕ, y ≤ ((s : ℝ≥0∞) *
        rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s) -
          ENNReal.ofReal (3 * log (1 + log s))).toReal / c - log (π ^ 2 / 3 / log c ^ 2)} ≤
      ENNReal.ofReal (exp (-y)) := by
  have hc0 : 0 < c := by linarith
  set C := π ^ 2 / 3 / log c ^ 2 with hC_def
  have hC : 0 < log C := log_pos (one_lt_pi_sq_div_three_div_log_sq hc hc')
  refine le_trans (measure_mono fun ω ⟨s, hs⟩ ↦ ?_)
    ((streamMeasure_exists_add_three_mul_log_le_mul_rateFunction_le hν hc hc' (c * y)).trans_eq
      (by rw [mul_div_cancel_left₀ y hc0.ne']))
  set V := (s : ℝ≥0∞) * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s) with hV
  have hv : c * (y + log C) ≤ (V - ENNReal.ofReal (3 * log (1 + log s))).toReal := by
    rw [le_sub_iff_add_le, le_div_iff₀ hc0] at hs
    linarith
  have hv0 : 0 < c * (y + log C) := by positivity
  -- the subtraction is positive, so the statistic exceeds the logarithmic correction
  have hlt : ENNReal.ofReal (3 * log (1 + log s)) < V :=
    tsub_pos_iff_lt.1 (ENNReal.toReal_pos_iff.1 (hv0.trans_le hv)).1
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp [hV] at hlt
    · exact h
  have hL : 0 ≤ 3 * log (1 + log s) := by
    have : 0 ≤ log (s : ℝ) := log_nonneg (by exact_mod_cast hs1)
    have : 0 ≤ log (1 + log (s : ℝ)) := log_nonneg (by linarith)
    linarith
  refine ⟨s, hs1, ?_⟩
  rw [show c * y + c * log C + 3 * log (1 + log s) = c * (y + log C) + 3 * log (1 + log s) by
    ring, ENNReal.ofReal_add hv0.le hL]
  exact (add_le_add (ENNReal.ofReal_le_of_le_toReal hv) le_rfl).trans_eq
    (tsub_add_cancel_of_le hlt.le)

/-- The Chernoff bound `exp (-(t x')) (1 - t)⁻¹ ^ k` for the threshold
`x' = k 𝒞^exp(x / k) / c - k log C`, at the tuning `c = 1 + ξ`, `t = λ c` that attains
`𝒞^exp(x / k) = (x / k - log (1 - λ c)) / λ + c log C`, is `exp (-x)`. -/
private lemma exp_neg_mul_mul_inv_one_sub_pow_eq_exp_neg {k : ℕ} {x c C l : ℝ} (hk : k ≠ 0)
    (hc : 0 < c) (hl : 0 < l) (hlc : l * c < 1)
    (h_eq : calibrationExp (x / k) = (x / k - log (1 - l * c)) / l + c * log C) :
    exp (-(l * c * (k * calibrationExp (x / k) / c - k * log C))) * (1 - l * c)⁻¹ ^ k =
      exp (-x) := by
  have h1 : 0 < 1 - l * c := by linarith
  have h_mul : l * c * (k * calibrationExp (x / k) / c - k * log C) = x - k * log (1 - l * c) := by
    rw [h_eq]
    field_simp
    ring
  rw [h_mul, neg_sub, exp_sub, exp_natCast_mul, exp_log h1, inv_pow, exp_neg]
  field_simp

/-- **Joint time-uniform deviations of the empirical means with iterated-logarithm corrections**
[KK21, Theorem 7], in the reward stream model, for the arms of a nonempty finite set `S`. If the
rewards of each arm `a ∈ S` are integrable, with rate function `I_a`, then for every real `x`, the
probability that
`#S 𝒞^exp(x / #S) ≤ ∑ a ∈ S, [s a I_a((∑ i < s a, X_i a) / s a) - 3 log (1 + log (s a))]⁺`
for some numbers of rewards `s : α → ℕ` is at most `exp (-x)`, with `𝒞^exp` the calibration
function `LMLExplore.calibrationExp`. The positive parts are those of the truncated subtraction of
`ℝ≥0∞`. -/
theorem streamMeasure_exists_card_mul_calibrationExp_le_sum_mul_rateFunction_sub_le [Countable α]
    (S : Finset α) (hS : S.Nonempty) (hν : ∀ a ∈ S, Integrable id (ν a)) (x : ℝ) :
    streamMeasure ν {ω | ∃ s : α → ℕ, ENNReal.ofReal (#S * calibrationExp (x / #S)) ≤
        ∑ a ∈ S, (s a * rateFunction id (ν a) ((∑ i ∈ range (s a), ω i a) / s a) -
          ENNReal.ofReal (3 * log (1 + log (s a))))} ≤ ENNReal.ofReal (exp (-x)) := by
  -- for `x ≤ 0` the bound is at least `1`
  rcases le_or_gt x 0 with hx | hx
  · exact prob_le_one.trans (by rw [ENNReal.one_le_ofReal]; exact one_le_exp (by linarith))
  have hk : (0 : ℝ) < #S := mod_cast hS.card_pos
  -- Step 1: the tuning `ξ`, `λ` at which `𝒞^exp(x / #S)` is attained, with `c = 1 + ξ`,
  -- `C = 2 ζ(2) / log² c` and `t = λ c`
  obtain ⟨ξ, ⟨hξ0, hξ⟩, l, ⟨hl0, hl⟩, h_eq⟩ := (isLeast_calibrationExp (div_pos hx hk)).1
  set c := 1 + ξ with hc_def
  have hc : 1 < c := by linarith
  have hc' : c ≤ 3 / 2 := by linarith
  have hc0 : 0 < c := by linarith
  set C := π ^ 2 / 3 / log c ^ 2 with hC_def
  have hlc : l * c < 1 :=
    (mul_lt_mul_of_pos_right hl hc0).trans_eq (inv_mul_cancel₀ hc0.ne')
  -- Step 2: the Chernoff bound at `t = λ c` for the statistics
  -- `[s I_a(μ̂_s) - 3 log (1 + log s)]⁺ / c - log C` of the arms, which have exponential tails
  have h := streamMeasure_exists_mul_card_mul_add_le_sum_le_of (ν := ν) S
    (F := fun a f s ↦ s * rateFunction id (ν a) ((∑ i ∈ range s, f i) / s) -
      ENNReal.ofReal (3 * log (1 + log s)))
    (fun a s ↦ (measurable_const.mul ((lowerSemicontinuous_rateFunction _ _).measurable.comp
      (by fun_prop))).sub measurable_const)
    (fun a ha ↦ streamMeasure_exists_mul_rateFunction_sub_eq_top (hν a ha) _) hc0 (log C)
    (#S * calibrationExp (x / #S) / c - #S * log C) (g := fun _ ↦ 0)
    (B := ENNReal.ofReal (exp (-x)))
    (fun a ha y hy ↦ by
      simpa only [zero_add] using streamMeasure_exists_le_toReal_div_sub_log_le (hν a ha) hc hc' hy)
    fun T hT hTm hTS ↦ by
      simpa only [Fintype.card_coe,
        exp_neg_mul_mul_inv_one_sub_pow_eq_exp_neg hS.card_pos.ne' hc0 hl0 hlc h_eq] using
        measure_exists_card_mul_add_le_sum_le_exp_mul_inv_one_sub_pow hT hTm monotone_const hTS
          (by positivity) hlc (#S * calibrationExp (x / #S) / c - #S * log C)
  -- Step 3: the threshold of the rescaled statistics is `#S 𝒞^exp(x / #S)`
  have h_thr : c * (#S * 0 + (#S * calibrationExp (x / #S) / c - #S * log C) + #S * log C) =
      #S * calibrationExp (x / #S) := by
    field_simp
    ring
  simpa only [h_thr] using h

/-! ### Runs of an algorithm -/

variable [DecidableEq α] [Countable α] [MeasurableSingletonClass α] {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {alg : Algorithm Unit α ℝ}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {x : ℝ}

/-- **Time-uniform deviations of the empirical means along a run above a monotone threshold**,
for the arms of a set `S`. In a run of any algorithm against `Environment.bandit ν`, let the
rewards of each arm `a ∈ S` be integrable, with rate function `I_a`, let `g` be monotone and
`c > 0`, and suppose that for each arm `a ∈ S` and `y ≥ 0`, the probability that
`c (g s + y) ≤ s I_a(μ̂_s)` for some number `s` of rewards is at most `exp (-y)` in the reward
stream model. Then for `x ≥ #S`, the probability that at some round `t`,
`c (#S g t + x) ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t))`, is at most `(x / #S) ^ #S exp (#S - x)`. -/
private lemma measure_exists_mul_card_mul_add_le_sum_pullCount_mul_rateFunction_le_of
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) {g : ℕ → ℝ} (hg : Monotone g) {c : ℝ} (hc : 0 < c)
    (h_one : ∀ a ∈ S, ∀ y, 0 ≤ y → streamMeasure ν {ω | ∃ s : ℕ, ENNReal.ofReal (c * (g s + y)) ≤
      s * rateFunction id (ν a) ((∑ i ∈ range s, ω i a) / s)} ≤ ENNReal.ofReal (exp (-y)))
    (hx : #S ≤ x) :
    P {ω | ∃ t : ℕ, ENNReal.ofReal (c * (#S * g t + x)) ≤
        ∑ a ∈ S, pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := by
  refine le_trans (measure_mono fun ω hω ↦ ?_)
    ((measure_exists_pullCount_sumRewards_pi_le h fun s y ↦
      ENNReal.ofReal (c * (#S * g (∑ a ∈ S, s a) + x)) ≤
        ∑ a ∈ S, s a * rateFunction id (ν a) (y a / s a)).trans
      (streamMeasure_exists_mul_card_mul_add_le_sum_mul_rateFunction_le_of S hν hg hc h_one hx))
  obtain ⟨t, ht⟩ := hω
  -- the arms of `S` have been pulled at most `t` times in total after `t` rounds
  have h_g := hg (sum_pullCount_le (A := A) S t ω)
  refine ⟨t, le_trans (ENNReal.ofReal_le_ofReal ?_) (by simpa only [empMean] using ht)⟩
  have hc0 := hc.le
  gcongr

/-- **Time-uniform deviations of the empirical means along a run, measured by the rate
functions** (the deviation inequality of [LS, Lemma 33.7], for any integrable rewards), for the
arms of a set `S`. In a run of any algorithm against `Environment.bandit ν`, if the rewards of each
arm `a ∈ S` are integrable, with rate function `I_a`, then for `x ≥ #S`, the probability that at
some round `t`, the pull counts `N_a(t)` and the empirical means `μ̂_a(t)` satisfy
`#S log (2 t (t + 1)) + x ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t))`, is at most
`(x / #S) ^ #S exp (#S - x)`. For `S = univ`, `#S` is the number `K` of arms; for the pairs of
arms, the threshold grows as `2 log (2 t (t + 1))` whatever the number of arms. -/
theorem measure_exists_card_mul_log_add_le_sum_pullCount_mul_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) (hx : #S ≤ x) :
    P {ω | ∃ t : ℕ, ENNReal.ofReal (#S * log (2 * t * (t + 1)) + x) ≤
        ∑ a ∈ S, pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) := by
  simpa only [one_mul] using measure_exists_mul_card_mul_add_le_sum_pullCount_mul_rateFunction_le_of
    h S hν monotone_log_two_mul_mul_add_one one_pos (fun a ha y hy ↦ by
      simpa only [one_mul] using streamMeasure_exists_log_add_le_mul_rateFunction_le (hν a ha) hy)
    hx

/-- **Peeled time-uniform deviations of the empirical means along a run, measured by the rate
functions**, for the arms of a set `S`. In a run of any algorithm against `Environment.bandit ν`,
if the rewards of each arm `a ∈ S` are integrable, with rate function `I_a`, then for `η > 0` and
`x ≥ #S`, the probability that at some round `t`, the pull counts `N_a(t)` and the empirical means
`μ̂_a(t)` satisfy
`2 (#S (η log₂ t + log (2 / (1 - exp (-η)))) + x) ≤ ∑ a ∈ S, N_a(t) I_a(μ̂_a(t))`, with
`log₂ t = Nat.log 2 t`, is at most `(x / #S) ^ #S exp (#S - x)`. -/
theorem measure_exists_two_mul_card_mul_add_le_sum_pullCount_mul_rateFunction_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α)
    (hν : ∀ a ∈ S, Integrable id (ν a)) {η : ℝ} (hη : 0 < η) (hx : #S ≤ x) :
    P {ω | ∃ t : ℕ, ENNReal.ofReal (2 * (#S *
        (η * Nat.log 2 t + log (2 / (1 - exp (-η)))) + x)) ≤
        ∑ a ∈ S, pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal ((x / #S) ^ #S * exp (#S - x)) :=
  measure_exists_mul_card_mul_add_le_sum_pullCount_mul_rateFunction_le_of h S hν
    (g := fun n ↦ η * Nat.log 2 n + log (2 / (1 - exp (-η)))) (fun _ _ h ↦ by dsimp only; gcongr)
    two_pos (fun a ha _ hy ↦
      streamMeasure_exists_two_mul_add_le_mul_rateFunction_le (hν a ha) hη hy) hx

/-- **Time-uniform deviations of the empirical means along a run, measured by the rate
functions** (the deviation inequality of [LS, Lemma 33.7], for any integrable rewards), for all the
`K` arms: the case `S = univ` of
`measure_exists_card_mul_log_add_le_sum_pullCount_mul_rateFunction_le`. In a run of any algorithm
against `Environment.bandit ν`, if the rewards of each arm `a` are integrable, with rate function
`I_a`, then for `x ≥ K`, the probability that at some round `t`,
`K log (2 t (t + 1)) + x ≤ ∑ a, N_a(t) I_a(μ̂_a(t))`, is at most `(x / K) ^ K exp (K - x)`. -/
theorem measure_exists_card_mul_log_add_le_sum_pullCount_mul_rateFunction_le_univ [Fintype α]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hν : ∀ a, Integrable id (ν a))
    (hx : Fintype.card α ≤ x) :
    P {ω | ∃ t : ℕ, ENNReal.ofReal (Fintype.card α * log (2 * t * (t + 1)) + x) ≤
        ∑ a, pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω)} ≤
      ENNReal.ofReal ((x / Fintype.card α) ^ Fintype.card α * exp (Fintype.card α - x)) := by
  have h_dev := measure_exists_card_mul_log_add_le_sum_pullCount_mul_rateFunction_le h univ
    (fun a _ ↦ hν a) (x := x) (by rwa [card_univ])
  rwa [card_univ] at h_dev

/-- **Joint time-uniform deviations of the empirical means along a run with iterated-logarithm
corrections** [KK21, Theorem 7], for the arms of a nonempty finite set `S`. In a run of any
algorithm against `Environment.bandit ν`, if the rewards of each arm `a ∈ S` are integrable, with
rate function `I_a`, then for every real `x`, the probability that at some round `t`, the pull
counts `N_a(t)` and the empirical means `μ̂_a(t)` satisfy
`#S 𝒞^exp(x / #S) ≤ ∑ a ∈ S, [N_a(t) I_a(μ̂_a(t)) - 3 log (1 + log N_a(t))]⁺`, is at most
`exp (-x)`, with `𝒞^exp` the calibration function `LMLExplore.calibrationExp`. The positive parts
are those of the truncated subtraction of `ℝ≥0∞`. -/
theorem measure_exists_card_mul_calibrationExp_le_sum_pullCount_mul_rateFunction_sub_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (S : Finset α) (hS : S.Nonempty)
    (hν : ∀ a ∈ S, Integrable id (ν a)) (x : ℝ) :
    P {ω | ∃ t : ℕ, ENNReal.ofReal (#S * calibrationExp (x / #S)) ≤
        ∑ a ∈ S, (pullCount A a t ω * rateFunction id (ν a) (empMean A R a t ω) -
          ENNReal.ofReal (3 * log (1 + log (pullCount A a t ω))))} ≤
      ENNReal.ofReal (exp (-x)) := by
  refine le_trans (measure_mono fun ω hω ↦ ?_)
    ((measure_exists_pullCount_sumRewards_pi_le h fun s y ↦
      ENNReal.ofReal (#S * calibrationExp (x / #S)) ≤
        ∑ a ∈ S, (s a * rateFunction id (ν a) (y a / s a) -
          ENNReal.ofReal (3 * log (1 + log (s a))))).trans
      (streamMeasure_exists_card_mul_calibrationExp_le_sum_mul_rateFunction_sub_le S hS hν x))
  obtain ⟨t, ht⟩ := hω
  exact ⟨t, by simpa only [empMean] using ht⟩

end LMLExplore
