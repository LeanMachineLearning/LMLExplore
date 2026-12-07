/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SequentialLearning.SumRewards
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasCondDistrib
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
import LMLExplore.InformationTheory.KullbackLeibler.BretagnolleHuber
import LMLExplore.Probability.Distributions.Bernoulli
import LMLExplore.Probability.Moments.KLChernoff
import LMLExplore.Probability.Moments.SubGaussian.Selection
import LMLExplore.SequentialLearning.SumRewards
import Statlib.Divergence.KullbackLeibler.CondKL

/-!
# Offline bandits: the lower confidence bound algorithm and the minimax lower bound

In an offline bandit problem, the learner does not choose the arms: it receives a dataset of `n`
independent pairs `(A i, Y i)`, `i < n`, of an arm `A i` drawn from a behavior law `μ` and a reward
`Y i` with conditional law `R (A i)` given the arm, and outputs one arm. With the counts
`N(a) = pullCount A a n` and the empirical means `r̂(a) = empMean A Y a n` of the dataset, the
lower confidence bound (LCB) algorithm returns an arm that maximizes the pessimistic index
`r̂(a) - √(L / (2 N(a)))`, which is `-1` when `N(a) = 0` [RZMJR21, Algorithm 1]. The confidence
level is `L = log (2 |𝓐| / δ)`.

Pessimism makes the output compete with every arm that the behavior law covers: for rewards in
`[0, 1]`, an arm `a` with `μ {a} ≥ 1 / C`, and `n ≥ 8 C log (1 / δ)`, with probability at least
`1 - 2 δ` the mean reward of the output is at most `min (1, 2 √(C L / n))` below that of `a`
[RZMJR21, (9)]. For an optimal arm `a⋆`, `C = 1 / μ {a⋆}` is the single-policy concentrability
coefficient of the behavior law. No coverage of the other arms is needed, unlike for the arm of
largest empirical mean.

Up to the logarithmic factor `L`, no estimator does better when `C ≥ 2` (the case `C ≥ 2` of
[RZMJR21, Theorem 2]): for
every estimator, a measurable function of the dataset, some instance with rewards in `[0, 1]` and
an optimal arm `a⋆` with `1 ≤ C μ {a⋆}` has expected suboptimality at least
`exp (-1) / 16 * min 1 √(C / n)`.

## Main definitions

* `LMLExplore.ReinforcementLearning.lcbIndex A Y L n a ω`: the lower confidence bound
  `r̂(a) - √(L / (2 N(a)))` of arm `a` from the first `n` samples, and `-1` if `N(a) = 0`.
* `LMLExplore.ReinforcementLearning.lcbArm A Y L n ω`: an arm of largest lower confidence bound.

## Main statements

* `LMLExplore.ReinforcementLearning.measureReal_exists_pullCount_ne_zero_and_lt_abs_empMean_sub_le`:
  the probability that the empirical mean of some sampled arm is more than `√(L / (2 N(a)))` away
  from its mean is at most `2 |𝓐| exp (-L)`, which is `δ` for `L = log (2 |𝓐| / δ)`
  [RZMJR21, Lemma 3].
* `LMLExplore.ReinforcementLearning.measureReal_pullCount_le_mul_div_two_le`: the probability that
  arm `a` is sampled at most `n μ {a} / 2` times is at most `exp (-(n μ {a} / 8))`
  [RZMJR21, Lemma 4].
* `LMLExplore.ReinforcementLearning.integral_sub_integral_lcbArm_le`: if the empirical mean of
  every sampled arm is within `√(L / (2 N(a)))` of its mean, then the mean of the LCB arm is at
  most `2 √(L / (2 N(a)))` below that of every sampled arm `a`.
* `LMLExplore.ReinforcementLearning.measureReal_min_lt_integral_sub_integral_lcbArm_le`: for
  rewards in `[0, 1]`, `1 ≤ C μ {a}` and `8 C log (1 / δ) ≤ n`, the mean reward of the LCB arm is
  more than `min (1, 2 √(C L / n))` below that of `a` with probability at most `2 δ`
  [RZMJR21, (9)].
* `LMLExplore.ReinforcementLearning.exists_mul_min_sqrt_le_integral_sub_integral`: the minimax
  lower bound, the case `C ≥ 2` of [RZMJR21, Theorem 2], with the constant `exp (-1) / 16`.

## Implementation notes

The deviation bound of [RZMJR21, Lemma 3] conditions on the counts. It is the instance of
Hoeffding's inequality for the samples that carry a label,
`LMLExplore.measureReal_sqrt_lt_abs_sum_filter_sub_integral_le`, and its confidence width has no
union bound over the possible counts. The bound on the count of [RZMJR21, Lemma 4] is the
multiplicative Chernoff bound `LMLExplore.measureReal_sum_le_card_mul_div_two_le`.

The lower bound is Le Cam's two-point method, as in [RZMJR21, Appendix A.3], with other instances.
The behavior law puts mass `1 / C` on an arm `a₂` and `1 - 1 / C` on another arm `a₁`, and the
rewards are Bernoulli. The arm `a₂` has mean `1 / 2 + 2 Δ` in the first instance and `1 / 2` in
the second, and every other arm has mean `1 / 2 + Δ`, with `Δ = min 1 √(C / n) / 4`. The
estimator loses `Δ` in the first instance unless it returns `a₂`, and in the second instance when
it returns `a₂`. The two laws of the dataset differ only through the rewards of `a₂`, and their
relative entropy is `n / C` times the binary relative entropy `d(1 / 2 + 2 Δ, 1 / 2) ≤ 16 Δ²`,
at most `1`. The Bretagnolle–Huber inequality `LMLExplore.exp_neg_klDiv_div_two_le` concludes. The
source's instances have the means `1 / 2 ± Δ` at `a₂` and `1 / 2` elsewhere. Here the second mean
at `a₂` is `1 / 2`, at which the `χ²` bound `LMLExplore.klBer_le_ofReal_sq_sub_div` reads
`d(p, 1 / 2) ≤ 4 (p - 1 / 2)²` for every `p ∈ [0, 1]`.

## References

* [RZMJR21] P. Rashidinejad, B. Zhu, C. Ma, J. Jiao and S. Russell, *Bridging offline
  reinforcement learning and imitation learning: a tale of pessimism*, NeurIPS 2021,
  arXiv:2103.12021v1, Algorithm 1, (9), Lemmas 3 and 4, Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Finset Learning
open Real (exp log)

namespace LMLExplore.ReinforcementLearning

variable {Ω 𝓐 : Type*} {mΩ : MeasurableSpace Ω} {m𝓐 : MeasurableSpace 𝓐} [DecidableEq 𝓐]
  {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → ℝ} {L : ℝ} {n : ℕ} {a : 𝓐} {ω : Ω}

/-! ### The algorithm -/

/-- The **lower confidence bound** of arm `a` at confidence level `L`, from the first `n` samples
of a dataset of arms `A` and rewards `Y`: the empirical mean of the arm minus the Hoeffding width
`√(L / (2 N(a)))`, with `N(a)` the number of samples of the arm, and `-1` if the arm has no
sample. -/
noncomputable def lcbIndex (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) (a : 𝓐) (ω : Ω) :
    ℝ :=
  if pullCount A a n ω = 0 then -1 else empMean A Y a n ω - √(L / (2 * pullCount A a n ω))

lemma lcbIndex_def (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) (a : 𝓐) (ω : Ω) :
    lcbIndex A Y L n a ω =
      if pullCount A a n ω = 0 then -1 else empMean A Y a n ω - √(L / (2 * pullCount A a n ω)) :=
  (rfl)

lemma lcbIndex_of_pullCount_eq_zero (h : pullCount A a n ω = 0) : lcbIndex A Y L n a ω = -1 := by
  simp [lcbIndex, h]

lemma lcbIndex_of_pullCount_ne_zero (h : pullCount A a n ω ≠ 0) :
    lcbIndex A Y L n a ω = empMean A Y a n ω - √(L / (2 * pullCount A a n ω)) := by
  simp [lcbIndex, h]

@[fun_prop]
lemma measurable_lcbIndex [MeasurableSingletonClass 𝓐] (hA : ∀ i, Measurable (A i))
    (hY : ∀ i, Measurable (Y i)) (L : ℝ) (n : ℕ) (a : 𝓐) :
    Measurable (lcbIndex A Y L n a) := by
  unfold lcbIndex
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact measurableSet_eq_fun (measurable_pullCount hA a n) measurable_const

/-- The **lower confidence bound algorithm** for offline bandits [RZMJR21, Algorithm 1]: an arm of
largest lower confidence bound `lcbIndex A Y L n a ω`. -/
noncomputable def lcbArm [Fintype 𝓐] [Nonempty 𝓐] (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → ℝ) (L : ℝ)
    (n : ℕ) (ω : Ω) : 𝓐 :=
  argmax fun a ↦ lcbIndex A Y L n a ω

lemma lcbArm_def [Fintype 𝓐] [Nonempty 𝓐] (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ)
    (ω : Ω) :
    lcbArm A Y L n ω = argmax fun a ↦ lcbIndex A Y L n a ω :=
  (rfl)

/-- The arm returned by the lower confidence bound algorithm maximizes the lower confidence
bound. -/
lemma lcbIndex_le_lcbIndex_lcbArm [Fintype 𝓐] [Nonempty 𝓐] :
    lcbIndex A Y L n a ω ≤ lcbIndex A Y L n (lcbArm A Y L n ω) ω := by
  rw [lcbArm_def]
  exact isMaxOn_argmax (fun a ↦ lcbIndex A Y L n a ω) (Set.mem_univ a)

@[fun_prop]
lemma measurable_lcbArm [Fintype 𝓐] [Nonempty 𝓐] [MeasurableSingletonClass 𝓐]
    (hA : ∀ i, Measurable (A i)) (hY : ∀ i, Measurable (Y i)) (L : ℝ) (n : ℕ) :
    Measurable (lcbArm A Y L n) := by
  simp_rw [funext (lcbArm_def A Y L n)]
  exact measurable_argmax.comp (Measurable.of_eval fun a ↦ measurable_lcbIndex hA hY L n a)

/-- **The deterministic core of the guarantee of the lower confidence bound algorithm**: if every
sampled arm has its empirical mean within `√(L / (2 N(a')))` of its mean `r(a')`, and every mean is
at least `-1`, then the mean of the arm returned by the algorithm is at most
`2 √(L / (2 N(a)))` below that of any sampled arm `a`. -/
lemma integral_sub_integral_lcbArm_le [Fintype 𝓐] [Nonempty 𝓐] {R : Kernel 𝓐 ℝ}
    (hR : ∀ a', -1 ≤ (R a')[id])
    (h_dev : ∀ a', pullCount A a' n ω ≠ 0 →
      |empMean A Y a' n ω - (R a')[id]| ≤ √(L / (2 * pullCount A a' n ω)))
    (ha : pullCount A a n ω ≠ 0) :
    (R a)[id] - (R (lcbArm A Y L n ω))[id] ≤ 2 * √(L / (2 * pullCount A a n ω)) := by
  -- every lower confidence bound is below the mean, and the one of `a` within `2 b(a)` of it
  have h_lower a' : lcbIndex A Y L n a' ω ≤ (R a')[id] := by
    by_cases ha' : pullCount A a' n ω = 0
    · rw [lcbIndex_of_pullCount_eq_zero ha']
      exact hR a'
    · rw [lcbIndex_of_pullCount_ne_zero ha']
      linarith [(abs_le.1 (h_dev a' ha')).2]
  have h_upper : (R a)[id] ≤ lcbIndex A Y L n a ω + 2 * √(L / (2 * pullCount A a n ω)) := by
    rw [lcbIndex_of_pullCount_ne_zero ha]
    linarith [(abs_le.1 (h_dev a ha)).1]
  linarith [h_lower (lcbArm A Y L n ω), lcbIndex_le_lcbIndex_lcbArm (A := A) (Y := Y) (L := L)
    (n := n) (a := a) (ω := ω)]

/-! ### Concentration of the counts and of the empirical means -/

variable {P : Measure Ω}

/-- **Deviation of the empirical means of an offline dataset** [RZMJR21, Lemma 3]: for independent
pairs `(A i, Y i)` of measurable arms and rewards such that `R` is the conditional law of the
rewards given the arms, with rewards in `[0, 1]`, the probability that the empirical mean of some
arm with a sample among the first `n` deviates from its mean by more than `√(L / (2 N(a)))` is at
most `2 |𝓐| exp (-L)`, for every `L`. For `L = log (2 |𝓐| / δ)` this is `δ`. -/
theorem measureReal_exists_pullCount_ne_zero_and_lt_abs_empMean_sub_le [Fintype 𝓐]
    [MeasurableSingletonClass 𝓐] {R : Kernel 𝓐 ℝ} (hA : ∀ i, Measurable (A i))
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, Y i ω)) P) (hY : ∀ i, HasCondDistrib (Y i) (A i) R P)
    (hR : ∀ a, ∀ᵐ y ∂(R a), y ∈ Set.Icc 0 1) (L : ℝ) (n : ℕ) :
    P.real {ω | ∃ a, pullCount A a n ω ≠ 0 ∧
        √(L / (2 * pullCount A a n ω)) < |empMean A Y a n ω - (R a)[id]|} ≤
      2 * Fintype.card 𝓐 * exp (-L) := by
  have := h_indep.isProbabilityMeasure
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (g := fun _ ↦ 2 * exp (-L)) fun a _ ↦ ?_).trans_eq ?_)
  swap
  · rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  -- Hoeffding's inequality for the samples of label `a` among the first `n`
  have h := measureReal_sqrt_lt_abs_sum_filter_sub_integral_le (A := fun i : Fin n ↦ A i)
    (Y := fun i : Fin n ↦ Y i) (fun i ↦ hA i) (h_indep.precomp Fin.val_injective) (fun i ↦ hY i)
    (hR a) L
  simp only [sub_zero, one_pow, mul_one] at h
  refine (measureReal_mono fun ω hω ↦ ?_).trans h
  obtain ⟨hN, hω⟩ := hω
  have hN' : (0 : ℝ) < pullCount A a n ω := by positivity
  simp only [Set.mem_ofPred_eq, ← pullCount_eq_card_filter_fin]
  -- `N √(L / (2 N)) = √(N L / 2)` and `N |r̂ - r| = |∑_{A i = a} (Y i - r)|`
  have h_sqrt : √(pullCount A a n ω * L / 2) =
      pullCount A a n ω * √(L / (2 * pullCount A a n ω)) := by
    rw [← Real.sqrt_sq hN'.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN'.le]
    congr 1
    field_simp
  have h_sum : ∑ i ∈ univ.filter (fun i : Fin n ↦ A i ω = a), (Y i ω - ∫ y, y ∂(R a)) =
      pullCount A a n ω * (empMean A Y a n ω - (R a)[id]) := by
    rw [sum_sub_distrib, ← sumRewards_eq_sum_filter_fin, sumRewards_eq_pullCount_mul_empMean hN]
    simp [pullCount_eq_card_filter_fin, mul_sub]
  rw [h_sqrt, h_sum, abs_mul, Nat.abs_cast]
  exact mul_lt_mul_of_pos_left hω hN'

/-- **Concentration of the count of an arm in an offline dataset** [RZMJR21, Lemma 4]: if the arms
`A i` are independent with law `μ`, then the arm `a` is sampled at most
`n μ {a} / 2` times among the first `n` samples with probability at most
`exp (-(n μ {a} / 8))`. -/
theorem measureReal_pullCount_le_mul_div_two_le [MeasurableSingletonClass 𝓐] {μ : Measure 𝓐}
    (h_indep : iIndepFun A P) (hμ : ∀ i, HasLaw (A i) μ P) (a : 𝓐) (n : ℕ) :
    P.real {ω | (pullCount A a n ω : ℝ) ≤ n * μ.real {a} / 2} ≤ exp (-(n * μ.real {a} / 8)) := by
  have := h_indep.isProbabilityMeasure
  -- the multiplicative Chernoff bound for the indicators of `A i = a`
  have h := measureReal_sum_le_card_mul_div_two_le (m := μ.real {a}) (s := range n)
    (h_indep.comp (fun _ ↦ ({a} : Set 𝓐).indicator 1) fun _ ↦
      measurable_one.indicator (measurableSet_singleton a))
    (fun i _ ↦ (measurable_one.indicator (measurableSet_singleton a)).comp_aemeasurable
      (hμ i).aemeasurable)
    (fun i _ ↦ .of_forall fun ω ↦ by
      by_cases h : A i ω = a <;> simp [h])
    (fun i _ ↦ by
      rw [(hμ i).integral_comp
        (measurable_one.indicator (measurableSet_singleton a)).aestronglyMeasurable,
        integral_indicator_one (measurableSet_singleton a)])
  simp only [card_range] at h
  refine le_of_eq_of_le ?_ (h.trans_eq (by ring_nf))
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, pullCount_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Function.comp_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
    mul_div_assoc]

/-! ### The guarantee of the lower confidence bound algorithm -/

/-- **The guarantee of the lower confidence bound algorithm** [RZMJR21, (9)]: let the dataset be
independent pairs `(A i, Y i)` of a measurable arm with law `μ` and a reward with conditional law
`R (A i)`, for a Markov kernel `R` with rewards in `[0, 1]`, and let `a` be an arm covered by the
behavior law, `1 ≤ C μ {a}`. For `δ > 0` and `n ≥ 8 C log (1 / δ)`, with `L = log (2 |𝓐| / δ)`,
the mean reward of the arm returned by the lower confidence bound algorithm from the first `n`
samples at level `L` is more than `min (1, 2 √(C L / n))` below that of `a` with probability at
most `2 δ`. The source states it for an optimal arm `a`. -/
theorem measureReal_min_lt_integral_sub_integral_lcbArm_le [Fintype 𝓐] [Nonempty 𝓐]
    [MeasurableSingletonClass 𝓐] {μ : Measure 𝓐} {R : Kernel 𝓐 ℝ} [IsMarkovKernel R]
    (hA : ∀ i, Measurable (A i)) (h_indep : iIndepFun (fun i ω ↦ (A i ω, Y i ω)) P)
    (hμ : ∀ i, HasLaw (A i) μ P) (hY : ∀ i, HasCondDistrib (Y i) (A i) R P)
    (hR : ∀ a, ∀ᵐ y ∂(R a), y ∈ Set.Icc 0 1) {C δ : ℝ} (hC : 1 ≤ C * μ.real {a}) (hδ : 0 < δ)
    (hn : 8 * C * log (1 / δ) ≤ n) :
    P.real {ω | min 1 (2 * √(C * log (2 * Fintype.card 𝓐 / δ) / n)) <
        (R a)[id] - (R (lcbArm A Y (log (2 * Fintype.card 𝓐 / δ)) n ω))[id]} ≤ 2 * δ := by
  have := h_indep.isProbabilityMeasure
  rcases le_or_gt (1 / 2) δ with hδ2 | hδ2
  · exact measureReal_le_one.trans (by linarith)
  set L := log (2 * Fintype.card 𝓐 / δ)
  have hcard : (1 : ℝ) ≤ Fintype.card 𝓐 := by exact_mod_cast Fintype.card_pos
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hm1 : μ.real {a} ≤ 1 := by
    rw [← (hμ 0).map_eq, map_measureReal_apply (hA 0) (measurableSet_singleton a)]
    exact measureReal_le_one
  have hC0 : 0 < C := by nlinarith [measureReal_nonneg (μ := μ) (s := {a})]
  have hlogδ : 0 ≤ log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hmean a : (R a)[id] ∈ Set.Icc 0 1 := integral_id_mem_Icc_of_ae_mem_Icc (hR a)
  -- Step 1: the deviation event of the empirical means has probability at most `δ`
  have h_dev := measureReal_exists_pullCount_ne_zero_and_lt_abs_empMean_sub_le hA h_indep hY
    hR L n
  replace h_dev : _ ≤ δ := h_dev.trans_eq (by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp)
  -- Step 2: the count of `a` is at most `n μ {a} / 2` with probability at most `δ`
  have h_count := measureReal_pullCount_le_mul_div_two_le (A := A)
    (h_indep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst) hμ a n
  have h_exp : exp (-(n * μ.real {a} / 8)) ≤ δ := by
    rw [← Real.exp_log hδ]
    gcongr
    -- `-log δ = log (1 / δ) ≤ n / (8 C) ≤ n μ {a} / 8`
    rw [← neg_le_neg_iff, ← Real.log_inv, ← one_div]
    nlinarith
  -- Step 3: outside both events, the LCB arm is at most `min (1, 2 √(C L / n))` below `a`
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (h_dev.trans_eq (by ring)) (h_count.trans h_exp)) |>.trans_eq (two_mul δ).symm)
  by_contra h_good
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_le]
    at h_good hω
  obtain ⟨h_dev_ω, h_count_ω⟩ := h_good
  have hN : (0 : ℝ) < pullCount A a n ω := lt_of_le_of_lt (by positivity) h_count_ω
  have hN0 : pullCount A a n ω ≠ 0 := by exact_mod_cast hN.ne'
  have h_core := integral_sub_integral_lcbArm_le (fun a' ↦ by linarith [(hmean a').1]) h_dev_ω hN0
  -- the width of `a` is at most `√(C L / n)`, since `2 N(a) > n μ {a} ≥ n / C`
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hN0
    · exact_mod_cast hn
  have h_width : √(L / (2 * pullCount A a n ω)) ≤ √(C * L / n) := by
    have h1 : (n : ℝ) ≤ C * (2 * pullCount A a n ω) := by
      nlinarith [mul_le_mul_of_nonneg_left hC hn0.le, mul_lt_mul_of_pos_left h_count_ω hC0]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hL]
  refine hω.not_ge (le_min ?_ ?_)
  · linarith [(hmean a).2, (hmean (lcbArm A Y L n ω)).1]
  · linarith

end LMLExplore.ReinforcementLearning

/-! ### The minimax lower bound -/

open InformationTheory
open scoped ENNReal unitInterval

namespace LMLExplore.ReinforcementLearning

variable {𝓐 : Type*} {m𝓐 : MeasurableSpace 𝓐} [MeasurableSingletonClass 𝓐] {a : 𝓐}

/-- The reward kernel of the instances of the minimax lower bound: the arm `b` has the Bernoulli
law of mean `θ` on `{0, 1}`, and every other arm the Bernoulli law of mean `m`. -/
private noncomputable def lowerBoundKernel (b : 𝓐) (θ m : I) : Kernel 𝓐 ℝ :=
  open Classical in
  Kernel.piecewise (measurableSet_singleton b) (Kernel.const 𝓐 Ber((1 : ℝ), 0, θ))
    (Kernel.const 𝓐 Ber((1 : ℝ), 0, m))

private instance (b : 𝓐) (θ m : I) : IsMarkovKernel (lowerBoundKernel b θ m) := by
  unfold lowerBoundKernel
  infer_instance

private lemma lowerBoundKernel_apply_self (b : 𝓐) (θ m : I) :
    lowerBoundKernel b θ m b = Ber((1 : ℝ), 0, θ) := by
  simp [lowerBoundKernel, Kernel.piecewise_apply]

private lemma lowerBoundKernel_apply_of_ne {b : 𝓐} (θ m : I) (ha : a ≠ b) :
    lowerBoundKernel b θ m a = Ber((1 : ℝ), 0, m) := by
  simp [lowerBoundKernel, Kernel.piecewise_apply, ha]

private lemma integral_id_lowerBoundKernel_self (b : 𝓐) (θ m : I) :
    (lowerBoundKernel b θ m b)[id] = (θ : ℝ) := by
  simp [lowerBoundKernel_apply_self, integral_bernoulliMeasure]

private lemma integral_id_lowerBoundKernel_of_ne {b : 𝓐} (θ m : I) (ha : a ≠ b) :
    (lowerBoundKernel b θ m a)[id] = (m : ℝ) := by
  simp [lowerBoundKernel_apply_of_ne θ m ha, integral_bernoulliMeasure]

private lemma ae_mem_Icc_lowerBoundKernel (b : 𝓐) (θ m : I) (a : 𝓐) :
    ∀ᵐ y ∂(lowerBoundKernel b θ m a), y ∈ Set.Icc 0 1 := by
  rcases eq_or_ne a b with rfl | ha
  · simpa [lowerBoundKernel_apply_self] using ae_mem_uIcc_bernoulliMeasure 1 0 θ
  · simpa [lowerBoundKernel_apply_of_ne θ m ha] using ae_mem_uIcc_bernoulliMeasure 1 0 m

/-- The relative entropy between the laws of a sample of two instances that differ only at the arm
`b` is the binary relative entropy of the means of `b` times the mass of `b`. -/
private lemma klDiv_compProd_lowerBoundKernel (μ : Measure 𝓐) [IsFiniteMeasure μ] (b : 𝓐)
    (θ θ' m : I) :
    klDiv (μ ⊗ₘ lowerBoundKernel b θ m) (μ ⊗ₘ lowerBoundKernel b θ' m) = klBer θ θ' * μ {b} := by
  -- `condKL κ η μ` is by definition `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`
  have h_eq : klDiv (μ ⊗ₘ lowerBoundKernel b θ m) (μ ⊗ₘ lowerBoundKernel b θ' m) =
      ∫⁻ a, klDiv (lowerBoundKernel b θ m a) (lowerBoundKernel b θ' m a) ∂μ :=
    condKL_eq_lintegral
  have h_ind : (fun a ↦ klDiv (lowerBoundKernel b θ m a) (lowerBoundKernel b θ' m a)) =
      ({b} : Set 𝓐).indicator fun _ ↦ klBer θ θ' := by
    ext a
    rcases eq_or_ne a b with rfl | ha
    · simp [lowerBoundKernel_apply_self]
    · simp [lowerBoundKernel_apply_of_ne _ _ ha, ha]
  rw [h_eq, h_ind, lintegral_indicator_const (measurableSet_singleton b)]

/-- The expected gap between the mean of an arm `c` and the mean of the arm returned by a
measurable estimator `â`, split on the event that `â` returns `b`. -/
private lemma integral_sub_integral_lowerBoundKernel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] {â : Ω → 𝓐} (hâ : Measurable â) (b c : 𝓐) (θ m : I) :
    ∫ ω, ((lowerBoundKernel b θ m c)[id] - (lowerBoundKernel b θ m (â ω))[id]) ∂P =
      ((lowerBoundKernel b θ m c)[id] - θ) * P.real (â ⁻¹' {b}) +
        ((lowerBoundKernel b θ m c)[id] - m) * P.real (â ⁻¹' {b})ᶜ := by
  have hE : MeasurableSet (â ⁻¹' {b}) := hâ (measurableSet_singleton b)
  have h : (fun ω ↦ (lowerBoundKernel b θ m c)[id] - (lowerBoundKernel b θ m (â ω))[id]) =
      (â ⁻¹' {b}).indicator (fun _ ↦ (lowerBoundKernel b θ m c)[id] - (θ : ℝ)) +
        (â ⁻¹' {b})ᶜ.indicator (fun _ ↦ (lowerBoundKernel b θ m c)[id] - (m : ℝ)) := by
    ext ω
    rcases eq_or_ne (â ω) b with hω | hω
    · rw [Pi.add_apply, Set.indicator_of_mem (by simp [hω]),
        Set.indicator_of_notMem (by simp [hω]), hω, integral_id_lowerBoundKernel_self, add_zero]
    · rw [Pi.add_apply, Set.indicator_of_notMem (by simpa using hω),
        Set.indicator_of_mem (by simpa using hω), integral_id_lowerBoundKernel_of_ne _ _ hω,
        zero_add]
  rw [h, integral_add' ((integrable_const _).indicator hE)
      ((integrable_const _).indicator hE.compl),
    integral_indicator_const _ hE, integral_indicator_const _ hE.compl, smul_eq_mul, smul_eq_mul,
    mul_comm, mul_comm (P.real _)]

/-- If the mean of the arm `b` is `1 / 2` in the second instance, the relative entropy between the
laws of `n` independent samples of the two instances is at most `4 n (θ - 1 / 2)² μ {b}`. -/
private lemma klDiv_pi_lowerBoundKernel_le (μ : Measure 𝓐) [IsProbabilityMeasure μ] (n : ℕ)
    (b : 𝓐) {θ θ' : I} (m : I) (hθ' : (θ' : ℝ) = 1 / 2) :
    klDiv (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ lowerBoundKernel b θ m)
        (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ lowerBoundKernel b θ' m) ≤
      ENNReal.ofReal (n * (4 * (θ - 1 / 2) ^ 2) * μ.real {b}) := by
  have h_bin : klBer θ θ' ≤ ENNReal.ofReal (4 * (θ - 1 / 2) ^ 2) := by
    refine (klBer_le_ofReal_sq_sub_div θ.property (by rw [hθ']; constructor <;> norm_num)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hθ']
    ring
  calc _ = n * (klBer θ θ' * μ {b}) := by
        rw [klDiv_pi_const, Fintype.card_fin, klDiv_compProd_lowerBoundKernel]
    _ ≤ n * (ENNReal.ofReal (4 * (θ - 1 / 2) ^ 2) * ENNReal.ofReal (μ.real {b})) := by
        rw [ofReal_measureReal]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- `n min (1, √(C / n))² ≤ C` for `C ≥ 0`. -/
private lemma natCast_mul_min_one_sqrt_sq_le {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    n * min 1 √(C / n) ^ 2 ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hC
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc n * min 1 √(C / n) ^ 2 ≤ n * √(C / n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2)
          n.cast_nonneg
    _ = C := by
        rw [Real.sq_sqrt (by positivity)]
        field_simp

/-- **The minimax lower bound for offline bandits**, the case `C ≥ 2` of [RZMJR21, Theorem 2]: with
at least two arms, let `â` be an estimator, a measurable function of a dataset of `n` pairs of an
arm and a reward. There is an offline bandit with a behavior law `μ` and a Markov kernel `R` of
rewards in `[0, 1]`, and an optimal arm `b` covered by the behavior law, `1 ≤ C μ {b}`, such that
the expected suboptimality `r(b) - r(â)` of the estimator, under the law of `n` independent pairs of
law `μ ⊗ₘ R`, is at least `exp (-1) / 16 * min 1 √(C / n)`. Up to constants and the logarithmic
factor `L`, this is the rate `min (1, 2 √(C L / n))` of the guarantee
`measureReal_min_lt_integral_sub_integral_lcbArm_le` of the lower confidence bound algorithm. -/
theorem exists_mul_min_sqrt_le_integral_sub_integral [Nontrivial 𝓐] {C : ℝ} (hC : 2 ≤ C)
    (n : ℕ) {â : (Fin n → 𝓐 × ℝ) → 𝓐} (hâ : Measurable â) :
    ∃ (μ : Measure 𝓐) (_ : IsProbabilityMeasure μ) (R : Kernel 𝓐 ℝ) (_ : IsMarkovKernel R)
      (b : 𝓐), (∀ a, ∀ᵐ y ∂(R a), y ∈ Set.Icc 0 1) ∧ (∀ a, (R a)[id] ≤ (R b)[id]) ∧
      1 ≤ C * μ.real {b} ∧
      exp (-1) / 16 * min 1 √(C / n) ≤
        ∫ D, ((R b)[id] - (R (â D))[id]) ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ R) := by
  obtain ⟨a₁, a₂, h12⟩ := exists_pair_ne 𝓐
  have hC0 : 0 < C := by linarith
  -- Step 1: the two instances. The behavior law puts mass `1 / C` on `a₂` and `1 - 1 / C` on
  -- `a₁`. The arm `a₂` has mean `1 / 2 + 2 Δ` in the first instance and `1 / 2` in the second,
  -- every other arm has mean `1 / 2 + Δ`, with `Δ = min 1 √(C / n) / 4`.
  set Δ := min 1 √(C / n) / 4 with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ ≤ 1 / 4 := by linarith [min_le_left 1 √(C / n)]
  let p : I := ⟨1 / C, by positivity, by rw [div_le_one hC0]; linarith⟩
  let m : I := ⟨1 / 2 + Δ, by linarith, by linarith⟩
  let θ₁ : I := ⟨1 / 2 + 2 * Δ, by linarith, by linarith⟩
  let θ₂ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure 𝓐 := Ber(a₂, a₁, p)
  let P₁ := Measure.pi fun _ : Fin n ↦ μ ⊗ₘ lowerBoundKernel a₂ θ₁ m
  let P₂ := Measure.pi fun _ : Fin n ↦ μ ⊗ₘ lowerBoundKernel a₂ θ₂ m
  have hμ₂ : μ.real {a₂} = 1 / C := by
    rw [measureReal_def, bernoulliMeasure_apply_singleton_left h12.symm p,
      ENNReal.toReal_ofReal p.property.1]
  have hμ₁ : μ.real {a₁} = 1 - 1 / C := by
    rw [measureReal_def, bernoulliMeasure_apply_singleton_right h12.symm p,
      ENNReal.toReal_ofReal (sub_nonneg.2 p.property.2)]
  have hE : MeasurableSet (â ⁻¹' {a₂}) := hâ (measurableSet_singleton a₂)
  -- Step 2: the estimator loses `Δ` when it misses `a₂` in the first instance, and when it
  -- returns `a₂` in the second instance
  have h_risk₁ : ∫ D, ((lowerBoundKernel a₂ θ₁ m a₂)[id] - (lowerBoundKernel a₂ θ₁ m (â D))[id])
      ∂P₁ = Δ * P₁.real (â ⁻¹' {a₂})ᶜ := by
    rw [integral_sub_integral_lowerBoundKernel P₁ hâ, integral_id_lowerBoundKernel_self, sub_self,
      zero_mul, zero_add]
    simp only [θ₁, m]
    ring
  have h_risk₂ : ∫ D, ((lowerBoundKernel a₂ θ₂ m a₁)[id] - (lowerBoundKernel a₂ θ₂ m (â D))[id])
      ∂P₂ = Δ * P₂.real (â ⁻¹' {a₂}) := by
    rw [integral_sub_integral_lowerBoundKernel P₂ hâ, integral_id_lowerBoundKernel_of_ne _ _ h12,
      sub_self, zero_mul, add_zero]
    simp only [θ₂, m]
    ring
  -- Step 3: the relative entropy between the laws of the datasets is at most `1`
  have h_kl : klDiv P₁ P₂ ≤ 1 := by
    refine (klDiv_pi_lowerBoundKernel_le μ n a₂ m rfl).trans (ENNReal.ofReal_le_one.2 ?_)
    have h_sq : 4 * ((θ₁ : ℝ) - 1 / 2) ^ 2 = min 1 √(C / n) ^ 2 := by
      simp only [θ₁]
      rw [hΔ]
      ring
    rw [hμ₂, h_sq, mul_one_div, div_le_one hC0]
    exact natCast_mul_min_one_sqrt_sq_le hC0.le n
  -- Step 4: by the Bretagnolle–Huber inequality, the two errors sum to at least `exp (-1) / 2`
  have h_bh : exp (-1) / 2 ≤ P₁.real (â ⁻¹' {a₂})ᶜ + P₂.real (â ⁻¹' {a₂}) := by
    have h := exp_neg_klDiv_div_two_le (μ := P₁) (ν := P₂) hE.compl
      (ne_top_of_le_ne_top ENNReal.one_ne_top h_kl)
    rw [compl_compl] at h
    refine le_trans ?_ h
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (h_kl.trans_eq ENNReal.ofReal_one.symm)
  have h_min : exp (-1) / 16 * min 1 √(C / n) = Δ * (exp (-1) / 4) := by
    rw [hΔ]
    ring
  -- Step 5: the instance with the larger error
  have hm₁ : (m : ℝ) ≤ θ₁ := by simp only [m, θ₁]; linarith
  have hm₂ : (θ₂ : ℝ) ≤ m := by simp only [m, θ₂]; linarith
  rcases le_total (P₂.real (â ⁻¹' {a₂})) (P₁.real (â ⁻¹' {a₂})ᶜ) with h | h
  · refine ⟨μ, inferInstance, lowerBoundKernel a₂ θ₁ m, inferInstance, a₂,
      ae_mem_Icc_lowerBoundKernel a₂ θ₁ m, fun a ↦ ?_, ?_, ?_⟩
    · rcases eq_or_ne a a₂ with rfl | ha
      · exact le_rfl
      · rw [integral_id_lowerBoundKernel_of_ne _ _ ha, integral_id_lowerBoundKernel_self]
        exact hm₁
    · rw [hμ₂, mul_one_div_cancel hC0.ne']
    · rw [h_risk₁, h_min]
      gcongr
      linarith
  · refine ⟨μ, inferInstance, lowerBoundKernel a₂ θ₂ m, inferInstance, a₁,
      ae_mem_Icc_lowerBoundKernel a₂ θ₂ m, fun a ↦ ?_, ?_, ?_⟩
    · rw [integral_id_lowerBoundKernel_of_ne _ _ h12]
      rcases eq_or_ne a a₂ with rfl | ha
      · rw [integral_id_lowerBoundKernel_self]
        exact hm₂
      · rw [integral_id_lowerBoundKernel_of_ne _ _ ha]
    · rw [hμ₁, mul_sub, mul_one_div_cancel hC0.ne']
      linarith
    · rw [h_risk₂, h_min]
      gcongr
      linarith

end LMLExplore.ReinforcementLearning
