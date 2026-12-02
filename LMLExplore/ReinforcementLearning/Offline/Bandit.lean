/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SequentialLearning.SumRewards
public import Mathlib.Probability.HasCondDistrib
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.Probability.Moments.KLChernoff
import LMLExplore.Probability.Moments.SubGaussian.Selection

/-!
# The lower confidence bound algorithm for offline bandits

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

## Implementation notes

The deviation bound of [RZMJR21, Lemma 3] conditions on the counts. It is the instance of
Hoeffding's inequality for the samples that carry a label,
`LMLExplore.measureReal_sqrt_lt_abs_sum_filter_sub_integral_le`, and its confidence width has no
union bound over the possible counts. The bound on the count of [RZMJR21, Lemma 4] is the
multiplicative Chernoff bound `LMLExplore.measureReal_sum_le_card_mul_div_two_le`.

## References

* [RZMJR21] P. Rashidinejad, B. Zhu, C. Ma, J. Jiao and S. Russell, *Bridging offline
  reinforcement learning and imitation learning: a tale of pessimism*, NeurIPS 2021,
  arXiv:2103.12021v1, Algorithm 1, (9), Lemmas 3 and 4.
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

/-- The count of arm `a` among the first `n` samples is the number of indices `i : Fin n` with
`A i = a`. -/
private lemma pullCount_eq_card_filter_fin :
    pullCount A a n ω = #(univ.filter fun i : Fin n ↦ A i ω = a) := by
  rw [pullCount_eq_sum, card_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if A i ω = a then 1 else 0)]

/-- The sum of the rewards of arm `a` among the first `n` samples is their sum over the indices
`i : Fin n` with `A i = a`. -/
private lemma sumRewards_eq_sum_filter_fin :
    sumRewards A Y a n ω = ∑ i ∈ univ.filter (fun i : Fin n ↦ A i ω = a), Y i ω := by
  rw [sumRewards, sum_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if A i ω = a then Y i ω else 0)]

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
    rw [sum_sub_distrib, ← sumRewards_eq_sum_filter_fin, sum_const, ← pullCount_eq_card_filter_fin,
      sumRewards_eq_pullCount_mul_empMean hN, nsmul_eq_mul, mul_sub]
    simp only [id_eq]
  rw [h_sqrt, h_sum, abs_mul, Nat.abs_cast]
  exact mul_lt_mul_of_pos_left hω hN'

/-- **Concentration of the count of an arm in an offline dataset** [RZMJR21, Lemma 4]: if the arms
`A i` are independent and measurable with law `μ`, then the arm `a` is sampled at most
`n μ {a} / 2` times among the first `n` samples with probability at most
`exp (-(n μ {a} / 8))`. -/
theorem measureReal_pullCount_le_mul_div_two_le [MeasurableSingletonClass 𝓐] {μ : Measure 𝓐}
    (hA : ∀ i, Measurable (A i)) (h_indep : iIndepFun A P) (hμ : ∀ i, HasLaw (A i) μ P)
    (a : 𝓐) (n : ℕ) :
    P.real {ω | (pullCount A a n ω : ℝ) ≤ n * μ.real {a} / 2} ≤ exp (-(n * μ.real {a} / 8)) := by
  have := h_indep.isProbabilityMeasure
  -- the multiplicative Chernoff bound for the indicators of `A i = a`
  have hX i : Measurable fun ω ↦ ({a} : Set 𝓐).indicator (1 : 𝓐 → ℝ) (A i ω) :=
    (measurable_one.indicator (measurableSet_singleton a)).comp (hA i)
  have h := measureReal_sum_le_card_mul_div_two_le (m := μ.real {a}) (s := range n)
    (h_indep.comp (fun _ ↦ ({a} : Set 𝓐).indicator 1) fun _ ↦
      measurable_one.indicator (measurableSet_singleton a))
    (fun i _ ↦ (hX i).aemeasurable)
    (fun i _ ↦ .of_forall fun ω ↦ by
      by_cases h : A i ω = a <;> simp [h])
    (fun i _ ↦ by
      rw [(hμ i).integral_comp
        (measurable_one.indicator (measurableSet_singleton a)).aestronglyMeasurable,
        integral_indicator_one (measurableSet_singleton a)])
    measureReal_nonneg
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
  have h_count := measureReal_pullCount_le_mul_div_two_le hA
    (h_indep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst) hμ a n
  have h_exp : exp (-(n * μ.real {a} / 8)) ≤ δ := by
    rw [← Real.exp_log hδ, Real.exp_le_exp, ← neg_le_neg_iff, neg_neg, ← Real.log_inv,
      ← one_div]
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
