/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins
public import LMLExplore.Bandits.ThompsonSampling.Basic
public import LMLExplore.Probability.Distributions.Exponential
public import LMLExplore.Probability.Distributions.ExponentialFamily.Exponential
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.Starvation
import LMLExplore.Probability.Kernel.Basic

/-!
# Thompson sampling with the Jeffreys prior is not optimal for exponential arms

The exponential laws `expMeasure l` of positive rates `l` form the natural exponential family of any
of them. [KKM13, Theorem 1] states that Thompson sampling with the Jeffreys prior satisfies
`E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d(μ_a, μ*)` on the bandits whose arms belong to a
one-dimensional canonical exponential family, among which [KKM13, Figure 1] lists the gamma laws of
known shape, hence the exponential laws. This file proves that the statement is false for
exponential arms, although their Jeffreys posteriors are proper after one observation: on a bandit
with a unique best arm, among at least two arms, the regret of this algorithm is eventually at least
`c log n` for a constant `c` larger than the sum above, unless the algorithm is not even consistent.

The Jeffreys prior on the rate `l` is a multiple of `dl / l`, and the posterior of the rate of an
arm pulled `s ≥ 1` times with sum of rewards `S` is the gamma law of shape `s` and rate `S`. After
one reward `S'` of the best arm `b`, the sampled mean of `b` is `1 / l` with `l ∼ Exp(S')`, which
exceeds a fixed level with probability of order `S'`. The first reward of `b` is at most `x / n`
with probability of order `x / n`, and `b` is then not pulled again before round `n` with a
probability bounded below. Such runs cost `∑_{t < n} 1 / t ≈ log n` in expectation, up to a constant
factor, on top of the Lai–Robbins constant (`Bandits/Starvation.lean`).

The hypothesis of `tendsto_expFamilyTS_jeffreysPrior_regret_div_log`
(`Bandits/AsymptoticOptimality.lean`) that the Jeffreys prior is finite on the natural parameters of
the means at most `m`, for every mean `m` of the family, therefore cannot be replaced by the
properness of the posteriors: it fails for exponential laws.

## Main statements

* `expFamilyTSStackLaw_gammaMeasure_jeffreysPrior`, `expFamilyTSStackLaw_expMeasure_jeffreysPrior`:
  for gamma arms of known shape `a`, the mean that Thompson sampling with the Jeffreys prior samples
  for an arm pulled `s ≥ 1` times with sum of rewards `S > 0` is `a / l`, for a rate `l` with the
  gamma law of shape `a s` and rate `S`; exponential arms are the case `a = 1`.
* `ExpFamilyTS.measure_action_eq_and_pullCount_eq_one_le_expMeasure`: an arm `b` pulled once with a
  reward at most `x` is played at a given round with probability at most `x / β`, on the event that
  the empirical mean of another arm is at least `β`.
* `ExpFamilyTS.exists_pos_eventually_div_le_measureReal_pullCount_lt_two_expMeasure`: any arm `b`,
  among at least two arms, is pulled at most once before round `n` with probability at least
  `y / n`, for some `y > 0` and every large `n`.
* `exists_gt_eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_expMeasure`: if Thompson
  sampling with the Jeffreys prior is consistent over the exponential bandits, then on each of them
  with a unique best arm it has regret at least `c log n` for every large `n`, for a constant `c`
  larger than the Lai–Robbins constant.
* `not_forall_tendsto_expFamilyTS_jeffreysPrior_regret_div_log_expMeasure`: the conclusion of
  [KKM13, Theorem 1] fails for some bandit with exponential arms.

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013 (arXiv 1307.3400), Theorem 1 and Figure 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits
open scoped ENNReal Topology

namespace LMLExplore.Bandits

section StackLaw

variable {a r S S' : ℝ} {s : ℕ}

/-- **Thompson sampling with the Jeffreys prior for gamma arms samples from gamma laws**: for the
exponential family of `gammaMeasure a r`, the gamma laws of shape `a`, and its Jeffreys prior, the
perturbation of an arm pulled `s ≠ 0` times with sum of rewards `S > 0` is the mean `a / l` of the
gamma law of shape `a` and rate `l`, for a rate `l` drawn from the gamma law of shape `a s` and rate
`S`. -/
theorem expFamilyTSStackLaw_gammaMeasure_jeffreysPrior (ha : 0 < a) (hr : 0 < r) (hs : s ≠ 0)
    (hS : 0 < S) :
    expFamilyTSStackLaw (gammaMeasure a r) ((gammaMeasure a r).jeffreysPrior id) s S =
      (gammaMeasure (a * s) S).map fun l ↦ ((a / l : ℝ) : EReal) := by
  have hprob := isProbabilityMeasure_expFamilyPosterior_gammaMeasure_jeffreysPrior ha hr hs hS
  rw [expFamilyTSStackLaw_of_ne_zero hs hprob.ne_zero,
    ← map_sub_expFamilyPosterior_gammaMeasure_jeffreysPrior ha hr hs hS,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  -- the posterior is concentrated on the natural parameters `η < r`
  have hη : ∀ᵐ η ∂(gammaMeasure a r).expFamilyPosterior id ((gammaMeasure a r).jeffreysPrior id)
      s S, η < r := by
    rw [Measure.expFamilyPosterior_def, interior_integrableExpSet_id_gammaMeasure ha hr]
    exact ae_cond_mem measurableSet_Iio
  filter_upwards [hη] with η hη
  simp [deriv_cgf_gammaMeasure ha hr hη]

/-- **Thompson sampling with the Jeffreys prior for exponential arms**: the perturbation of an arm
pulled `s ≠ 0` times with sum of rewards `S > 0` is the mean `l⁻¹` of the exponential law of rate
`l`, for a rate `l` drawn from the gamma law of shape `s` and rate `S`. -/
theorem expFamilyTSStackLaw_expMeasure_jeffreysPrior (hr : 0 < r) (hs : s ≠ 0) (hS : 0 < S) :
    expFamilyTSStackLaw (expMeasure r) ((expMeasure r).jeffreysPrior id) s S =
      (gammaMeasure s S).map fun l ↦ ((l⁻¹ : ℝ) : EReal) := by
  simp [expMeasure, expFamilyTSStackLaw_gammaMeasure_jeffreysPrior one_pos hr hs hS]

/-- **An arm pulled once with a small reward is rarely preferred.** Consider an exponential arm
pulled `s ≠ 0` times with sum of rewards `S > 0`, and another one pulled once with reward `S' > 0`.
The perturbation of the second arm in Thompson sampling with the Jeffreys prior is at least that of
the first arm with probability at most `S' (s / S)`: its reward `S'` divided by the empirical mean
of the first arm. -/
theorem lintegral_expFamilyTSStackLaw_expMeasure_jeffreysPrior_one_Ici_le (hr : 0 < r) (hs : s ≠ 0)
    (hS : 0 < S) (hS' : 0 < S') :
    ∫⁻ y, expFamilyTSStackLaw (expMeasure r) ((expMeasure r).jeffreysPrior id) 1 S' (Set.Ici y)
      ∂expFamilyTSStackLaw (expMeasure r) ((expMeasure r).jeffreysPrior id) s S ≤
        ENNReal.ofReal (S' * (s / S)) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs)
  have := isProbabilityMeasure_gammaMeasure hs' hS
  have hS'P := isProbabilityMeasure_expMeasure hS'
  have hpos : ∀ᵐ l ∂gammaMeasure s S, 0 < l := TauCeti.Probability.ae_pos_gammaMeasure _ _
  have hint : Integrable (fun l ↦ l) (gammaMeasure s S) :=
    (TauCeti.Probability.memLp_id_gammaMeasure hs' hS).integrable (by norm_num)
  rw [expFamilyTSStackLaw_expMeasure_jeffreysPrior hr hs hS,
    expFamilyTSStackLaw_expMeasure_jeffreysPrior hr one_ne_zero hS', Nat.cast_one,
    lintegral_map (Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ici_subset_Ici.2 h))
      (by fun_prop)]
  calc ∫⁻ l, (gammaMeasure 1 S').map (fun l ↦ ((l⁻¹ : ℝ) : EReal)) (Set.Ici ((l⁻¹ : ℝ) : EReal))
        ∂gammaMeasure s S
      ≤ ∫⁻ l, ENNReal.ofReal (S' * l) ∂gammaMeasure s S := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpos] with l hl
        rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
        refine (measure_mono_ae (t := Set.Iic l) ?_).trans ?_
        · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 S'] with l' hl' h
          exact (inv_le_inv₀ hl hl').1 (EReal.coe_le_coe_iff.1 h)
        · rw [← expMeasure, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (measureReal_Iic_expMeasure_le_mul hS' hl.le)
    _ = ENNReal.ofReal (S' * (s / S)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul S')
          (hpos.mono fun l hl ↦ mul_nonneg hS'.le hl.le)]
        rw [integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure hs' hS]

/-- The perturbation of an exponential arm pulled `s ≠ 0` times with sum of rewards `S > 0` is
almost surely finite. -/
theorem expFamilyTSStackLaw_expMeasure_jeffreysPrior_singleton_top (hr : 0 < r) (hs : s ≠ 0)
    (hS : 0 < S) :
    expFamilyTSStackLaw (expMeasure r) ((expMeasure r).jeffreysPrior id) s S {⊤} = 0 := by
  have hpre : (fun l : ℝ ↦ ((l⁻¹ : ℝ) : EReal)) ⁻¹' {⊤} = ∅ := by
    ext
    simp
  rw [expFamilyTSStackLaw_expMeasure_jeffreysPrior hr hs hS,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre, measure_empty]

end StackLaw

section Starvation

variable {α Ω : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {r β x : ℝ} {a b : α}

/-- **An arm with a small first reward is rarely pulled again.** Consider a run of Thompson sampling
with the Jeffreys prior for exponential arms, in any environment, and two arms `a ≠ b`. Up to a
factor at most `x / β`, for `β > 0`, the probability that `b` was pulled once before round `n`, with
a reward in `(0, x]`, bounds the probability that moreover `b` is played at round `n` while the sum
of the rewards of `a` is at least `β` times its number of pulls. -/
theorem ExpFamilyTS.measure_action_eq_and_pullCount_eq_one_le_expMeasure [IsFiniteMeasure P]
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {env : Environment Unit α ℝ} (hr : 0 < r)
    (h : IsAlgEnvSeq O A R
      (expFamilyTS (fun _ ↦ expMeasure r) fun _ ↦ (expMeasure r).jeffreysPrior id) env P)
    (hab : a ≠ b) (hβ : 0 < β) (n : ℕ) :
    P {ω | A n ω = b ∧ pullCount A b n ω = 1 ∧ sumRewards A R b n ω ∈ Set.Ioc 0 x ∧
        β * pullCount A a n ω ≤ sumRewards A R a n ω} ≤
      ENNReal.ofReal (x / β) *
        P {ω | pullCount A b n ω = 1 ∧ sumRewards A R b n ω ∈ Set.Ioc 0 x} := by
  rw [expFamilyTS_def] at h
  -- the set of pasts at which the bound on the probability of playing `b` holds
  set s : Set (Hist Unit α ℝ n × Unit) := {y | pullCount' n y.1 b = 1 ∧
    sumRewards' n y.1 b ∈ Set.Ioc 0 x ∧ β * pullCount' n y.1 a ≤ sumRewards' n y.1 a}
  have hs : MeasurableSet s := by
    have h1 (c : α) : Measurable fun y : Hist Unit α ℝ n × Unit ↦ pullCount' n y.1 c :=
      (measurable_pullCount' n c).comp measurable_fst
    have h2 (c : α) : Measurable fun y : Hist Unit α ℝ n × Unit ↦ sumRewards' n y.1 c :=
      (measurable_sumRewards' n c).comp measurable_fst
    exact (h1 b (measurableSet_singleton 1)).inter ((h2 b measurableSet_Ioc).inter
      (measurableSet_le ((measurable_from_nat.comp (h1 a)).const_mul β) (h2 a)))
  have hpre : (fun ω ↦ (history O A R n ω, O n ω)) ⁻¹' s =
      {ω | pullCount A b n ω = 1 ∧ sumRewards A R b n ω ∈ Set.Ioc 0 x ∧
        β * pullCount A a n ω ≤ sumRewards A R a n ω} := by
    ext ω
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← pullCount_eq_pullCount', ← pullCount_eq_pullCount', ← sumRewards_eq_sumRewards',
      ← sumRewards_eq_sumRewards']
  have hrun := PerturbedLeader.measure_preimage_inter_action_eq h n hs b
  have hsm : MeasurableSet ((fun ω ↦ (history O A R n ω, O n ω)) ⁻¹' s) :=
    ((h.measurable_history n).prodMk (h.measurable_obs n)) hs
  calc P {ω | A n ω = b ∧ pullCount A b n ω = 1 ∧ sumRewards A R b n ω ∈ Set.Ioc 0 x ∧
        β * pullCount A a n ω ≤ sumRewards A R a n ω}
      = P ((fun ω ↦ (history O A R n ω, O n ω)) ⁻¹' s ∩ A n ⁻¹' {b}) := by
        rw [hpre]
        congr 1
        ext ω
        simp [and_comm]
    _ ≤ ∫⁻ _ in (fun ω ↦ (history O A R n ω, O n ω)) ⁻¹' s, ENNReal.ofReal (x / β) ∂P := by
        rw [hrun]
        refine setLIntegral_mono measurable_const fun ω hω ↦ ?_
        rw [hpre] at hω
        obtain ⟨hb1, ⟨hSb, hSbx⟩, hSa⟩ := hω
        refine (measure_pi_argmax_eq_le_lintegral _ hab).trans ?_
        rw [expFamilyTSLaw_history, expFamilyTSLaw_history, hb1]
        rcases Nat.eq_zero_or_pos (pullCount A a n ω) with ha0 | ha0
        · rw [ha0, expFamilyTSStackLaw_zero, lintegral_dirac, Set.Ici_top,
            expFamilyTSStackLaw_expMeasure_jeffreysPrior_singleton_top hr one_ne_zero hSb]
          exact zero_le
        have hNa : (0 : ℝ) < pullCount A a n ω := Nat.cast_pos.2 ha0
        have hSa0 : 0 < sumRewards A R a n ω := (mul_pos hβ hNa).trans_le hSa
        refine (lintegral_expFamilyTSStackLaw_expMeasure_jeffreysPrior_one_Ici_le hr ha0.ne' hSa0
          hSb).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [div_eq_mul_one_div x β]
        refine mul_le_mul hSbx ?_ (by positivity) (hSb.le.trans hSbx)
        rw [div_le_div_iff₀ hSa0 hβ]
        linarith
    _ ≤ _ := by
        rw [setLIntegral_const, hpre]
        gcongr
        exact fun hω ↦ hω.1

omit [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSingletonClass α] in
/-- In the reward-stack model of a bandit whose arms `a ≠ b` have the laws `Exp(la)` and `Exp(lb)`,
with probability at least `(3 / 4) P(X ≤ x)`, for `X ∼ Exp(lb)`, the first reward of `b` is at most
`x` and all the sums of the first `s` rewards of `a` are at least `β s`, if `e la β ≤ 1 / 8`. -/
private lemma mul_le_measureReal_streamMeasure {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hab : a ≠ b) {la lb : ℝ} (hla : 0 < la) (hνa : ν a = expMeasure la)
    (hνb : ν b = expMeasure lb) (hβ : 0 < β) (hβa : Real.exp 1 * la * β ≤ 1 / 8) (x : ℝ) :
    3 / 4 * (expMeasure lb).real (Set.Ioc 0 x) ≤ (streamMeasure ν).real
      {z | z 0 b ∈ Set.Ioc 0 x ∧ ∀ s : ℕ, β * s ≤ ∑ i ∈ range s, z i a} := by
  have hlaw (i : ℕ) (c : α) : HasLaw (fun z : ℕ → α → ℝ ↦ z i c) (ν c) (streamMeasure ν) :=
    hasLaw_eval_eval_streamMeasure ν i c
  have hB₁ : MeasurableSet {w : ℕ → ℝ | w 0 ∈ Set.Ioc 0 x} :=
    measurable_pi_apply 0 measurableSet_Ioc
  have hB₂ : MeasurableSet {w : ℕ → ℝ | ∀ s : ℕ, β * s ≤ ∑ i ∈ range s, w i} := by
    rw [Set.ofPred_forall]
    exact .iInter fun s ↦ measurableSet_le measurable_const (by fun_prop)
  have hind := congrArg ENNReal.toReal
    ((indepFun_eval_streamMeasure' ν hab.symm).measure_inter_preimage_eq_mul _ _ hB₁ hB₂)
  rw [ENNReal.toReal_mul] at hind
  simp only [← measureReal_def] at hind
  -- the sums of the rewards of `a` are bounded below with probability at least `3 / 4`
  have h34 : 3 / 4 ≤ (streamMeasure ν).real
      ((fun z n ↦ z n a) ⁻¹' {w : ℕ → ℝ | ∀ s : ℕ, β * s ≤ ∑ i ∈ range s, w i}) := by
    have h := measureReal_exists_sum_range_lt_mul_le (iIndepFun_eval_streamMeasure'' ν a) hla
      (fun i ↦ by simpa only [hνa] using hlaw i a) hβ (by linarith)
    have hc := probReal_compl_eq_one_sub (μ := streamMeasure ν)
      (hB₂.preimage (by fun_prop : Measurable fun (z : ℕ → α → ℝ) n ↦ z n a))
    have hset : ((fun (z : ℕ → α → ℝ) n ↦ z n a) ⁻¹'
        {w : ℕ → ℝ | ∀ s : ℕ, β * s ≤ ∑ i ∈ range s, w i})ᶜ =
          {z | ∃ s : ℕ, ∑ i ∈ range s, z i a < β * s} := by
      ext z
      simp
    rw [hset] at hc
    linarith
  have hb : (streamMeasure ν).real ((fun z n ↦ z n b) ⁻¹' {w : ℕ → ℝ | w 0 ∈ Set.Ioc 0 x}) =
      (expMeasure lb).real (Set.Ioc 0 x) := by
    rw [← hνb, ← (hlaw 0 b).map_eq, map_measureReal_apply (by fun_prop) measurableSet_Ioc,
      Set.preimage_ofPred_eq, Set.preimage]
  rw [hb] at hind
  refine le_of_le_of_eq ?_ hind.symm
  rw [mul_comm]
  gcongr

/-- **Starvation in the array model.** In the array model of Thompson sampling with the Jeffreys
prior on a bandit whose arms `a ≠ b` have the laws `Exp(la)` and `Exp(lb)`, `b` is pulled at most
once before round `n` with probability at least `P(0 < X ≤ x) / 2`, for `X ∼ Exp(lb)`, if
`e la β ≤ 1 / 8` and `n x / β ≤ 1 / 4`. -/
private lemma div_two_le_measureReal_arrayMeasure_pullCount_lt_two
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hr : 0 < r) (hab : a ≠ b) {la lb : ℝ} (hla : 0 < la)
    (hνa : ν a = expMeasure la) (hνb : ν b = expMeasure lb) (hβ : 0 < β)
    (hβa : Real.exp 1 * la * β ≤ 1 / 8) (hx : 0 ≤ x) {n : ℕ} (hxn : n * (x / β) ≤ 1 / 4) :
    (expMeasure lb).real (Set.Ioc 0 x) / 2 ≤ (ArrayModel.arrayMeasure ν).real {ω |
      pullCount (ArrayModel.action (expFamilyTS (fun _ ↦ expMeasure r)
        fun _ ↦ (expMeasure r).jeffreysPrior id)) b n ω < 2} := by
  set alg := expFamilyTS (fun _ : α ↦ expMeasure r) fun _ ↦ (expMeasure r).jeffreysPrior id
    with halg
  set p := (expMeasure lb).real (Set.Ioc 0 x)
  have hrun := ArrayModel.isAlgEnvSeq_bandit alg ν
  set A := ArrayModel.action alg
  set R := ArrayModel.reward alg
  have hsum (c : α) (t : ℕ) (ω : ArrayModel.ProbSpace α ℝ) :
      sumRewards A R c t ω = ∑ i ∈ range (pullCount A c t ω), ω.2 i c :=
    ArrayModel.sumRewards_eq alg c t ω
  have hsnd : HasLaw Prod.snd (streamMeasure ν) (ArrayModel.arrayMeasure ν) := hasLaw_snd_prod _ _
  -- Step 1: the event `G`: a small first reward of `b`, and large partial sums of `a`
  set G : Set (ℕ → α → ℝ) :=
    {z | z 0 b ∈ Set.Ioc 0 x ∧ ∀ s : ℕ, β * s ≤ ∑ i ∈ range s, z i a}
  have hG : MeasurableSet G := by
    have h1 : MeasurableSet {z : ℕ → α → ℝ | z 0 b ∈ Set.Ioc 0 x} :=
      (by fun_prop : Measurable fun z : ℕ → α → ℝ ↦ z 0 b) measurableSet_Ioc
    have h2 : MeasurableSet {z : ℕ → α → ℝ | ∀ s : ℕ, β * s ≤ ∑ i ∈ range s, z i a} := by
      rw [Set.ofPred_forall]
      exact .iInter fun s ↦ measurableSet_le measurable_const (by fun_prop)
    simpa only [G, Set.ofPred_and] using h1.inter h2
  have hGp : 3 / 4 * p ≤ (ArrayModel.arrayMeasure ν).real (Prod.snd ⁻¹' G) := by
    rw [← map_measureReal_apply measurable_snd hG, hsnd.map_eq]
    exact mul_le_measureReal_streamMeasure hab hla hνa hνb hβ hβa x
  -- Step 2: the events `E t` that `b` is pulled at round `t` for the second time, in the event `G`
  set E : ℕ → Set (ArrayModel.ProbSpace α ℝ) := fun t ↦ {ω | A t ω = b ∧ pullCount A b t ω = 1 ∧
    sumRewards A R b t ω ∈ Set.Ioc 0 x ∧ β * pullCount A a t ω ≤ sumRewards A R a t ω}
  have hE (t : ℕ) : (ArrayModel.arrayMeasure ν).real (E t) ≤ x / β * p := by
    have hp : (ArrayModel.arrayMeasure ν) {ω | pullCount A b t ω = 1 ∧
        sumRewards A R b t ω ∈ Set.Ioc 0 x} ≤ ENNReal.ofReal p := by
      have hlaw := ArrayModel.hasLaw_snd_apply_arrayMeasure ν 0 b
      rw [ofReal_measureReal, ← hνb, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioc]
      refine measure_mono fun ω ⟨h1, h2⟩ ↦ ?_
      rwa [hsum, h1, sum_range_one] at h2
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (ExpFamilyTS.measure_action_eq_and_pullCount_eq_one_le_expMeasure hr hrun hab hβ t).trans
      (by gcongr)
  -- Step 3: on `G`, `b` is pulled at most once before `n`, or some `E t` with `t < n` holds
  have hsub : Prod.snd ⁻¹' G ⊆ {ω | pullCount A b n ω < 2} ∪ ⋃ t ∈ range n, E t := by
    rintro ω ⟨hωb, hωa⟩
    by_cases h2 : pullCount A b n ω < 2
    · exact Or.inl h2
    obtain ⟨t, ht, hta, ht1⟩ := exists_lt_action_eq_and_pullCount_eq
      (Nat.lt_of_succ_le (not_lt.1 h2))
    refine Or.inr (Set.mem_biUnion (mem_coe.2 (mem_range.2 ht)) ⟨hta, ht1, ?_, ?_⟩)
    · rwa [hsum, ht1, sum_range_one]
    · rw [hsum]
      exact hωa _
  have hle := (measureReal_mono (μ := ArrayModel.arrayMeasure ν) hsub).trans
    (measureReal_union_le _ _)
  have hU : (ArrayModel.arrayMeasure ν).real (⋃ t ∈ range n, E t) ≤ 1 / 4 * p :=
    calc _ ≤ ∑ t ∈ range n, (ArrayModel.arrayMeasure ν).real (E t) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ range n, x / β * p := sum_le_sum fun t _ ↦ hE t
      _ = n * (x / β) * p := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 / 4 * p := by gcongr
  linarith

/-- **Thompson sampling with the Jeffreys prior starves exponential arms.** On a stochastic bandit
whose arms `a ≠ b` have exponential laws of positive rates, Thompson sampling with the Jeffreys
prior pulls `b` at most once before round `n` with probability at least `y / n`, for some `y > 0`
and every large `n`. The laws of the other arms are arbitrary. -/
theorem ExpFamilyTS.exists_pos_eventually_div_le_measureReal_pullCount_lt_two_expMeasure
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hr : 0 < r) (hab : a ≠ b) {la lb : ℝ} (hla : 0 < la)
    (hlb : 0 < lb) (hνa : ν a = expMeasure la) (hνb : ν b = expMeasure lb) :
    ∃ y > 0, ∀ᶠ n : ℕ in atTop, y / n ≤ (trajMeasure (expFamilyTS (fun _ ↦ expMeasure r)
      fun _ ↦ (expMeasure r).jeffreysPrior id) (Environment.bandit ν)).real
        {ω | pullCount IT.action b n ω < 2} := by
  set alg := expFamilyTS (fun _ : α ↦ expMeasure r) fun _ ↦ (expMeasure r).jeffreysPrior id
  set β := (8 * (Real.exp 1 * la))⁻¹ with hβ_def
  have hβ : 0 < β := by positivity
  refine ⟨lb * β / 16, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈lb * β⌉₊, eventually_ne_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by positivity
  -- the threshold `x = β / (4 n)` for the first reward of `b`
  have hx : 0 ≤ β / (4 * n) := by positivity
  have hlbx : lb * (β / (4 * n)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (by positivity)]
    linarith [Nat.ceil_le.1 hn]
  have hβa : Real.exp 1 * la * β ≤ 1 / 8 := le_of_eq (by rw [hβ_def]; field_simp)
  have hxn : n * (β / (4 * n) / β) ≤ 1 / 4 := le_of_eq (by field_simp)
  have h := div_two_le_measureReal_arrayMeasure_pullCount_lt_two hr hab hla hνa hνb hβ hβa hx hxn
  have hp : (expMeasure lb).real (Set.Ioc 0 (β / (4 * n))) =
      (expMeasure lb).real (Set.Iic (β / (4 * n))) := by
    refine measureReal_congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lb] with l hl
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hl, h⟩⟩
  have hp' := mul_div_two_le_measureReal_Iic_expMeasure hlb hx hlbx
  -- the law of the number of pulls is the same in the array model and on the canonical space
  have htransfer : (trajMeasure alg (Environment.bandit ν)).real
      {ω | pullCount IT.action b n ω < 2} =
        (ArrayModel.arrayMeasure ν).real {ω | pullCount (ArrayModel.action alg) b n ω < 2} := by
    have h2 : MeasurableSet (Set.Iio 2 : Set ℕ) := measurableSet_Iio
    have hmap := congrArg (fun μ : Measure ℕ ↦ μ.real (Set.Iio 2)) ((IT.isAlgEnvSeq_trajMeasure alg
      (Environment.bandit ν)).map_pullCount_eq_arrayMeasure b n)
    rwa [map_measureReal_apply (measurable_pullCount IT.measurable_action b n) h2,
      map_measureReal_apply (measurable_pullCount (ArrayModel.measurable_action alg) b n) h2]
      at hmap
  rw [htransfer]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (hp'.trans_eq hp.symm)
    two_pos.le).trans h)
  field_simp
  norm_num

end Starvation

section NotOptimal

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {r : ℝ}

/-- **Thompson sampling with the Jeffreys prior is not optimal for exponential arms.** Suppose that
Thompson sampling with the Jeffreys prior is consistent over the bandits with at least two arms, all
with exponential laws of positive rates. On each of these bandits with a unique best arm `b`, there
is a constant `c` larger than the Lai–Robbins constant `∑_{a : Δ_a > 0} Δ_a / d(μ_a, μ*)` such that
`c log n ≤ E[R_n]` for every large `n`. -/
theorem exists_gt_eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_expMeasure (hr : 0 < r)
    (halg : IsConsistent
      (expFamilyTS (fun _ ↦ expMeasure r) fun _ ↦ (expMeasure r).jeffreysPrior id)
      {ν : Kernel α ℝ | ∀ a, ν a ∈
        (expMeasure r).expFamily id '' interior (integrableExpSet id (expMeasure r))})
    {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ∀ a, ν a ∈ (expMeasure r).expFamily id '' interior (integrableExpSet id (expMeasure r)))
    {b : α} (hb : ∀ a ≠ b, (ν a)[id] < (ν b)[id]) :
    ∃ c > ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
        gap ν a / (expMeasure r).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id],
      ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ ∫ ω, regret ν IT.action n ω
        ∂trajMeasure (expFamilyTS (fun _ ↦ expMeasure r) fun _ ↦ (expMeasure r).jeffreysPrior id)
          (Environment.bandit ν) := by
  -- the smallest gap `Δ` of the arms other than `b`
  obtain ⟨a, ha, hmin⟩ := (univ.erase b).exists_min_image (gap ν)
    ((exists_ne b).imp fun a ha ↦ mem_erase.2 ⟨ha, mem_univ a⟩)
  have hab : a ≠ b := ne_of_mem_erase ha
  have hΔ0 : 0 < gap ν a := gap_pos_of_forall_lt hb hab
  -- the rates of the exponential laws of the arms `a` and `b`
  have hrate (c : α) : ∃ l > 0, ν c = expMeasure l := by
    have h := hν c
    rw [image_expFamily_expMeasure hr] at h
    obtain ⟨l, hl, h⟩ := h
    exact ⟨l, hl, h.symm⟩
  obtain ⟨la, hla, hνa⟩ := hrate a
  obtain ⟨lb, hlb, hνb⟩ := hrate b
  obtain ⟨y, hy, hstarve⟩ :=
    ExpFamilyTS.exists_pos_eventually_div_le_measureReal_pullCount_lt_two_expMeasure hr hab hla hlb
      hνa hνb
  have hyΔ : 0 < y * gap ν a := mul_pos hy hΔ0
  exact ⟨_, lt_add_of_pos_right _ (half_pos hyΔ),
    eventually_mul_log_le_integral_regret_expFamily_of_le_measureReal_pullCount_lt halg hν
      (fun _ _ ↦ Measure.integral_mem_expFamilyMeans_of_mem_image (hν _)) hΔ0
      (fun c hc ↦ hmin c (mem_erase.2 ⟨hc, mem_univ c⟩)) hy.le hstarve
      (add_lt_add_right (half_lt_self hyΔ) _)⟩

/-- **Counterexample to the asymptotic optimality of Thompson sampling with the Jeffreys prior**
stated in [KKM13, Theorem 1]. For at least two arms, it is false that the expected regret of
Thompson sampling with the Jeffreys prior satisfies
`E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d(μ_a, μ*)` on every bandit whose arms have
exponential laws of positive rates. The Jeffreys posteriors of the family are nevertheless proper
after `s ≠ 0` observations of positive sum
(`isProbabilityMeasure_expFamilyPosterior_gammaMeasure_jeffreysPrior`, for the shape `1`). -/
theorem not_forall_tendsto_expFamilyTS_jeffreysPrior_regret_div_log_expMeasure (hr : 0 < r) :
    ¬ ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
      (∀ a, ν a ∈ (expMeasure r).expFamily id '' interior (integrableExpSet id (expMeasure r))) →
        Tendsto (fun n : ℕ ↦ (∫ ω, regret ν IT.action n ω ∂trajMeasure (expFamilyTS
          (fun _ ↦ expMeasure r) fun _ ↦ (expMeasure r).jeffreysPrior id) (Environment.bandit ν)) /
            Real.log n) atTop
          (𝓝 (∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
            gap ν a / (expMeasure r).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id])) := by
  intro H
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log n :=
    (eventually_gt_atTop 1).mono fun n hn ↦ Real.log_pos (by exact_mod_cast hn)
  -- the limits would make the algorithm consistent
  have halg : IsConsistent
      (expFamilyTS (fun _ ↦ expMeasure r) fun _ ↦ (expMeasure r).jeffreysPrior id)
      {ν : Kernel α ℝ | ∀ a, ν a ∈
        (expMeasure r).expFamily id '' interior (integrableExpSet id (expMeasure r))} :=
    isConsistent_of_eventually_le_mul_log fun ν hν _ ↦ ⟨_, by
      filter_upwards [(H ν hν).eventually_le_const (lt_add_one _), hlog] with n hn hn0
      exact (div_le_iff₀ hn0).1 hn⟩
  -- a bandit whose arm `b` has rate `1` and the others rate `2`
  obtain ⟨b⟩ : Nonempty α := inferInstance
  set l : α → ℝ := fun a ↦ if a = b then 1 else 2
  have hl (a : α) : 0 < l a := by
    simp only [l]
    split_ifs <;> norm_num
  have (a : α) : IsProbabilityMeasure (expMeasure (l a)) := isProbabilityMeasure_expMeasure (hl a)
  set ν : Kernel α ℝ := Kernel.ofFunOfCountable fun a ↦ expMeasure (l a)
  have hν (a : α) : ν a ∈
      (expMeasure r).expFamily id '' interior (integrableExpSet id (expMeasure r)) := by
    rw [image_expFamily_expMeasure hr]
    exact ⟨l a, hl a, rfl⟩
  have hmean (a : α) : (ν a)[id] = (l a)⁻¹ :=
    TauCeti.Probability.integral_id_expMeasure (hl a)
  obtain ⟨c, hc, hcn⟩ :=
    exists_gt_eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_expMeasure hr halg hν (b := b)
      fun a ha ↦ by
        rw [hmean, hmean]
        simp only [l, ha, ite_false, ite_true]
        norm_num
  refine hc.not_ge (ge_of_tendsto (H ν hν) ?_)
  filter_upwards [hcn, hlog] with n hn hn0
  exact (le_div_iff₀ hn0).2 hn

end NotOptimal

end LMLExplore.Bandits
