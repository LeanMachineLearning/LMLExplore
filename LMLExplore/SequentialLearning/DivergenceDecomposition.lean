/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.Algorithm
public import LMLExplore.SequentialLearning.Environments.KeyDetermined
public import LMLExplore.SequentialLearning.FiniteActions
public import LMLExplore.SequentialLearning.StoppedHistory
public import LMLExplore.SequentialLearning.Wald
public import LeanMachineLearning.SequentialLearning.DivergenceDecomposition

import LMLExplore.InformationTheory.KullbackLeibler.ChainRule

/-!
# The divergence decomposition, regrouped by keys, and the chain rule at a stopping time

Run one algorithm against two environments. The relative entropy between the laws of the histories
of the first `M` rounds is the expected sum over the rounds `t < M` of the divergences between the
observation kernels and between the feedback kernels of the two environments. If both environments
are determined by the same countably many keys (`Environment.IsKeyDetermined`), with feedback
kernels `ηY`, `ηY'` and observation kernels `ηO`, `ηO'` on the keys, and have the same law of the
first observation, this file regroups the sum by the key of the round:
`KL = ∑ k, (E[N_k(M - 1)] KL(ηO k ‖ ηO' k) + E[N_k(M)] KL(ηY k ‖ ηY' k))`, where `N_k(n)` is the
number of rounds before `n` with key `k`. The regrouping is
`LMLExplore.lintegral_sum_add_sum_eq_tsum_pullCount`, one of the Wald identities of
`LMLExplore/SequentialLearning/Wald.lean`. The key of round `M - 1` determines the law of the
observation of round `M`, which is not part of the history of the first `M` rounds: this is why
`N_k(M - 1)` weighs the observations. With the observation of round `M` added to the history, the
relative entropy is `∑ k, E[N_k(M)] (KL(ηO k ‖ ηO' k) + KL(ηY k ‖ ηY' k))`. The statements about
one algorithm in two environments and their keys assume countably generated spaces of observations
and of feedback, and a countable space of keys with measurable singletons.

For two stationary environments with reward kernels `κ` and `κ'` and a finite set of actions, the
key of a round is its action, the observations carry no information, and the decomposition by keys
is the *divergence decomposition* of bandit lower bounds [LS, Lemma 15.1]:
`KL = ∑ a, E[N_a(M)] KL(κ a ‖ κ' a)`, where `N_a(M) = pullCount A a M` is the number of rounds
before `M` at which `a` was played. It regroups by actions the sum over the rounds
`∑ t < M, E[KL(κ (A t) ‖ κ' (A t))]` of LML's `IsAlgEnvSeq.klDiv_map_history_bandit`.

At a stopping time `τ`, the hitting time of a stopping rule `S`, the chain rule bounds the
relative entropy between the laws of the histories stopped by `S` under any two
algorithm-environment pairs `(alg, env)` and `(alg', env')` by the series over the rounds `t` of
the divergences of the step of round `t`, on the event that `S` has not stopped after the first `t`
rounds under `(alg, env)`. For countably generated spaces and a `τ` that is almost surely finite
under `(alg, env)`, this series is
`E[∑ t < τ, KL(stepKernel alg env t (H t) ‖ stepKernel alg' env' t (H t))]`. For one algorithm
against two environments determined by the same keys and an almost surely finite `τ`, it gives
`KL ≤ ∑ k, (E[N_k(τ - 1)] KL(ηO k ‖ ηO' k) + E[N_k(τ)] KL(ηY k ‖ ηY' k))`, and for two stationary
environments `KL ≤ ∑ a, E[N_a(τ)] KL(κ a ‖ κ' a)`. These are the changes of measure behind the lower
bounds of reinforcement learning and of bandit identification.

The bound is an equality when `τ` is almost surely finite under both pairs. At a fixed time `M`,
the divergence between the laws of the histories stopped at `M`, the histories of the first
`min M τ` rounds, is the sum over the rounds `t < M` of the same terms, without any finiteness
assumption. For one algorithm against two stationary environments, the equality reads
`KL = ∑ a, E[N_a(τ)] KL(κ a ‖ κ' a)`.

## Main statements

* `Learning.IsAlgEnvSeq.klDiv_map_history_eq_sum_pullCount`: the divergence decomposition for two
  stationary environments.
* `Learning.IsAlgEnvSeq.klDiv_map_history_eq_lintegral_pullCount_mul`: if the reward kernels
  agree outside the action `i`, then `KL = E[N_i(M)] KL(κ i ‖ κ' i)`.
* `Learning.IsAlgEnvSeq.klDiv_map_history_le_ofReal_integral_pullCount_mul`: if moreover
  `KL(κ i ‖ κ' i) ≤ c`, then `KL ≤ E[N_i(M)] c`.
* `Learning.IsAlgEnvSeq.klDiv_map_history_le_ofReal_integral_pullCount_comp_mul`: the same bound
  for reward kernels that agree outside the set of the actions with a given key.
* `Learning.klDiv_stoppedHistMeasure_le_tsum`: the chain rule at a stopping time for any two
  algorithm-environment pairs, as a series over the rounds of the divergences of the steps, with
  the law of the history restricted to the histories after which `S` has not stopped.
* `Learning.IsAlgEnvSeq.klDiv_map_stoppedProcess_sigmaHistory_eq_sum`: the chain rule at a bounded
  stopping time, with equality, for the histories stopped at a fixed time `M`.
* `Learning.klDiv_stoppedHistMeasure_eq_tsum`: the chain rule at a stopping time is an equality
  when the hitting time is almost surely finite under both pairs.
* `Learning.klDiv_stoppedHistMeasure_le_lintegral`,
  `Learning.klDiv_stoppedHistMeasure_eq_lintegral`: their integral forms
  `KL ≤ E[∑ t < τ, KL(stepKernel alg env t (H t) ‖ stepKernel alg' env' t (H t))]`, for countably
  generated spaces and an almost surely finite hitting time `τ`, with equality when `τ` is also
  almost surely finite under `(alg', env')`.
* `Learning.IsAlgEnvSeq.klDiv_restrict_compProd_stepKernel`: for one algorithm against two
  environments, the divergence of the step of round `t` on an event of the history of the first `t`
  rounds is the expectation on that event of the divergence between the observation kernels plus
  the divergence between the feedback kernels.
* `Learning.IsAlgEnvSeq.klDiv_map_history_eq_lintegral_sum`: for one algorithm against two
  environments, the divergence between the laws of the histories of the first `M` rounds is the
  expected sum of these divergences over the rounds before `M`.
* `Learning.IsAlgEnvSeq.klDiv_map_history_obs_eq_lintegral_sum`: the same with the observation of
  round `M`, whose divergence adds that of the observation kernels of round `M`.
* `Learning.Environment.IsKeyDetermined.klDiv_map_history_eq_tsum`,
  `Learning.Environment.IsKeyDetermined.klDiv_map_history_obs_eq_tsum`: the divergence
  decomposition by keys, for the history of the first `M` rounds, and with the observation of
  round `M`.
* `Learning.Environment.IsKeyDetermined.klDiv_stoppedHistMeasure_le_tsum`,
  `Learning.Environment.IsKeyDetermined.klDiv_stoppedHistMeasure_le_tsum_mul_add`: the divergence
  decomposition by keys at an almost surely finite stopping time `τ`, with the counts `N_k(τ - 1)`
  for the observations, and with the counts `N_k(τ)` for both.
* `Learning.Environment.IsKeyDetermined.klDiv_stoppedHistMeasure_eq_tsum`: the first of these two
  bounds is an equality when `τ` is also almost surely finite under the second environment.
* `Learning.klDiv_stoppedHistMeasure_le`: for two stationary environments, at a stopping time,
  `KL(stoppedHistMeasure alg (Environment.bandit κ) S ‖
    stoppedHistMeasure alg (Environment.bandit κ') S) ≤ ∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)` when the
  hitting time `τ` of `S` is almost surely finite under `κ`.
* `Learning.klDiv_stoppedHistMeasure_eq`: the same decomposition with equality when `τ` is also
  almost surely finite under `κ'`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Lemma 15.1.
* E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016), proof of Lemma 1, for the decomposition at a
  stopping time.
* A. Garivier, P. Ménard and G. Stoltz, *Explore first, exploit next: the true shape of regret in
  bandit problems*, Mathematics of Operations Research 44(2) (2019), Section 2, for the chain rule
  at a stopping time.
* O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning in finite
  MDPs: minimax lower bounds revisited*, ALT (2021), arXiv:2010.03531, Lemma 5, for the
  decomposition by the state-action pairs of a Markov decision process.
* The proofs of the fixed-horizon statements are adapted from the formalization in the LMLPapers
  project
  (`LMLPapers/LeanMachineLearning/SequentialLearning/DivergenceDecomposition.lean`).
* The proof of the equality at a stopping time, by induction over the histories stopped at a
  fixed time and truncation of the stopped history, is adapted from the formalization in the
  Essakine2026Tight project (`RemyDegenne/Essakine2026Tight`, Apache 2.0,
  `ForLMLExplore/InformationTheory/KLStoppedPrefix.lean`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal

namespace Learning

section ChainRule

/-! ### The chain rule at a stopping time

Let `τ` be the hitting time of a stopping rule `S`. The algorithm `alg'.piecewise` and the
environment `env'.piecewise` below follow `(alg', env')` until `τ` and `(alg, env)` afterwards.
Their stopped history has the same law as under `(alg', env')` (`stoppedHistMeasure_congr`), and
the divergence between their trajectory and the trajectory under `(alg, env)` only collects the
rounds before `τ` (`klDiv_compProd_piecewise`). The data processing inequality for the stopped
history, a function of the trajectory, gives the bound. The partial sums of the series are the
divergences between the laws of the histories stopped at a fixed time
(`IsAlgEnvSeq.klDiv_map_stoppedProcess_sigmaHistory_eq_sum`), which are truncations of the stopped
histories when `τ` is almost surely finite under both pairs: the data processing inequality for
the truncation gives the converse. -/

variable {𝓞 𝓐 𝓨 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {alg alg' : Algorithm 𝓞 𝓐 𝓨} {env env' : Environment 𝓞 𝓐 𝓨}
  {S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)}

/-- **Chain rule at a bounded stopping time.** For two algorithms `alg`, `alg'` run against two
environments `env`, `env'` and a measurable stopping rule `S` with hitting time `τ`, the divergence
between the laws of the histories stopped at the time `M`, that is of the histories of the first
`min M τ` rounds, is the sum over the rounds `t < M` of the divergences of the step at round `t`,
where the law of the history of the first `t` rounds under `(alg, env)` is restricted to the
histories after which `S` has not stopped. -/
theorem IsAlgEnvSeq.klDiv_map_stoppedProcess_sigmaHistory_eq_sum {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {O : ℕ → Ω → 𝓞} {X : ℕ → Ω → 𝓐}
    {Y : ℕ → Ω → 𝓨} {O' : ℕ → Ω' → 𝓞} {X' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓨}
    (h : IsAlgEnvSeq O X Y alg env P) (h' : IsAlgEnvSeq O' X' Y' alg' env' P')
    (hS : MeasurableSet S) (M : ℕ) :
    klDiv (P.map (stoppedProcess (sigmaHistory O X Y)
      (fun ω ↦ Function.hittingAfter (sigmaHistory O X Y · ω) S 0) M))
        (P'.map (stoppedProcess (sigmaHistory O' X' Y')
          (fun ω ↦ Function.hittingAfter (sigmaHistory O' X' Y' · ω) S 0) M)) =
      ∑ t ∈ range M, klDiv
        ((P.map (history O X Y t)).restrict (notStoppedSet S t) ⊗ₘ stepKernel alg env t)
        ((P.map (history O X Y t)).restrict (notStoppedSet S t) ⊗ₘ stepKernel alg' env' t) := by
  have hO := h.measurable_obs
  have hX := h.measurable_action
  have hY := h.measurable_feedback
  have hO' := h'.measurable_obs
  have hX' := h'.measurable_action
  have hY' := h'.measurable_feedback
  induction M with
  | zero =>
    simp only [stoppedProcess_sigmaHistory_zero, Measure.map_const, measure_univ, one_smul,
      klDiv_self, range_zero, sum_empty]
  | succ M ih =>
    have hN := measurableSet_notStoppedSet hS M
    have hT : MeasurableSet (Sigma.mk M '' notStoppedSet S M) :=
      (measurableEmbedding_sigmaMk M).measurableSet_image.2 hN
    -- The image by `Sigma.mk M` of a measure restricted to `notStoppedSet S M` lives on the
    -- histories of `M` rounds in `notStoppedSet S M`.
    have h_supp (μ : Measure (Hist 𝓞 𝓐 𝓨 M)) :
        (μ.restrict (notStoppedSet S M)).map (Sigma.mk M) (Sigma.mk M '' notStoppedSet S M)ᶜ =
          0 := by
      rw [Measure.map_apply (measurable_sigmaMk M) hT.compl, Set.preimage_compl,
        Set.preimage_image_eq _ sigma_mk_injective, Measure.restrict_apply hN.compl,
        Set.compl_inter_self, measure_empty]
    -- Split the laws of the histories stopped at the times `M` and `M + 1` according to whether
    -- round `M` is played. The two parts have disjoint supports, so that the divergences add up,
    -- and on the event that round `M` is played the chain rule for the step of round `M` applies.
    rw [sum_range_succ, ← ih, map_stoppedProcess_sigmaHistory_succ_eq_add hO hX hY hS M,
      map_stoppedProcess_sigmaHistory_succ_eq_add hO' hX' hY' hS M,
      map_stoppedProcess_sigmaHistory_eq_add (P := P) hO hX hY hS M,
      map_stoppedProcess_sigmaHistory_eq_add (P := P') hO' hX' hY' hS M,
      klDiv_add_add_of_measure_eq_zero (measurableSet_sigma_fst_le M)
        (map_stoppedProcess_sigmaHistory_apply_compl_fst_le hO hX hY
          (measurable_hittingAfter_sigmaHistory hO hX hY hS) M)
        (map_stoppedProcess_sigmaHistory_apply_compl_fst_le hO' hX' hY'
          (measurable_hittingAfter_sigmaHistory hO' hX' hY' hS) M)
        (Measure.map_sigmaMk_succ_apply_fst_le _) (Measure.map_sigmaMk_succ_apply_fst_le _),
      klDiv_add_add_of_measure_eq_zero hT.compl
        (by rw [compl_compl]
            exact map_restrict_stoppedProcess_sigmaHistory_apply_image_notStoppedSet hO hX hY hS M)
        (by rw [compl_compl]
            exact map_restrict_stoppedProcess_sigmaHistory_apply_image_notStoppedSet hO' hX' hY'
              hS M)
        (h_supp _) (h_supp _),
      klDiv_map_measurableEmbedding _ _ (measurableEmbedding_sigmaMk (M + 1)),
      klDiv_map_measurableEmbedding _ _ (measurableEmbedding_sigmaMk M),
      h.map_restrict_history_succ hN, h'.map_restrict_history_succ hN, klDiv_map_measurableEquiv,
      klDiv_compProd_eq_add, add_assoc]

/-- **Chain rule at a stopping time.** For two algorithms `alg`, `alg'` run against two
environments `env`, `env'` and a measurable stopping rule `S`, the divergence between the laws of
the histories stopped by `S` is at most the series over the rounds `t` of the divergences of the
step at round `t`, where the law of the history of the first `t` rounds under `(alg, env)` is
restricted to the histories after which `S` has not stopped. -/
theorem klDiv_stoppedHistMeasure_le_tsum (hS : MeasurableSet S) :
    klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg' env' S) ≤
      ∑' t, klDiv
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg env t)
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg' env' t) := by
  have hs : ∀ n, MeasurableSet (notStoppedSet S n) := measurableSet_notStoppedSet hS
  -- The stopped history under the pair that switches to `(alg, env)` at the stopping time has
  -- the same law as under `(alg', env')`.
  have h_swap : stoppedHistMeasure alg' env' S =
      stoppedHistMeasure (alg'.piecewise _ hs alg) (env'.piecewise _ hs env) S :=
    stoppedHistMeasure_congr hS fun _ _ hx ↦ (stepKernel_piecewise_of_mem alg' alg hx).symm
  have h := IT.isAlgEnvSeq_trajMeasure alg env
  have h' := IT.isAlgEnvSeq_trajMeasure (alg'.piecewise _ hs alg) (env'.piecewise _ hs env)
  have h_chain := h.klDiv_map_trajectory_stepKernel h'
  rw [h.map_trajectory, h'.map_trajectory] at h_chain
  calc klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg' env' S)
      ≤ klDiv (trajMeasure alg env)
          (trajMeasure (alg'.piecewise _ hs alg) (env'.piecewise _ hs env)) := by
        rw [h_swap, stoppedHistMeasure, stoppedHistMeasure]
        exact klDiv_map_le _ _ (measurable_stoppedValue_sigmaHistory IT.measurable_obs
          IT.measurable_action IT.measurable_feedback (measurable_hittingAfter_sigmaHistory
            IT.measurable_obs IT.measurable_action IT.measurable_feedback hS))
    _ = _ := by
        classical
        rw [h_chain]
        exact tsum_congr fun t ↦ by rw [stepKernel_piecewise, klDiv_compProd_piecewise]

/-- **Chain rule at a stopping time**, with equality. For two algorithms `alg`, `alg'` run against
two environments `env`, `env'` and a measurable stopping rule `S` whose hitting time is almost
surely finite under both pairs, the divergence between the laws of the histories stopped by `S`
is the series over the rounds `t` of the divergences of the step at round `t`, where the law of
the history of the first `t` rounds under `(alg, env)` is restricted to the histories after which
`S` has not stopped. -/
theorem klDiv_stoppedHistMeasure_eq_tsum (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤)
    (hτ' : ∀ᵐ ω ∂(trajMeasure alg' env'),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg' env' S) =
      ∑' t, klDiv
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg env t)
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg' env' t) := by
  refine le_antisymm (klDiv_stoppedHistMeasure_le_tsum hS)
    (ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_)
  have hτm := measurable_hittingAfter_sigmaHistory (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨)
    IT.measurable_obs IT.measurable_action IT.measurable_feedback hS
  -- The sum over the rounds `t < M` is the divergence between the laws of the histories stopped
  -- at the time `M`, which are the truncations to at most `M` rounds of the stopped histories.
  rw [← (IT.isAlgEnvSeq_trajMeasure alg env).klDiv_map_stoppedProcess_sigmaHistory_eq_sum
      (IT.isAlgEnvSeq_trajMeasure alg' env') hS M,
    map_stoppedProcess_sigmaHistory_eq_map_truncHist IT.measurable_obs IT.measurable_action
      IT.measurable_feedback hτm hτ M,
    map_stoppedProcess_sigmaHistory_eq_map_truncHist IT.measurable_obs IT.measurable_action
      IT.measurable_feedback hτm hτ' M, stoppedHistMeasure, stoppedHistMeasure]
  exact klDiv_map_le _ _ (measurable_truncHist M)

/-- For countably generated spaces and a hitting time `τ` of `S` that is almost surely finite
under `(alg, env)`, the series of the chain rule at a stopping time is
`E[∑ t < τ, KL(stepKernel alg env t (H t) ‖ stepKernel alg' env' t (H t))]`. -/
private lemma tsum_klDiv_restrict_compProd_stepKernel_eq_lintegral
    [MeasurableSpace.CountablyGenerated 𝓞] [MeasurableSpace.CountablyGenerated 𝓐]
    [MeasurableSpace.CountablyGenerated 𝓨] (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    ∑' t, klDiv
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg env t)
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg' env' t) =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat
          (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)),
        klDiv (stepKernel alg env t (history IT.obs IT.action IT.feedback t ω))
          (stepKernel alg' env' t (history IT.obs IT.action IT.feedback t ω))
        ∂(trajMeasure alg env) := by
  have hH (t : ℕ) : Measurable (history (IT.obs (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨)) IT.action
      IT.feedback t) :=
    measurable_history IT.measurable_obs IT.measurable_action IT.measurable_feedback t
  have hf (t : ℕ) : Measurable fun ω ↦
      klDiv (stepKernel alg env t (history IT.obs IT.action IT.feedback t ω))
        (stepKernel alg' env' t (history IT.obs IT.action IT.feedback t ω)) :=
    (measurable_klDiv _ _).comp (hH t)
  refine (tsum_congr fun t ↦ ?_).trans
    (tsum_setLIntegral_notStoppedSet IT.measurable_obs IT.measurable_action IT.measurable_feedback
      hS hτ hf)
  rw [← condKL, condKL_eq_lintegral,
    setLIntegral_map (measurableSet_notStoppedSet hS t) (measurable_klDiv _ _) (hH t)]

/-- **Chain rule at a stopping time**, integral form. For two algorithms `alg`, `alg'` run against
two environments `env`, `env'` with countably generated spaces of observations, actions and
feedback, and a measurable stopping rule `S` whose hitting time `τ` is almost surely finite under
`(alg, env)`, the divergence between the laws of the histories stopped by `S` is at most
`E[∑ t < τ, KL(stepKernel alg env t (H t) ‖ stepKernel alg' env' t (H t))]`, where `H t` is the
history of the first `t` rounds under `(alg, env)`. -/
theorem klDiv_stoppedHistMeasure_le_lintegral [MeasurableSpace.CountablyGenerated 𝓞]
    [MeasurableSpace.CountablyGenerated 𝓐] [MeasurableSpace.CountablyGenerated 𝓨]
    (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg' env' S) ≤
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat
          (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)),
        klDiv (stepKernel alg env t (history IT.obs IT.action IT.feedback t ω))
          (stepKernel alg' env' t (history IT.obs IT.action IT.feedback t ω))
        ∂(trajMeasure alg env) :=
  (klDiv_stoppedHistMeasure_le_tsum hS).trans_eq
    (tsum_klDiv_restrict_compProd_stepKernel_eq_lintegral hS hτ)

/-- **Chain rule at a stopping time**, integral form with equality. For two algorithms `alg`,
`alg'` run against two environments `env`, `env'` with countably generated spaces of
observations, actions and feedback, and a measurable stopping rule `S` whose hitting time `τ` is
almost surely finite under both pairs, the divergence between the laws of the histories stopped by
`S` is `E[∑ t < τ, KL(stepKernel alg env t (H t) ‖ stepKernel alg' env' t (H t))]`, where `H t`
is the history of the first `t` rounds under `(alg, env)`. -/
theorem klDiv_stoppedHistMeasure_eq_lintegral [MeasurableSpace.CountablyGenerated 𝓞]
    [MeasurableSpace.CountablyGenerated 𝓐] [MeasurableSpace.CountablyGenerated 𝓨]
    (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤)
    (hτ' : ∀ᵐ ω ∂(trajMeasure alg' env'),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg' env' S) =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat
          (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)),
        klDiv (stepKernel alg env t (history IT.obs IT.action IT.feedback t ω))
          (stepKernel alg' env' t (history IT.obs IT.action IT.feedback t ω))
        ∂(trajMeasure alg env) :=
  (klDiv_stoppedHistMeasure_eq_tsum hS hτ hτ').trans
    (tsum_klDiv_restrict_compProd_stepKernel_eq_lintegral hS hτ)

end ChainRule

section OneAlgorithm

/-! ### One algorithm run against two environments

The two step kernels share the policy of the algorithm, so that the divergence of a round is the
sum of the divergences of its observation and of its feedback. -/

variable {𝓞 𝓐 𝓨 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} [MeasurableSpace.CountablyGenerated 𝓞]
  [MeasurableSpace.CountablyGenerated 𝓨] {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
  {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
  {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {O' : ℕ → Ω' → 𝓞}
  {A' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓨} {alg : Algorithm 𝓞 𝓐 𝓨} {env env' : Environment 𝓞 𝓐 𝓨}

omit [MeasurableSpace.CountablyGenerated 𝓨] in
/-- The divergence between the observation kernels of a round, at the history before the round, is
a measurable function of the outcome. -/
private lemma measurable_klDiv_obs (h : IsAlgEnvSeq O A Y alg env P) (t : ℕ) :
    Measurable fun ω ↦
      klDiv (env.obs t (history O A Y t ω)) (env'.obs t (history O A Y t ω)) :=
  (measurable_klDiv _ _).comp (h.measurable_history t)

/-- The sum of the divergences between the observation kernels and between the feedback kernels of a
round is a measurable function of the outcome. -/
private lemma measurable_klDiv_obs_add_klDiv_feedback (h : IsAlgEnvSeq O A Y alg env P) (t : ℕ) :
    Measurable fun ω ↦
      klDiv (env.obs t (history O A Y t ω)) (env'.obs t (history O A Y t ω)) +
        klDiv (env.feedback t ((history O A Y t ω, O t ω), A t ω))
          (env'.feedback t ((history O A Y t ω, O t ω), A t ω)) :=
  (measurable_klDiv_obs h t).add ((measurable_klDiv _ _).comp
    (((h.measurable_history t).prodMk (h.measurable_obs t)).prodMk (h.measurable_action t)))

/-- The divergence of round `t` of one algorithm run against two environments, with the law of the
history of the first `t` rounds restricted to a measurable set `s`, is the expectation, on the event
that this history belongs to `s`, of the sum of the divergence between the observation kernels at
the history and of the divergence between the feedback kernels at the history, the observation and
the action. -/
lemma IsAlgEnvSeq.klDiv_restrict_compProd_stepKernel [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg env P) (env' : Environment 𝓞 𝓐 𝓨) {t : ℕ}
    {s : Set (Hist 𝓞 𝓐 𝓨 t)} (hs : MeasurableSet s) :
    klDiv ((P.map (history O A Y t)).restrict s ⊗ₘ stepKernel alg env t)
        ((P.map (history O A Y t)).restrict s ⊗ₘ stepKernel alg env' t) =
      ∫⁻ ω in history O A Y t ⁻¹' s,
        (klDiv (env.obs t (history O A Y t ω)) (env'.obs t (history O A Y t ω)) +
          klDiv (env.feedback t ((history O A Y t ω, O t ω), A t ω))
            (env'.feedback t ((history O A Y t ω, O t ω), A t ω))) ∂P := by
  have hX : Measurable fun ω ↦ ((history O A Y t ω, O t ω), A t ω) :=
    ((h.measurable_history t).prodMk (h.measurable_obs t)).prodMk (h.measurable_action t)
  -- The restriction to `s` of the law of the history, followed by the observation and the action
  -- of round `t`, is the restricted joint law of the history, the observation and the action.
  have h_joint : (P.map (history O A Y t)).restrict s ⊗ₘ env.obs t ⊗ₘ alg.policy t =
      (P.map fun ω ↦ ((history O A Y t ω, O t ω), A t ω)).restrict ((s ×ˢ .univ) ×ˢ .univ) := by
    rw [Measure.compProd_restrict_left _ _ hs, Measure.compProd_restrict_left _ _ (hs.prod .univ),
      ← (h.hasCondDistrib_obs t).map_eq, ← (h.hasCondDistrib_action t).map_eq]
  have h_pre : (fun ω ↦ ((history O A Y t ω, O t ω), A t ω)) ⁻¹' ((s ×ˢ .univ) ×ˢ .univ) =
      history O A Y t ⁻¹' s := by
    ext; simp
  -- The chain rule, for the observation, the action, which has the same kernel in both steps, and
  -- the feedback.
  have h_chain : klDiv ((P.map (history O A Y t)).restrict s ⊗ₘ stepKernel alg env t)
        ((P.map (history O A Y t)).restrict s ⊗ₘ stepKernel alg env' t) =
      condKL (env.obs t) (env'.obs t) ((P.map (history O A Y t)).restrict s) +
        condKL (env.feedback t) (env'.feedback t)
          ((P.map fun ω ↦ ((history O A Y t ω, O t ω), A t ω)).restrict
            ((s ×ˢ .univ) ×ˢ .univ)) := by
    simp_rw [stepKernel_def, klDiv_compProd_assoc]
    rw [klDiv_compProd_eq_add, klDiv_compProd_left, h_joint, condKL, condKL]
  rw [h_chain, condKL_eq_lintegral, condKL_eq_lintegral,
    lintegral_add_left (measurable_klDiv_obs h t)]
  congr 1
  · exact setLIntegral_map hs (measurable_klDiv _ _) (h.measurable_history t)
  · rw [setLIntegral_map ((hs.prod .univ).prod .univ) (measurable_klDiv _ _) hX, h_pre]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- **Divergence decomposition** for one algorithm run against two environments: the divergence
between the laws of the histories of the first `M` rounds is the expected sum over the rounds
`t < M` of the divergence between the observation kernels at the history and of the divergence
between the feedback kernels at the history, the observation and the action. -/
lemma IsAlgEnvSeq.klDiv_map_history_eq_lintegral_sum (h : IsAlgEnvSeq O A Y alg env P)
    (h' : IsAlgEnvSeq O' A' Y' alg env' P') (M : ℕ) :
    klDiv (P.map (history O A Y M)) (P'.map (history O' A' Y' M)) =
      ∫⁻ ω, ∑ t ∈ range M,
        (klDiv (env.obs t (history O A Y t ω)) (env'.obs t (history O A Y t ω)) +
          klDiv (env.feedback t ((history O A Y t ω, O t ω), A t ω))
            (env'.feedback t ((history O A Y t ω, O t ω), A t ω))) ∂P := by
  rw [h.klDiv_map_history_stepKernel h',
    lintegral_finsetSum _ fun t _ ↦ measurable_klDiv_obs_add_klDiv_feedback h t]
  refine sum_congr rfl fun t _ ↦ ?_
  simpa using h.klDiv_restrict_compProd_stepKernel env' (t := t) MeasurableSet.univ

/-- **Divergence decomposition** for one algorithm run against two environments, with the next
observation: the divergence between the joint laws of the history of the first `M` rounds and of the
observation of round `M` is the expected sum over the rounds `t < M` of the divergence between the
observation kernels and of the divergence between the feedback kernels, plus the divergence between
the observation kernels of round `M`. -/
lemma IsAlgEnvSeq.klDiv_map_history_obs_eq_lintegral_sum (h : IsAlgEnvSeq O A Y alg env P)
    (h' : IsAlgEnvSeq O' A' Y' alg env' P') (M : ℕ) :
    klDiv (P.map fun ω ↦ (history O A Y M ω, O M ω))
        (P'.map fun ω ↦ (history O' A' Y' M ω, O' M ω)) =
      ∫⁻ ω, (∑ t ∈ range M,
          (klDiv (env.obs t (history O A Y t ω)) (env'.obs t (history O A Y t ω)) +
            klDiv (env.feedback t ((history O A Y t ω, O t ω), A t ω))
              (env'.feedback t ((history O A Y t ω, O t ω), A t ω))) +
        klDiv (env.obs M (history O A Y M ω)) (env'.obs M (history O A Y M ω))) ∂P := by
  -- The chain rule splits off the observation of round `M`, given the history of the first `M`
  -- rounds, whose divergence is the expectation of the divergence between the observation kernels.
  rw [(h.hasCondDistrib_obs M).map_eq, (h'.hasCondDistrib_obs M).map_eq, klDiv_compProd_eq_add,
    ← condKL, condKL_eq_lintegral, lintegral_map (measurable_klDiv _ _) (h.measurable_history M)]
  -- The divergence between the laws of the histories is the expected sum over the rounds `t < M`.
  rw [h.klDiv_map_history_eq_lintegral_sum h', ← lintegral_add_right _ (measurable_klDiv_obs h M)]

variable {S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)}

/-- For one algorithm run against two environments and a hitting time `τ` of `S` that is almost
surely finite under the first one, the series of the chain rule at a stopping time is the expected
sum over the rounds `t < τ` of the divergence between the observation kernels and of the divergence
between the feedback kernels. -/
private lemma tsum_klDiv_restrict_compProd_stepKernel_eq_lintegral_add (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    ∑' t, klDiv
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg env t)
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg env' t) =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat
          (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)),
        (klDiv (env.obs t (history IT.obs IT.action IT.feedback t ω))
            (env'.obs t (history IT.obs IT.action IT.feedback t ω)) +
          klDiv (env.feedback t ((history IT.obs IT.action IT.feedback t ω, IT.obs t ω),
              IT.action t ω))
            (env'.feedback t ((history IT.obs IT.action IT.feedback t ω, IT.obs t ω),
              IT.action t ω))) ∂(trajMeasure alg env) := by
  have h := IT.isAlgEnvSeq_trajMeasure alg env
  exact (tsum_congr fun t ↦ h.klDiv_restrict_compProd_stepKernel env'
    (measurableSet_notStoppedSet hS t)).trans (tsum_setLIntegral_notStoppedSet IT.measurable_obs
      IT.measurable_action IT.measurable_feedback hS hτ
        (measurable_klDiv_obs_add_klDiv_feedback h))

/-! ### Key-determined environments

The observation of round `t + 1` is drawn from the key of round `t`, and the first observation has
the same law in the two environments. Hence a history of `n` rounds collects the divergences of
its `n` feedbacks, and the divergences of the observations drawn from the keys of its first `n - 1`
rounds. The sums over the rounds are regrouped by keys by the Wald identity
`LMLExplore.lintegral_sum_add_sum_eq_tsum_pullCount`. -/

namespace Environment.IsKeyDetermined

variable {𝒦 : Type*} {m𝒦 : MeasurableSpace 𝒦} {key : (n : ℕ) → (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐 → 𝒦}
  {ηY ηY' : Kernel 𝒦 𝓨} {ηO ηO' : Kernel 𝒦 𝓞}

omit [MeasurableSpace.CountablyGenerated 𝓞] [MeasurableSpace.CountablyGenerated 𝓨] in
/-- For two environments determined by the same keys, with the same law of the first observation,
the sum over the first `n + 1` rounds of the divergences between the observation kernels is the sum
over the first `n` rounds of `KL(ηO k ‖ ηO' k)` at the keys `k` of the rounds. -/
private lemma sum_klDiv_obs (hk : env.IsKeyDetermined key ηY ηO)
    (hk' : env'.IsKeyDetermined key ηY' ηO') (h0 : env.obsZero = env'.obsZero) (n : ℕ) (ω : Ω) :
    ∑ t ∈ range (n + 1), klDiv (env.obs t (history O A Y t ω)) (env'.obs t (history O A Y t ω)) =
      ∑ t ∈ range n,
        klDiv (ηO (keyProcess key O A Y t ω)) (ηO' (keyProcess key O A Y t ω)) := by
  rw [sum_range_succ', obs_zero, obs_zero, h0, klDiv_self, add_zero]
  simp only [hk.obs_add_one_history, hk'.obs_add_one_history]

omit [MeasurableSpace.CountablyGenerated 𝓞] [MeasurableSpace.CountablyGenerated 𝓨] in
/-- For two environments determined by the same keys, with the same law of the first observation,
the divergences of the first `n` rounds add up to the sum of `KL(ηO k ‖ ηO' k)` over the keys `k` of
the first `n - 1` rounds and of `KL(ηY k ‖ ηY' k)` over the keys `k` of the first `n` rounds. -/
private lemma sum_klDiv_obs_add_klDiv_feedback (hk : env.IsKeyDetermined key ηY ηO)
    (hk' : env'.IsKeyDetermined key ηY' ηO') (h0 : env.obsZero = env'.obsZero) (n : ℕ) (ω : Ω) :
    ∑ t ∈ range n, (klDiv (env.obs t (history O A Y t ω)) (env'.obs t (history O A Y t ω)) +
        klDiv (env.feedback t ((history O A Y t ω, O t ω), A t ω))
          (env'.feedback t ((history O A Y t ω, O t ω), A t ω))) =
      ∑ t ∈ range (n - 1),
          klDiv (ηO (keyProcess key O A Y t ω)) (ηO' (keyProcess key O A Y t ω)) +
        ∑ t ∈ range n,
          klDiv (ηY (keyProcess key O A Y t ω)) (ηY' (keyProcess key O A Y t ω)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_add_distrib, hk.sum_klDiv_obs hk' h0, Nat.add_sub_cancel]
    simp only [hk.feedback_history, hk'.feedback_history]

variable [Countable 𝒦] [MeasurableSingletonClass 𝒦] [DecidableEq 𝒦]

/-- **Divergence decomposition by keys.** For one algorithm run against two environments determined
by the same keys, with the same law of the first observation, the divergence between the laws of the
histories of the first `M` rounds is
`∑' k, (E[N_k(M - 1)] KL(ηO k ‖ ηO' k) + E[N_k(M)] KL(ηY k ‖ ηY' k))`, where `N_k(n)` is the number
of rounds before `n` with key `k`. The observation drawn from the key of round `M - 1` is the one of
round `M`, which the history of the first `M` rounds does not contain. -/
theorem klDiv_map_history_eq_tsum (hk : env.IsKeyDetermined key ηY ηO)
    (hk' : env'.IsKeyDetermined key ηY' ηO') (h0 : env.obsZero = env'.obsZero)
    (h : IsAlgEnvSeq O A Y alg env P) (h' : IsAlgEnvSeq O' A' Y' alg env' P') (M : ℕ) :
    klDiv (P.map (history O A Y M)) (P'.map (history O' A' Y' M)) =
      ∑' k, ((∫⁻ ω, (pullCount (keyProcess key O A Y) k (M - 1) ω : ℝ≥0∞) ∂P) *
          klDiv (ηO k) (ηO' k) +
        (∫⁻ ω, (pullCount (keyProcess key O A Y) k M ω : ℝ≥0∞) ∂P) *
          klDiv (ηY k) (ηY' k)) := by
  rw [h.klDiv_map_history_eq_lintegral_sum h']
  simp_rw [hk.sum_klDiv_obs_add_klDiv_feedback hk' h0]
  exact LMLExplore.lintegral_sum_add_sum_eq_tsum_pullCount (hk.measurable_keyProcess h)
    (measurable_const (a := M - 1)) (measurable_const (a := M)) (fun k ↦ klDiv (ηO k) (ηO' k))
    fun k ↦ klDiv (ηY k) (ηY' k)

/-- **Divergence decomposition by keys**, with the next observation. For one algorithm run against
two environments determined by the same keys, with the same law of the first observation, the
divergence between the joint laws of the history of the first `M` rounds and of the observation of
round `M` is `∑' k, E[N_k(M)] (KL(ηO k ‖ ηO' k) + KL(ηY k ‖ ηY' k))`, where `N_k(M)` is the number
of rounds before `M` with key `k`. -/
theorem klDiv_map_history_obs_eq_tsum (hk : env.IsKeyDetermined key ηY ηO)
    (hk' : env'.IsKeyDetermined key ηY' ηO') (h0 : env.obsZero = env'.obsZero)
    (h : IsAlgEnvSeq O A Y alg env P) (h' : IsAlgEnvSeq O' A' Y' alg env' P') (M : ℕ) :
    klDiv (P.map fun ω ↦ (history O A Y M ω, O M ω))
        (P'.map fun ω ↦ (history O' A' Y' M ω, O' M ω)) =
      ∑' k, (∫⁻ ω, (pullCount (keyProcess key O A Y) k M ω : ℝ≥0∞) ∂P) *
        (klDiv (ηO k) (ηO' k) + klDiv (ηY k) (ηY' k)) := by
  -- Step 1: the chain rule, for any two environments.
  rw [h.klDiv_map_history_obs_eq_lintegral_sum h']
  -- Step 2: the Wald identity regroups by keys the sums over the rounds `t < M`.
  simp_rw [mul_add]
  rw [← LMLExplore.lintegral_sum_add_sum_eq_tsum_pullCount (hk.measurable_keyProcess h)
    (measurable_const (a := M)) (measurable_const (a := M)) (fun k ↦ klDiv (ηO k) (ηO' k))
    fun k ↦ klDiv (ηY k) (ηY' k)]
  -- Step 3: at each outcome, the divergences of the rounds are those of the kernels at the keys;
  -- the observation of round `t + 1` is drawn from the key of round `t`.
  refine lintegral_congr fun ω ↦ ?_
  rw [sum_add_distrib, add_right_comm, ← sum_range_succ, hk.sum_klDiv_obs hk' h0]
  simp only [hk.feedback_history, hk'.feedback_history]

/-- For two environments determined by the same keys, with the same law of the first observation,
and a hitting time `τ` of `S` that is almost surely finite under the first one, the series of the
chain rule at a stopping time is
`∑' k, (E[N_k(τ - 1)] KL(ηO k ‖ ηO' k) + E[N_k(τ)] KL(ηY k ‖ ηY' k))`. -/
private lemma tsum_klDiv_restrict_compProd_stepKernel_eq_tsum
    (hk : env.IsKeyDetermined key ηY ηO) (hk' : env'.IsKeyDetermined key ηY' ηO')
    (h0 : env.obsZero = env'.obsZero) (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    ∑' t, klDiv
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg env t)
        (((trajMeasure alg env).map (history IT.obs IT.action IT.feedback t)).restrict
          (notStoppedSet S t) ⊗ₘ stepKernel alg env' t) =
      ∑' k, ((∫⁻ ω, (pullCount (keyProcess key IT.obs IT.action IT.feedback) k
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)
              - 1) ω :
              ℝ≥0∞) ∂(trajMeasure alg env)) * klDiv (ηO k) (ηO' k) +
        (∫⁻ ω, (pullCount (keyProcess key IT.obs IT.action IT.feedback) k
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
              ω :
              ℝ≥0∞) ∂(trajMeasure alg env)) * klDiv (ηY k) (ηY' k)) := by
  have hτm := measurable_hittingAfter_sigmaHistory (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨)
    IT.measurable_obs IT.measurable_action IT.measurable_feedback hS
  rw [tsum_klDiv_restrict_compProd_stepKernel_eq_lintegral_add hS hτ]
  simp_rw [hk.sum_klDiv_obs_add_klDiv_feedback hk' h0]
  exact LMLExplore.lintegral_sum_add_sum_eq_tsum_pullCount
    (hk.measurable_keyProcess (IT.isAlgEnvSeq_trajMeasure alg env))
    ((Measurable.of_discrete (f := fun n : WithTop ℕ ↦ ENat.toNat n - 1)).comp hτm)
    (Measurable.of_discrete.comp hτm) (fun k ↦ klDiv (ηO k) (ηO' k)) fun k ↦ klDiv (ηY k) (ηY' k)

/-- **Divergence decomposition by keys at a stopping time.** Run one algorithm against two
environments determined by the same keys, with the same law of the first observation. If the hitting
time `τ` of a measurable stopping rule `S` is almost surely finite under the first environment, the
divergence between the laws of the history stopped by `S` is at most
`∑' k, (E[N_k(τ - 1)] KL(ηO k ‖ ηO' k) + E[N_k(τ)] KL(ηY k ‖ ηY' k))`, where `N_k(n)` is the number
of rounds before `n` with key `k`, and the expectations are under the first environment. -/
theorem klDiv_stoppedHistMeasure_le_tsum (hk : env.IsKeyDetermined key ηY ηO)
    (hk' : env'.IsKeyDetermined key ηY' ηO') (h0 : env.obsZero = env'.obsZero)
    (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg env' S) ≤
      ∑' k, ((∫⁻ ω, (pullCount (keyProcess key IT.obs IT.action IT.feedback) k
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)
              - 1) ω :
              ℝ≥0∞) ∂(trajMeasure alg env)) * klDiv (ηO k) (ηO' k) +
        (∫⁻ ω, (pullCount (keyProcess key IT.obs IT.action IT.feedback) k
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
              ω :
              ℝ≥0∞) ∂(trajMeasure alg env)) * klDiv (ηY k) (ηY' k)) :=
  (Learning.klDiv_stoppedHistMeasure_le_tsum hS).trans_eq
    (hk.tsum_klDiv_restrict_compProd_stepKernel_eq_tsum hk' h0 hS hτ)

/-- **Divergence decomposition by keys at a stopping time**, with equality. Run one algorithm
against two environments determined by the same keys, with the same law of the first observation.
If the hitting time `τ` of a measurable stopping rule `S` is almost surely finite under both
environments, the divergence between the laws of the history stopped by `S` is
`∑' k, (E[N_k(τ - 1)] KL(ηO k ‖ ηO' k) + E[N_k(τ)] KL(ηY k ‖ ηY' k))`, where `N_k(n)` is the number
of rounds before `n` with key `k`, and the expectations are under the first environment. -/
theorem klDiv_stoppedHistMeasure_eq_tsum (hk : env.IsKeyDetermined key ηY ηO)
    (hk' : env'.IsKeyDetermined key ηY' ηO') (h0 : env.obsZero = env'.obsZero)
    (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤)
    (hτ' : ∀ᵐ ω ∂(trajMeasure alg env'),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg env' S) =
      ∑' k, ((∫⁻ ω, (pullCount (keyProcess key IT.obs IT.action IT.feedback) k
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)
              - 1) ω :
              ℝ≥0∞) ∂(trajMeasure alg env)) * klDiv (ηO k) (ηO' k) +
        (∫⁻ ω, (pullCount (keyProcess key IT.obs IT.action IT.feedback) k
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
              ω :
              ℝ≥0∞) ∂(trajMeasure alg env)) * klDiv (ηY k) (ηY' k)) :=
  (Learning.klDiv_stoppedHistMeasure_eq_tsum hS hτ hτ').trans
    (hk.tsum_klDiv_restrict_compProd_stepKernel_eq_tsum hk' h0 hS hτ)

/-- **Divergence decomposition by keys at a stopping time**, with the same counts for the
observations and for the feedbacks. Run one algorithm against two environments determined by the
same keys, with the same law of the first observation. If the hitting time `τ` of a measurable
stopping rule `S` is almost surely finite under the first environment, the divergence between the
laws of the history stopped by `S` is at most
`∑' k, E[N_k(τ)] (KL(ηO k ‖ ηO' k) + KL(ηY k ‖ ηY' k))`, where `N_k(τ)` is the number of rounds
before `τ` with key `k`, and the expectation is under the first environment. -/
theorem klDiv_stoppedHistMeasure_le_tsum_mul_add (hk : env.IsKeyDetermined key ηY ηO)
    (hk' : env'.IsKeyDetermined key ηY' ηO') (h0 : env.obsZero = env'.obsZero)
    (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg env),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg env S) (stoppedHistMeasure alg env' S) ≤
      ∑' k, (∫⁻ ω, (pullCount (keyProcess key IT.obs IT.action IT.feedback) k
          (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
            ω :
            ℝ≥0∞) ∂(trajMeasure alg env)) * (klDiv (ηO k) (ηO' k) + klDiv (ηY k) (ηY' k)) := by
  refine (hk.klDiv_stoppedHistMeasure_le_tsum hk' h0 hS hτ).trans
    (tsum_le_tsum fun k ↦ ?_)
  rw [mul_add]
  gcongr
  exact Nat.sub_le _ 1

end Environment.IsKeyDetermined

end OneAlgorithm

section Bandit

/-! ### One algorithm run against two stationary bandits -/

variable {𝓐 𝓨 : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  [Fintype 𝓐] [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐] [MeasurableSpace.CountablyGenerated 𝓨]
  {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}
  {O' : ℕ → Ω' → Unit} {A' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓨}
  {alg : Algorithm Unit 𝓐 𝓨} {κ κ' : Kernel 𝓐 𝓨} [IsMarkovKernel κ] [IsMarkovKernel κ']

/-- **Divergence decomposition** [LS, Lemma 15.1]: the relative entropy between the laws of the
histories of the first `M` rounds of an algorithm run against two stationary environments with
reward kernels `κ` and `κ'` is `∑ a, E[N_a(M)] KL(κ a ‖ κ' a)`, where `N_a(M) = pullCount A a M`
is the number of rounds before `M` at which `a` was played. -/
lemma IsAlgEnvSeq.klDiv_map_history_eq_sum_pullCount
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (Environment.bandit κ') P') (M : ℕ) :
    klDiv (P.map (history O A Y M)) (P'.map (history O' A' Y' M)) =
      ∑ a, (∫⁻ ω, (pullCount A a M ω : ℝ≥0∞) ∂P) * klDiv (κ a) (κ' a) := by
  have h_key := (Environment.isKeyDetermined_bandit κ).klDiv_map_history_eq_tsum
    (Environment.isKeyDetermined_bandit κ') (by rw [obsZero_bandit, obsZero_bandit]) h h' M
  simpa using h_key

omit [Fintype 𝓐] in
/-- **Divergence decomposition** for reward kernels `κ` and `κ'` that agree outside the action
`i`: the relative entropy between the laws of the histories of the first `M` rounds is
`E[N_i(M)] KL(κ i ‖ κ' i)`. -/
lemma IsAlgEnvSeq.klDiv_map_history_eq_lintegral_pullCount_mul [Finite 𝓐]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (Environment.bandit κ') P') {i : 𝓐} (hκ : ∀ a ≠ i, κ a = κ' a)
    (M : ℕ) :
    klDiv (P.map (history O A Y M)) (P'.map (history O' A' Y' M)) =
      (∫⁻ ω, (pullCount A i M ω : ℝ≥0∞) ∂P) * klDiv (κ i) (κ' i) := by
  have := Fintype.ofFinite 𝓐
  rw [h.klDiv_map_history_eq_sum_pullCount h' M,
    sum_eq_single i (fun a _ ha ↦ by rw [hκ a ha, klDiv_self, mul_zero])
      (fun hi ↦ absurd (mem_univ i) hi)]

omit [Fintype 𝓐] [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐] in
/-- Let `k` be a measurable map from the actions to a type of keys. If the reward kernels `κ` and
`κ'` agree on the actions whose key is not `i`, and `KL(κ a ‖ κ' a) ≤ c` for every action `a` with
key `i`, then the relative entropy between the laws of the histories of the first `M` rounds is at
most `E[N_i(M)] c`, where `N_i(M)` is the number of rounds before `M` whose action has key `i`. -/
lemma IsAlgEnvSeq.klDiv_map_history_le_ofReal_integral_pullCount_comp_mul {ι : Type*}
    {mι : MeasurableSpace ι} [DecidableEq ι] [MeasurableSingletonClass ι]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (Environment.bandit κ') P') {k : 𝓐 → ι} (hk : Measurable k)
    {i : ι} (hκ : ∀ a, k a ≠ i → κ a = κ' a) {c : ℝ}
    (hc : ∀ a, k a = i → klDiv (κ a) (κ' a) ≤ ENNReal.ofReal c) (M : ℕ) :
    klDiv (P.map (history O A Y M)) (P'.map (history O' A' Y' M)) ≤
      ENNReal.ofReal ((∫ ω, (pullCount (fun t ω ↦ k (A t ω)) i M ω : ℝ) ∂P) * c) := by
  have hkA (t : ℕ) : Measurable fun ω ↦ k (A t ω) := hk.comp (h.measurable_action t)
  rw [h.klDiv_map_history_bandit h', ENNReal.ofReal_mul (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    ← LMLExplore.lintegral_pullCount_eq_ofReal_integral hkA,
    LMLExplore.lintegral_pullCount_eq_sum hkA, sum_mul]
  refine sum_le_sum fun t _ ↦ ?_
  have hs : MeasurableSet ((fun ω ↦ k (A t ω)) ⁻¹' {i}) := hkA t (measurableSet_singleton i)
  rw [mul_comm, ← lintegral_indicator_const hs]
  refine lintegral_mono fun ω ↦ ?_
  by_cases hω : k (A t ω) = i
  · simpa [hω] using hc _ hω
  · simp [hω, hκ _ hω]

omit [Fintype 𝓐] in
/-- If the reward kernels `κ` and `κ'` agree outside the action `i` and
`KL(κ i ‖ κ' i) ≤ c`, then the relative entropy between the laws of the histories of the first `M`
rounds is at most `E[N_i(M)] c`. -/
lemma IsAlgEnvSeq.klDiv_map_history_le_ofReal_integral_pullCount_mul
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (Environment.bandit κ') P') {i : 𝓐} (hκ : ∀ a ≠ i, κ a = κ' a)
    {c : ℝ} (hc : klDiv (κ i) (κ' i) ≤ ENNReal.ofReal c) (M : ℕ) :
    klDiv (P.map (history O A Y M)) (P'.map (history O' A' Y' M)) ≤
      ENNReal.ofReal ((∫ ω, (pullCount A i M ω : ℝ) ∂P) * c) :=
  h.klDiv_map_history_le_ofReal_integral_pullCount_comp_mul h' (k := id) measurable_id hκ
    (by rintro _ rfl; exact hc) M

section StoppingTime

/-! ### The divergence decomposition at a stopping time for one algorithm and two bandits -/

variable {S : Set (Σ n : ℕ, Hist Unit 𝓐 𝓨 n)}

/-- **Divergence decomposition at a stopping time.** Let `τ` be the hitting time of a measurable
stopping rule `S` by an algorithm run against a stationary environment with reward kernel `κ`, and
suppose that `τ` is almost surely finite. Then the relative entropy between the laws of the history
stopped by `S` under the reward kernels `κ` and `κ'` is at most
`∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)`, where `N_a(τ)` is the number of pulls of `a` before `τ`. -/
theorem klDiv_stoppedHistMeasure_le (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit κ)),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg (Environment.bandit κ) S)
        (stoppedHistMeasure alg (Environment.bandit κ') S) ≤
      ∑ a, (∫⁻ ω, (pullCount IT.action a
          (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
            ω :
            ℝ≥0∞) ∂(trajMeasure alg (Environment.bandit κ))) * klDiv (κ a) (κ' a) := by
  have h_key := (Environment.isKeyDetermined_bandit κ).klDiv_stoppedHistMeasure_le_tsum
    (Environment.isKeyDetermined_bandit κ') (by rw [obsZero_bandit, obsZero_bandit]) hS hτ
  simpa using h_key

/-- **Divergence decomposition at a stopping time**, with equality. Let `τ` be the hitting time of
a measurable stopping rule `S` by an algorithm run against two stationary environments with reward
kernels `κ` and `κ'`, and suppose that `τ` is almost surely finite under both. Then the relative
entropy between the laws of the history stopped by `S` under `κ` and `κ'` is
`∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)`, where `N_a(τ)` is the number of pulls of `a` before `τ`. -/
theorem klDiv_stoppedHistMeasure_eq (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit κ)),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤)
    (hτ' : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit κ')),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg (Environment.bandit κ) S)
        (stoppedHistMeasure alg (Environment.bandit κ') S) =
      ∑ a, (∫⁻ ω, (pullCount IT.action a
          (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
            ω :
            ℝ≥0∞) ∂(trajMeasure alg (Environment.bandit κ))) * klDiv (κ a) (κ' a) := by
  have h_key := (Environment.isKeyDetermined_bandit κ).klDiv_stoppedHistMeasure_eq_tsum
    (Environment.isKeyDetermined_bandit κ') (by rw [obsZero_bandit, obsZero_bandit]) hS hτ hτ'
  simpa using h_key

end StoppingTime

end Bandit

end Learning
