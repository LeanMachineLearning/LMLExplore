/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Basic
public import LMLExplore.SequentialLearning.DivergenceDecomposition

/-!
# The divergence decomposition of runs in Markov decision processes

One algorithm is run in two Markov decision processes `M` and `M'` from the same initial law, with
countable state and action spaces, whose singletons are measurable, and a countably generated
reward space. The environment of an MDP is key-determined, the key of a round
being its state-action pair, so the divergence decomposition by keys of
`LMLExplore/SequentialLearning/DivergenceDecomposition.lean` writes the relative entropy between
the laws of the two histories through the expected numbers of visits `E_M[N_p(n)]` of the
state-action pairs `p` before round `n`. This is the change of measure of the lower bounds on
learning in Markov decision processes.

The history of the first `n` rounds contains the rewards of these rounds, but only the transitions
out of the first `n - 1` rounds: the state of round `n` is not part of it. The divergences of the
transitions are therefore weighted by `E_M[N_p(n - 1)]` and those of the rewards by `E_M[N_p(n)]`.
The weights are both `E_M[N_p(n)]` when the state of round `n` is added to the history, and in the
upper bound at a stopping time.

## Main statements

* `Learning.MDP.klDiv_map_history_env_eq_tsum`: the decomposition for the history of the first `n`
  rounds.
* `Learning.MDP.klDiv_map_history_obs_env_eq_tsum`: the decomposition for the history of the first
  `n` rounds and the state of round `n`.
* `Learning.MDP.klDiv_stoppedHistMeasure_env_le_tsum`: the upper bound for the history stopped at an
  almost surely finite stopping time.
* `Learning.MDP.klDiv_stoppedHistMeasure_env_eq_tsum`: the decomposition for the history stopped at
  a stopping time that is almost surely finite in both MDPs.

## References

* J. Ok, A. Proutière and D. Tranos, *Exploration in structured reinforcement learning*, NeurIPS
  (2018), arXiv:1806.00775.
* A. Al Marjani, A. Garivier and A. Proutière, *Navigating to the best policy in Markov decision
  processes*, NeurIPS (2021), arXiv:2106.02847.
* O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning in finite
  MDPs: minimax lower bounds revisited*, ALT (2021), arXiv:2010.03531, Lemma 5.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning

open scoped ENNReal

namespace Learning.MDP

variable {𝓢 𝓐 𝓡 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓡 : MeasurableSpace 𝓡} [Nonempty 𝓢] [Countable 𝓢] [MeasurableSingletonClass 𝓢]
  [DecidableEq 𝓢] [Countable 𝓐] [MeasurableSingletonClass 𝓐] [DecidableEq 𝓐]
  [MeasurableSpace.CountablyGenerated 𝓡] {M M' : MDP 𝓢 𝓐 𝓡} {μ : Measure 𝓢} {alg : Algorithm 𝓢 𝓐 𝓡}

section Run

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {O : ℕ → Ω → 𝓢}
  {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓡} {O' : ℕ → Ω' → 𝓢} {A' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓡}

/-- **Divergence decomposition for MDP runs.** For one algorithm run in two MDPs with countable
state and action spaces from the same initial law, the divergence between the laws of the histories
of the first `n` rounds is
`∑' p, (E_M[N_p(n - 1)] KL(M.P p ‖ M'.P p) + E_M[N_p(n)] KL(M.R p ‖ M'.R p))`, where `N_p(n)` is the
number of visits of the state-action pair `p` before round `n`. -/
theorem klDiv_map_history_env_eq_tsum (h : IsAlgEnvSeq O A Y alg (M.env μ) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (M'.env μ) P') (n : ℕ) :
    klDiv (P.map (history O A Y n)) (P'.map (history O' A' Y' n)) =
      ∑' p, ((∫⁻ ω, (pullCount (fun t ω ↦ (O t ω, A t ω)) p (n - 1) ω : ℝ≥0∞) ∂P) *
          klDiv (M.P p) (M'.P p) +
        (∫⁻ ω, (pullCount (fun t ω ↦ (O t ω, A t ω)) p n ω : ℝ≥0∞) ∂P) *
          klDiv (M.R p) (M'.R p)) := by
  simpa only [keyProcess_fst_snd_snd] using (isKeyDetermined_env M μ).klDiv_map_history_eq_tsum
    (isKeyDetermined_env M' μ) (obsZero_env_congr M M' μ) h h' n

/-- **Divergence decomposition for MDP runs**, with the next state. For one algorithm run in two
MDPs with countable state and action spaces from the same initial law, the divergence between the
joint laws of the history of the first `n` rounds and of the state of round `n` is
`∑' p, E_M[N_p(n)] (KL(M.P p ‖ M'.P p) + KL(M.R p ‖ M'.R p))`, where `N_p(n)` is the number of
visits of the state-action pair `p` before round `n`. -/
theorem klDiv_map_history_obs_env_eq_tsum (h : IsAlgEnvSeq O A Y alg (M.env μ) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (M'.env μ) P') (n : ℕ) :
    klDiv (P.map fun ω ↦ (history O A Y n ω, O n ω))
        (P'.map fun ω ↦ (history O' A' Y' n ω, O' n ω)) =
      ∑' p, (∫⁻ ω, (pullCount (fun t ω ↦ (O t ω, A t ω)) p n ω : ℝ≥0∞) ∂P) *
        (klDiv (M.P p) (M'.P p) + klDiv (M.R p) (M'.R p)) := by
  simpa only [keyProcess_fst_snd_snd] using
    (isKeyDetermined_env M μ).klDiv_map_history_obs_eq_tsum (isKeyDetermined_env M' μ)
      (obsZero_env_congr M M' μ) h h' n

end Run

variable {S : Set (Σ n : ℕ, Hist 𝓢 𝓐 𝓡 n)}

/-- **Divergence decomposition for MDP runs at a stopping time.** Run one algorithm in two MDPs with
countable state and action spaces from the same initial law. If the hitting time `τ` of a measurable
stopping rule `S` is almost surely finite in `M`, the divergence between the laws of the history
stopped by `S` is at most `∑' p, E_M[N_p(τ)] (KL(M.P p ‖ M'.P p) + KL(M.R p ‖ M'.R p))`, where
`N_p(τ)` is the number of visits of the state-action pair `p` before `τ`. -/
theorem klDiv_stoppedHistMeasure_env_le_tsum (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg (M.env μ)),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg (M.env μ) S) (stoppedHistMeasure alg (M'.env μ) S) ≤
      ∑' p, (∫⁻ ω, (pullCount (fun t ω ↦ (IT.obs t ω, IT.action t ω)) p
          (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
            ω :
            ℝ≥0∞) ∂(trajMeasure alg (M.env μ))) *
        (klDiv (M.P p) (M'.P p) + klDiv (M.R p) (M'.R p)) := by
  simpa only [keyProcess_fst_snd_snd] using
    (isKeyDetermined_env M μ).klDiv_stoppedHistMeasure_le_tsum_mul_add (isKeyDetermined_env M' μ)
      (obsZero_env_congr M M' μ) hS hτ

/-- **Divergence decomposition for MDP runs at a stopping time**, with equality. Run one algorithm
in two MDPs with countable state and action spaces from the same initial law. If the hitting time
`τ` of a measurable stopping rule `S` is almost surely finite in both MDPs, the divergence between
the laws of the history stopped by `S` is
`∑' p, (E_M[N_p(τ - 1)] KL(M.P p ‖ M'.P p) + E_M[N_p(τ)] KL(M.R p ‖ M'.R p))`, where `N_p(n)` is the
number of visits of the state-action pair `p` before round `n`. -/
theorem klDiv_stoppedHistMeasure_env_eq_tsum (hS : MeasurableSet S)
    (hτ : ∀ᵐ ω ∂(trajMeasure alg (M.env μ)),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤)
    (hτ' : ∀ᵐ ω ∂(trajMeasure alg (M'.env μ)),
      Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≠ ⊤) :
    klDiv (stoppedHistMeasure alg (M.env μ) S) (stoppedHistMeasure alg (M'.env μ) S) =
      ∑' p, ((∫⁻ ω, (pullCount (fun t ω ↦ (IT.obs t ω, IT.action t ω)) p
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0)
              - 1) ω :
              ℝ≥0∞) ∂(trajMeasure alg (M.env μ))) * klDiv (M.P p) (M'.P p) +
        (∫⁻ ω, (pullCount (fun t ω ↦ (IT.obs t ω, IT.action t ω)) p
            (ENat.toNat (Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0))
              ω :
              ℝ≥0∞) ∂(trajMeasure alg (M.env μ))) * klDiv (M.R p) (M'.R p)) := by
  simpa only [keyProcess_fst_snd_snd] using
    (isKeyDetermined_env M μ).klDiv_stoppedHistMeasure_eq_tsum (isKeyDetermined_env M' μ)
      (obsZero_env_congr M M' μ) hS hτ hτ'

end Learning.MDP
