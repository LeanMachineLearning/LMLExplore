/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Basic
public import LMLExplore.SequentialLearning.KeyedStream

/-!
# The stream model of the visits of a Markov decision process

In a run of any algorithm in a Markov decision process `M`, the reward and the next state observed
at the `j`-th visit of a state-action pair `p` are the `j`-th draws of independent streams with laws
`M.R p` and `M.P p`. The learner chooses, through its actions, how many draws of each stream it
sees, but it does not change their law. A concentration bound for `n` independent draws of
`M.R p` or `M.P p`, uniform over the number of draws, is therefore a confidence bound for the
empirical rewards and transitions of the run, at all rounds.

The environment of an MDP is key-determined, the key of a round being its state-action pair
(`Learning.MDP.isKeyDetermined_env`), and the statements are those of
`LMLExplore/SequentialLearning/KeyedStream.lean` for these keys. The state and action spaces are
countable with measurable singletons, and the reward space is standard Borel. The number of visits
of `p` before round `t` is `pullCount (fun m ω ↦ (O m ω, A m ω)) p t`, and
`armObs (fun m ω ↦ (O m ω, A m ω)) (fun m ω ↦ (Y m ω, O (m + 1) ω)) p t` lists the rewards and next
states observed at these visits.

## Main statements

* `Learning.MDP.exists_identDistrib_trajectory_env_arrayMeasure`: the law of every run in an MDP is
  that of a model in which the rewards and the next states are read from an independent table, at
  the row of the number of visits of the current state-action pair.
* `Learning.MDP.measure_exists_pullCount_armObs_env_pi_le`: the probability that an event about the
  rewards and next states observed at the visits of all state-action pairs holds at some round is at
  most its probability in the stream model.
* `Learning.MDP.measure_exists_lt_pullCount_armObs_env_obs_le`: the same for the next states
  observed at the visits of one pair, up to a horizon, with the stream of the transition kernel.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Exercise 38.21.
-/

public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore

namespace Learning.MDP

variable {𝓢 𝓐 𝓡 Ω : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓡 : MeasurableSpace 𝓡} {mΩ : MeasurableSpace Ω} [Nonempty 𝓢] [Countable 𝓢]
  [MeasurableSingletonClass 𝓢] [DecidableEq 𝓢] [Countable 𝓐] [MeasurableSingletonClass 𝓐]
  [DecidableEq 𝓐] {M : MDP 𝓢 𝓐 𝓡} {μ : Measure 𝓢} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → 𝓢} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓡} {alg : Algorithm 𝓢 𝓐 𝓡}

/-- **The law of a run in an MDP is that of an array model.** For every run in the environment of
`M` there is an algorithm `alg'` whose actions are state-action pairs, such that the states,
actions and rewards of the run have the law of the following process, on the product of a sequence
of independent uniform variables and of an independent table of law `streamMeasure (M.R ×ₖ M.P)`:
the state-action pair of each round is the action of `alg'` in LML's array model, and the reward at
the `(i + 1)`-th visit of a pair `p` is the first component of the entry `(i, p)` of the table. -/
theorem exists_identDistrib_trajectory_env_arrayMeasure [Nonempty 𝓐] [StandardBorelSpace 𝓡]
    (h : IsAlgEnvSeq O A Y alg (M.env μ) P) :
    ∃ alg' : Algorithm Unit (𝓢 × 𝓐) (𝓡 × 𝓢),
      IdentDistrib (trajectory O A Y)
        (trajectory (fun n ω ↦ (ArrayModel.action alg' n ω).1)
          (fun n ω ↦ (ArrayModel.action alg' n ω).2) (fun n ω ↦ (ArrayModel.reward alg' n ω).1)) P
        (ArrayModel.arrayMeasure (M.R ×ₖ M.P)) := by
  obtain ⟨alg', h'⟩ := (isKeyDetermined_env M μ).exists_identDistrib_trajectory_arrayMeasure h
  rw [keyProcess_fst_snd_snd] at h'
  -- the run is read off the sequence of its state-action pairs, rewards and next states
  have hF : Measurable fun (x : ℕ → Round Unit (𝓢 × 𝓐) (𝓡 × 𝓢)) n ↦
      (((x n).action.1, (x n).action.2, (x n).feedback.1) : Round 𝓢 𝓐 𝓡) := by fun_prop
  -- `h'.comp hF` is the statement by the definition of `trajectory`
  exact ⟨alg', h'.comp hF⟩

/-- **Joint transfer at the visits of an MDP.** In a run of any algorithm in `M`, the probability
that `q` holds at some round, for the numbers of previous visits of all state-action pairs and the
rewards and next states observed at these visits, is at most the probability that
`q s (fun p ↦ (X₀ p, …, X_{s p - 1} p))` holds for some numbers of visits `s : 𝓢 × 𝓐 → ℕ`, for
independent draws `X i p` of law `M.R p ⊗ M.P p`. The predicate `q` need not be measurable. -/
theorem measure_exists_pullCount_armObs_env_pi_le [StandardBorelSpace 𝓡]
    (h : IsAlgEnvSeq O A Y alg (M.env μ) P)
    (q : (s : 𝓢 × 𝓐 → ℕ) → ((p : 𝓢 × 𝓐) → Fin (s p) → 𝓡 × 𝓢) → Prop) :
    P {ω | ∃ t, q (fun p ↦ pullCount (fun m ω ↦ (O m ω, A m ω)) p t ω)
      (fun p ↦ armObs (fun m ω ↦ (O m ω, A m ω)) (fun m ω ↦ (Y m ω, O (m + 1) ω)) p t ω)} ≤
      streamMeasure (M.R ×ₖ M.P) {x | ∃ s : 𝓢 × 𝓐 → ℕ, q s (fun p i ↦ x i p)} := by
  have h_key := (isKeyDetermined_env M μ).measure_exists_pullCount_armObs_pi_le h q
  rwa [keyProcess_fst_snd_snd] at h_key

/-- **Transfer of the next states at the visits of a state-action pair.** In a run of any algorithm
in `M`, the probability that `q` holds at some round `t < n`, for the number of previous visits of
the state-action pair `p` and the next states observed at these visits, is at most the probability
that `q s (X₀, …, X_{s-1})` holds for some `s < n`, for the samples `X i` of law `M.P p` of the pair
`p` in the generative model `streamMeasure M.P`. -/
theorem measure_exists_lt_pullCount_armObs_env_obs_le
    (h : IsAlgEnvSeq O A Y alg (M.env μ) P) (p : 𝓢 × 𝓐) (n : ℕ)
    (q : (s : ℕ) → (Fin s → 𝓢) → Prop) :
    P {ω | ∃ t < n, q (pullCount (fun m ω ↦ (O m ω, A m ω)) p t ω)
      (armObs (fun m ω ↦ (O m ω, A m ω)) (fun m ↦ O (m + 1)) p t ω)} ≤
      streamMeasure M.P {x | ∃ s < n, q s (fun i ↦ x i p)} := by
  have : Nonempty (𝓢 × 𝓐) := ⟨p⟩
  obtain ⟨_, h'⟩ := (isKeyDetermined_env M μ).exists_isAlgEnvSeq_bandit_obs h
  rw [keyProcess_fst_snd_snd] at h'
  exact measure_exists_lt_pullCount_armObs_le h' p n q

end Learning.MDP
