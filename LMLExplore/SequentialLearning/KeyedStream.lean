/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.Environments.KeyDetermined
public import LMLExplore.SequentialLearning.SumRewards

/-!
# From a run in a key-determined environment to the streams of its keys

In a key-determined environment (`Learning.Environment.IsKeyDetermined`), the feedback of a round
and the observation of the next one are drawn from a kernel `ηY ×ₖ ηO` at the key of the round. Call
this pair the *outcome* of the round. This file proves that the outcomes of the rounds with key `k`,
read in the order of these rounds, are the first draws of a stream of independent variables with law
`ηY k ⊗ ηO k`, independent across the keys, whatever the algorithm. For a stochastic bandit the
keys are the actions, and these are the reward streams of the arms. For a Markov decision process
the keys are the state-action pairs, and the `j`-th visit of the pair `(s, a)` reads the `j`-th draw
from the reward law and the transition law at `(s, a)`.

Every statement here comes from the reduction
`Learning.Environment.IsKeyDetermined.exists_isAlgEnvSeq_bandit`: the keys and the outcomes of a run
are a run of some algorithm against the stochastic bandit `Environment.bandit (ηY ×ₖ ηO)`, whose
arms are the keys.

The keys lie in a countable space with measurable singletons, and the feedbacks and the observations
in standard Borel spaces. The number of rounds before `n` with key `k` is
`pullCount (keyProcess key O A Y) k n`, and `armObs (keyProcess key O A Y) Z k n` lists the outcomes
of these rounds, for the outcomes `Z m = (Y m, O (m + 1))`.

## Main statements

* `Learning.Environment.IsKeyDetermined.hasLaw_rewardByCount_streamMeasure`: the table of the
  outcomes of all keys, completed by an independent stream where a key occurs finitely many times,
  has the law `streamMeasure (ηY ×ₖ ηO)`.
* `Learning.Environment.IsKeyDetermined.exists_identDistrib_trajectory_arrayMeasure`: the law of the
  keys and outcomes of a run is that of the array model, in which an algorithm draws the keys with
  independent uniform variables and reads the outcomes from an independent table.
* `Learning.Environment.IsKeyDetermined.measure_exists_pullCount_armObs_pi_le`: the probability that
  an event about the outcomes of all keys holds at some round is at most its probability in the
  stream model.
* `Learning.Environment.IsKeyDetermined.measure_exists_lt_pullCount_armObs_le`: the same for the
  outcomes of one key, up to a horizon.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 4.6 for the stream of rewards of a bandit, and Exercise 38.21 for Markov decision
  processes.
-/

public section

open MeasureTheory ProbabilityTheory Bandits LMLExplore

namespace Learning.Environment.IsKeyDetermined

variable {𝓞 𝓐 𝓨 𝒦 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝒦 : MeasurableSpace 𝒦} {mΩ : MeasurableSpace Ω}
  [StandardBorelSpace 𝓞] [StandardBorelSpace 𝓨] [Countable 𝒦] [MeasurableSingletonClass 𝒦]
  [DecidableEq 𝒦] {env : Environment 𝓞 𝓐 𝓨} {key : (n : ℕ) → (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐 → 𝒦}
  {ηY : Kernel 𝒦 𝓨} {ηO : Kernel 𝒦 𝓞} [IsMarkovKernel ηY] [IsMarkovKernel ηO]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}
  {alg : Algorithm 𝓞 𝓐 𝓨}

omit [StandardBorelSpace 𝓞] [StandardBorelSpace 𝓨] [Countable 𝒦] [MeasurableSingletonClass 𝒦]
  [DecidableEq 𝒦] [IsMarkovKernel ηY] [IsMarkovKernel ηO] in
/-- A run provides a key. -/
private lemma nonempty_key (P : Measure Ω) [IsProbabilityMeasure P] (O : ℕ → Ω → 𝓞)
    (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨) (key : (n : ℕ) → (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐 → 𝒦) :
    Nonempty 𝒦 :=
  (nonempty_of_isProbabilityMeasure P).map (keyProcess key O A Y 0)

/-- **The stream representation of a run in a key-determined environment.** On the product of the
space of a run with an independent stream of law `streamMeasure (ηY ×ₖ ηO)`, the table whose entry
`(i, k)` is the outcome `(Y m, O (m + 1))` of the round `m` at which the key `k` occurs for the
`(i + 1)`-th time, and the entry `(i + 1, k)` of the stream if there is no such round, has the law
`streamMeasure (ηY ×ₖ ηO)`: its entries are independent, and those of `k` have law
`ηY k ⊗ ηO k`. -/
theorem hasLaw_rewardByCount_streamMeasure (hk : env.IsKeyDetermined key ηY ηO)
    (h : IsAlgEnvSeq O A Y alg env P) :
    HasLaw (fun ω i k ↦ rewardByCount (keyProcess key O A Y) (fun m ω ↦ (Y m ω, O (m + 1) ω)) k
      (i + 1) ω) (streamMeasure (ηY ×ₖ ηO)) (P.prod (streamMeasure (ηY ×ₖ ηO))) := by
  have := nonempty_key P O A Y key
  obtain ⟨_, h'⟩ := hk.exists_isAlgEnvSeq_bandit h
  exact LMLExplore.hasLaw_rewardByCount_streamMeasure h'

/-- **The keys and outcomes of a run have the law of an array model.** For every run in a
key-determined environment there is an algorithm `alg'` whose actions are keys, such that the
sequence of the keys and of the outcomes `(Y m, O (m + 1))` of the run has the law of the actions
and the rewards of `alg'` in LML's array model: `alg'` draws its actions with independent uniform
variables, and its `(i + 1)`-th choice of the key `k` reads the entry `(i, k)` of an independent
table of law `streamMeasure (ηY ×ₖ ηO)`. -/
theorem exists_identDistrib_trajectory_arrayMeasure [Nonempty 𝒦]
    (hk : env.IsKeyDetermined key ηY ηO)
    (h : IsAlgEnvSeq O A Y alg env P) :
    ∃ alg' : Algorithm Unit 𝒦 (𝓨 × 𝓞),
      IdentDistrib (trajectory (noObs Ω) (keyProcess key O A Y) fun m ω ↦ (Y m ω, O (m + 1) ω))
        (trajectory (noObs _) (ArrayModel.action alg') (ArrayModel.reward alg')) P
        (ArrayModel.arrayMeasure (ηY ×ₖ ηO)) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty (𝓨 × 𝓞) := ⟨(Y 0 ω₀, O 0 ω₀)⟩
  obtain ⟨alg', h'⟩ := hk.exists_isAlgEnvSeq_bandit h
  exact ⟨alg', h'.identDistrib_trajectory (ArrayModel.isAlgEnvSeq_arrayMeasure alg' _)⟩

/-- **Joint keyed transfer.** In a run of any algorithm in a key-determined environment, the
probability that `q` holds at some round, for the numbers of previous occurrences of all keys and
the outcomes `(Y m, O (m + 1))` of these occurrences, is at most the probability that
`q s (fun k ↦ (X₀ k, …, X_{s k - 1} k))` holds for some numbers of occurrences `s : 𝒦 → ℕ`, for the
independent draws `X i k` of law `ηY k ⊗ ηO k` of the stream model. The predicate `q` need not be
measurable: for a non-measurable event, both sides are outer measures. -/
theorem measure_exists_pullCount_armObs_pi_le (hk : env.IsKeyDetermined key ηY ηO)
    (h : IsAlgEnvSeq O A Y alg env P)
    (q : (s : 𝒦 → ℕ) → ((k : 𝒦) → Fin (s k) → 𝓨 × 𝓞) → Prop) :
    P {ω | ∃ t, q (fun k ↦ pullCount (keyProcess key O A Y) k t ω)
      (fun k ↦ armObs (keyProcess key O A Y) (fun m ω ↦ (Y m ω, O (m + 1) ω)) k t ω)} ≤
      streamMeasure (ηY ×ₖ ηO) {x | ∃ s : 𝒦 → ℕ, q s (fun k i ↦ x i k)} := by
  have := nonempty_key P O A Y key
  obtain ⟨_, h'⟩ := hk.exists_isAlgEnvSeq_bandit h
  exact LMLExplore.measure_exists_pullCount_armObs_pi_le h' q

/-- **Keyed transfer, up to a horizon.** In a run of any algorithm in a key-determined environment,
the probability that `p` holds at some round `t < n`, for the number of previous occurrences of the
key `k` and the outcomes `(Y m, O (m + 1))` of these occurrences, is at most the probability that
`p s (X₀, …, X_{s-1})` holds for some `s < n`, for independent draws `X i` of law `ηY k ⊗ ηO k`,
those of `k` in the stream model. -/
theorem measure_exists_lt_pullCount_armObs_le (hk : env.IsKeyDetermined key ηY ηO)
    (h : IsAlgEnvSeq O A Y alg env P) (k : 𝒦) (n : ℕ)
    (p : (s : ℕ) → (Fin s → 𝓨 × 𝓞) → Prop) :
    P {ω | ∃ t < n, p (pullCount (keyProcess key O A Y) k t ω)
      (armObs (keyProcess key O A Y) (fun m ω ↦ (Y m ω, O (m + 1) ω)) k t ω)} ≤
      streamMeasure (ηY ×ₖ ηO) {x | ∃ s < n, p s (fun i ↦ x i k)} := by
  have := nonempty_key P O A Y key
  obtain ⟨_, h'⟩ := hk.exists_isAlgEnvSeq_bandit h
  exact LMLExplore.measure_exists_lt_pullCount_armObs_le h' k n p

end Learning.Environment.IsKeyDetermined
