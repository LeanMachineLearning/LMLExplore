/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.Comap
public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LeanMachineLearning.SequentialLearning.SumRewards
import LMLExplore.Probability.HasCondDistrib

/-!
# Transport of histories, and algorithms that use an observation only after the action

Complements to `LeanMachineLearning.SequentialLearning.Comap`, which transports algorithms along
maps of the past rounds and of the current observation.

A map of the feedbacks of a history of processes `O`, `A`, `Y` gives the history of `O`, `A` and the
images of `Y`, and maps of the observations and of the feedbacks do not change the numbers of pulls.

In a round, a learner sees an observation, plays an action and receives a feedback. If it does not
use the observation of a round for the action of this round, but only for the later ones, then the
observation can as well be given to it after the action, as a part of the feedback. The learner is
then an algorithm without observations, whose feedbacks are the pairs of a feedback and an
observation. `Round.delayObs` and `Hist.delayObs` turn a round and a history into what this
algorithm sees, and `alg.comapDelayObs` is the algorithm with observations that plays `alg` on it.

The action of a round of `alg.comapDelayObs` is conditionally independent of the observation of this
round given the past, in every environment. So the law of the observation given the past does not
change when the action is known.

## Main definitions

* `Learning.Round.delayObs`, `Learning.Hist.delayObs`: the rounds without observation whose
  feedback is the pair of the feedback and the observation.
* `Learning.Algorithm.comapDelayObs alg`: the algorithm that plays `alg` on these rounds.

## Main statements

* `Learning.Hist.mapFeedback_history`: the history of the processes `O`, `A`, `Y` with the feedbacks
  transformed by `f` is the history of `O`, `A`, `f(Y)`.
* `Learning.pullCount'_map`: maps of the observations and of the feedbacks of a history do not
  change the number of pulls of an action.
* `Learning.sumRewards'_mapFeedback`: the sum of the feedbacks of an action, for the feedbacks
  transformed by `f`, is the sum of `f` over the rounds of the history at which it is played.
* `Learning.IsAlgEnvSeq.hasCondDistrib_action_comapDelayObs`: in a run of `alg.comapDelayObs`, the
  conditional law of the action given the past seen by `alg` is the policy of `alg`.
* `Learning.IsAlgEnvSeq.hasCondDistrib_obs_comapDelayObs`: in a run of `alg.comapDelayObs` in
  `env`, the conditional law of the observation of round `n` given the history of the first `n`
  rounds and the action of round `n` is the law `env.obs n` given this history.

## Implementation notes

Adapted from
`EValuesResearch/ForLMLExplore/SequentialLearning/Environments/SeededBandit/Reduction.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Learning

variable {𝓞 𝓐 𝓨 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-! ### Rounds and histories -/

/-- The round `r` for a learner that sees its observation after the action only: there is no
observation, and the feedback is the pair of the feedback and the observation of `r`. -/
def Round.delayObs (r : Round 𝓞 𝓐 𝓨) : Round Unit 𝓐 (𝓨 × 𝓞) :=
  ((), r.action, (r.feedback, r.obs))

/-- `Round.delayObs` does not change the action. -/
@[simp]
lemma Round.action_delayObs (r : Round 𝓞 𝓐 𝓨) : r.delayObs.action = r.action := (rfl)

/-- The feedback of `r.delayObs` is the pair of the feedback and the observation of `r`. -/
@[simp]
lemma Round.feedback_delayObs (r : Round 𝓞 𝓐 𝓨) :
    r.delayObs.feedback = (r.feedback, r.obs) := (rfl)

/-- `Round.delayObs` is measurable. -/
@[fun_prop]
lemma Round.measurable_delayObs : Measurable (Round.delayObs (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨)) := by
  unfold Round.delayObs
  fun_prop

/-- The history `h` for a learner that sees the observation of every round after the action only:
there are no observations, and the feedbacks are the pairs of a feedback and an observation. -/
def Hist.delayObs (h : Hist 𝓞 𝓐 𝓨 n) : Hist Unit 𝓐 (𝓨 × 𝓞) n := fun i ↦ (h i).delayObs

/-- The rounds of `h.delayObs` are the rounds `(h i).delayObs`. -/
@[simp]
lemma Hist.delayObs_apply (h : Hist 𝓞 𝓐 𝓨 n) (i : Fin n) : h.delayObs i = (h i).delayObs := (rfl)

/-- `Hist.delayObs` is measurable. -/
@[fun_prop]
lemma Hist.measurable_delayObs :
    Measurable (Hist.delayObs (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨) (n := n)) := by
  unfold Hist.delayObs
  fun_prop

/-- `Hist.delayObs` maps the history of the processes `O`, `A`, `Y` to the history without
observations of the actions `A` and of the pairs of `Y` and `O`. -/
@[simp]
lemma Hist.delayObs_history (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    (history O A Y n ω).delayObs = history (noObs Ω) A (fun n ω ↦ (Y n ω, O n ω)) n ω := (rfl)

/-- Forgetting the observations maps the history of the processes `O`, `A`, `Y` to the history
without observations of the actions `A` and of the feedbacks `Y`. -/
@[simp]
lemma Hist.mapObs_unit_history (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    (history O A Y n ω).mapObs (fun _ ↦ ()) = history (noObs Ω) A Y n ω := (rfl)

/-- Transforming the feedbacks by `f` maps the history of the processes `O`, `A`, `Y` to the history
of `O`, `A` and `f(Y)`. -/
@[simp]
lemma Hist.mapFeedback_history {𝓨' : Type*} (f : 𝓨 → 𝓨') (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐)
    (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    (history O A Y n ω).mapFeedback f = history O A (fun n ω ↦ f (Y n ω)) n ω := (rfl)

/-- Maps of the observations and of the feedbacks of a history do not change the number of pulls of
an action. -/
@[simp]
lemma pullCount'_map [DecidableEq 𝓐] {𝓞' 𝓨' : Type*} (fo : 𝓞 → 𝓞') (fy : 𝓨 → 𝓨') (h : Hist 𝓞 𝓐 𝓨 n)
    (a : 𝓐) : pullCount' n (Hist.map fo id fy h) a = pullCount' n h a := by
  rw [pullCount'_eq_sum, pullCount'_eq_sum]
  exact Finset.sum_congr rfl fun s _ ↦ if_congr (by simp) rfl rfl

/-- For the feedbacks transformed by `f`, the sum of the feedbacks of the action `a` is the sum of
the values of `f` at the feedbacks of the rounds of the history at which `a` is played. -/
lemma sumRewards'_mapFeedback [DecidableEq 𝓐] {𝓨' : Type*} [AddCommMonoid 𝓨'] (f : 𝓨 → 𝓨')
    (h : Hist 𝓞 𝓐 𝓨 n) (a : 𝓐) :
    sumRewards' n (h.mapFeedback f) a = ∑ t with (h t).action = a, f (h t).feedback := by
  rw [sumRewards', Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ ↦ if_congr (by simp) (by simp) rfl

/-! ### Algorithms -/

/-- The algorithm with observations that plays `alg` on the past rounds, with the pairs of a
feedback and an observation as feedbacks. It does not use the observation of the current round. -/
noncomputable def Algorithm.comapDelayObs (alg : Algorithm Unit 𝓐 (𝓨 × 𝓞)) : Algorithm 𝓞 𝓐 𝓨 :=
  alg.comap (fun _ p ↦ (p.1.delayObs, ())) fun _ ↦ by fun_prop

/-- `Algorithm.comapDelayObs` is a special case of LML's `Algorithm.comap`. -/
lemma Algorithm.comapDelayObs_def (alg : Algorithm Unit 𝓐 (𝓨 × 𝓞)) :
    alg.comapDelayObs = alg.comap (fun _ p ↦ (p.1.delayObs, ())) fun _ ↦ by fun_prop := (rfl)

/-- The policy of `alg.comapDelayObs` is that of `alg` on the history with delayed observations,
whatever the current observation is. -/
@[simp]
lemma Algorithm.policy_comapDelayObs (alg : Algorithm Unit 𝓐 (𝓨 × 𝓞)) (n : ℕ) :
    alg.comapDelayObs.policy n =
      (alg.policy n).comap (fun p ↦ (p.1.delayObs, ())) (by fun_prop) := (rfl)

/-- The law of the first action of `alg.comapDelayObs` is that of `alg`, whatever the first
observation is. -/
@[simp]
lemma Algorithm.policyZero_comapDelayObs (alg : Algorithm Unit 𝓐 (𝓨 × 𝓞)) :
    alg.comapDelayObs.policyZero = alg.policyZero.comap (fun _ ↦ ()) measurable_const := by
  rw [comapDelayObs_def, policyZero_comap]

/-! ### Runs -/

namespace IsAlgEnvSeq

variable {alg : Algorithm Unit 𝓐 (𝓨 × 𝓞)} {env : Environment 𝓞 𝓐 𝓨} {P : Measure Ω} [SFinite P]
  {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- In a run of `alg.comapDelayObs`, the conditional law of the action of round `n` given the
actions of the first `n` rounds and the pairs of their feedbacks and observations is the policy of
`alg`. -/
lemma hasCondDistrib_action_comapDelayObs (h : IsAlgEnvSeq O A Y alg.comapDelayObs env P) (n : ℕ) :
    HasCondDistrib (A n)
      (fun ω ↦ (history (noObs Ω) A (fun n ω ↦ (Y n ω, O n ω)) n ω, noObs Ω n ω))
      (alg.policy n) P :=
  HasCondDistrib.comp_right (f := fun p : Hist 𝓞 𝓐 𝓨 n × 𝓞 ↦ (p.1.delayObs, ()))
    (hf := by fun_prop) (h.hasCondDistrib_action n)

/-- In a run of `alg.comapDelayObs` in `env`, whose actions do not depend on the observation of
their round, the conditional law of the observation of round `n` given the history of the first `n`
rounds and the action of round `n` is the law `env.obs n` given the history. -/
lemma hasCondDistrib_obs_comapDelayObs (h : IsAlgEnvSeq O A Y alg.comapDelayObs env P) (n : ℕ) :
    HasCondDistrib (O n) (fun ω ↦ (history O A Y n ω, A n ω)) ((env.obs n).prodMkRight 𝓐) P :=
  (h.hasCondDistrib_obs n).prodMkRight_of_prodMkRight
    (η := (alg.policy n).comap (fun h ↦ (h.delayObs, ())) (by fun_prop))
    (h.hasCondDistrib_action n)

end IsAlgEnvSeq

end Learning
