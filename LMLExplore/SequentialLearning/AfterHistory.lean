/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.StationaryEnv
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import LMLExplore.Probability.HasCondDistrib

/-!
# Algorithms and environments after a history, and the law of the rounds after a given round

After the history `x` of the first `m` rounds, an algorithm `alg` continues as an algorithm
`alg.after x`: its policy at round `n` is the policy of `alg` at round `m + n`, for the history `x`
followed by the `n` rounds seen since then. In the same way, an environment `env` continues as the
environment `env.after x`. A stationary environment does not change, and an environment whose
kernels are those of a stationary environment `env'` from the round `m` on, whatever they are
before, continues as `env'` after every history of `m` rounds
(`Learning.Environment.after_eq_of_forall_ge`).

This gives the **Markov property** of the interaction, for the events of the past. Consider a run of
`alg` in `env`, and an event of the first `m` rounds on which `alg` continues as an algorithm `alg'`
and `env` as an environment `env'`: the history of the first `m` rounds lies in a measurable set
`s`, with `alg.after x = alg'` and `env.after x = env'` for every `x ∈ s`. Given this event, the
rounds from the round `m` on are a run of `alg'` in `env'`. So, if the event has positive
probability, the sequence of these rounds has the conditional law `trajMeasure alg' env'`, by LML's
`Learning.IsAlgEnvSeq.hasLaw_trajectory`. If only the policies and the kernels of the `N` rounds
after the round `m` are those of `alg'` and `env'`, then the same holds for these `N` rounds.

## Main definitions

* `Learning.Algorithm.after alg x`, `Learning.Environment.after env x`: the algorithm and the
  environment after the history `x`.

## Main statements

* `Learning.Environment.after_eq_of_forall_ge`: an environment that is equal to a stationary
  environment `env'` from the round `m` on is `env'` after every history of `m` rounds.
* `Learning.IsAlgEnvSeq.shift_cond`: given an event of the first `m` rounds on which `alg` and `env`
  continue as `alg'` and `env'`, the rounds from the round `m` on are a run of `alg'` in `env'`.
* `Learning.IsAlgEnvSeqUntil.shift_cond`: the same for the `N` rounds that follow the round `m`,
  when the policies and the kernels are those of `alg'` and `env'` in these rounds.

## Implementation notes

The events of the first `m` rounds are written as preimages of measurable sets by the history of
these rounds, like the events of the past in LML's
`Learning.IsAlgEnvSeq.hasLaw_action_cond_policyCondObs`. The conclusions hold under any s-finite
measure, also when the event has probability `0`: the conditional measure is then `0`.

The law of the rounds after a given round is adapted from
`EValuesResearch/ForLMLExplore/SequentialLearning/FutureRounds.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where it is an identity between integrals for
the trajectory measure.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Learning

variable {𝓞 𝓐 𝓨 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {m n N : ℕ}

namespace Algorithm

/-- The algorithm that `alg` continues as after the history `x` of the first `m` rounds: its policy
at round `n` is the policy of `alg` at round `m + n`, for the history `x` followed by the `n` rounds
seen since then. -/
noncomputable def after (alg : Algorithm 𝓞 𝓐 𝓨) (x : Hist 𝓞 𝓐 𝓨 m) : Algorithm 𝓞 𝓐 𝓨 where
  policy n := (alg.policy (m + n)).comap (fun p ↦ (Fin.append x p.1, p.2)) (by fun_prop)

/-- The policy at round `n` of the algorithm after a history `x` of `m` rounds. -/
@[simp]
lemma policy_after_apply (alg : Algorithm 𝓞 𝓐 𝓨) (x : Hist 𝓞 𝓐 𝓨 m) (h : Hist 𝓞 𝓐 𝓨 n) (o : 𝓞) :
    (alg.after x).policy n (h, o) = alg.policy (m + n) (Fin.append x h, o) :=
  (rfl)

end Algorithm

namespace Environment

variable {env env' : Environment 𝓞 𝓐 𝓨}

/-- The environment that `env` continues as after the history `x` of the first `m` rounds: its
kernels at round `n` are those of `env` at round `m + n`, for the history `x` followed by the `n`
rounds seen since then. -/
noncomputable def after (env : Environment 𝓞 𝓐 𝓨) (x : Hist 𝓞 𝓐 𝓨 m) : Environment 𝓞 𝓐 𝓨 where
  obs n := (env.obs (m + n)).comap (Fin.append x) (by fun_prop)
  feedback n := (env.feedback (m + n)).comap (fun p ↦ ((Fin.append x p.1.1, p.1.2), p.2))
    (by fun_prop)

/-- The law of the observation of round `n` in the environment after a history `x` of `m` rounds. -/
@[simp]
lemma obs_after_apply (env : Environment 𝓞 𝓐 𝓨) (x : Hist 𝓞 𝓐 𝓨 m) (h : Hist 𝓞 𝓐 𝓨 n) :
    (env.after x).obs n h = env.obs (m + n) (Fin.append x h) :=
  (rfl)

/-- The law of the feedback of round `n` in the environment after a history `x` of `m` rounds. -/
@[simp]
lemma feedback_after_apply (env : Environment 𝓞 𝓐 𝓨) (x : Hist 𝓞 𝓐 𝓨 m) (h : Hist 𝓞 𝓐 𝓨 n)
    (o : 𝓞) (a : 𝓐) :
    (env.after x).feedback n ((h, o), a) = env.feedback (m + n) ((Fin.append x h, o), a) :=
  (rfl)

/-- **Environments that are stationary from a round on.** If the kernels of `env` are those of a
stationary environment `env'` from the round `m` on, then `env` continues as `env'` after every
history of `m` rounds. -/
lemma after_eq_of_forall_ge [env'.IsStationary] (hobs : ∀ n ≥ m, env.obs n = env'.obs n)
    (hfeed : ∀ n ≥ m, env.feedback n = env'.feedback n) (x : Hist 𝓞 𝓐 𝓨 m) :
    env.after x = env' := by
  refine Environment.ext (funext fun n ↦ Kernel.ext fun h ↦ ?_)
    (funext fun n ↦ Kernel.ext fun ((h, o), a) ↦ ?_)
  · rw [obs_after_apply, hobs _ (Nat.le_add_right m n)]
    simp only [env'.obs_eq_const_obsZero, Kernel.const_apply]
  · rw [feedback_after_apply, hfeed _ (Nat.le_add_right m n)]
    simp only [env'.feedback_eq_comap_feedbackZero, Kernel.comap_apply]

/-- A stationary environment is the same after every history. -/
@[simp]
lemma after_eq_self [env.IsStationary] (x : Hist 𝓞 𝓐 𝓨 m) : env.after x = env :=
  after_eq_of_forall_ge (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x

end Environment

variable {alg alg' : Algorithm 𝓞 𝓐 𝓨} {env env' : Environment 𝓞 𝓐 𝓨} {P : Measure Ω} [SFinite P]
  {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {s : Set (Hist 𝓞 𝓐 𝓨 m)}

/-- **The `N` rounds after the round `m`.** Consider a run of `alg` in `env` until the round
`m + N`, and the event that the history of the first `m` rounds lies in a measurable set `s`. If,
after every history of `s`, the policies of `alg` and the kernels of `env` in the next `N` rounds
are those of `alg'` and `env'` in their first `N` rounds, then given this event the rounds from the
round `m` on are a run of `alg'` in `env'` until the round `N`. -/
theorem IsAlgEnvSeqUntil.shift_cond (h : IsAlgEnvSeqUntil O A Y alg env P (m + N))
    (hs : MeasurableSet s) (hpol : ∀ x ∈ s, ∀ n < N, (alg.after x).policy n = alg'.policy n)
    (hobs : ∀ x ∈ s, ∀ n < N, (env.after x).obs n = env'.obs n)
    (hfeed : ∀ x ∈ s, ∀ n < N, (env.after x).feedback n = env'.feedback n) :
    IsAlgEnvSeqUntil (fun n ↦ O (m + n)) (fun n ↦ A (m + n)) (fun n ↦ Y (m + n)) alg' env'
      P[|history O A Y m ⁻¹' s] N := by
  -- a history of `m + n` rounds is one of `m` rounds, which decides the event, followed by one of
  -- `n` rounds, the history of the shifted run
  have happ {n : ℕ} (x : Hist 𝓞 𝓐 𝓨 (m + n)) :
      Fin.append (fun i ↦ x (Fin.castAdd n i)) (fun i ↦ x (Fin.natAdd m i)) = x :=
    Fin.append_castAdd_natAdd
  have hsm (n : ℕ) : MeasurableSet {x : Hist 𝓞 𝓐 𝓨 (m + n) | (fun i ↦ x (Fin.castAdd n i)) ∈ s} :=
    hs.preimage (by fun_prop)
  refine
    { measurable_obs n := h.measurable_obs (m + n)
      measurable_action n := h.measurable_action (m + n)
      measurable_feedback n := h.measurable_feedback (m + n)
      hasCondDistrib_obs n hn := ?_
      hasCondDistrib_action n hn := ?_
      hasCondDistrib_feedback n hn := ?_ }
  · refine (h.hasCondDistrib_obs (m + n) (by omega)).comp_cond_preimage (hsm n)
      (f := fun x i ↦ x (Fin.natAdd m i)) (by fun_prop) fun x hx ↦ ?_
    rw [← hobs _ hx n hn, Environment.obs_after_apply, happ]
  · refine (h.hasCondDistrib_action (m + n) (by omega)).comp_cond_preimage
      ((hsm n).preimage measurable_fst)
      (f := fun p ↦ (fun i ↦ p.1 (Fin.natAdd m i), p.2)) (by fun_prop) fun p hp ↦ ?_
    rw [← hpol _ hp n hn, Algorithm.policy_after_apply, happ]
  · refine (h.hasCondDistrib_feedback (m + n) (by omega)).comp_cond_preimage
      ((hsm n).preimage measurable_fst.fst)
      (f := fun p ↦ ((fun i ↦ p.1.1 (Fin.natAdd m i), p.1.2), p.2)) (by fun_prop) fun p hp ↦ ?_
    rw [← hfeed _ hp n hn, Environment.feedback_after_apply, happ]

/-- **The rounds after the round `m`: the Markov property of the interaction.** Consider a run of
`alg` in `env`, and the event that the history of the first `m` rounds lies in a measurable set `s`.
If `alg` continues as `alg'` and `env` as `env'` after every history of `s`, then given this event
the rounds from the round `m` on are a run of `alg'` in `env'`. -/
theorem IsAlgEnvSeq.shift_cond (h : IsAlgEnvSeq O A Y alg env P) (hs : MeasurableSet s)
    (halg : ∀ x ∈ s, alg.after x = alg') (henv : ∀ x ∈ s, env.after x = env') :
    IsAlgEnvSeq (fun n ↦ O (m + n)) (fun n ↦ A (m + n)) (fun n ↦ Y (m + n)) alg' env'
      P[|history O A Y m ⁻¹' s] :=
  isAlgEnvSeq_iff_forall_isAlgEnvSeqUntil.2 fun N ↦ (h.isAlgEnvSeqUntil (m + N)).shift_cond hs
    (fun x hx _ _ ↦ by rw [halg x hx]) (fun x hx _ _ ↦ by rw [henv x hx])
    fun x hx _ _ ↦ by rw [henv x hx]

end Learning
