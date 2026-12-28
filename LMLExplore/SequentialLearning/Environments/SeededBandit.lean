/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.Comap
public import LMLExplore.SequentialLearning.Environments.KeyDetermined
public import LeanMachineLearning.SequentialLearning.StationaryEnv
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.Kernel.Composition.KernelLemmas
import LMLExplore.SequentialLearning.Algorithm

/-!
# Stochastic bandits with seeds

In LML's stochastic bandit `Environment.bandit ν` the learner observes nothing before it acts, and
randomizes its actions through its policies, which are Markov kernels. The outcome of such a
randomization is not in the history, so neither a later action nor a stopping rule can use it. An
algorithm that draws a random time in advance, or that stops at random, needs *seeds*.

`Environment.seededBandit π ν` is the stochastic bandit in which the learner observes, at the start
of every round, a fresh seed of law `π`, independent of the past. The law of the feedback of the
action `a` is `ν a`, whatever the seeds are. The seeds are the observations of a stationary
environment, so they are in the history, and the actions, the stopping rule and the output of an
algorithm can depend on them.

This file relates the bandits with seeds and the bandits without.

* **Change of seeds.** If `g` maps the law `π` to `π'`, an algorithm for seeds of law `π'` can be
  run with seeds of law `π`, which it reads through `g`: this is LML's `alg.comapObs g`. Hence
  seeds that are not random are useless: up to this transport, the bandit whose seeds have a Dirac
  law is `Environment.bandit ν`. And an algorithm without seeds can be run in the bandit with seeds,
  which it ignores.
* **Seeds seen after the action.** An algorithm that uses the seed of a round only after the action
  of this round, `alg.comapDelayObs`, is the algorithm `alg` of the bandit without seeds whose
  feedbacks are the pairs of a feedback and a seed, of law `ν a ⊗ π` for the action `a`
  [EVR26, Note 59].
* **Actions and feedbacks.** For any algorithm in the bandit with seeds, with actions in a standard
  Borel space, the actions and the feedbacks alone are a run of some algorithm in the bandit without
  seeds, whose policies integrate the past seeds out. So a statement on the actions and the
  feedbacks of all the algorithms without seeds also holds for the algorithms with seeds.

## Main definitions

* `Learning.Environment.seededBandit π ν`: the stochastic bandit with feedbacks drawn from `ν` and a
  seed of law `π` at the start of every round.

## Main statements

* `Learning.Environment.seededBandit_unit`: with seeds in `Unit` this is `Environment.bandit ν`.
* `Learning.Environment.isKeyDetermined_seededBandit`: the bandit with seeds is key-determined, the
  key of a round being its action.
* `Learning.IsAlgEnvSeq.seededBandit_of_comapObs`: a run of `alg.comapObs g` with seeds of law `π`
  is a run of `alg` with seeds of law `π'`, if `g` maps `π` to `π'`.
* `Learning.IsAlgEnvSeq.bandit_of_comapObs`: a run of an algorithm that ignores the seeds is a run
  in the bandit without seeds.
* `Learning.IsAlgEnvSeq.seededBandit_dirac_of_comapObs`: a run in the bandit without seeds of an
  algorithm that is given the seed `s` in every round is a run in the bandit with seeds of law
  `Measure.dirac s`.
* `Learning.IsAlgEnvSeq.bandit_of_comapDelayObs`: a run of an algorithm that uses the seed of a
  round only after the action of this round is a run in the bandit without seeds whose feedbacks are
  the pairs of a feedback and a seed.
* `Learning.IsAlgEnvSeq.exists_bandit_of_seededBandit`: the actions, in a standard Borel space, and
  the feedbacks of a run in the bandit with seeds are a run in the bandit without seeds.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/Environments/SeededBandit.lean` and
`EValuesResearch/ForLMLExplore/SequentialLearning/Environments/SeededBandit/Reduction.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. An algorithm that sees, after the action, a
function `f` of the feedback and of the seed is `(alg.comapFeedback f).comapDelayObs`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 59, *Identification with several correct answers*.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Learning

variable {𝓢 𝓢' 𝓐 𝓨 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓢' : MeasurableSpace 𝓢'}
  {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}

/-- The stochastic bandit with seeds: the stationary environment in which the learner observes, at
the start of every round, a seed of law `π` independent of the past, and in which the feedback of
the action `a` has law `ν a`, whatever the seeds are. -/
noncomputable def Environment.seededBandit (π : Measure 𝓢) [IsProbabilityMeasure π]
    (ν : Kernel 𝓐 𝓨) [IsMarkovKernel ν] : Environment 𝓢 𝓐 𝓨 :=
  Environment.stationary π (ν.prodMkLeft 𝓢)

section API

variable {π : Measure 𝓢} [IsProbabilityMeasure π] {ν : Kernel 𝓐 𝓨} [IsMarkovKernel ν]

/-- The bandit with seeds is the stationary environment whose observations have law `π` and whose
feedback kernel `ν.prodMkLeft 𝓢` does not depend on the observation. -/
lemma Environment.seededBandit_def :
    Environment.seededBandit π ν = Environment.stationary π (ν.prodMkLeft 𝓢) := (rfl)

/-- The bandit with seeds in `Unit`, whose law is a Dirac mass, is the stochastic bandit. -/
lemma Environment.seededBandit_unit (π : Measure Unit) [IsProbabilityMeasure π] :
    Environment.seededBandit π ν = Environment.bandit ν := by
  obtain rfl : π = Measure.dirac () := Measure.eq_dirac_of_subsingleton' π ()
  rw [seededBandit_def, bandit_def]

/-- The bandit with seeds is a stationary environment. -/
instance : (Environment.seededBandit π ν).IsStationary := by
  rw [Environment.seededBandit_def]
  infer_instance

/-- The seeds have law `π`, whatever the history. -/
@[simp]
lemma obs_seededBandit (n : ℕ) : (Environment.seededBandit π ν).obs n = Kernel.const _ π := (rfl)

/-- The law of the feedback depends on the action only. -/
@[simp]
lemma feedback_seededBandit (n : ℕ) :
    (Environment.seededBandit π ν).feedback n = ν.prodMkLeft _ := (rfl)

/-- The first seed has law `π`. -/
@[simp]
lemma obsZero_seededBandit : (Environment.seededBandit π ν).obsZero = π := (rfl)

/-- The law of the first feedback depends on the first action only. -/
@[simp]
lemma feedbackZero_seededBandit :
    (Environment.seededBandit π ν).feedbackZero = ν.prodMkLeft 𝓢 := by
  rw [Environment.seededBandit_def, feedbackZero_stationary]

/-- The law of the round `n` given the past: a seed drawn from `π`, an action drawn from the policy
and a feedback drawn from `ν`. -/
lemma stepKernel_seededBandit (alg : Algorithm 𝓢 𝓐 𝓨) (n : ℕ) :
    stepKernel alg (Environment.seededBandit π ν) n =
      Kernel.const _ π ⊗ₖ (alg.policy n ⊗ₖ ν.prodMkLeft _) := by
  rw [stepKernel_def, obs_seededBandit, feedback_seededBandit]

/-- The bandit with seeds is key-determined: the key of a round is its action, the feedback kernel
is `ν`, and the seeds have law `π` whatever the key is. -/
lemma Environment.isKeyDetermined_seededBandit (π : Measure 𝓢) [IsProbabilityMeasure π]
    (ν : Kernel 𝓐 𝓨) [IsMarkovKernel ν] :
    (Environment.seededBandit π ν).IsKeyDetermined (fun _ p ↦ p.2) ν (Kernel.const 𝓐 π) where
  measurable_key _ := measurable_snd
  feedback_apply n p := by rw [feedback_seededBandit, Kernel.prodMkLeft_apply]
  obs_add_one_apply n h := by rw [obs_seededBandit, Kernel.const_apply, Kernel.const_apply]

end API

/-! ### Runs -/

namespace IsAlgEnvSeq

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {π : Measure 𝓢}
  [IsProbabilityMeasure π] {ν : Kernel 𝓐 𝓨} [IsMarkovKernel ν] {O : ℕ → Ω → 𝓢} {A : ℕ → Ω → 𝓐}
  {Y : ℕ → Ω → 𝓨}

/-- **Change of seeds.** Let `g` map the law `π` to the law `π'`. A run, with seeds `O n` of law
`π`, of the algorithm that reads the seeds through `g` is a run of the algorithm `alg` with the
seeds `g (O n)` of law `π'`. -/
theorem seededBandit_of_comapObs {alg : Algorithm 𝓢' 𝓐 𝓨} {π' : Measure 𝓢'}
    [IsProbabilityMeasure π'] {g : 𝓢 → 𝓢'} (hg : MeasurePreserving g π π')
    (h : IsAlgEnvSeq O A Y (alg.comapObs g hg.measurable) (Environment.seededBandit π ν) P) :
    IsAlgEnvSeq (fun n ω ↦ g (O n ω)) A Y alg (Environment.seededBandit π' ν) P where
  measurable_obs n := hg.measurable.comp (h.measurable_obs n)
  measurable_action := h.measurable_action
  measurable_feedback := h.measurable_feedback
  hasCondDistrib_obs n := by
    have hO := (h.hasCondDistrib_obs n).comp_left hg.measurable
    rw [obs_seededBandit, Kernel.map_const _ hg.measurable, hg.map_eq] at hO
    exact HasCondDistrib.comp_right (κ := Kernel.const _ π') (f := Hist.mapObs g)
      (hf := Hist.measurable_map hg.measurable measurable_id measurable_id n) hO
  hasCondDistrib_action := h.hasCondDistrib_action_comapObs
  hasCondDistrib_feedback n := by
    have hg' := hg.measurable
    exact HasCondDistrib.comp_right (κ := ν.prodMkLeft _) (hf := by fun_prop)
      (f := fun p : (Hist 𝓢 𝓐 𝓨 n × 𝓢) × 𝓐 ↦ ((Hist.mapObs g p.1.1, g p.1.2), p.2))
      (h.hasCondDistrib_feedback n)

/-- **Algorithms that ignore the seeds.** A run in the bandit with seeds of an algorithm that
ignores them is a run in the bandit without seeds. -/
theorem bandit_of_comapObs {alg : Algorithm Unit 𝓐 𝓨}
    (h : IsAlgEnvSeq O A Y (alg.comapObs fun _ ↦ ()) (Environment.seededBandit π ν) P) :
    IsAlgEnvSeq (noObs Ω) A Y alg (Environment.bandit ν) P := by
  have hg : MeasurePreserving (fun _ ↦ ()) π (Measure.dirac ()) := ⟨measurable_const, by simp⟩
  have h' := seededBandit_of_comapObs hg h
  rwa [Environment.seededBandit_unit] at h'

/-- **Seeds with a Dirac law.** A run in the bandit without seeds of the algorithm that plays as
`alg` does when all the seeds are `s` is a run of `alg` in the bandit with seeds of law
`Measure.dirac s`. -/
theorem seededBandit_dirac_of_comapObs {alg : Algorithm 𝓢 𝓐 𝓨} {s : 𝓢} {O : ℕ → Ω → Unit}
    (h : IsAlgEnvSeq O A Y (alg.comapObs fun _ ↦ s) (Environment.bandit ν) P) :
    IsAlgEnvSeq (fun _ _ ↦ s) A Y alg (Environment.seededBandit (Measure.dirac s) ν) P := by
  have hg : MeasurePreserving (fun _ ↦ s) (Measure.dirac ()) (Measure.dirac s) :=
    ⟨measurable_const, by simp⟩
  rw [← Environment.seededBandit_unit (Measure.dirac ())] at h
  exact seededBandit_of_comapObs hg h

/-- **Seeds seen after the action.** A run in the bandit with seeds of an algorithm that uses the
seed of a round only after the action of this round is a run in the bandit without seeds whose
feedbacks are the pairs of a feedback and a seed: for the action `a`, their law is the product of
`ν a` and `π`. -/
theorem bandit_of_comapDelayObs {alg : Algorithm Unit 𝓐 (𝓨 × 𝓢)}
    (h : IsAlgEnvSeq O A Y alg.comapDelayObs (Environment.seededBandit π ν) P) :
    IsAlgEnvSeq (noObs Ω) A (fun n ω ↦ (Y n ω, O n ω)) alg
      (Environment.bandit (ν ×ₖ Kernel.const 𝓐 π)) P := by
  refine isAlgEnvSeq_bandit_of_hasCondDistrib h.measurable_action
    (fun n ↦ (h.measurable_feedback n).prodMk (h.measurable_obs n))
    h.hasCondDistrib_action_comapDelayObs fun n ↦ ?_
  -- the feedback given the past, the action and the seed
  have hY : HasCondDistrib (Y n) (fun ω ↦ ((history O A Y n ω, A n ω), O n ω))
      ((ν.prodMkLeft (Hist 𝓢 𝓐 𝓨 n)).prodMkRight 𝓢) P :=
    HasCondDistrib.comp_right (Z := fun ω ↦ ((history O A Y n ω, O n ω), A n ω))
      (f := fun p ↦ ((p.1.1, p.2), p.1.2)) (hf := by fun_prop) (h.hasCondDistrib_feedback n)
  -- the pair of the feedback and the seed given the past and the action
  have hYO := ((h.hasCondDistrib_obs_comapDelayObs n).compProd hY).comp_left measurable_swap
  have hf : Measurable fun p : Hist 𝓢 𝓐 𝓨 n × 𝓐 ↦ (p.1.delayObs, p.2) := by fun_prop
  have h_ker : ν.prodMkLeft (Hist 𝓢 𝓐 𝓨 n) ×ₖ (Kernel.const _ π).prodMkRight 𝓐 =
      ((ν ×ₖ Kernel.const 𝓐 π).prodMkLeft _).comap _ hf := by
    ext p : 1
    simp only [Kernel.prod_apply, Kernel.prodMkLeft_apply, Kernel.prodMkRight_apply,
      Kernel.comap_apply, Kernel.const_apply]
  rw [Kernel.compProd_prodMkRight_eq_prod, Kernel.map_prod_swap, obs_seededBandit, h_ker] at hYO
  simpa only [Function.comp_def, Hist.delayObs_history, Prod.swap_prod_mk] using hYO.comp_right

/-- **The actions and the feedbacks of a run with seeds are a run without seeds.** Let the actions
have values in a standard Borel space. For every run in the bandit with seeds, the actions and the
feedbacks are a run of some algorithm in the bandit without seeds. This algorithm draws each action
from its conditional law given the past actions and feedbacks, with the seeds integrated out. -/
theorem exists_bandit_of_seededBandit [StandardBorelSpace 𝓐] {P : Measure Ω} [IsFiniteMeasure P]
    {alg : Algorithm 𝓢 𝓐 𝓨} (h : IsAlgEnvSeq O A Y alg (Environment.seededBandit π ν) P) :
    ∃ alg' : Algorithm Unit 𝓐 𝓨, IsAlgEnvSeq (noObs Ω) A Y alg' (Environment.bandit ν) P := by
  have : Nonempty 𝓐 := by
    obtain ⟨s⟩ := π.nonempty_of_neZero
    exact (alg.policy 0 (default, s)).nonempty_of_neZero
  simpa only [keyProcess_snd] using
    (Environment.isKeyDetermined_seededBandit π ν).exists_isAlgEnvSeq_bandit_feedback h

end IsAlgEnvSeq

end Learning
