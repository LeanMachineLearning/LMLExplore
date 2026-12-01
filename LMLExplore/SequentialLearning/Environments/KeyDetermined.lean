/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.HasCondDistrib
public import LeanMachineLearning.SequentialLearning.StationaryEnv
public import LMLExplore.Probability.HasCondDistrib
public import LMLExplore.Probability.Kernel.Composition.KernelLemmas
public import Mathlib.Probability.Independence.Conditional

/-!
# Key-determined environments

In a stationary bandit, the law of the feedback of a round depends on the past only through the
action played. In a Markov decision process, the laws of the reward of a round and of the next
state depend on the past only through the state and the action of the round. Both are
*key-determined* environments: a measurable *key* of the history, the observation and the action of
a round determines the law of its feedback, through a kernel `ηY`, and the law of the observation
of the next round, through a kernel `ηO`.

The observation of round `n + 1` is drawn from the key of round `n`, which does not involve the
feedback of round `n`. Hence, given the history, the observation and the action of round `n`, its
feedback and the observation of round `n + 1` are independent, with laws `ηY k` and `ηO k` at the
key `k` of round `n`.

The relative entropy between the laws of the histories of one algorithm in two environments with
the same keys is regrouped by keys in `LMLExplore/SequentialLearning/DivergenceDecomposition.lean`.

## Main definitions

* `Learning.Environment.IsKeyDetermined env key ηY ηO`: the environment `env` is determined by the
  keys `key` and the kernels `ηY` and `ηO`.
* `Learning.keyProcess key O A Y n`: the key of round `n` along the processes `O`, `A`, `Y`.

## Main statements

* `Learning.Environment.IsKeyDetermined.hasCondDistrib_feedback_obs_add_one`: in a run in a
  key-determined environment, the pair of the feedback of round `n` and of the observation of
  round `n + 1` has conditional law `ηY k ⊗ ηO k` given the history, the observation and the action
  of round `n`, where `k` is the key of round `n`.
* `Learning.Environment.IsKeyDetermined.condIndepFun_feedback_obs_add_one`: hence they are
  conditionally independent.
* `Learning.Environment.isKeyDetermined_bandit`: the stationary bandit with reward kernel `κ` is
  key-determined, the key of a round being its action, with `ηY = κ`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Learning

variable {𝓞 𝓐 𝓨 𝒦 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝒦 : MeasurableSpace 𝒦}

/-- An environment is *key-determined* by the maps `key n` from the histories of `n` rounds, with
an observation and an action, to a space of keys, and by the kernels `ηY` and `ηO`, if the keys are
measurable, the feedback of round `n` has law `ηY k` and the observation of round `n + 1` has law
`ηO k`, where `k` is the key of round `n`. The law of the observation of round `0` is not
restricted. -/
structure Environment.IsKeyDetermined (env : Environment 𝓞 𝓐 𝓨)
    (key : (n : ℕ) → (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐 → 𝒦) (ηY : Kernel 𝒦 𝓨) (ηO : Kernel 𝒦 𝓞) :
    Prop where
  /-- The keys are measurable. -/
  measurable_key (n : ℕ) : Measurable (key n)
  /-- The feedback of a round is drawn from `ηY` at the key of the round. -/
  feedback_apply (n : ℕ) (p : (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐) : env.feedback n p = ηY (key n p)
  /-- The observation of round `n + 1` is drawn from `ηO` at the key of round `n`. -/
  obs_add_one_apply (n : ℕ) (h : Hist 𝓞 𝓐 𝓨 (n + 1)) :
    env.obs (n + 1) h =
      ηO (key n ((Fin.init h, (h (Fin.last n)).obs), (h (Fin.last n)).action))

section KeyProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {key : (n : ℕ) → (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐 → 𝒦}
  {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- The key of round `n`, read from the history before round `n`, the observation and the action of
round `n`. -/
def keyProcess (key : (n : ℕ) → (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐 → 𝒦) (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐)
    (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) : 𝒦 :=
  key n ((history O A Y n ω, O n ω), A n ω)

lemma keyProcess_apply (n : ℕ) (ω : Ω) :
    keyProcess key O A Y n ω = key n ((history O A Y n ω, O n ω), A n ω) :=
  (rfl)

/-- The key process of measurable keys along measurable processes is measurable. -/
@[fun_prop]
lemma measurable_keyProcess (hkey : ∀ n, Measurable (key n)) (hO : ∀ n, Measurable (O n))
    (hA : ∀ n, Measurable (A n)) (hY : ∀ n, Measurable (Y n)) (n : ℕ) :
    Measurable (keyProcess key O A Y n) :=
  (hkey n).comp (((measurable_history hO hA hY n).prodMk (hO n)).prodMk (hA n))

end KeyProcess

namespace Environment.IsKeyDetermined

variable {env : Environment 𝓞 𝓐 𝓨} {key : (n : ℕ) → (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐 → 𝒦}
  {ηY : Kernel 𝒦 𝓨} {ηO : Kernel 𝒦 𝓞} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The feedback kernel of a key-determined environment is the kernel `ηY` read at the key. -/
lemma feedback_eq_comap (hk : env.IsKeyDetermined key ηY ηO) (n : ℕ) :
    env.feedback n = ηY.comap (key n) (hk.measurable_key n) := by
  ext p : 1
  rw [hk.feedback_apply, Kernel.comap_apply]

/-- After the history `h` of `n` rounds and the round `(o, a, y)`, the observation of a
key-determined environment is drawn from `ηO` at the key of `h`, `o` and `a`. -/
lemma obs_add_one_snoc (hk : env.IsKeyDetermined key ηY ηO) (n : ℕ) (h : Hist 𝓞 𝓐 𝓨 n)
    (r : Round 𝓞 𝓐 𝓨) :
    env.obs (n + 1) (Fin.snoc (α := fun _ ↦ Round 𝓞 𝓐 𝓨) h r) =
      ηO (key n ((h, r.obs), r.action)) := by
  rw [hk.obs_add_one_apply, Fin.init_snoc, Fin.snoc_last]

/-- Along processes `O`, `A`, `Y`, the feedback kernel of a key-determined environment at round `n`
is `ηY` at the key of round `n`. -/
lemma feedback_history (hk : env.IsKeyDetermined key ηY ηO) (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐)
    (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    env.feedback n ((history O A Y n ω, O n ω), A n ω) = ηY (keyProcess key O A Y n ω) := by
  rw [hk.feedback_apply, keyProcess_apply]

/-- Along processes `O`, `A`, `Y`, the observation kernel of a key-determined environment at
round `n + 1` is `ηO` at the key of round `n`. -/
lemma obs_add_one_history (hk : env.IsKeyDetermined key ηY ηO) (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐)
    (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    env.obs (n + 1) (history O A Y (n + 1) ω) = ηO (keyProcess key O A Y n ω) := by
  simp only [history_succ, Function.comp_apply, MeasurableEquiv.finSuccProd_symm_apply]
  rw [hk.obs_add_one_snoc, keyProcess_apply, obs_step, action_step]

section Run

variable {P : Measure Ω} {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {alg : Algorithm 𝓞 𝓐 𝓨}

/-- The keys of the rounds of a run in a key-determined environment are measurable. -/
lemma measurable_keyProcess (hk : env.IsKeyDetermined key ηY ηO)
    (h : IsAlgEnvSeq O A Y alg env P) (n : ℕ) : Measurable (keyProcess key O A Y n) :=
  Learning.measurable_keyProcess hk.measurable_key h.measurable_obs h.measurable_action
    h.measurable_feedback n

/-- The measurable equivalence between `((Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐) × 𝓨` and the histories of
`n + 1` rounds, appending the round `(o, a, y)` to a history of `n` rounds. -/
private def snocEquiv (n : ℕ) : ((Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐) × 𝓨 ≃ᵐ Hist 𝓞 𝓐 𝓨 (n + 1) :=
  (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n).symm

/-- `snocEquiv n` appends the round `(o, a, y)` to the history `h`. -/
@[simp]
private lemma snocEquiv_apply (n : ℕ) (h : Hist 𝓞 𝓐 𝓨 n) (o : 𝓞) (a : 𝓐) (y : 𝓨) :
    (snocEquiv n : ((Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐) × 𝓨 ≃ᵐ Hist 𝓞 𝓐 𝓨 (n + 1)) (((h, o), a), y) =
      Fin.snoc (α := fun _ ↦ Round 𝓞 𝓐 𝓨) h (o, a, y) := by
  simp only [snocEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.finSuccProd_symm_apply]
  -- The reassociation of `(((h, o), a), y)` is `(h, (o, a, y))` by definition.
  rfl

/-- In a run in a key-determined environment, given the history before round `n`, the observation
and the action of round `n`, the pair formed by the feedback of round `n` and the observation of
round `n + 1` has conditional law `ηY k ⊗ ηO k`, where `k` is the key of round `n`: the feedback
and the next observation are drawn independently. -/
lemma hasCondDistrib_feedback_obs_add_one [SFinite P] [IsSFiniteKernel ηY] [IsSFiniteKernel ηO]
    (hk : env.IsKeyDetermined key ηY ηO) (h : IsAlgEnvSeq O A Y alg env P) (n : ℕ) :
    HasCondDistrib (fun ω ↦ (Y n ω, O (n + 1) ω))
      (fun ω ↦ ((history O A Y n ω, O n ω), A n ω))
      ((ηY ×ₖ ηO).comap (key n) (hk.measurable_key n)) P := by
  have hO := h.measurable_obs
  have hA := h.measurable_action
  have hY := h.measurable_feedback
  have h_feedback := h.hasCondDistrib_feedback n
  rw [hk.feedback_eq_comap] at h_feedback
  -- the next observation, given the history of the rounds up to `n` in the form `(((h, o), a), y)`
  have h_obs : HasCondDistrib (O (n + 1))
      (fun ω ↦ (((history O A Y n ω, O n ω), A n ω), Y n ω))
      ((ηO.comap (key n) (hk.measurable_key n)).prodMkRight 𝓨) P := by
    have h_hist : history O A Y (n + 1) =
        (snocEquiv n : ((Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐) × 𝓨 ≃ᵐ Hist 𝓞 𝓐 𝓨 (n + 1)) ∘
          fun ω ↦ (((history O A Y n ω, O n ω), A n ω), Y n ω) := by
      ext ω : 1
      simp only [history_succ, Function.comp_apply, snocEquiv_apply,
        MeasurableEquiv.finSuccProd_symm_apply]
      rw [← Round.mk_obs_action_feedback (step O A Y n ω), obs_step, action_step, feedback_step]
    have h' := h.hasCondDistrib_obs (n + 1)
    rw [h_hist, hasCondDistrib_measurableEquiv_comp_right_iff] at h'
    convert h' using 1
    ext ⟨⟨⟨h, o⟩, a⟩, y⟩ : 1
    simp [hk.obs_add_one_snoc]
  have h_prod := h_feedback.compProd h_obs
  rwa [Kernel.compProd_prodMkRight_eq_prod, ← Kernel.comap_prod] at h_prod

/-- In a run in a key-determined environment, the feedback of round `n` and the observation of
round `n + 1` are conditionally independent given the history before round `n`, the observation and
the action of round `n`. -/
lemma condIndepFun_feedback_obs_add_one [IsFiniteMeasure P] [StandardBorelSpace Ω]
    [StandardBorelSpace 𝓞] [Nonempty 𝓞] [StandardBorelSpace 𝓨] [Nonempty 𝓨] [IsMarkovKernel ηY]
    [IsMarkovKernel ηO] (hk : env.IsKeyDetermined key ηY ηO) (h : IsAlgEnvSeq O A Y alg env P)
    (n : ℕ) :
    Y n ⟂ᵢ[fun ω ↦ ((history O A Y n ω, O n ω), A n ω),
      ((h.measurable_history n).prodMk (h.measurable_obs n)).prodMk (h.measurable_action n); P]
      O (n + 1) := by
  have hO := h.measurable_obs
  have hA := h.measurable_action
  have hY := h.measurable_feedback
  have h_pair := hk.hasCondDistrib_feedback_obs_add_one h n
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (by fun_prop) (by fun_prop)
    (by fun_prop)]
  have h_fst := h_pair.fst.condDistrib_ae_eq
  have h_snd := h_pair.snd.condDistrib_ae_eq
  simp only [Kernel.comap_prod, Kernel.fst_prod, Kernel.snd_prod] at h_fst h_snd
  rw [h_pair.map_eq, Measure.compProd_eq_comp_prod]
  refine Measure.bind_congr_right ?_
  filter_upwards [h_fst, h_snd] with p h1 h2
  simp only [Kernel.prod_apply, Kernel.comap_apply] at h1 h2 ⊢
  rw [h1, h2]

end Run

end Environment.IsKeyDetermined

/-- The stationary bandit with reward kernel `κ` is key-determined: the key of a round is its
action, the feedback kernel is `κ`, and the observations are constant. -/
lemma Environment.isKeyDetermined_bandit (κ : Kernel 𝓐 𝓨) [IsMarkovKernel κ] :
    (Environment.bandit κ).IsKeyDetermined (fun _ p ↦ p.2) κ
      (Kernel.const 𝓐 (Measure.dirac ())) where
  measurable_key _ := measurable_snd
  feedback_apply n p := by rw [feedback_bandit, Kernel.prodMkLeft_apply]
  obs_add_one_apply n h := by rw [obs_bandit, Kernel.const_apply, Kernel.const_apply]

/-- The process of the keys of the stationary bandits is the process of the actions. -/
@[simp]
lemma keyProcess_snd {Ω : Type*} (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨) :
    keyProcess (fun n (p : (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐) ↦ p.2) O A Y = A := by
  ext n ω : 2
  rw [keyProcess_apply]

/-- The process of the keys of the environments of Markov decision processes, the pairs of the
observation and of the action of each round. -/
@[simp]
lemma keyProcess_fst_snd_snd {Ω : Type*} (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨) :
    keyProcess (fun n (p : (Hist 𝓞 𝓐 𝓨 n × 𝓞) × 𝓐) ↦ (p.1.2, p.2)) O A Y =
      fun n ω ↦ (O n ω, A n ω) := by
  ext n ω : 2
  rw [keyProcess_apply]

end Learning
