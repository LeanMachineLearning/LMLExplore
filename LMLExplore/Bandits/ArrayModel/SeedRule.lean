/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ProductMeasure.Table
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions

/-!
# Runs read from seeds and from a table of feedbacks

LML's array model (`Bandits.ArrayModel`) realizes a run of an algorithm without observations on a
space of pairs `ω`: a sequence `ω.1` of seeds, from which the algorithm draws its actions, and a
table `ω.2` of feedbacks, in which the entry `ω.2 i a` is the feedback of the round that plays the
action `a` for the time number `i`. This file gives this construction for algorithms that observe
something at the start of each round, such as the seeds of `Learning.Environment.seededBandit`
[EVR26, Note 59].

All that the construction uses of an algorithm is a *seed rule* `R : SeedRule 𝓤 𝓢 α 𝓨`: the
observation in `𝓢` and the action in `α` of a round are a measurable function of the history of the
previous rounds and of the seed in `𝓤` of the round. The history of the rounds is then a function of
`ω`. With seeds of law `ρ`, the rule *represents* an algorithm whose observations have law `π` if,
given the history, the observation and the action that it draws have the law of an observation of
law `π` and of an action drawn from the policy of the algorithm.

Every algorithm with actions in a nonempty standard Borel space is represented by the rule
`Learning.Algorithm.seedRule`, whose seeds are pairs of an observation of law `π` and of a uniform
variable. LML's array model is the case of the rule `Bandits.ArrayModel.seedRule`, whose seeds are
uniform variables and which represents an algorithm without observations.

## Main definitions

* `LMLExplore.Bandits.SeedRule`: the rules that give the observation and the action of a round from
  the history and a seed.
* `LMLExplore.Bandits.SeedRule.Represents R ρ alg π`: with seeds of law `ρ`, the rule `R` draws the
  observations from `π` and the actions from the policies of `alg`.
* `LMLExplore.Bandits.SeedRule.hist R ω n`: the history of the first `n` rounds, as a function of
  the seeds and of the table; `LMLExplore.Bandits.SeedRule.obs`,
  `LMLExplore.Bandits.SeedRule.action` and `LMLExplore.Bandits.SeedRule.feedback` are the
  observation, the action and the feedback of a round.
* `Learning.Algorithm.seedRule alg`: a rule for an algorithm `alg` with observations in `𝓢`, with
  seeds in `𝓢 × [0, 1]`.
* `Bandits.ArrayModel.seedRule alg`: the rule of LML's array model, for an algorithm `alg` without
  observations.

## Main statements

* `LMLExplore.Bandits.SeedRule.hist_eq_history`: the history is that of the sequences of the
  observations, actions and feedbacks.
* `LMLExplore.Bandits.SeedRule.feedback_eq`: the feedback of a round that plays `a` is the entry of
  the table for `a` whose number is the number of earlier rounds that play `a`.
* `LMLExplore.Bandits.SeedRule.hist_congr`: the history of `n` rounds is determined by the first
  `n` seeds and by the entries of the table that these rounds read.
* `Learning.Algorithm.represents_seedRule`: for an s-finite measure `π`, the rule `alg.seedRule`
  with seeds of law `π.prod volume` represents the algorithm `alg` with observations of law `π`.
* `Bandits.ArrayModel.represents_seedRule`: the rule of LML's array model with uniform seeds
  represents its algorithm.
* `Bandits.ArrayModel.hist_seedRule`, `Bandits.ArrayModel.action_seedRule`,
  `Bandits.ArrayModel.feedback_seedRule`: the runs of `Bandits.ArrayModel.seedRule alg` are those of
  LML's array model.
* `Bandits.ArrayModel.arrayMeasure_eq_arrayLaw`: the array measure of LML is
  `ProbabilityTheory.arrayLaw` for the uniform law of the seeds.

## Implementation notes

LML's array model draws the actions with its own choice of a function of a uniform variable, so it
is not the case of trivial observations of `Learning.Algorithm.seedRule`. The files of this
directory are written for a seed rule, which covers both.

The rule of an algorithm with observations and its histories are adapted from
`EValuesResearch/ForLMLExplore/Bandits/ArrayModel/Seeded.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`. The proofs on the histories follow those of LML's array model.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 59, *Identification with several correct answers*.
-/

public section

open MeasureTheory ProbabilityTheory Learning

namespace LMLExplore.Bandits

/-- A **seed rule**: the observation in `𝓢` and the action in `α` of each round, as a measurable
function of the history of the previous rounds and of a seed in `𝓤`. -/
structure SeedRule (𝓤 𝓢 α 𝓨 : Type*) [MeasurableSpace 𝓤] [MeasurableSpace 𝓢] [MeasurableSpace α]
    [MeasurableSpace 𝓨] where
  /-- The observation and the action of round `n`, from the history of the first `n` rounds and the
  seed of round `n`. -/
  draw (n : ℕ) : Hist 𝓢 α 𝓨 n × 𝓤 → 𝓢 × α
  /-- The observation and the action are measurable in the history and the seed. -/
  measurable_draw (n : ℕ) : Measurable (draw n)

namespace SeedRule

attribute [fun_prop] measurable_draw

variable {𝓤 𝓢 α 𝓨 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓢 : MeasurableSpace 𝓢}
  {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}

/-! ### Rules that represent an algorithm -/

/-- With seeds of law `ρ`, the rule `R` **represents** the algorithm `alg` with observations of law
`π`: given any history of `n` rounds, the pair of the observation and the action that it draws from
a seed of law `ρ` has law `π ⊗ₘ policy`, the law of an observation of law `π` and of an action drawn
from the policy of `alg` for this history and this observation. -/
def Represents (R : SeedRule 𝓤 𝓢 α 𝓨) (ρ : Measure 𝓤) (alg : Algorithm 𝓢 α 𝓨) (π : Measure 𝓢) :
    Prop :=
  ∀ (n : ℕ) (h : Hist 𝓢 α 𝓨 n),
    ρ.map (fun u ↦ R.draw n (h, u)) = π ⊗ₘ (alg.policy n).sectR h

lemma represents_iff {R : SeedRule 𝓤 𝓢 α 𝓨} {ρ : Measure 𝓤} {alg : Algorithm 𝓢 α 𝓨}
    {π : Measure 𝓢} :
    R.Represents ρ alg π ↔ ∀ (n : ℕ) (h : Hist 𝓢 α 𝓨 n),
      ρ.map (fun u ↦ R.draw n (h, u)) = π ⊗ₘ (alg.policy n).sectR h := Iff.rfl

/-! ### The rounds as functions of the seeds and of the table -/

variable [DecidableEq α] (R : SeedRule 𝓤 𝓢 α 𝓨) {ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓨)}

/-- The history of the first `n` rounds of the rule `R` with the seeds `ω.1` and the table `ω.2` of
feedbacks. The feedback of a round that plays the action `a` is the entry `ω.2 i a`, for `i` the
number of earlier rounds that play `a`. -/
noncomputable def hist (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) : (n : ℕ) → Hist 𝓢 α 𝓨 n
  | 0 => default
  | n + 1 =>
    let h := hist ω n
    let d := R.draw n (h, ω.1 n)
    Fin.snoc h (d.1, d.2, ω.2 (pullCount' n h d.2) d.2)

/-- The observation of round `n`. -/
noncomputable def obs (n : ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) : 𝓢 := (R.draw n (R.hist ω n, ω.1 n)).1

/-- The action of round `n`. -/
noncomputable def action (n : ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) : α := (R.draw n (R.hist ω n, ω.1 n)).2

/-- The feedback of round `n`: the entry of the table for the action of the round whose number is
the number of earlier rounds with the same action. -/
noncomputable def feedback (n : ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) : 𝓨 :=
  ω.2 (pullCount' n (R.hist ω n) (R.action n ω)) (R.action n ω)

@[simp]
lemma hist_zero (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) : R.hist ω 0 = default := (rfl)

/-- The observation and the action of round `n` are drawn by the rule from the history and the seed
of the round. -/
lemma draw_hist (n : ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) :
    R.draw n (R.hist ω n, ω.1 n) = (R.obs n ω, R.action n ω) := (rfl)

lemma hist_succ (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) (n : ℕ) :
    R.hist ω (n + 1) = Fin.snoc (R.hist ω n) (R.obs n ω, R.action n ω, R.feedback n ω) := (rfl)

/-- The history is the history of the sequences of the observations, actions and feedbacks. -/
lemma hist_eq_history (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) (n : ℕ) :
    R.hist ω n = history R.obs R.action R.feedback n ω := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    ext i : 1
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [hist_succ, Fin.snoc_last, history_apply, Fin.val_last]
    · rw [hist_succ, Fin.snoc_castSucc, ih, history_apply, history_apply, Fin.val_castSucc]

/-- The history of the first `s` rounds is the prefix of length `s` of the history of the first `t`
rounds, for `s ≤ t`. -/
lemma hist_eq_castLE {s t : ℕ} (hst : s ≤ t) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) :
    R.hist ω s = fun i ↦ R.hist ω t (Fin.castLE hst i) := by
  simp only [hist_eq_history, history_eq_comp_history hst, Function.comp_apply]

/-- The number of the rounds before `n` that play `a`, read in the history. -/
lemma pullCount_action_eq (a : α) (n : ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) :
    pullCount R.action a n ω = pullCount' n (R.hist ω n) a := by
  rw [pullCount_eq_pullCount' (O := R.obs) (R' := R.feedback), hist_eq_history]

/-- The feedback of round `n` is the entry of the table for the action of the round whose number is
the number of earlier rounds with the same action. -/
lemma feedback_eq (n : ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓨)) :
    R.feedback n ω = ω.2 (pullCount R.action (R.action n ω) n ω) (R.action n ω) := by
  rw [pullCount_action_eq, feedback]

/-- **The entries read by the first `n` rounds.** The history of the first `n` rounds is determined
by the first `n` seeds and by the entries `ω.2 i a` for `i` less than the number of these rounds
that play `a`. -/
lemma hist_congr (n : ℕ) (h_seed : ∀ i < n, ω.1 i = ω'.1 i)
    (h_table : ∀ i a, i < pullCount R.action a n ω → ω.2 i a = ω'.2 i a) :
    R.hist ω n = R.hist ω' n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi ↦ h_seed i (by lia)) fun i a hi ↦
      h_table i a (hi.trans_le (pullCount_mono a n.le_succ ω))
    have hd := R.draw_hist n ω
    rw [h, h_seed n n.lt_succ_self, draw_hist, Prod.mk.injEq] at hd
    have hp : pullCount R.action (R.action n ω) n ω' = pullCount R.action (R.action n ω) n ω := by
      rw [pullCount_action_eq, pullCount_action_eq, h]
    rw [hist_succ, hist_succ, feedback_eq, feedback_eq, h, hd.1, hd.2, hp,
      h_table _ _ (by simp [pullCount_action_eq_pullCount_add_one])]

/-! ### Measurability -/

section Measurability

variable [Countable α] [MeasurableSingletonClass α]

@[fun_prop]
lemma measurable_hist (n : ℕ) : Measurable (R.hist · n) := by
  induction n with
  | zero => simp only [hist_zero, measurable_const]
  | succ n ih =>
    have hd : Measurable fun ω : (ℕ → 𝓤) × (ℕ → α → 𝓨) ↦ R.draw n (R.hist ω n, ω.1 n) := by
      fun_prop
    -- the feedback is an entry of the table, at a measurable index
    have hY : Measurable fun q : ((ℕ → α → 𝓨) × ℕ) × α ↦ q.1.1 q.1.2 q.2 :=
      measurable_from_prod_countable_left fun a ↦
        measurable_from_prod_countable_left fun i ↦ by simp only; fun_prop
    exact ih.finSnoc (hd.fst.prodMk (hd.snd.prodMk (hY.comp ((measurable_snd.prodMk
      ((measurable_uncurry_pullCount' n).comp (ih.prodMk hd.snd))).prodMk hd.snd))))

@[fun_prop]
lemma measurable_obs (n : ℕ) : Measurable (R.obs n) := by unfold obs; fun_prop

@[fun_prop]
lemma measurable_action (n : ℕ) : Measurable (R.action n) := by unfold action; fun_prop

@[fun_prop]
lemma measurable_feedback (n : ℕ) : Measurable (R.feedback n) := by
  have h_eq : R.feedback n = fun ω ↦ (R.hist ω (n + 1) (Fin.last n)).feedback := by
    funext ω
    rw [hist_succ, Fin.snoc_last, Round.feedback_mk]
  rw [h_eq]
  fun_prop

end Measurability

end SeedRule

end LMLExplore.Bandits

/-! ### The rule of an algorithm with observations -/

namespace Learning.Algorithm

open LMLExplore.Bandits

variable {𝓢 α 𝓨 : Type*} {m𝓢 : MeasurableSpace 𝓢} {mα : MeasurableSpace α}
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty α] [StandardBorelSpace α]

/-- A seed rule of the algorithm `alg`: the seed of a round is a pair of the observation of the
round and of a uniform variable, from which the action is drawn. -/
noncomputable def seedRule (alg : Algorithm 𝓢 α 𝓨) : SeedRule (𝓢 × unitInterval) 𝓢 α 𝓨 where
  draw n p := (p.2.1,
    (Kernel.exists_measurable_map_eq_unitInterval (alg.policy n)).choose (p.1, p.2.1) p.2.2)
  measurable_draw n := measurable_snd.fst.prodMk
    ((Kernel.exists_measurable_map_eq_unitInterval (alg.policy n)).choose_spec.1.comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))

/-- The observation drawn by the rule is the first component of the seed. -/
@[simp]
lemma fst_draw_seedRule (alg : Algorithm 𝓢 α 𝓨) (n : ℕ)
    (p : Hist 𝓢 α 𝓨 n × 𝓢 × unitInterval) : (alg.seedRule.draw n p).1 = p.2.1 := (rfl)

/-- The observation of round `n` is the first component of the seed of the round. -/
@[simp]
lemma obs_seedRule [DecidableEq α] (alg : Algorithm 𝓢 α 𝓨) (n : ℕ)
    (ω : (ℕ → 𝓢 × unitInterval) × (ℕ → α → 𝓨)) : alg.seedRule.obs n ω = (ω.1 n).1 := by
  rw [← fst_draw_seedRule alg n (alg.seedRule.hist ω n, ω.1 n), SeedRule.draw_hist]

/-- For seeds of law `π.prod volume`, the rule `alg.seedRule` represents the algorithm `alg` with
observations of law `π`. -/
theorem represents_seedRule (alg : Algorithm 𝓢 α 𝓨) (π : Measure 𝓢) [SFinite π] :
    alg.seedRule.Represents (π.prod volume) alg π := by
  refine SeedRule.represents_iff.2 fun n h ↦ Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hm : Measurable fun u ↦ alg.seedRule.draw n (h, u) := by fun_prop
  rw [lintegral_map hf hm, lintegral_prod _ (by fun_prop), Measure.lintegral_compProd hf]
  refine lintegral_congr fun s ↦ ?_
  obtain ⟨hg, hmap⟩ := (Kernel.exists_measurable_map_eq_unitInterval (alg.policy n)).choose_spec
  rw [Kernel.sectR_apply, ← hmap (h, s), lintegral_map (f := fun a ↦ f (s, a)) (by fun_prop)
    hg.of_uncurry_left]
  -- the action of the rule is the chosen function, by definition of `seedRule`
  rfl

end Learning.Algorithm

/-! ### LML's array model -/

namespace Bandits.ArrayModel

open LMLExplore.Bandits

/-- The array measure of LML is the law of the uniform seeds and of the table. -/
lemma arrayMeasure_eq_arrayLaw {α 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
    (ν : Kernel α 𝓨) : arrayMeasure ν = arrayLaw volume fun a ↦ ν a := by
  rw [arrayLaw_def, arrayMeasure, streamMeasure]

variable {α 𝓨 : Type*} [Nonempty α] {mα : MeasurableSpace α} [StandardBorelSpace α]
  {m𝓨 : MeasurableSpace 𝓨}

/-- The seed rule of LML's array model, for an algorithm without observations: the action is drawn
by LML's `Bandits.ArrayModel.algFunction` from the history and a uniform variable. -/
noncomputable def seedRule (alg : Algorithm Unit α 𝓨) : SeedRule unitInterval Unit α 𝓨 where
  draw n p := ((), algFunction alg n p.1 p.2)
  measurable_draw n := measurable_const.prodMk (measurable_algFunction alg n)

@[simp]
lemma draw_seedRule (alg : Algorithm Unit α 𝓨) (n : ℕ) (p : Hist Unit α 𝓨 n × unitInterval) :
    (seedRule alg).draw n p = ((), algFunction alg n p.1 p.2) := (rfl)

/-- For uniform seeds, the rule of LML's array model represents its algorithm, whose observations
are trivial. -/
theorem represents_seedRule (alg : Algorithm Unit α 𝓨) :
    (seedRule alg).Represents volume alg (Measure.dirac ()) := by
  refine SeedRule.represents_iff.2 fun n h ↦ ?_
  have hm : Measurable (algFunction alg n h) := by fun_prop
  simp only [draw_seedRule]
  rw [Measure.dirac_unit_compProd, Kernel.sectR_apply, ← algFunction_map,
    Measure.map_map measurable_prodMk_left hm, Function.comp_def]

variable [DecidableEq α] (alg : Algorithm Unit α 𝓨)

/-- The histories of the seed rule of LML's array model are those of this model. -/
@[simp]
lemma hist_seedRule (ω : ProbSpace α 𝓨) (n : ℕ) : (seedRule alg).hist ω n = hist alg ω n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (seedRule alg).draw_hist n ω
    rw [draw_seedRule, Prod.mk.injEq] at h
    rw [SeedRule.hist_succ, SeedRule.feedback, hist_add_one, ← h.2, ih]

/-- The observations of the seed rule of LML's array model are trivial. -/
@[simp]
lemma obs_seedRule : (seedRule alg).obs = noObs (ProbSpace α 𝓨) := (rfl)

/-- The actions of the seed rule of LML's array model are those of this model. -/
@[simp]
lemma action_seedRule : (seedRule alg).action = action alg := by
  funext n ω
  rw [SeedRule.action, draw_seedRule, hist_seedRule, action_eq]

/-- The feedbacks of the seed rule of LML's array model are the rewards of this model. -/
@[simp]
lemma feedback_seedRule : (seedRule alg).feedback = reward alg := by
  funext n ω
  rw [SeedRule.feedback, action_seedRule, hist_seedRule, reward_eq']

end Bandits.ArrayModel
