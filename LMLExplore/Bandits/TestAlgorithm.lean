/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import LeanMachineLearning.SequentialLearning.Deterministic
public import LMLExplore.SequentialLearning.SumRewards
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Basic
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions

/-!
# Algorithms that test the observations of one arm

Let `a ≠ b` be two arms of a bandit with observations in any measurable space `𝓧`. The algorithm
`armTestAlgorithm a b x₀ T hT` plays at round `t` the arm `b` if the observations `y : Fin s → 𝓧`
of the arm `a` made before round `t`, `s` in number, satisfy the test `T t s y`, and plays `a`
otherwise. Algorithms of this kind attain the optimal constants on the number of pulls of an
informative arm `a`: they pull `a` until its observations reject the hypothesis that `a` is the
better arm, and pull `b` while they do.

The run lemma `Learning.IsAlgEnvSeq.action_ae_all_eq_ite_armTest` describes the actions along any
run. In LML's array model (`Bandits.ArrayModel`), the observations of `a` are the first entries of
the row of `a` in the i.i.d. table (`Bandits.ArrayModel.armObs_action_reward`), so that the actions
are functions of that row (`LMLExplore.Bandits.ArrayModel.action_ae_all_eq_ite_armTest`): bounds on
the numbers of pulls are proved there, for an i.i.d. sequence of observations of `a`, and
transferred to every run through the laws of the actions
(`Learning.IsAlgEnvSeq.measure_action_preimage`, `Learning.IsAlgEnvSeq.lintegral_pullCount_eq`).

## Main definitions

* `LMLExplore.Bandits.armTestAlgorithm a b x₀ T hT`: the deterministic algorithm that plays `b`
  at round `t` if the observations of `a` so far pass the test `T t`, and `a` otherwise.

## Main statements

* `Learning.IsAlgEnvSeq.action_ae_all_eq_ite_armTest`: along a run of `armTestAlgorithm`, almost
  surely, every round `t` plays `b` if the observations of `a` before round `t` pass the test
  `T t`, and `a` otherwise.
* `LMLExplore.Bandits.ArrayModel.action_ae_all_eq_ite_armTest`: in the array model, the same with
  the first entries of the row of `a` in place of the observations of `a`.

## Implementation notes

The algorithm is deterministic (`Learning.Algorithm.deterministic`). It reads the number of pulls
and the observations of `a` in a history of `n` rounds with `Learning.pullCount` and
`LMLExplore.armObs`, on the history extended to a sequence of rounds by the round `((), b, x₀)`;
these depend only on the first `n` rounds (`LMLExplore.comp_pullCount_armObs_congr`), so the
point `x₀` is never read.
-/

public section

open MeasureTheory ProbabilityTheory Learning

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [MeasurableSingletonClass α]
  {m𝓧 : MeasurableSpace 𝓧} {T : (t s : ℕ) → (Fin s → 𝓧) → Prop}

open Classical in
/-- The arm played at round `n` by `armTestAlgorithm` after the history `h`. -/
private noncomputable def armTestAction (a b : α) (x₀ : 𝓧) (T : (t s : ℕ) → (Fin s → 𝓧) → Prop)
    (n : ℕ) (h : Hist Unit α 𝓧 n) : α :=
  if T n (pullCount IT.action a n (padSeq ((), b, x₀) h))
    (armObs IT.action IT.feedback a n (padSeq ((), b, x₀) h)) then b else a

private lemma measurable_armTestAction (hT : ∀ t s, Measurable (T t s)) (a b : α) (x₀ : 𝓧)
    (n : ℕ) : Measurable (armTestAction a b x₀ T n) := by
  refine Measurable.ite (measurableSet_setOfPred.2 ?_) measurable_const measurable_const
  exact (measurable_comp_pullCount_armObs IT.measurable_action IT.measurable_feedback (hT n) a
    n).comp (measurable_padSeq _ n)

/-- **Testing the observations of an arm.** The deterministic algorithm that plays `b` at round `t`
if the observations `y : Fin s → 𝓧` of the arm `a` made before round `t`, `s` in number, satisfy
`T t s y`, and plays `a` otherwise. The point `x₀` completes the histories into sequences of
rounds; it is never read. -/
noncomputable def armTestAlgorithm (a b : α) (x₀ : 𝓧) (T : (t s : ℕ) → (Fin s → 𝓧) → Prop)
    (hT : ∀ t s, Measurable (T t s)) : Algorithm Unit α 𝓧 :=
  Algorithm.deterministic (fun n p ↦ armTestAction a b x₀ T n p.1)
    fun n ↦ (measurable_armTestAction hT a b x₀ n).comp measurable_fst

instance (a b : α) (x₀ : 𝓧) (hT : ∀ t s, Measurable (T t s)) :
    (armTestAlgorithm a b x₀ T hT).IsDeterministic := by
  unfold armTestAlgorithm
  infer_instance

private lemma nextAction_armTestAlgorithm (a b : α) (x₀ : 𝓧) (hT : ∀ t s, Measurable (T t s))
    (n : ℕ) :
    (armTestAlgorithm a b x₀ T hT).nextAction n = fun p ↦ armTestAction a b x₀ T n p.1 :=
  nextAction_deterministic (nextA := fun n p ↦ armTestAction a b x₀ T n p.1) n

end LMLExplore.Bandits

namespace Learning.IsAlgEnvSeq

open LMLExplore LMLExplore.Bandits

variable {α 𝓧 Ω : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] {m𝓧 : MeasurableSpace 𝓧} {mΩ : MeasurableSpace Ω}
  {T : (t s : ℕ) → (Fin s → 𝓧) → Prop} {hT : ∀ t s, Measurable (T t s)} {a b : α} {x₀ : 𝓧}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓧} {env : Environment Unit α 𝓧}
  {P : Measure Ω}

open Classical in
/-- **The run lemma of `armTestAlgorithm`.** Almost surely, every round `n` plays `b` if the
observations of `a` before round `n` pass the test `T n`, and `a` otherwise. -/
theorem action_ae_all_eq_ite_armTest [SFinite P]
    (h : IsAlgEnvSeq O A Y (armTestAlgorithm a b x₀ T hT) env P) :
    ∀ᵐ ω ∂P, ∀ n, A n ω = if T n (pullCount A a n ω) (armObs A Y a n ω) then b else a := by
  filter_upwards [h.action_ae_all_eq_nextAction] with ω hω n
  rw [hω n, nextAction_armTestAlgorithm]
  -- the history extended by `((), b, x₀)` agrees with the run before round `n`
  have hext (s : ℕ) (hs : s < n) :
      padSeq ((), b, x₀) (history O A Y n ω) s = (O s ω, A s ω, Y s ω) := by
    rw [padSeq_of_lt _ _ hs, history_apply]
  have hcongr := comp_pullCount_armObs_congr (A := A) (A' := IT.action) (Y := Y)
    (Y' := IT.feedback) (ω := ω) (ω' := padSeq ((), b, x₀) (history O A Y n ω))
    (fun s hs ↦ by rw [IT.action, hext s hs, Round.action_mk])
    (fun s hs ↦ by rw [IT.feedback, hext s hs, Round.feedback_mk]) (T n) a
  simp only [armTestAction]
  exact if_congr (by rw [hcongr]) rfl rfl

end Learning.IsAlgEnvSeq

namespace LMLExplore.Bandits.ArrayModel

open _root_.Bandits.ArrayModel

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α] [Nonempty α]
  [StandardBorelSpace α] {m𝓧 : MeasurableSpace 𝓧} {T : (t s : ℕ) → (Fin s → 𝓧) → Prop}
  {hT : ∀ t s, Measurable (T t s)} {a b : α} {x₀ : 𝓧}

open Classical in
/-- **The run lemma of `armTestAlgorithm` in the array model.** Under the array measure of `ν`,
almost surely, every round `n` plays `b` if the first `N_a(n)` entries of the row of `a` pass the
test `T n`, with `N_a(n)` the number of pulls of `a` before round `n`, and `a` otherwise. -/
theorem action_ae_all_eq_ite_armTest (ν : Kernel α 𝓧) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂arrayMeasure ν, ∀ n, action (armTestAlgorithm a b x₀ T hT) n ω =
      if T n (pullCount (action (armTestAlgorithm a b x₀ T hT)) a n ω) (fun i ↦ ω.2 i a)
        then b else a := by
  filter_upwards [(isAlgEnvSeq_bandit (armTestAlgorithm a b x₀ T hT)
    ν).action_ae_all_eq_ite_armTest] with ω hω n
  rw [hω n, funext (armObs_action_reward _ a n ω)]

end LMLExplore.Bandits.ArrayModel
