/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.SeedRule
public import LMLExplore.SequentialLearning.SumRewards

/-!
# The rows of the array model

In the array model of a seed rule `R` (`LMLExplore.Bandits.SeedRule`), a point is a pair of seeds
`ω.1 t` and of a table `ω.2 i a` of feedbacks, the feedback number `i` of the action `a`. This file
relates the rounds of the run to the rows `fun i ↦ ω.2 i a` of the table, which the rounds that play
`a` read in order. It also gives the law of a row in LML's array model (`Bandits.ArrayModel`), the
case of the rule `Bandits.ArrayModel.seedRule alg`. When there is a single action, the run reads the
row of this action in order, so that the run of any algorithm on a single source observes an i.i.d.
sequence, and results about algorithms on finitely many sources specialize to results about i.i.d.
sequences.

## Main statements

* `Bandits.ArrayModel.hasLaw_row_arrayMeasure`: under the array measure of `ν`, the row of the
  action `a` has the i.i.d. law of `ν a`.
* `LMLExplore.Bandits.SeedRule.feedback_unique`: with a single action, the feedback of round `n` is
  the entry `n` of its row.
* `LMLExplore.Bandits.SeedRule.armObs_action_feedback`: the feedbacks of an action before a round
  are the first entries of its row.
* `LMLExplore.Bandits.SeedRule.sum_range_pullCount_action`,
  `LMLExplore.Bandits.SeedRule.prod_range_pullCount_action`: the sum (product) of a function over
  these entries is its sum (product) over the rounds that play the action.
* `LMLExplore.Bandits.SeedRule.sum_range_action_feedback`,
  `LMLExplore.Bandits.SeedRule.prod_range_action_feedback`: the sum (product) over the rounds before
  `t` of a function of the action and of the feedback is its sum (product) over the actions and over
  the entries of their rows read before round `t`.
-/

public section

open MeasureTheory ProbabilityTheory Learning

/-- Under the array measure of `ν`, the feedbacks `ω.2 i a` of the action `a` are i.i.d. with
law `ν a`. -/
lemma Bandits.ArrayModel.hasLaw_row_arrayMeasure {α 𝓧 : Type*} {mα : MeasurableSpace α}
    {m𝓧 : MeasurableSpace 𝓧} (ν : Kernel α 𝓧) [IsMarkovKernel ν] (a : α) :
    HasLaw (fun ω : ProbSpace α 𝓧 ↦ fun i ↦ ω.2 i a) (Measure.infinitePi fun _ : ℕ ↦ ν a)
      (arrayMeasure ν) := by
  refine ⟨by fun_prop, ?_⟩
  have h : (fun ω : ProbSpace α 𝓧 ↦ fun i ↦ ω.2 i a) =
      (fun x : ℕ → α → 𝓧 ↦ fun i ↦ x i a) ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map (by fun_prop) measurable_snd, arrayMeasure, Measure.map_snd_prod,
    measure_univ, one_smul, streamMeasure,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_pi_apply a)]
  simp_rw [Measure.infinitePi_map_eval]

namespace LMLExplore.Bandits.SeedRule

variable {𝓤 𝓢 α 𝓧 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓢 : MeasurableSpace 𝓢}
  {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}

/-- With a single action, every round plays it, and the feedback of round `n` is the entry `n` of
its row. -/
lemma feedback_unique [Unique α] (R : SeedRule 𝓤 𝓢 α 𝓧) (n : ℕ)
    (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) : R.feedback n ω = ω.2 n default := by
  have hp : pullCount R.action default n ω = n := by
    simpa using sum_pullCount (A := R.action) (t := n) (ω := ω)
  rw [feedback_eq, Unique.eq_default (R.action n ω), hp]

/-- The feedbacks of the action `a` before round `t` are the first entries of its row: the feedback
number `i` is `ω.2 i a`. -/
lemma armObs_action_feedback [DecidableEq α] (R : SeedRule 𝓤 𝓢 α 𝓧) (a : α) (t : ℕ)
    (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) (i : Fin (pullCount R.action a t ω)) :
    armObs R.action R.feedback a t ω i = ω.2 i a := by
  -- the `(i + 1)`-th pull of `a` happens at a round `k`, after `i` pulls of `a`
  have hlt := stepsUntil_lt_of_lt_pullCount i.isLt
  set k := (stepsUntil R.action a (i + 1) ω).toNat with hk_def
  have hk : stepsUntil R.action a (i + 1) ω = k := (ENat.natCast_toNat hlt.ne_top).symm
  simp only [armObs_def, feedback_eq, ← hk_def,
    action_eq_of_stepsUntil_eq_coe (Nat.succ_ne_zero _) hk,
    pullCount_eq_of_stepsUntil_eq_coe (Nat.succ_ne_zero _) hk, Nat.succ_sub_one]

section Reindex

/-! ### Sums and products over the rounds and over the entries that they read -/

variable {M : Type*} [CommMonoid M] [DecidableEq α] (R : SeedRule 𝓤 𝓢 α 𝓧) {t : ℕ}
  {ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)}

/-- The product of `f` over the feedbacks of the action `a` read before round `t`, the first
entries of its row, is the product over the rounds `s < t` that play `a` of `f` at the
feedback of the round. -/
@[to_additive /-- The sum of `f` over the feedbacks of the action `a` read before round `t`, the
first entries of its row, is the sum over the rounds `s < t` that play `a` of `f` at the
feedback of the round. -/]
lemma prod_range_pullCount_action (f : 𝓧 → M) (a : α) (t : ℕ)
    (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    ∏ i ∈ Finset.range (pullCount R.action a t ω), f (ω.2 i a) =
      ∏ s ∈ Finset.range t, if R.action s ω = a then f (R.feedback s ω) else 1 := by
  rw [← prod_range_ite_action_eq fun i ↦ f (ω.2 i a)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  split_ifs with h <;> simp only [feedback_eq, h]

/-- **Reindexing the rounds by the entries that they read.** The product over the rounds `s < t` of
a function `g` of the action and of the feedback of the round is the product over the actions of
the products of `g` over the feedbacks of the action read before round `t`. The product over the
actions is over any finite set that contains the actions of these rounds. -/
@[to_additive /-- **Reindexing the rounds by the entries that they read.** The sum over the rounds
`s < t` of a function `g` of the action and of the feedback of the round is the sum over the
actions of the sums of `g` over the feedbacks of the action read before round `t`. The sum over
the actions is over any finite set that contains the actions of these rounds. -/]
lemma prod_range_action_feedback (g : α → 𝓧 → M) {S : Finset α} (hS : ∀ s < t, R.action s ω ∈ S) :
    ∏ s ∈ Finset.range t, g (R.action s ω) (R.feedback s ω) =
      ∏ a ∈ S, ∏ i ∈ Finset.range (pullCount R.action a t ω), g a (ω.2 i a) := by
  simp_rw [prod_range_pullCount_action]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_ite_eq, ite_eq_left (hS s (Finset.mem_range.1 hs))]

end Reindex

end LMLExplore.Bandits.SeedRule
