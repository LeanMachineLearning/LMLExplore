/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import LMLExplore.SequentialLearning.SumRewards

/-!
# The rows of the array model

In LML's array model (`Bandits.ArrayModel`), a point is a pair of seeds `ω.1 t` and of a table
`ω.2 i a` of observations, the observation number `i` of the source `a`. This file records the law
of a row `fun i ↦ ω.2 i a` of the table, the observations of one source, and the run of an
algorithm when there is a single source: it then reads that row in order. Together they say that
the run of any algorithm on a single source observes an i.i.d. sequence, so that results about
algorithms on finitely many sources specialize to results about i.i.d. sequences.

## Main statements

* `Bandits.ArrayModel.hasLaw_row_arrayMeasure`: under the array measure of `ν`, the row of the
  source `a` has the i.i.d. law of `ν a`.
* `Bandits.ArrayModel.reward_unique`: with a single source, the observation of round `n` is the
  entry `n` of its row.
* `Bandits.ArrayModel.armObs_action_reward`: the observations of a source before a round are the
  first entries of its row.
* `Bandits.ArrayModel.sum_range_pullCount_action`, `Bandits.ArrayModel.prod_range_pullCount_action`:
  the sum (product) of a function over these entries is its sum (product) over the rounds that
  observe the source.
* `Bandits.ArrayModel.sum_range_action_reward`, `Bandits.ArrayModel.prod_range_action_reward`: the
  sum (product) over the rounds before `t` of a function of the source and of the observation is its
  sum (product) over the sources and over the entries of their rows read before round `t`.
-/

public section

open MeasureTheory ProbabilityTheory Learning

namespace Bandits.ArrayModel

variable {α 𝓧 : Type*} {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}

/-- Under the array measure of `ν`, the observations `ω.2 i a` of the source `a` are i.i.d. with
law `ν a`. -/
lemma hasLaw_row_arrayMeasure (ν : Kernel α 𝓧) [IsMarkovKernel ν] (a : α) :
    HasLaw (fun ω : ProbSpace α 𝓧 ↦ fun i ↦ ω.2 i a) (Measure.infinitePi fun _ : ℕ ↦ ν a)
      (arrayMeasure ν) := by
  refine ⟨by fun_prop, ?_⟩
  have h : (fun ω : ProbSpace α 𝓧 ↦ fun i ↦ ω.2 i a) =
      (fun x : ℕ → α → 𝓧 ↦ fun i ↦ x i a) ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map (by fun_prop) measurable_snd, arrayMeasure, Measure.map_snd_prod,
    measure_univ, one_smul, streamMeasure,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_pi_apply a)]
  simp_rw [Measure.infinitePi_map_eval]

/-- With a single source, every round observes it, and the observation of round `n` is the entry
`n` of its row. -/
lemma reward_unique [Unique α] [StandardBorelSpace α] (alg : Algorithm Unit α 𝓧) (n : ℕ)
    (ω : ProbSpace α 𝓧) : reward alg n ω = ω.2 n default := by
  have hp : pullCount (action alg) default n ω = n := by
    simpa using sum_pullCount (A := action alg) (t := n) (ω := ω)
  rw [reward_eq]
  dsimp only
  rw [Unique.eq_default (action alg n ω), hp]

/-- The observations of the source `a` before round `t` are the first entries of its row: the
observation number `i` is `ω.2 i a`. -/
lemma armObs_action_reward [DecidableEq α] [Nonempty α] [StandardBorelSpace α]
    (alg : Algorithm Unit α 𝓧) (a : α) (t : ℕ) (ω : ProbSpace α 𝓧)
    (i : Fin (pullCount (action alg) a t ω)) :
    LMLExplore.armObs (action alg) (reward alg) a t ω i = ω.2 i a := by
  -- the `(i + 1)`-th pull of `a` happens at a round `k`, after `i` pulls of `a`
  have hlt := LMLExplore.stepsUntil_lt_of_lt_pullCount i.isLt
  set k := (stepsUntil (action alg) a (i + 1) ω).toNat with hk_def
  have hk : stepsUntil (action alg) a (i + 1) ω = k := (ENat.natCast_toNat hlt.ne_top).symm
  simp only [LMLExplore.armObs_def, reward_eq, ← hk_def,
    action_eq_of_stepsUntil_eq_coe (Nat.succ_ne_zero _) hk,
    pullCount_eq_of_stepsUntil_eq_coe (Nat.succ_ne_zero _) hk, Nat.succ_sub_one]

section Reindex

/-! ### Sums and products over the rounds and over the entries that they read -/

variable {M : Type*} [CommMonoid M] [DecidableEq α] [Nonempty α] [StandardBorelSpace α]
  (alg : Algorithm Unit α 𝓧) {t : ℕ} {ω : ProbSpace α 𝓧}

/-- The product of `f` over the observations of the source `a` read before round `t`, the first
entries of its row, is the product over the rounds `s < t` that observe `a` of `f` at the
observation of the round. -/
@[to_additive /-- The sum of `f` over the observations of the source `a` read before round `t`, the
first entries of its row, is the sum over the rounds `s < t` that observe `a` of `f` at the
observation of the round. -/]
lemma prod_range_pullCount_action (f : 𝓧 → M) (a : α) (t : ℕ) (ω : ProbSpace α 𝓧) :
    ∏ i ∈ Finset.range (pullCount (action alg) a t ω), f (ω.2 i a) =
      ∏ s ∈ Finset.range t, if action alg s ω = a then f (reward alg s ω) else 1 := by
  rw [← LMLExplore.prod_range_ite_action_eq fun i ↦ f (ω.2 i a)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  split_ifs with h <;> simp only [reward_eq, h]

/-- **Reindexing the rounds by the entries that they read.** The product over the rounds `s < t` of
a function `g` of the source and of the observation of the round is the product over the sources of
the products of `g` over the observations of the source read before round `t`. The product over the
sources is over any finite set that contains the sources of these rounds. -/
@[to_additive /-- **Reindexing the rounds by the entries that they read.** The sum over the rounds
`s < t` of a function `g` of the source and of the observation of the round is the sum over the
sources of the sums of `g` over the observations of the source read before round `t`. The sum over
the sources is over any finite set that contains the sources of these rounds. -/]
lemma prod_range_action_reward (g : α → 𝓧 → M) {S : Finset α} (hS : ∀ s < t, action alg s ω ∈ S) :
    ∏ s ∈ Finset.range t, g (action alg s ω) (reward alg s ω) =
      ∏ a ∈ S, ∏ i ∈ Finset.range (pullCount (action alg) a t ω), g a (ω.2 i a) := by
  simp_rw [prod_range_pullCount_action]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_ite_eq, ite_eq_left (hS s (Finset.mem_range.1 hs))]

end Reindex

end Bandits.ArrayModel
