/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import LMLExplore.MarkovDecisionProcess.Episodic.EpisodeEnv
public import LMLExplore.MarkovDecisionProcess.Episodic.Optimal
public import LMLExplore.Probability.Kernel.Basic
public import LMLExplore.ReinforcementLearning.HardTree

import LMLExplore.MarkovDecisionProcess.Episodic.PerformanceDifference

/-!
# The hard instances of episodic MDPs

The minimax lower bounds for episodic reinforcement learning of [DMKV21] hide one good decision
among many equivalent ones. An episode of their hard MDPs starts in a waiting state. At each step
the learner may wait, up to the step `W - 1`, or enter a tree with `n` nodes at its root, and then
walks down the tree by choosing one of its `A` actions at each internal node. At a leaf `l`,
reached at a step `h`, the action `a` leads to an absorbing good state with probability
`p (h, l, a)` and to an absorbing bad state otherwise. The good state gives the reward `1` at each
step from the step `T` on, and all other rewards are `0`. Since the transitions before the leaf
are deterministic, a deterministic policy makes exactly one decision `(h, l, a)` at a leaf, and its
value is `(H - T) p (h, l, a)` if `h < T ≤ H`: learning in this MDP is a bandit problem whose arms
are the decisions.

The decisions are indexed by the number `t < W` of steps spent waiting, a leaf `l` and an action
`a` (`HardKey`), the step of the decision being `t + 1 + depth A l` (`HardKey.decision`). When `T`
is at least `W` plus the height of the tree, the rewards start after all the decisions, so that
every decision is worth the same when `p` is constant.

This file defines these MDPs for any spaces of states and actions with `n + 3` and `A` elements,
through equivalences `e : HardState n ≃ 𝓢` and `f : 𝓐 ≃ Fin A`. It computes the values of the
deterministic policies, bounds the optimal value from below by the value of each decision, and
computes the relative entropy between the laws of an episode in two of these MDPs that differ at
one decision: it is the binary relative entropy between their probabilities of the good state if
the policy makes this decision, and `0` otherwise.

## Main definitions

* `LMLExplore.ReinforcementLearning.HardState n`: the states.
* `LMLExplore.ReinforcementLearning.hardTrans e f W p`,
  `LMLExplore.ReinforcementLearning.hardReward e T`: the transition kernels and the rewards.
* `LMLExplore.ReinforcementLearning.hardMDP e f W T p`: the hard episodic MDP.
* `LMLExplore.ReinforcementLearning.HardKey A n W 𝓐`: the indices `(t, l, a)` of the decisions.
* `LMLExplore.ReinforcementLearning.HardKey.decision`: the step, the leaf and the action
  `(t + 1 + depth A l, l, a)` of a decision.

## Main statements

The statements about all the decisions assume that there are at least two actions, `2 ≤ A`, and
that the rewards start after all the decisions and not after the horizon,
`W + height A n ≤ T ≤ H`. We call this assumption (R).

* `LMLExplore.ReinforcementLearning.exists_hardState_equiv`: for `S ≥ 6` states, `A ≥ 2` actions
  and a horizon `H` at least three times the height of the tree, a choice of the parameters with a
  number of decisions between `H S A / 16` and `H S A / 3`.
* `LMLExplore.ReinforcementLearning.exists_forall_value_hardMDP_wait`: under (R), every
  deterministic policy has a decision `i` such that its value from the waiting state at a step
  `h < W` is `(H - T) p i`, for all `p`.
* `LMLExplore.ReinforcementLearning.mul_le_optValue_hardMDP_wait`: under (R), the optimal value from
  the waiting state at the step `0` is at least `(H - T) p i` for every decision `i`.
* `LMLExplore.ReinforcementLearning.mul_sub_le_optValue_sub_value_hardMDP_update`: under (R), when
  `p` is changed to `q` at a decision `i`, a policy that makes another decision `k` is suboptimal
  by at least `(H - T) (q - p k)`.
* `LMLExplore.ReinforcementLearning.integral_value_hardMDP_update_sub`,
  `LMLExplore.ReinforcementLearning.klDiv_statesKernel_hardMDP_update`: the change of the value of a
  policy, and the relative entropy between the laws of the state sequence of an episode, when `p`
  changes at one decision, in terms of the probability that the policy makes this decision. The
  first one assumes that the step of the decision is less than `T` and that `T ≤ H`, the second one
  that this step is less than `H`.
* `LMLExplore.ReinforcementLearning.exists_decision_hardMDP`: under (R), if moreover `0 < W` and
  `T < H`, every `H`-step policy makes one decision `k`, which determines its value for every `p`,
  and the relative entropy between the laws of the state sequence of an episode when `p` changes at
  a decision `i` is the binary relative entropy between the two probabilities if `i = k`, and `0`
  otherwise.

## Implementation notes

The source counts the steps from `1` and takes a full tree, whose leaves all have the same depth.
Here the steps are counted from `0` and the tree is any tree of `HardTree`, so that the number of
states is arbitrary: leaves of different depths are reached at different steps.

## References

* [DMKV21] O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning
  in finite MDPs: minimax lower bounds revisited*, ALT 2021, arXiv:2010.03531, Section 3.1.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset unitInterval Learning
open Learning.MDP.Episodic Learning.MDP.Episodic.EpisodicMDP
open scoped ENNReal

namespace LMLExplore.ReinforcementLearning

open HardTree

/-! ### States and decisions -/

/-- The states of the hard episodic MDPs with `n` tree nodes: the waiting state, the good and the
bad absorbing states, and the nodes `0, …, n - 1` of the tree. -/
inductive HardState (n : ℕ)
  /-- The waiting state, where episodes start. -/
  | wait
  /-- The absorbing state with rewards. -/
  | good
  /-- The absorbing state without rewards. -/
  | bad
  /-- The node `j` of the tree. -/
  | node (j : Fin n)
deriving DecidableEq, Fintype

open HardState

/-- The hard episodic MDPs with `n` tree nodes have `n + 3` states. -/
@[simp]
lemma card_hardState (n : ℕ) : Fintype.card (HardState n) = n + 3 := by
  have e : HardState n ≃ Fin n ⊕ Fin 3 :=
    { toFun
        | wait => .inr 0
        | good => .inr 1
        | bad => .inr 2
        | node j => .inl j
      invFun
        | .inr 0 => wait
        | .inr 1 => good
        | .inr 2 => bad
        | .inl j => node j
      left_inv s := by cases s <;> rfl
      right_inv s := by
        rcases s with j | i
        · rfl
        · fin_cases i <;> rfl }
  simp [Fintype.card_congr e]

/-- The decisions of the hard episodic MDPs: the number `t < W` of steps spent in the waiting
state, the leaf `l` of the tree reached by the walk from its root, and the action `a` played
there. -/
abbrev HardKey (A n W : ℕ) (𝓐 : Type*) := Fin W × {l : Fin n // n ≤ A * l + 1} × 𝓐

/-- The step `t + 1 + depth A l`, the leaf `l` and the action `a` of the decision `(t, l, a)`. -/
def HardKey.decision {A n W : ℕ} {𝓐 : Type*} (i : HardKey A n W 𝓐) : ℕ × Fin n × 𝓐 :=
  (i.1 + 1 + depth A i.2.1, i.2.1, i.2.2)

@[simp]
lemma HardKey.decision_mk {A n W : ℕ} {𝓐 : Type*} (t : Fin W) (l : {l : Fin n // n ≤ A * l + 1})
    (a : 𝓐) : HardKey.decision (t, l, a) = (t + 1 + depth A l, l.val, a) :=
  (rfl)

lemma HardKey.decision_injective {A n W : ℕ} {𝓐 : Type*} :
    Function.Injective (HardKey.decision (A := A) (n := n) (W := W) (𝓐 := 𝓐)) := by
  rintro ⟨t, l, a⟩ ⟨t', l', a'⟩ h
  simp only [HardKey.decision_mk, Prod.mk.injEq] at h
  obtain ⟨ht, hl, rfl⟩ := h
  obtain rfl := Subtype.ext hl
  obtain rfl : t = t' := Fin.ext (by omega)
  rfl

/-- The number of decisions is `W` times the number of leaves times the number of actions. -/
lemma card_hardKey {A n W : ℕ} {𝓐 : Type*} [Fintype 𝓐] :
    Fintype.card (HardKey A n W 𝓐) = W * (#(leaves A n) * Fintype.card 𝓐) := by
  have h : Fintype.card {l : Fin n // n ≤ A * l + 1} = #(leaves A n) := by
    rw [Fintype.card_subtype]
    refine card_nbij (fun l ↦ (l : ℕ)) (fun l hl ↦ ?_) (Fin.val_injective.injOn) fun j hj ↦ ?_
    · simpa using hl
    · simp only [mem_coe, mem_leaves] at hj
      exact ⟨⟨j, hj.1⟩, by simpa using hj.2, rfl⟩
  rw [Fintype.card_prod, Fintype.card_prod, h, Fintype.card_fin]

/-- For `A ≥ 2`, `n ≥ 3` and `H ≥ 6`, the number `m` of decisions with `⌊H / 3⌋` waiting steps
satisfies `8 ≤ m` and `H S A / 16 ≤ m ≤ H S A / 3`, where `S = n + 3` is the number of states. -/
lemma card_hardKey_bounds {n H : ℕ} {𝓐 : Type*} [Fintype 𝓐] (hA : 2 ≤ Fintype.card 𝓐) (hn : 3 ≤ n)
    (hH : 6 ≤ H) :
    8 ≤ Fintype.card (HardKey (Fintype.card 𝓐) n (H / 3) 𝓐) ∧
      H * (n + 3) * Fintype.card 𝓐 ≤ 16 * Fintype.card (HardKey (Fintype.card 𝓐) n (H / 3) 𝓐) ∧
      3 * Fintype.card (HardKey (Fintype.card 𝓐) n (H / 3) 𝓐) ≤
        H * (n + 3) * Fintype.card 𝓐 := by
  rw [card_hardKey]
  set A := Fintype.card 𝓐
  have hL := le_two_mul_card_leaves hA n
  have hL' := card_leaves_le A n
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.mul_le_mul (show 2 ≤ H / 3 by omega)
      (Nat.mul_le_mul (show 2 ≤ #(leaves A n) by omega) hA)
  · calc H * (n + 3) * A ≤ (4 * (H / 3)) * (4 * #(leaves A n)) * A := by gcongr <;> omega
      _ = 16 * (H / 3 * (#(leaves A n) * A)) := by ring
  · calc 3 * (H / 3 * (#(leaves A n) * A)) = (3 * (H / 3)) * #(leaves A n) * A := by ring
      _ ≤ H * (n + 3) * A := by gcongr <;> omega

/-- **The parameters of the hard MDPs.** For `S ≥ 6` states, `A ≥ 2` actions and `H` at least three
times the height of the `A`-ary tree with `n = S - 3` nodes, take `W = ⌊H / 3⌋` waiting steps and
rewards from the step `T = W + height A n` on. Then `0 < W`, `T < H`, `H / 3 ≤ H - T`, and the
number `m` of decisions satisfies `8 ≤ m` and `H S A / 16 ≤ m ≤ H S A / 3`. -/
lemma exists_hardState_equiv {𝓢 𝓐 : Type*} [Fintype 𝓢] [Fintype 𝓐] {H : ℕ}
    (hS : 6 ≤ Fintype.card 𝓢) (hA : 2 ≤ Fintype.card 𝓐)
    (hH : 3 * height (Fintype.card 𝓐) (Fintype.card 𝓢 - 3) ≤ H) :
    ∃ n, n ≠ 0 ∧ Nonempty (HardState n ≃ 𝓢) ∧ 0 < H / 3 ∧
      H / 3 + height (Fintype.card 𝓐) n < H ∧
      (H / 3 : ℝ) ≤ H - (H / 3 + height (Fintype.card 𝓐) n : ℕ) ∧
      8 ≤ Fintype.card (HardKey (Fintype.card 𝓐) n (H / 3) 𝓐) ∧
      H * Fintype.card 𝓢 * Fintype.card 𝓐 ≤
        16 * Fintype.card (HardKey (Fintype.card 𝓐) n (H / 3) 𝓐) ∧
      3 * Fintype.card (HardKey (Fintype.card 𝓐) n (H / 3) 𝓐) ≤
        H * Fintype.card 𝓢 * Fintype.card 𝓐 := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card 𝓢 = n + 3 := ⟨Fintype.card 𝓢 - 3, by omega⟩
  rw [hn, Nat.add_sub_cancel] at hH
  have hD : 2 ≤ height (Fintype.card 𝓐) n := two_le_height (by omega) (by omega)
  obtain ⟨hm8, hm16, hm3⟩ := card_hardKey_bounds (n := n) hA (by omega) (show 6 ≤ H by omega)
  refine ⟨n, by omega, ⟨Fintype.equivOfCardEq (by rw [card_hardState, hn])⟩, by omega, by omega,
    ?_, hm8, hn ▸ hm16, hn ▸ hm3⟩
  have : (3 * (H / 3 + height (Fintype.card 𝓐) n : ℕ) : ℝ) ≤ 2 * H := by exact_mod_cast (by omega)
  linarith

variable {𝓢 𝓐 : Type*} {n : ℕ}

/-! ### Definition of the hard MDPs -/

section Reward

variable (e : HardState n ≃ 𝓢) (T : ℕ) {h : ℕ} {a : 𝓐}

/-- The reward function of the hard episodic MDPs: `1` in the good state from the step `T` on, and
`0` otherwise. -/
def hardReward (h : ℕ) (s : 𝓢) (_ : 𝓐) : ℝ := if e.symm s = good ∧ T ≤ h then 1 else 0

@[simp]
lemma hardReward_wait : hardReward e T h (e wait) a = 0 := by simp [hardReward]

@[simp]
lemma hardReward_good : hardReward e T h (e good) a = if T ≤ h then 1 else 0 := by
  simp [hardReward]

@[simp]
lemma hardReward_bad : hardReward e T h (e bad) a = 0 := by simp [hardReward]

@[simp]
lemma hardReward_node {j : Fin n} : hardReward e T h (e (node j)) a = 0 := by simp [hardReward]

lemma hardReward_mem_Icc (h : ℕ) (s : 𝓢) (a : 𝓐) : hardReward e T h s a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hardReward
  split_ifs <;> simp

end Reward

variable [MeasurableSpace 𝓢] [MeasurableSpace 𝓐]
  [Finite 𝓢] [MeasurableSingletonClass 𝓢] [Countable 𝓐] [MeasurableSingletonClass 𝓐]
  {A : ℕ} [NeZero n] (e : HardState n ≃ 𝓢) (f : 𝓐 ≃ Fin A) (W T : ℕ)
  (p : ℕ × Fin n × 𝓐 → I)

/-- The transition kernel of the step `h` of the hard episodic MDPs. Waiting is possible by the
action `0` while `h + 1 < W`, and every other move of the waiting state leads to the root of the
tree. An internal node leads to its child chosen by the action. A leaf `l` leads to the good state
with probability `p (h, l, a)` under the action `a`, and to the bad state otherwise. The good and
the bad states are absorbing. -/
noncomputable def hardTrans (h : ℕ) : Kernel (𝓢 × 𝓐) 𝓢 :=
  Kernel.ofFunOfCountable fun q ↦ match e.symm q.1 with
    | wait => Measure.dirac (e (if h + 1 < W ∧ (f q.2 : ℕ) = 0 then wait else node 0))
    | good => Measure.dirac (e good)
    | bad => Measure.dirac (e bad)
    | node j =>
      if hj : A * j + 1 < n then Measure.dirac (e (node ⟨child A n j (f q.2), child_lt hj⟩))
      else Ber(e good, e bad, p (h, j, q.2))

section Trans

variable {h : ℕ} {a : 𝓐} {j : Fin n}

@[simp]
lemma hardTrans_wait : hardTrans e f W p h (e wait, a) =
    Measure.dirac (e (if h + 1 < W ∧ (f a : ℕ) = 0 then wait else node 0)) := by
  simp [hardTrans]

@[simp]
lemma hardTrans_good : hardTrans e f W p h (e good, a) = Measure.dirac (e good) := by
  simp [hardTrans]

@[simp]
lemma hardTrans_bad : hardTrans e f W p h (e bad, a) = Measure.dirac (e bad) := by
  simp [hardTrans]

lemma hardTrans_node_of_lt (hj : A * j + 1 < n) : hardTrans e f W p h (e (node j), a) =
    Measure.dirac (e (node ⟨child A n j (f a), child_lt hj⟩)) := by
  simp [hardTrans, hj]

lemma hardTrans_node_of_le (hj : n ≤ A * j + 1) : hardTrans e f W p h (e (node j), a) =
    Ber(e good, e bad, p (h, j, a)) := by
  simp [hardTrans, not_lt.2 hj]

instance : IsMarkovKernel (hardTrans e f W p h) := by
  refine ⟨fun ⟨s, a⟩ ↦ ?_⟩
  obtain ⟨s, rfl⟩ := e.surjective s
  match s with
  | wait => rw [hardTrans_wait]; infer_instance
  | good => rw [hardTrans_good]; infer_instance
  | bad => rw [hardTrans_bad]; infer_instance
  | node j =>
    rcases lt_or_ge (A * j + 1) n with hj | hj
    · rw [hardTrans_node_of_lt e f W p hj]; infer_instance
    · rw [hardTrans_node_of_le e f W p hj]; infer_instance

end Trans

/-- The **hard episodic MDP** with transition kernels `hardTrans e f W p` and deterministic rewards
`hardReward e T`. The equivalences `e` and `f` label the states and the actions, `W` is the number
of steps at which the learner can leave the waiting state, `T` is the first step with rewards, and
`p (h, l, a)` is the probability of reaching the good state from the leaf `l` by the action `a` at
the step `h`. -/
noncomputable def hardMDP : EpisodicMDP 𝓢 𝓐 :=
  .ofDet (hardTrans e f W p) (hardReward e T) fun _ ↦ measurable_of_countable _

@[simp]
lemma hardMDP_trans : (hardMDP e f W T p).trans = hardTrans e f W p := by
  simp [hardMDP]

lemma hasRewardFn_hardMDP : (hardMDP e f W T p).HasRewardFn (hardReward e T) :=
  hasRewardFn_ofDet _ _ _

@[simp]
lemma meanReward_hardMDP (h : ℕ) (s : 𝓢) (a : 𝓐) :
    (hardMDP e f W T p).meanReward h s a = hardReward e T h s a :=
  meanReward_eq_of_hasRewardFn (hasRewardFn_hardMDP e f W T p) h s a

lemma rewardsIn_hardMDP : (hardMDP e f W T p).RewardsIn (Set.Icc 0 1) :=
  (hasRewardFn_hardMDP e f W T p).rewardsIn (hardReward_mem_Icc e T)

/-! ### Values of the policies -/

section Value

variable {e f W T p} {H : ℕ}

/-- The value of the bad state is `0`. -/
@[simp]
lemma value_hardMDP_bad (π : ℕ → Kernel 𝓢 𝓐) (h : ℕ) :
    (hardMDP e f W T p).value H π h (e bad) = 0 := by
  by_cases hh : h < H
  · rw [value_of_lt hh]
    simp [qValue_def, value_hardMDP_bad π (h + 1)]
  · exact value_of_le (not_lt.1 hh) _
termination_by H - h

/-- The value of the good state is the number of steps to go from the step `T` on. -/
lemma value_hardMDP_good (π : ℕ → Kernel 𝓢 𝓐) [∀ h, IsMarkovKernel (π h)] (h : ℕ) :
    (hardMDP e f W T p).value H π h (e good) = (H - max h T : ℕ) := by
  by_cases hh : h < H
  · rw [value_of_lt hh]
    simp only [qValue_def, meanReward_hardMDP, hardReward_good, hardMDP_trans, hardTrans_good,
      integral_dirac, value_hardMDP_good π (h + 1), integral_const, probReal_univ, one_smul]
    split_ifs with hT
    · rw [← Nat.cast_one, ← Nat.cast_add]
      congr 1
      omega
    · rw [zero_add]
      congr 1
      omega
  · rw [value_of_le (not_lt.1 hh), Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
termination_by H - h

variable {d : ℕ → 𝓢 → 𝓐} (hd : ∀ h, Measurable (d h)) {h : ℕ}

lemma value_hardMDP_wait (hh : h < H) :
    (hardMDP e f W T p).value H (fun h ↦ Kernel.deterministic (d h) (hd h)) h (e wait) =
      (hardMDP e f W T p).value H (fun h ↦ Kernel.deterministic (d h) (hd h)) (h + 1)
        (e (if h + 1 < W ∧ (f (d h (e wait)) : ℕ) = 0 then wait else node 0)) := by
  rw [value_deterministic_of_lt hd hh, qValue_def]
  simp

lemma value_hardMDP_node_of_lt (hh : h < H) {j : Fin n} (hj : A * j + 1 < n) :
    (hardMDP e f W T p).value H (fun h ↦ Kernel.deterministic (d h) (hd h)) h (e (node j)) =
      (hardMDP e f W T p).value H (fun h ↦ Kernel.deterministic (d h) (hd h)) (h + 1)
        (e (node ⟨child A n j (f (d h (e (node j)))), child_lt hj⟩)) := by
  rw [value_deterministic_of_lt hd hh, qValue_def]
  simp [hardTrans_node_of_lt, hj]

/-- If `T ≤ H`, the value of a leaf `l` at a step `h < T` is `(H - T) p (h, l, a)`, with `a` the
action played by the deterministic policy. -/
lemma value_hardMDP_node_of_le (hT : h < T) (hTH : T ≤ H) {l : Fin n} (hl : n ≤ A * l + 1) :
    (hardMDP e f W T p).value H (fun h ↦ Kernel.deterministic (d h) (hd h)) h (e (node l)) =
      (H - T) * p (h, l, d h (e (node l))) := by
  rw [value_deterministic_of_lt hd (hT.trans_le hTH), qValue_def]
  simp [hardTrans_node_of_le _ _ _ _ hl, integral_bernoulliMeasure, value_hardMDP_good,
    max_eq_right (Nat.succ_le_of_lt hT), Nat.cast_sub hTH, mul_comm]

/-- Assume that there are at least two actions and that `W + height A n ≤ T ≤ H`. For a
deterministic policy and `t < W`, there is a decision `i` such that, for every `p`, the value of the
node `j` at the step `t + 1 + depth A j` is `(H - T) p i`. -/
private lemma exists_forall_value_hardMDP_node (hT : W + height A n ≤ T) (hTH : T ≤ H)
    (hA : 2 ≤ A) (t : Fin W) (j : Fin n) :
    ∃ i : HardKey A n W 𝓐, ∀ p : ℕ × Fin n × 𝓐 → I,
      (hardMDP e f W T p).value H (fun h ↦ Kernel.deterministic (d h) (hd h))
        (t + 1 + depth A j) (e (node j)) = (H - T) * p i.decision := by
  have hlt : (t : ℕ) + 1 + depth A j < T := by
    have := depth_lt_height (A := A) (by omega) j.isLt
    omega
  rcases lt_or_ge (A * j + 1) n with hj | hj
  · -- the child of `j` has a larger number than `j`, and is one level below
    let a := d (t + 1 + depth A j) (e (node j))
    have hchild : (j : ℕ) < child A n j (f a) := lt_child (by omega)
    obtain ⟨i, hi⟩ := exists_forall_value_hardMDP_node hT hTH hA t ⟨child A n j (f a), child_lt hj⟩
    refine ⟨i, fun p ↦ ?_⟩
    rw [value_hardMDP_node_of_lt hd (hlt.trans_le hTH) hj, ← hi p, depth_child (f a).isLt]
    rfl
  · exact ⟨(t, ⟨j, hj⟩, _), fun p ↦ value_hardMDP_node_of_le hd hlt hTH hj⟩
termination_by n - j
decreasing_by exact Nat.sub_lt_sub_left j.isLt hchild

/-- **Every deterministic policy makes one decision.** Assume that there are at least two actions
and that the rewards start after all the decisions and not after the horizon,
`W + height A n ≤ T ≤ H`. Then for a deterministic policy and a step `h < W`, there is a decision
`i` such that, for every `p`, the value of the policy from the waiting state at the step `h` is
`(H - T) p i`. -/
theorem exists_forall_value_hardMDP_wait (hT : W + height A n ≤ T) (hTH : T ≤ H) (hA : 2 ≤ A)
    {h : ℕ} (hh : h < W) :
    ∃ i : HardKey A n W 𝓐, ∀ p : ℕ × Fin n × 𝓐 → I,
      (hardMDP e f W T p).value H (fun h ↦ Kernel.deterministic (d h) (hd h)) h (e wait) =
        (H - T) * p i.decision := by
  by_cases hw : h + 1 < W ∧ (f (d h (e wait)) : ℕ) = 0
  · obtain ⟨i, hi⟩ := exists_forall_value_hardMDP_wait hT hTH hA hw.1
    exact ⟨i, fun p ↦ by rw [value_hardMDP_wait hd (by omega), ite_eq_left hw, hi p]⟩
  · obtain ⟨i, hi⟩ := exists_forall_value_hardMDP_node (e := e) (f := f) hd hT hTH hA ⟨h, hh⟩ 0
    refine ⟨i, fun p ↦ ?_⟩
    rw [value_hardMDP_wait hd (by omega), ite_eq_right hw, ← hi p]
    simp
termination_by W - h

end Value

/-! ### The optimal value -/

section OptValue

variable {e f W T p} {H : ℕ}

/-- A lower bound `c` on the optimal value after a move of the hard MDP is a lower bound on the
optimal value before it. -/
private lemma le_optValue_hardMDP_of_trans_eq {c : ℝ} {h : ℕ} (hh : h < H) {s s' : 𝓢} (a : 𝓐)
    (htrans : hardTrans e f W p h (s, a) = Measure.dirac s')
    (hc : c ≤ (hardMDP e f W T p).optValue H (h + 1) s') :
    c ≤ (hardMDP e f W T p).optValue H h s := by
  have : Nonempty 𝓐 := ⟨a⟩
  refine le_trans ?_ (optQValue_le_optValue (rewardsIn_hardMDP e f W T p) hh s a)
  rw [optQValue_def, hardMDP_trans, htrans, integral_dirac, meanReward_hardMDP]
  linarith [(hardReward_mem_Icc e T h s a).1]

/-- If `T ≤ H`, the optimal value of a leaf `l` at a step `h < T` is at least `(H - T) p (h, l, a)`
for every action `a`. -/
lemma mul_le_optValue_hardMDP_node {h : ℕ} (hT : h < T) (hTH : T ≤ H) {l : Fin n}
    (hl : n ≤ A * l + 1) (a : 𝓐) :
    (H - T : ℝ) * p (h, l, a) ≤ (hardMDP e f W T p).optValue H h (e (node l)) := by
  have : Nonempty 𝓐 := ⟨a⟩
  have hM := rewardsIn_hardMDP e f W T p
  -- after the decision, the good state is worth `H - T`
  have hgood := value_le_optValue (H := H) (π := fun _ ↦ Kernel.const 𝓢 (Measure.dirac a)) hM
    (h + 1) (e good)
  rw [value_hardMDP_good, max_eq_right (by omega), Nat.cast_sub hTH] at hgood
  have hbad := optValue_nonneg (H := H) hM (h + 1) (e bad)
  obtain ⟨hp0, hp1⟩ := (p (h, l, a)).property
  refine le_trans ?_ (optQValue_le_optValue hM (by omega) _ a)
  rw [optQValue_def, meanReward_hardMDP, hardReward_node, hardMDP_trans,
    hardTrans_node_of_le e f W p hl, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hgood hp0, mul_nonneg (sub_nonneg.2 hp1) hbad]

/-- **Every decision can be made.** If there are at least two actions and the rewards start after
all the decisions and not after the horizon, `W + height A n ≤ T ≤ H`, the optimal value from the
waiting state at the step `0` is at least `(H - T) p i` for every decision `i`. -/
theorem mul_le_optValue_hardMDP_wait (hT : W + height A n ≤ T) (hTH : T ≤ H) (hA : 2 ≤ A)
    (i : HardKey A n W 𝓐) :
    (H - T : ℝ) * p i.decision ≤ (hardMDP e f W T p).optValue H 0 (e wait) := by
  obtain ⟨t, ⟨l, hl⟩, a⟩ := i
  have : Nonempty 𝓐 := ⟨a⟩
  have hM := rewardsIn_hardMDP e f W T p
  have hdepth := depth_lt_height (A := A) (by omega) l.isLt
  obtain ⟨acts, hacts, hwalk, hint⟩ := exists_walk (A := A) (by omega) l.isLt
  have hlt (m : ℕ) (hm : m ≤ depth A l) : walk A n acts m < n := by
    rcases hm.lt_or_eq with hm | rfl
    · have := hint m hm
      have := Nat.le_mul_of_pos_left (walk A n acts m) (show 0 < A by omega)
      omega
    · rw [hwalk]; exact l.isLt
  -- along the walk from the root to the leaf `l`
  have htree : ∀ m, ∀ hm : m ≤ depth A l, ((H : ℝ) - T) * p (t + 1 + depth A l, l, a) ≤
      (hardMDP e f W T p).optValue H (t + 1 + m) (e (node ⟨walk A n acts m, hlt m hm⟩)) := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self => simpa only [hwalk] using mul_le_optValue_hardMDP_node (by omega) hTH hl a
    | of_succ m hm ih =>
      refine le_optValue_hardMDP_of_trans_eq (by omega) (f.symm ⟨acts m, hacts m⟩)
        (hardTrans_node_of_lt e f W p (hint m hm)) ?_
      simpa [add_assoc] using ih
  -- along the waiting steps
  have hwait : ∀ m ≤ (t : ℕ), ((H : ℝ) - T) * p (t + 1 + depth A l, l, a) ≤
      (hardMDP e f W T p).optValue H m (e wait) := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      refine le_optValue_hardMDP_of_trans_eq (by omega) (f.symm ⟨1, by omega⟩)
        (hardTrans_wait e f W p) ?_
      simpa using htree 0 (Nat.zero_le _)
    | of_succ m hm ih =>
      refine le_optValue_hardMDP_of_trans_eq (by omega) (f.symm ⟨0, by omega⟩)
        (hardTrans_wait e f W p) ?_
      simpa [show m + 1 < W by omega] using ih
  simpa using hwait 0 (Nat.zero_le _)

end OptValue

/-! ### Changing the probability of one decision -/

section Update

variable [DecidableEq 𝓐]

/-- Changing `p` at `x` changes the transitions only at the step `x.1`, at the leaf `x.2.1` and
the action `x.2.2`. -/
lemma hardTrans_update_of_ne {x : ℕ × Fin n × 𝓐} (q : I) {h : ℕ} {y : 𝓢 × 𝓐}
    (hy : ¬ (h = x.1 ∧ y = (e (node x.2.1), x.2.2))) :
    hardTrans e f W (Function.update p x q) h y = hardTrans e f W p h y := by
  obtain ⟨s, a⟩ := y
  obtain ⟨s, rfl⟩ := e.surjective s
  match s with
  | wait => simp
  | good => simp
  | bad => simp
  | node j =>
    rcases lt_or_ge (A * j + 1) n with hj | hj
    · simp [hardTrans_node_of_lt, hj]
    · rw [hardTrans_node_of_le _ _ _ _ hj, hardTrans_node_of_le _ _ _ _ hj,
        Function.update_of_ne]
      rintro rfl
      exact hy ⟨rfl, rfl⟩

variable {x : ℕ × Fin n × 𝓐} (hx : n ≤ A * x.2.1 + 1)
include hx

variable {e f W T p} {H : ℕ} {μ : Measure 𝓢} [IsProbabilityMeasure μ]

/-- If `T ≤ H`, changing `p` to `q` at a decision `x`, made at a leaf at a step before `T`, changes
the value at the step `0` of a Markov policy `π`, averaged over the initial law `μ`, by
`(H - T) (q - p x)` times the probability that `π` makes the decision `x`. -/
theorem integral_value_hardMDP_update_sub (hxT : x.1 < T) (hTH : T ≤ H) (q : I)
    (π : ℕ → Kernel 𝓢 𝓐) [∀ h, IsMarkovKernel (π h)] :
    ∫ s, (hardMDP e f W T (Function.update p x q)).value H π 0 s ∂μ -
        ∫ s, (hardMDP e f W T p).value H π 0 s ∂μ =
      (H - T) * (q - p x) *
        ((hardMDP e f W T p).occupancy π μ x.1).real {(e (node x.2.1), x.2.2)} := by
  have := Classical.decEq 𝓢
  set M := hardMDP e f W T p
  set M' := hardMDP e f W T (Function.update p x q)
  have hM : M.RewardsIn (Set.Icc (-1) 1) := (rewardsIn_hardMDP e f W T p).mono
    (Set.Icc_subset_Icc_left (by norm_num))
  have hM' : M'.RewardsIn (Set.Icc (-1) 1) := (rewardsIn_hardMDP e f W T _).mono
    (Set.Icc_subset_Icc_left (by norm_num))
  have h := integral_sub_integral_value (V := M'.value H π) (Q := M'.qValue H π) (μ := μ)
    (π := π) hM (fun h _ ↦ measurable_value h) (fun h _ ↦ abs_value_le_mul_abs hM' h)
    (fun h _ ↦ measurable_qValue h) (fun _ hh ↦ abs_qValue_le_mul_abs hM' hh)
  have hmis : ∀ h ∈ range H, ∫ s, (M'.value H π h s - ∫ a, M'.qValue H π h s a ∂(π h s))
      ∂(MDP.stateMarginal M.trans π μ h) = 0 := fun h hh ↦ by
    simp [value_of_lt (mem_range.1 hh)]
  -- the Bellman errors vanish except at the decision `x`
  have hbellman (h : ℕ) (y : 𝓢 × 𝓐) : M'.qValue H π h y.1 y.2 - M.meanReward h y.1 y.2 -
      ∫ s, M'.value H π (h + 1) s ∂(M.trans h y) =
        if h = x.1 ∧ y = (e (node x.2.1), x.2.2) then (H - T : ℝ) * (q - p x) else 0 := by
    split_ifs with hy
    · obtain ⟨rfl, rfl⟩ := hy
      simp only [M, M', qValue_def, hardMDP_trans, meanReward_hardMDP,
        hardTrans_node_of_le _ _ _ _ hx, integral_bernoulliMeasure, value_hardMDP_good,
        value_hardMDP_bad, Function.update_self, max_eq_right (Nat.succ_le_of_lt hxT),
        Nat.cast_sub hTH, smul_eq_mul]
      ring
    · simp [M, M', qValue_def, hardTrans_update_of_ne e f W p q hy]
  simp only [hbellman] at h
  rw [h, sum_eq_zero hmis, sum_eq_single_of_mem x.1 (mem_range.2 (hxT.trans_le hTH))
    fun h _ hh ↦ by simp [hh]]
  have hind := integral_indicator_const (μ := M.occupancy π μ x.1) ((H - T : ℝ) * (q - p x))
    (measurableSet_singleton (e (node x.2.1), x.2.2))
  simp only [Set.indicator_apply, Set.mem_singleton_iff] at hind
  simp only [true_and, hind, value_self, integral_zero, zero_add, add_zero, smul_eq_mul]
  ring

omit hx [IsProbabilityMeasure μ] in
/-- **The other decisions are suboptimal.** Assume that there are at least two actions and that the
rewards start after all the decisions and not after the horizon, `W + height A n ≤ T ≤ H`. In the
hard MDP where `p` is changed to `q` at the decision `i`, a policy whose value from the waiting
state at the step `0` is that of another decision `k` is suboptimal by at least
`(H - T) (q - p k)`. -/
lemma mul_sub_le_optValue_sub_value_hardMDP_update (hT : W + height A n ≤ T) (hTH : T ≤ H)
    (hA : 2 ≤ A) {i k : HardKey A n W 𝓐} (hki : k ≠ i) (q : I) {π : ℕ → Kernel 𝓢 𝓐}
    (hval : (hardMDP e f W T (Function.update p i.decision q)).value H π 0 (e wait) =
      (H - T) * Function.update p i.decision q k.decision) :
    (H - T : ℝ) * (q - p k.decision) ≤
      (hardMDP e f W T (Function.update p i.decision q)).optValue H 0 (e wait) -
        (hardMDP e f W T (Function.update p i.decision q)).value H π 0 (e wait) := by
  have hopt := mul_le_optValue_hardMDP_wait (e := e) (f := f)
    (p := Function.update p i.decision q) hT hTH hA i
  rw [Function.update_self] at hopt
  rw [hval, Function.update_of_ne fun h ↦ hki (HardKey.decision_injective h)]
  linarith

variable [Nonempty 𝓢] [Nonempty 𝓐]

/-- The relative entropy between the laws of the state sequence of an episode of an `H`-step policy
`π` when `p` changes at a decision `x`, made at a leaf at a step before `H`, is the binary relative
entropy between the two values of `p` at `x`, times the probability that `π` makes the decision
`x`. -/
theorem klDiv_statesKernel_hardMDP_update (hxH : x.1 < H) (q : I) (π : Policy 𝓢 𝓐 H) :
    klDiv ((hardMDP e f W T p).statesKernel H μ π)
        ((hardMDP e f W T (Function.update p x q)).statesKernel H μ π) =
      klBer (p x) q * (hardMDP e f W T p).occupancy (π.toKernel fun _ ↦ measurable_of_countable _)
        μ x.1 {(e (node x.2.1), x.2.2)} := by
  have := Classical.decEq 𝓢
  -- the relative entropies of the transitions vanish except at the decision `x`
  have hkl (h : ℕ) (y : 𝓢 × 𝓐) :
      klDiv (hardTrans e f W p h y) (hardTrans e f W (Function.update p x q) h y) =
        if h = x.1 ∧ y = (e (node x.2.1), x.2.2) then klBer (p x) q else 0 := by
    split_ifs with hy
    · obtain ⟨rfl, rfl⟩ := hy
      rw [hardTrans_node_of_le _ _ _ _ hx, hardTrans_node_of_le _ _ _ _ hx,
        klDiv_bernoulliMeasure (by simp), Function.update_self]
    · rw [hardTrans_update_of_ne e f W p q hy, klDiv_self]
  simp only [klDiv_statesKernel_eq_sum_lintegral_occupancy, hardMDP_trans, hkl]
  rw [sum_eq_single_of_mem ⟨x.1, hxH⟩ (mem_univ _) fun h _ hh ↦ by
    simp [show (h : ℕ) ≠ x.1 from fun h' ↦ hh (Fin.ext h')]]
  have hind := lintegral_indicator_const (μ := (hardMDP e f W T p).occupancy
    (π.toKernel fun _ ↦ measurable_of_countable _) μ x.1)
    (measurableSet_singleton (e (node x.2.1), x.2.2)) (klBer (p x) q)
  simp only [Set.indicator_apply, Set.mem_singleton_iff] at hind
  simpa using hind

omit hx in
/-- **An episode is the observation of one decision.** Assume that there are at least two actions,
that `0 < W`, and that the rewards start after all the decisions and before the horizon,
`W + height A n ≤ T < H`. Then every `H`-step policy `π` has a decision `k` such that, for every
`p`:
* the value of `π` from the waiting state at the step `0` is `(H - T) p k`;
* when `p` changes at a decision `i`, the relative entropy between the laws of the state sequence of
  an episode of `π` from the waiting state is the binary relative entropy between the two values of
  `p` at `i` if `i = k`, and `0` otherwise. -/
theorem exists_decision_hardMDP (hT : W + height A n ≤ T) (hTH : T < H) (hW : 0 < W) (hA : 2 ≤ A)
    (π : Policy 𝓢 𝓐 H) :
    ∃ k : HardKey A n W 𝓐, ∀ p : ℕ × Fin n × 𝓐 → I,
      (hardMDP e f W T p).value H (π.toKernel fun _ ↦ measurable_of_countable _) 0 (e wait) =
        (H - T) * p k.decision ∧
      ∀ i : HardKey A n W 𝓐, ∀ q : I,
        klDiv ((hardMDP e f W T p).statesKernel H (Measure.dirac (e wait)) π)
          ((hardMDP e f W T (Function.update p i.decision q)).statesKernel H
            (Measure.dirac (e wait)) π) =
        if i = k then klBer (p k.decision) q else 0 := by
  obtain ⟨k, hk⟩ := exists_forall_value_hardMDP_wait (e := e) (f := f)
    (Policy.measurable_extend fun h ↦ measurable_of_countable (π h)) hT hTH.le hA hW
  have hdef := π.toKernel_def fun _ ↦ measurable_of_countable _
  rw [← hdef] at hk
  refine ⟨k, fun p ↦ ⟨hk p, fun i q ↦ ?_⟩⟩
  have hi : i.decision.1 < T := by
    have := depth_lt_height (A := A) (by omega) i.2.1.val.isLt
    have := i.1.isLt
    simp only [HardKey.decision]
    omega
  rw [klDiv_statesKernel_hardMDP_update i.2.1.property (hi.trans hTH)]
  -- the probability of the decision `i`, from the values of `π`
  have hval := integral_value_hardMDP_update_sub (e := e) (f := f) (W := W) (p := p)
    (μ := Measure.dirac (e wait)) i.2.1.property hi hTH.le q
    (π.toKernel fun _ ↦ measurable_of_countable _)
  have hR : (0 : ℝ) < H - T := sub_pos.2 (by exact_mod_cast hTH)
  simp only [integral_dirac, hk] at hval
  rcases eq_or_ne q (p i.decision) with rfl | hq
  · rw [klBer_self, zero_mul]
    split_ifs with hik
    · rw [hik, klBer_self]
    · rfl
  have hq' : (H - T : ℝ) * (q - p i.decision) ≠ 0 :=
    mul_ne_zero hR.ne' (sub_ne_zero.2 fun h ↦ hq (Subtype.ext h))
  rw [← ofReal_measureReal]
  split_ifs with hik
  · rw [← hik, Function.update_self, ← mul_sub] at hval
    rw [← mul_left_cancel₀ hq' ((mul_one _).trans hval), hik, ENNReal.ofReal_one, mul_one]
  · rw [Function.update_of_ne fun h ↦ hik (HardKey.decision_injective h).symm, sub_self] at hval
    rw [(mul_eq_zero.1 hval.symm).resolve_left hq', ENNReal.ofReal_zero, mul_zero]

end Update

end LMLExplore.ReinforcementLearning
