/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.EmpiricalLaw

import LMLExplore.SequentialLearning.Algorithm
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Rounds made of several steps

In some interactions a round is itself a sequence of `H` steps: in episodic reinforcement learning,
the learner chooses a policy, and the feedback of the round is a whole episode. Each step `h` of the
round `k` has a *key* `K k h`, for instance the state-action pair that it visits, and an *outcome*
`Z k h`, for instance the next state, drawn from a law which only depends on the key.

This file lists the steps of all rounds one after the other: `flattenSteps Z` is the sequence whose
term of index `k * H + h` is `Z k h`. If, within a round, the outcome of each step has the law
`ν (key)` given the keys and the outcomes of the previous steps and its own key, then the flattened
keys and outcomes are a run of some algorithm against the stochastic bandit `Environment.bandit ν`,
whose arms are the keys (`Learning.IsAlgEnvSeq.exists_flattenSteps_bandit`). The results on the
rewards of a bandit, such as the stream representation and the event transfers of
`LMLExplore/SequentialLearning/SumRewards.lean`, therefore apply to the outcomes of the steps, which
are not independent of one another within a round.

When the keys record the step, that is when the key of the step `h` of the round `k` is the pair
`(h, K k h)`, an arm `(h, a)` is pulled at most once per round, and its flattened pulls are those of
`a` by the process `k ↦ K k h` of the step `h` alone. The counts and the observations of the
flattened process are then those of this process, and the results are stated without the flattening.

## Main definitions

* `Learning.flattenSteps Z`: the sequence of the `Z k h`, `h < H`, for the successive rounds `k`.

## Main statements

* `Learning.IsAlgEnvSeq.exists_flattenSteps_bandit`: the flattened keys and outcomes of the steps
  are a bandit run.
* `Learning.pullCount_flattenSteps_mul`: the number of steps with key `a` in the first `k` rounds is
  the sum over the steps `h` of the number of these rounds with key `a` at the step `h`.
* `Learning.empiricalLaw_flattenSteps_mul`: the empirical law of the outcomes of the steps with key
  `a` in the first `k` rounds is that of the first `k * H` terms of the flattened sequence.
* `LMLExplore.hasLaw_rewardByCount_streamMeasure_of_flattenSteps`: the table of the outcomes of all
  steps and keys, completed by an independent stream, has the law `streamMeasure ν`.
* `LMLExplore.measure_exists_pullCount_armObs_pi_le_of_flattenSteps`: the probability that an event
  about the outcomes observed at all steps and keys holds before some round is at most its
  probability in the stream model.
* `LMLExplore.measure_exists_lt_pullCount_armObs_le_of_flattenSteps`: the same for one step and one
  key, up to a horizon.
-/

public section

open MeasureTheory ProbabilityTheory Finset Bandits LMLExplore

namespace Learning

variable {α Ω : Type*} {H : ℕ} [NeZero H]

/-! ### The flattened sequence -/

/-- The sequence of the steps of the successive rounds of `H` steps each: its term of index
`k * H + h` is the step `h` of the round `k`. -/
def flattenSteps (Z : ℕ → Fin H → Ω → α) (n : ℕ) : Ω → α :=
  Z (n / H) (Fin.ofNat H n)

lemma flattenSteps_def (Z : ℕ → Fin H → Ω → α) (n : ℕ) :
    flattenSteps Z n = Z (n / H) (Fin.ofNat H n) :=
  (rfl)

@[simp]
lemma flattenSteps_mul_add (Z : ℕ → Fin H → Ω → α) (k : ℕ) (h : Fin H) :
    flattenSteps Z (k * H + h) = Z k h := by
  have hk : (k * H + h) / H = k := by
    rw [mul_comm, Nat.mul_add_div (NeZero.pos H), Nat.div_eq_of_lt h.isLt, add_zero]
  have hh : Fin.ofNat H (k * H + h) = h := by
    ext
    simp [Nat.mod_eq_of_lt h.isLt]
  rw [flattenSteps_def, hk, hh]

/-- Applying a function to the terms of the flattened sequence applies it to every step. -/
lemma comp_flattenSteps {β : Type*} (f : α → β) (Z : ℕ → Fin H → Ω → α) :
    (fun n ω ↦ f (flattenSteps Z n ω)) = flattenSteps fun k h ω ↦ f (Z k h ω) := by
  simp only [funext_iff, flattenSteps_def, implies_true]

/-- The sum of the terms of the flattened sequence before the round `k` is the sum over the steps of
the previous rounds. -/
lemma sum_range_mul_flattenSteps {M : Type*} [AddCommMonoid M] (Z : ℕ → Fin H → Ω → M) (k : ℕ)
    (ω : Ω) : ∑ n ∈ range (k * H), flattenSteps Z n ω = ∑ i ∈ range k, ∑ h, Z i h ω := by
  rw [mul_comm k H, sum_range_mul_eq_sum_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range fun l ↦ flattenSteps Z (H * i + l) ω]
  simp only [mul_comm H i, flattenSteps_mul_add]

/-- Every index of the flattened sequence is that of a step of a round. -/
lemma exists_eq_mul_add_fin (H : ℕ) [NeZero H] (n : ℕ) : ∃ (k : ℕ) (h : Fin H), n = k * H + h :=
  ⟨n / H, Fin.ofNat H n, by simp [Nat.div_add_mod']⟩

@[fun_prop]
lemma measurable_flattenSteps [MeasurableSpace α] [MeasurableSpace Ω] {Z : ℕ → Fin H → Ω → α}
    (hZ : ∀ k h, Measurable (Z k h)) (n : ℕ) : Measurable (flattenSteps Z n) :=
  hZ _ _

/-! ### Counts and observations of the flattened sequence -/

section Counts

variable [DecidableEq α]

/-- In the flattened sequence, the visits of `a` before the round `k` are the visits of `a` at all
steps of the previous rounds. -/
lemma pullCount_flattenSteps_mul (K : ℕ → Fin H → Ω → α) (a : α) (k : ℕ) (ω : Ω) :
    pullCount (flattenSteps K) a (k * H) ω = ∑ h, pullCount (fun i ↦ K i h) a k ω := by
  simp only [pullCount_eq_sum]
  rw [sum_comm, ← sum_range_mul_flattenSteps fun i h ω ↦ if K i h ω = a then 1 else 0]
  simp only [flattenSteps_def]

/-- When the keys record the step, the visits of `(h, a)` in the flattened sequence before the round
`k` are those of `a` by the step `h` of the previous rounds. -/
@[simp]
lemma pullCount_flattenSteps_prodMk_mul (K : ℕ → Fin H → Ω → α) (h : Fin H) (a : α) (k : ℕ)
    (ω : Ω) :
    pullCount (flattenSteps fun i j ω ↦ (j, K i j ω)) (h, a) (k * H) ω =
      pullCount (fun i ↦ K i h) a k ω := by
  rw [pullCount_flattenSteps_mul, sum_eq_single_of_mem h (mem_univ h) fun j _ hj ↦ ?_]
  · simp [pullCount]
  · simp [pullCount_eq_zero_iff, hj]

/-- When the keys record the step, the visits of `(h, a)` in the flattened sequence before the step
`h` of the round `k` are those of `a` by the step `h` of the previous rounds. -/
@[simp]
lemma pullCount_flattenSteps_prodMk_mul_add (K : ℕ → Fin H → Ω → α) (h : Fin H) (a : α) (k : ℕ)
    (ω : Ω) :
    pullCount (flattenSteps fun i j ω ↦ (j, K i j ω)) (h, a) (k * H + h) ω =
      pullCount (fun i ↦ K i h) a k ω := by
  -- the previous steps of the round `k` have other keys
  have hj (j : ℕ) (hjh : j ≤ h) :
      pullCount (flattenSteps fun i j ω ↦ (j, K i j ω)) (h, a) (k * H + j) ω =
        pullCount (fun i ↦ K i h) a k ω := by
    induction j with
    | zero => rw [add_zero, pullCount_flattenSteps_prodMk_mul]
    | succ j ih =>
      have hne : (⟨j, by omega⟩ : Fin H) ≠ h := Fin.ne_of_lt (Nat.lt_of_succ_le hjh)
      have hflat := flattenSteps_mul_add (fun i j ω ↦ (j, K i j ω)) k ⟨j, by omega⟩
      rw [← add_assoc, pullCount_add_one, ih (by omega), hflat]
      simp [hne]
  exact hj h le_rfl

/-- When the keys record the step, the `m`-th visit of `(h, a)` in the flattened sequence is the
step `h` of the round of the `m`-th visit of `a` by the step `h`. -/
lemma stepsUntil_flattenSteps_prodMk (K : ℕ → Fin H → Ω → α) (h : Fin H) (a : α) {m : ℕ}
    (hm : m ≠ 0) (ω : Ω) :
    stepsUntil (flattenSteps fun i j ω ↦ (j, K i j ω)) (h, a) m ω =
      stepsUntil (fun i ↦ K i h) a m ω * H + h := by
  -- the visits of the flattened sequence at the step `h` of a round are the visits of the step `h`
  have hiff (k : ℕ) : stepsUntil (flattenSteps fun i j ω ↦ (j, K i j ω)) (h, a) m ω =
      (k * H + h : ℕ) ↔ stepsUntil (fun i ↦ K i h) a m ω = k := by
    rw [stepsUntil_eq_iff' hm, stepsUntil_eq_iff' hm, pullCount_flattenSteps_prodMk_mul_add,
      flattenSteps_mul_add, Prod.mk.injEq, and_iff_right rfl]
  cases hs : stepsUntil (fun i ↦ K i h) a m ω with
  | coe k => simpa using (hiff k).2 hs
  | top =>
    rw [ENat.top_mul (by simp [NeZero.ne H]), top_add]
    -- a visit of `(h, a)` in the flattened sequence is a visit of `a` by the step `h`
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
    obtain ⟨k, j, rfl⟩ := exists_eq_mul_add_fin H n
    have hj := ((stepsUntil_eq_iff' hm _).1 hn.symm).1
    rw [flattenSteps_mul_add, Prod.mk.injEq] at hj
    obtain ⟨rfl, -⟩ := hj
    exact ENat.top_ne_natCast k (hs.symm.trans ((hiff k).1 hn.symm))

variable {𝓩 : Type*}

/-- When the keys record the step, the outcome of the `m`-th visit of `(h, a)` in the flattened
sequence is the outcome of the `m`-th visit of `a` by the step `h`, completed by the entries
`(h, a)` of the auxiliary stream. -/
lemma rewardByCount_flattenSteps_prodMk (K : ℕ → Fin H → Ω → α) (Z : ℕ → Fin H → Ω → 𝓩)
    (h : Fin H) (a : α) {m : ℕ} (hm : m ≠ 0) (ω : Ω × (ℕ → Fin H × α → 𝓩)) :
    rewardByCount (flattenSteps fun i j ω ↦ (j, K i j ω)) (flattenSteps Z) (h, a) m ω =
      rewardByCount (fun i ↦ K i h) (fun i ↦ Z i h) a m (ω.1, fun i b ↦ ω.2 i (h, b)) := by
  have hs := stepsUntil_flattenSteps_prodMk K h a hm ω.1
  cases hk : stepsUntil (fun i ↦ K i h) a m ω.1 with
  | coe k =>
    rw [hk] at hs
    rw [rewardByCount_of_stepsUntil_eq_coe (n := k * H + h) (by exact_mod_cast hs),
      rewardByCount_of_stepsUntil_eq_coe (n := k) hk, flattenSteps_mul_add]
  | top =>
    rw [hk, ENat.top_mul (by simp [NeZero.ne H]), top_add] at hs
    rw [rewardByCount_of_stepsUntil_eq_top hs, rewardByCount_of_stepsUntil_eq_top hk]

/-- When the keys record the step, a function of the numbers of visits of all pairs `(h, a)` in the
flattened sequence before the round `k`, and of the outcomes of these visits, is the same function
of the visits and the outcomes of the steps `h` of the previous rounds. -/
lemma comp_pullCount_armObs_flattenSteps_prodMk {β : Type*} (K : ℕ → Fin H → Ω → α)
    (Z : ℕ → Fin H → Ω → 𝓩) (g : (s : Fin H × α → ℕ) → ((p : Fin H × α) → Fin (s p) → 𝓩) → β)
    (k : ℕ) (ω : Ω) :
    g (fun p ↦ pullCount (flattenSteps fun i j ω ↦ (j, K i j ω)) p (k * H) ω)
        (fun p ↦ armObs (flattenSteps fun i j ω ↦ (j, K i j ω)) (flattenSteps Z) p (k * H) ω) =
      g (fun p ↦ pullCount (fun i ↦ K i p.1) p.2 k ω)
        (fun p ↦ armObs (fun i ↦ K i p.1) (fun i ↦ Z i p.1) p.2 k ω) := by
  have key (s s' : Fin H × α → ℕ) (hs : s = s') (y : (p : Fin H × α) → Fin (s p) → 𝓩)
      (y' : (p : Fin H × α) → Fin (s' p) → 𝓩)
      (hy : ∀ p i, y p i = y' p (Fin.cast (congrFun hs p) i)) : g s y = g s' y' := by
    subst hs
    exact congrArg (g s) (funext₂ hy)
  refine key _ _ (funext fun p ↦ pullCount_flattenSteps_prodMk_mul K p.1 p.2 k ω) _ _ fun p i ↦ ?_
  -- both entries are rewards by count, whatever the auxiliary stream
  set z : ℕ → Fin H × α → 𝓩 := fun _ _ ↦ Z 0 p.1 ω
  exact (armObs_eq_rewardByCount _ p _ (ω, z) i).trans
    ((rewardByCount_flattenSteps_prodMk K Z p.1 p.2 (Nat.succ_ne_zero _) (ω, z)).trans
      (armObs_eq_rewardByCount _ p.2 k (ω, fun i b ↦ z i (p.1, b)) (Fin.cast _ i)).symm)

/-- The empirical law of the outcomes of the steps with key `a` in the first `k` rounds is that of
the flattened sequence before the index `k * H`. -/
lemma empiricalLaw_flattenSteps_mul [MeasurableSpace 𝓩] (K : ℕ → Fin H → Ω → α)
    (Z : ℕ → Fin H → Ω → 𝓩) (a : α) (k : ℕ) (ω : Ω) :
    empiricalLaw (range (k * H)) (flattenSteps K · ω) (flattenSteps Z · ω) a =
      empiricalLaw (range k ×ˢ univ) (fun p : ℕ × Fin H ↦ K p.1 p.2 ω) (fun p ↦ Z p.1 p.2 ω) a := by
  have hcard : #{n ∈ range (k * H) | flattenSteps K n ω = a} =
      #{p ∈ range k ×ˢ (univ : Finset (Fin H)) | K p.1 p.2 ω = a} := by
    simp only [card_filter, sum_product]
    rw [← sum_range_mul_flattenSteps fun i h ω ↦ if K i h ω = a then 1 else 0]
    simp only [flattenSteps_def]
  by_cases h : #{n ∈ range (k * H) | flattenSteps K n ω = a} = 0
  · rw [empiricalLaw_of_card_eq_zero h, empiricalLaw_of_card_eq_zero (hcard ▸ h)]
  · rw [empiricalLaw_eq_smul_sum h, empiricalLaw_eq_smul_sum (hcard ▸ h), hcard]
    simp only [sum_filter, sum_product]
    rw [← sum_range_mul_flattenSteps fun i h ω ↦ if K i h ω = a then Measure.dirac (Z i h ω) else 0]
    simp only [flattenSteps_def]

end Counts

/-! ### The steps of a bandit run -/

section Run

variable {𝓧 𝓨 𝒦 𝓩 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {m𝒦 : MeasurableSpace 𝒦} {m𝓩 : MeasurableSpace 𝓩} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The history of the flattened keys and outcomes before the step `h` of the round `k`, with the
key of this step, is a measurable function of the history of the first `k` rounds, of the action of
the round `k`, and of the keys and outcomes of its steps up to `h`. -/
private lemma exists_measurable_history_flattenSteps_eq {key : Fin H → 𝓧 × 𝓨 → 𝒦}
    {out : Fin H → 𝓨 → 𝓩} (hkey : ∀ h, Measurable (key h)) (hout : ∀ h, Measurable (out h))
    (O : ℕ → Ω → Unit) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (k : ℕ) (h : Fin H) :
    ∃ g : Hist Unit 𝓧 𝓨 k × (Set.Iio h → 𝒦 × 𝓩) → Hist Unit 𝒦 𝓩 (k * H + h), Measurable g ∧
      ∀ ω, history (noObs Ω) (flattenSteps fun i j ω ↦ key j (X i ω, Y i ω))
        (flattenSteps fun i j ω ↦ out j (Y i ω)) (k * H + h) ω =
          g (history O X Y k ω, fun j ↦ (key j (X k ω, Y k ω), out j (Y k ω))) := by
  -- the flattened index `m` is a step of a round before `k`, or a step of the round `k` before `h`
  have hidx (m : Fin (k * H + h)) (hm : ¬ (m : ℕ) / H < k) :
      (m : ℕ) / H = k ∧ Fin.ofNat H m < h := by
    have hk : (m : ℕ) / H = k := by
      refine le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (NeZero.pos H)).2 ?_))
        (not_lt.1 hm)
      rw [Nat.succ_mul]
      omega
    have hmod := Nat.div_add_mod' (m : ℕ) H
    rw [hk] at hmod
    exact ⟨hk, Fin.lt_def.2 (by rw [Fin.val_ofNat]; omega)⟩
  refine ⟨fun p m ↦ ((), if hm : (m : ℕ) / H < k then
      (key (Fin.ofNat H m) ((p.1 ⟨_, hm⟩).action, (p.1 ⟨_, hm⟩).feedback),
        out (Fin.ofNat H m) (p.1 ⟨_, hm⟩).feedback)
      else p.2 ⟨Fin.ofNat H m, (hidx m hm).2⟩), .of_eval fun m ↦ ?_, fun ω ↦ ?_⟩
  · refine measurable_const.prodMk ?_
    split_ifs <;> fun_prop
  · ext m : 1
    rw [history_apply, flattenSteps_def, flattenSteps_def, noObs_apply]
    by_cases hm : (m : ℕ) / H < k
    · simp only [hm, ↓reduceDIte, history_apply, Round.action_mk, Round.feedback_mk]
    · simp only [(hidx m hm).1, lt_irrefl, ↓reduceDIte]

/-- **The steps of a bandit run are a bandit run over their keys.** Along a run against the
stochastic bandit `Environment.bandit κ`, the feedback of each round consists of `H` steps: the step
`h` has the key `key h (x, y)` and the outcome `out h y`, for the action `x` and the feedback `y` of
the round. Suppose that for every action `x`, under the law `κ x` of the feedback, the outcome of
the step `h` has conditional law `ν (key h (x, y))` given the keys and the outcomes of the previous
steps and its own key. Then the keys and the outcomes of the steps of all rounds, listed one after
the other, are a run of some algorithm against the stochastic bandit `Environment.bandit ν`. -/
theorem IsAlgEnvSeq.exists_flattenSteps_bandit [IsFiniteMeasure P] [StandardBorelSpace 𝒦]
    [Nonempty 𝒦] {κ : Kernel 𝓧 𝓨} [IsMarkovKernel κ] {ν : Kernel 𝒦 𝓩} [IsMarkovKernel ν]
    {O : ℕ → Ω → Unit} {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {alg : Algorithm Unit 𝓧 𝓨}
    (hr : IsAlgEnvSeq O X Y alg (Environment.bandit κ) P) {key : Fin H → 𝓧 × 𝓨 → 𝒦}
    {out : Fin H → 𝓨 → 𝓩} (hkey : ∀ h, Measurable (key h)) (hout : ∀ h, Measurable (out h))
    (hκ : ∀ x h, HasCondDistrib (out h)
      (fun y ↦ ((fun j : Set.Iio h ↦ (key j (x, y), out j y)), key h (x, y))) (ν.prodMkLeft _)
      (κ x)) :
    ∃ alg', IsAlgEnvSeq (noObs Ω) (flattenSteps fun k h ω ↦ key h (X k ω, Y k ω))
      (flattenSteps fun k h ω ↦ out h (Y k ω)) alg' (Environment.bandit ν) P := by
  have hX := hr.measurable_action
  have hY := hr.measurable_feedback
  refine exists_isAlgEnvSeq_bandit_of_hasCondDistrib
    (measurable_flattenSteps fun k h ↦ (hkey h).comp ((hX k).prodMk (hY k)))
    (measurable_flattenSteps fun k h ↦ (hout h).comp (hY k)) fun n ↦ ?_
  obtain ⟨k, h, rfl⟩ := exists_eq_mul_add_fin H n
  -- given the previous rounds and the action of the round `k`, its feedback has law `κ (X k)`
  have hU := hr.hasCondDistrib_feedback k
  rw [feedback_bandit] at hU
  have hlaw : HasLaw (fun ω ↦ (((history O X Y k ω, O k ω), X k ω), Y k ω)) _ P :=
    ⟨hU.aemeasurable, hU.map_eq⟩
  -- glue the laws of the step `h` under every `κ x`
  have hstep := (hasCondDistrib_compProd_of_forall_sectR
    (μ := P.map fun ω ↦ ((history O X Y k ω, O k ω), X k ω)) (κ := κ.prodMkLeft _)
    (X := fun u y ↦ ((fun j : Set.Iio h ↦ (key j (u.2, y), out j y)), key h (u.2, y)))
    (Y := fun _ ↦ out h) (η := (ν.prodMkLeft _).prodMkLeft _) (by fun_prop) (by fun_prop)
    fun u ↦ hκ u.2 h).comp_hasLaw hlaw
  -- the flattened history is a function of the variables of `hstep`
  obtain ⟨g, hg, hgn⟩ := exists_measurable_history_flattenSteps_eq hkey hout O X Y k h
  have hG : Measurable fun p : ((Hist Unit 𝓧 𝓨 k × Unit) × 𝓧) × (Set.Iio h → 𝒦 × 𝓩) × 𝒦 ↦
      (g (p.1.1.1, p.2.1), p.2.2) := by fun_prop
  have h_ker : (ν.prodMkLeft (Set.Iio h → 𝒦 × 𝓩)).prodMkLeft
      ((Hist Unit 𝓧 𝓨 k × Unit) × 𝓧) = (ν.prodMkLeft _).comap _ hG := by
    ext p : 1
    simp only [Kernel.comap_apply, Kernel.prodMkLeft_apply]
  rw [h_ker] at hstep
  simp only [hgn, flattenSteps_mul_add]
  exact hstep.comp_right

end Run

end Learning

namespace LMLExplore

open Learning

/-! ### The streams of the steps

Let the flattened keys `(h, K k h)` and outcomes `Z k h` be a run against `Environment.bandit ν`. -/

variable {α Ω 𝓩 : Type*} {mα : MeasurableSpace α} {m𝓩 : MeasurableSpace 𝓩}
  {mΩ : MeasurableSpace Ω} [StandardBorelSpace 𝓩] [DecidableEq α] [MeasurableSingletonClass α]
  {H : ℕ} [NeZero H] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Kernel (Fin H × α) 𝓩}
  [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {K : ℕ → Fin H → Ω → α} {Z : ℕ → Fin H → Ω → 𝓩}
  {alg : Algorithm Unit (Fin H × α) 𝓩}

/-- **The stream representation of the steps.** Let the keys `(h, K k h)` and the outcomes `Z k h`
of the steps `h < H` of the rounds `k` be, once flattened, a run against `Environment.bandit ν`. On
the product of the space of the run with an independent stream of law `streamMeasure ν`, the table
whose entry `(i, (h, a))` is the outcome of the step `h` in the round in which its key is `a` for
the `(i + 1)`-th time, and the entry `(i + 1, (h, a))` of the stream if there is no such round, has
the law `streamMeasure ν`: its entries are independent, and those of `(h, a)` have law
`ν (h, a)`. -/
theorem hasLaw_rewardByCount_streamMeasure_of_flattenSteps [Countable α]
    (hr : IsAlgEnvSeq O (flattenSteps fun k h ω ↦ (h, K k h ω)) (flattenSteps Z) alg
      (Environment.bandit ν) P) :
    HasLaw (fun (ω : Ω × (ℕ → Fin H × α → 𝓩)) i (p : Fin H × α) ↦
      rewardByCount (fun k ↦ K k p.1) (fun k ↦ Z k p.1) p.2 (i + 1)
        (ω.1, fun j a ↦ ω.2 j (p.1, a))) (streamMeasure ν) (P.prod (streamMeasure ν)) := by
  simpa only [rewardByCount_flattenSteps_prodMk _ _ _ _ (Nat.succ_ne_zero _)] using
    hasLaw_rewardByCount_streamMeasure hr

/-- **Joint event transfer of the steps to the streams.** Let the keys `(h, K k h)` and the
outcomes `Z k h` of the steps `h < H` of the rounds `k` be, once flattened, a run against
`Environment.bandit ν`. The probability that `q` holds before some round, for the numbers of
previous visits of all keys `a` by all steps `h` and the outcomes of these visits, is at most the
probability that `q s (fun p ↦ (X₀ p, …, X_{s p - 1} p))` holds for some numbers of visits
`s : Fin H × α → ℕ`, for the independent draws `X i p` of law `ν p` of the stream model. The
predicate `q` need not be measurable. -/
theorem measure_exists_pullCount_armObs_pi_le_of_flattenSteps [Countable α]
    (hr : IsAlgEnvSeq O (flattenSteps fun k h ω ↦ (h, K k h ω)) (flattenSteps Z) alg
      (Environment.bandit ν) P)
    (q : (s : Fin H × α → ℕ) → ((p : Fin H × α) → Fin (s p) → 𝓩) → Prop) :
    P {ω | ∃ k, q (fun p ↦ pullCount (fun i ↦ K i p.1) p.2 k ω)
      (fun p ↦ armObs (fun i ↦ K i p.1) (fun i ↦ Z i p.1) p.2 k ω)} ≤
      streamMeasure ν {x | ∃ s : Fin H × α → ℕ, q s (fun p i ↦ x i p)} := by
  refine le_trans (measure_mono ?_) (measure_exists_pullCount_armObs_pi_le hr q)
  rintro ω ⟨k, hk⟩
  exact ⟨k * H, by rwa [comp_pullCount_armObs_flattenSteps_prodMk K Z q k ω]⟩

/-- **Event transfer of a step to its stream, up to a horizon.** Let the keys `(h, K k h)` and the
outcomes `Z k h` of the steps `h < H` of the rounds `k` be, once flattened, a run against
`Environment.bandit ν`. The probability that `q` holds before some round `k < n`, for the number of
previous rounds in which the key of the step `h` is `a` and the outcomes of the step in these
rounds, is at most the probability that `q s (X₀, …, X_{s-1})` holds for some `s < n`, for
independent draws `X i` of law `ν (h, a)`, those of `(h, a)` in the stream model. -/
theorem measure_exists_lt_pullCount_armObs_le_of_flattenSteps [Countable α]
    (hr : IsAlgEnvSeq O (flattenSteps fun k h ω ↦ (h, K k h ω)) (flattenSteps Z) alg
      (Environment.bandit ν) P) (h : Fin H) (a : α) (n : ℕ)
    (q : (s : ℕ) → (Fin s → 𝓩) → Prop) :
    P {ω | ∃ k < n, q (pullCount (fun i ↦ K i h) a k ω)
      (armObs (fun i ↦ K i h) (fun i ↦ Z i h) a k ω)} ≤
      streamMeasure ν {x | ∃ s < n, q s (fun i ↦ x i (h, a))} := by
  refine le_trans (measure_mono ?_)
    ((measure_exists_pullCount_armObs_pi_le_of_flattenSteps hr fun s y ↦
      s (h, a) < n ∧ q (s (h, a)) (y (h, a))).trans
        (measure_mono fun _ ⟨s, hs⟩ ↦ ⟨s (h, a), hs⟩))
  -- before the round `k < n`, there are at most `k < n` visits
  rintro ω ⟨k, hk, hqk⟩
  exact ⟨k, (pullCount_le a k ω).trans_lt hk, hqk⟩

end LMLExplore
