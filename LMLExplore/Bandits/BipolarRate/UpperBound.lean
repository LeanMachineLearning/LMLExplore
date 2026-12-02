/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.Deterministic
public import LMLExplore.EValues.BipolarRate.SequentialTest
public import LMLExplore.SequentialLearning.SumRewards
import Mathlib.Analysis.PSeries
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Basic
import LMLExplore.Data.EReal.Operations
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FiniteActions

/-!
# Algorithms that attain the bipolar rate on the pulls of an informative arm

A bandit `κ` with countably many arms and observations in any measurable space `𝓧`, and a set `Λ`
of alternative bandits. The arm `a` is the informative one: an algorithm with small regret pulls
it often at `κ`, where it is the worse arm, and rarely at every `ν ∈ Λ`, where it is the better
arm. If the bandits of `Λ` differ from `κ` at `a` only and the algorithm pulls the other arms
at most `n ^ p` times in expectation, uniformly over `Λ`, for every `p > 0` and every large `n`,
then it pulls `a` at least `c log n` times in expectation at `κ` for every `c` with `c d < 1` and
every large `n`, with `d = bipolarRate (κ a) {ν a | ν ∈ Λ}` the bipolar rate
(`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_bipolarRate`). This file proves
that the constant `1 / d` is attained within any factor [EVR26, Note 47, Corollary 3, part 1]:
for every `c` with `1 < c d` there is an algorithm that pulls `a` at most `c log n` times in
expectation at `κ` for every large `n`, and pulls the other arms a bounded number of times in
expectation, uniformly over `ν ∈ Λ` and over the horizon.

The algorithm `blockBetAlgorithm a b x₀ hV c` bets on the observations of the arm `a`. A bet
`V` on blocks of `m` observations has expectation at most `1` under the `m`-fold product of every
law of the arm `a` under the alternatives, so the products of the bets over the complete blocks of
the observations of `a` form an e-process along the blocks for each alternative. At round `t`, the
algorithm plays the other arm `b` if this product has reached the level `c t` over the
observations of `a` made so far (`LMLExplore.Bandits.BlockBetReaches`), and plays `a` otherwise.

* **At an alternative**
  (`Learning.IsAlgEnvSeq.measure_action_preimage_compl_blockBetAlgorithm_le`): playing `b` at
  round `t` needs the product of the bets to reach `c t`, which by Ville's inequality has
  probability at most `(c t)⁻¹`. With `c t = (t + 1) ^ q` and `q > 1`, the expected number of
  rounds that play `b` is at most `∑ t, ((t + 1) ^ q)⁻¹`.
* **At `κ`** (`Learning.IsAlgEnvSeq.lintegral_pullCount_blockBetAlgorithm_le`): the arm `a` is
  pulled before round `n` at most `m K` times, with `K` the first number of blocks of its
  observations over which the product of the bets reaches `c n`, since the levels increase. For
  bets `exp v` with `v` bounded above and of mean `μ > 0` under `(κ a) ^ m`, Wald's bound gives
  `E[K] ≤ (log (c n) + C) / μ` (`ProbabilityTheory.lintegral_hittingAfter_seqBlockProd_le`). A bet
  with `μ > m L` exists for every `L < d` (`ProbabilityTheory.exists_bounded_bet`), so that
  `E_κ[N_a(n)] ≤ q (log (n + 1) + C') / L`.

## Main definitions

* `LMLExplore.Bandits.BlockBetReaches V c s x`: the product of the bets `V` over some number of
  complete blocks among the first `s` terms of `x` reaches `c`.
* `LMLExplore.Bandits.blockBetAlgorithm a b x₀ hV c`: the algorithm that plays `b` at round `t` if
  the product of the bets on the observations of `a` has reached `c t`, and `a` otherwise.

## Main statements

* `Learning.IsAlgEnvSeq.action_ae_all_eq_ite_blockBetReaches`: along a run of
  `blockBetAlgorithm`, almost surely, every round plays `b` if the product of the bets on the
  observations of `a` so far reaches the level of the round, and `a` otherwise.
* `Learning.IsAlgEnvSeq.lintegral_pullCount_blockBetAlgorithm_le`: for `a ≠ b`, `m ≠ 0` and
  increasing levels, along a run on the bandit `κ`, the expected number of pulls of `a` before
  `n` is at most `m` times the expected first number of blocks of `m` i.i.d. observations of
  `κ a` over which the product of the bets reaches `c n`.
* `Learning.IsAlgEnvSeq.measure_action_preimage_compl_blockBetAlgorithm_le`: for a bet of
  expectation at most `1` under `(ν a) ^ m`, along a run on the bandit `ν`, round `t` plays an
  arm other than `a` with probability at most `(c t)⁻¹`.
* `LMLExplore.Bandits.exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le`:
  [EVR26, Note 47, Corollary 3, part 1] with at least two arms, for every real `c` with `1 < c d`
  there is an algorithm with `E_κ[N_a(n)] ≤ c log n` for every large `n`, and a constant `C` with
  `E_ν[n - N_a(n)] ≤ C` for all `ν ∈ Λ` and all `n`.

## Implementation notes

The algorithm is deterministic (`Learning.Algorithm.deterministic`). It reads the observations of
`a` in a history of `n` rounds with `LMLExplore.armObs`, on the history extended to a sequence of
rounds by the round `((), b, x₀)`, and pads them by `x₀` into a sequence. In LML's array model
(`Bandits.ArrayModel`) the observations of `a` are the first entries of the row of `a` in the
i.i.d. table (`Bandits.ArrayModel.armObs_action_reward`), and the array model is a run of the
algorithm (`LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit`); the bounds are proved there and
transferred to every run through the laws of the actions
(`Learning.IsAlgEnvSeq.measure_action_preimage`).

The algorithm is a variant of the algorithm of [EVR26, Note 47, Theorem 2] for the cover `{Λ}`:
instead of forcing `(1 + ε) log t / θ` pulls of `a` and then testing the sample of each size, it
plays `b` as soon as the product of the bets over the sample so far has reached the level of the
round. The bound at `κ` is then Wald's bound on a hitting time instead of Hoeffding's inequality,
and the bound at the alternatives is Ville's inequality.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 47,
  `results/47-regret-constants-one-sided-models.md`, Theorem 2 and Corollary 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Learning Finset
open scoped ENNReal

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] {m𝓧 : MeasurableSpace 𝓧} {m : ℕ}
  {V : (Fin m → 𝓧) → ℝ≥0∞}

/-! ### The product of the bets over the complete blocks reaches a level -/

variable (V) in
/-- The product of the bets `V` over some number `j ≤ s / m` of complete blocks of `m` terms among
the first `s` terms of `x` reaches `c`. -/
def BlockBetReaches (c : ℝ≥0∞) (s : ℕ) (x : ℕ → 𝓧) : Prop :=
  ∃ j ≤ s / m, c ≤ seqBlockProd m V j x

lemma blockBetReaches_iff {c : ℝ≥0∞} {s : ℕ} {x : ℕ → 𝓧} :
    BlockBetReaches V c s x ↔ ∃ j ≤ s / m, c ≤ seqBlockProd m V j x :=
  Iff.rfl

/-- The product of the bets reaches `c` among the first `s` terms if and only if the first number
of blocks over which it reaches `c` is at most `s / m`. -/
lemma blockBetReaches_iff_hittingAfter_le {c : ℝ≥0∞} {s : ℕ} {x : ℕ → 𝓧} :
    BlockBetReaches V c s x ↔ hittingAfter (seqBlockProd m V) (Set.Ici c) 0 x ≤ (s / m : ℕ) := by
  rw [blockBetReaches_iff, Nat.cast_withTop, hittingAfter_le_iff]
  simp

/-- A lower level is reached, and it is reached among more terms. -/
lemma BlockBetReaches.mono {c c' : ℝ≥0∞} {s s' : ℕ} {x : ℕ → 𝓧} (h : BlockBetReaches V c s x)
    (hc : c' ≤ c) (hs : s ≤ s') : BlockBetReaches V c' s' x := by
  obtain ⟨j, hj, hjc⟩ := h
  exact ⟨j, hj.trans (Nat.div_le_div_right hs), hc.trans hjc⟩

/-- Whether the product of the bets reaches `c` among the first `s` terms depends only on these
terms. -/
lemma blockBetReaches_congr {c : ℝ≥0∞} {s : ℕ} {x x' : ℕ → 𝓧} (h : ∀ i < s, x i = x' i) :
    BlockBetReaches V c s x ↔ BlockBetReaches V c s x' := by
  simp only [blockBetReaches_iff]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  rw [dependsOn_seqBlockProd V j fun i hi ↦ h i
    ((Set.mem_Iio.1 hi).trans_le ((Nat.mul_le_mul_right m hj).trans (Nat.div_mul_le_self s m)))]

lemma measurableSet_blockBetReaches (hV : Measurable V) (c : ℝ≥0∞) (s : ℕ) :
    MeasurableSet {x : ℕ → 𝓧 | BlockBetReaches V c s x} := by
  simp only [blockBetReaches_iff, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun j ↦ (MeasurableSet.const _).inter
    (measurableSet_le measurable_const (measurable_seqBlockProd hV j))

/-! ### The algorithm -/

section Algorithm

variable [DecidableEq α] [MeasurableSingletonClass α]

/-- A history of `n` rounds, extended to a sequence of rounds by the round `r₀`. -/
private def extendHist (r₀ : Round Unit α 𝓧) {n : ℕ} (h : Hist Unit α 𝓧 n) :
    ℕ → Round Unit α 𝓧 :=
  fun s ↦ if hs : s < n then h ⟨s, hs⟩ else r₀

omit [DecidableEq α] [MeasurableSingletonClass α] in
private lemma measurable_extendHist (r₀ : Round Unit α 𝓧) (n : ℕ) :
    Measurable (extendHist r₀ (n := n)) := by
  refine Measurable.of_eval fun s ↦ ?_
  by_cases hs : s < n
  · simpa only [extendHist, hs, dite_true] using measurable_pi_apply _
  · simpa only [extendHist, hs, dite_false] using measurable_const

variable (V) in
/-- The product of the bets on the first `s` observations `y`, padded by `x₀`, reaches `c`. -/
private def BlockBetReachesFin (x₀ : 𝓧) (c : ℝ≥0∞) (s : ℕ) (y : Fin s → 𝓧) : Prop :=
  BlockBetReaches V c s fun i ↦ if hi : i < s then y ⟨i, hi⟩ else x₀

private lemma measurable_blockBetReachesFin (hV : Measurable V) (x₀ : 𝓧) (c : ℝ≥0∞) (s : ℕ) :
    Measurable (BlockBetReachesFin V x₀ c s) := by
  have hpad : Measurable fun (y : Fin s → 𝓧) (i : ℕ) ↦ if hi : i < s then y ⟨i, hi⟩ else x₀ := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i < s
    · simpa only [hi, dite_true] using measurable_pi_apply _
    · simpa only [hi, dite_false] using measurable_const
  exact measurableSet_setOfPred.1 ((measurableSet_blockBetReaches hV c s).preimage hpad)

open Classical in
variable (V) in
/-- The arm played at round `n` by `blockBetAlgorithm` after the history `h`. -/
private noncomputable def blockBetAction (a b : α) (x₀ : 𝓧) (c : ℕ → ℝ≥0∞) (n : ℕ)
    (h : Hist Unit α 𝓧 n) : α :=
  if BlockBetReachesFin V x₀ (c n) (pullCount IT.action a n (extendHist ((), b, x₀) h))
    (armObs IT.action IT.feedback a n (extendHist ((), b, x₀) h)) then b else a

private lemma measurable_blockBetAction (hV : Measurable V) (a b : α) (x₀ : 𝓧) (c : ℕ → ℝ≥0∞)
    (n : ℕ) : Measurable (blockBetAction V a b x₀ c n) := by
  refine Measurable.ite (measurableSet_setOfPred.2 ?_) measurable_const measurable_const
  exact (measurable_comp_pullCount_armObs IT.measurable_action IT.measurable_feedback
    (measurable_blockBetReachesFin hV x₀ (c n)) a n).comp (measurable_extendHist _ n)

/-- **Betting on the informative arm.** The deterministic algorithm that plays `b` at round `t` if
the product of the bets `V` over the complete blocks of `m` observations of the arm `a` made before
round `t` has reached `c t`, and plays `a` otherwise. The point `x₀` pads the observations of `a`
into a sequence; it is never read by the bets. -/
noncomputable def blockBetAlgorithm (a b : α) (x₀ : 𝓧) (hV : Measurable V) (c : ℕ → ℝ≥0∞) :
    Algorithm Unit α 𝓧 :=
  Algorithm.deterministic (fun n p ↦ blockBetAction V a b x₀ c n p.1)
    fun n ↦ (measurable_blockBetAction hV a b x₀ c n).comp measurable_fst

instance (a b : α) (x₀ : 𝓧) (hV : Measurable V) (c : ℕ → ℝ≥0∞) :
    (blockBetAlgorithm a b x₀ hV c).IsDeterministic := by
  unfold blockBetAlgorithm
  infer_instance

private lemma nextAction_blockBetAlgorithm (a b : α) (x₀ : 𝓧) (hV : Measurable V)
    (c : ℕ → ℝ≥0∞) (n : ℕ) :
    (blockBetAlgorithm a b x₀ hV c).nextAction n = fun p ↦ blockBetAction V a b x₀ c n p.1 :=
  nextAction_deterministic (nextA := fun n p ↦ blockBetAction V a b x₀ c n p.1) n

end Algorithm

end LMLExplore.Bandits

namespace Learning.IsAlgEnvSeq

open LMLExplore LMLExplore.Bandits

variable {α 𝓧 Ω : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] {m𝓧 : MeasurableSpace 𝓧} {mΩ : MeasurableSpace Ω} {m : ℕ}
  {V : (Fin m → 𝓧) → ℝ≥0∞}
  {hV : Measurable V} {a b : α} {x₀ : 𝓧} {c : ℕ → ℝ≥0∞} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {Y : ℕ → Ω → 𝓧} {env : Environment Unit α 𝓧} {P : Measure Ω}

open Classical in
/-- **The run lemma of `blockBetAlgorithm`.** Almost surely, every round `n` plays `b` if the
product of the bets over the complete blocks of the observations of `a` before round `n`, padded
by `x₀`, reaches `c n`, and `a` otherwise. -/
theorem action_ae_all_eq_ite_blockBetReaches [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y (blockBetAlgorithm a b x₀ hV c) env P) :
    ∀ᵐ ω ∂P, ∀ n, A n ω = if BlockBetReaches V (c n) (pullCount A a n ω)
      (fun i ↦ if hi : i < pullCount A a n ω then armObs A Y a n ω ⟨i, hi⟩ else x₀) then b
      else a := by
  filter_upwards [h.action_ae_all_eq_nextAction] with ω hω n
  rw [hω n, nextAction_blockBetAlgorithm]
  -- the history extended by `((), b, x₀)` agrees with the run before round `n`
  have hext (s : ℕ) (hs : s < n) :
      extendHist ((), b, x₀) (history O A Y n ω) s = (O s ω, A s ω, Y s ω) := by
    simp only [extendHist, hs, dite_true, history_apply]
  have hcongr := comp_pullCount_armObs_congr (A := A) (A' := IT.action) (Y := Y)
    (Y' := IT.feedback) (ω := ω) (ω' := extendHist ((), b, x₀) (history O A Y n ω))
    (fun s hs ↦ by rw [IT.action, hext s hs, Round.action_mk])
    (fun s hs ↦ by rw [IT.feedback, hext s hs, Round.feedback_mk])
    (BlockBetReachesFin V x₀ (c n)) a
  simp only [blockBetAction]
  -- the condition of the algorithm, read on the run
  exact if_congr (by rw [← hcongr, BlockBetReachesFin]) rfl rfl

variable [StandardBorelSpace α]

open Classical in
/-- In the array model, almost surely, every round `n` plays `b` if the product of the bets over
the complete blocks of the first `N_a(n)` entries of the row of `a` reaches `c n`, and `a`
otherwise. -/
private lemma ae_action_eq_ite_row [Nonempty α] (ν : Kernel α 𝓧) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂Bandits.ArrayModel.arrayMeasure ν, ∀ n,
      Bandits.ArrayModel.action (blockBetAlgorithm a b x₀ hV c) n ω =
        if BlockBetReaches V (c n)
          (pullCount (Bandits.ArrayModel.action (blockBetAlgorithm a b x₀ hV c)) a n ω)
          (fun i ↦ ω.2 i a) then b else a := by
  filter_upwards [(ArrayModel.isAlgEnvSeq_bandit (blockBetAlgorithm a b x₀ hV c)
    ν).action_ae_all_eq_ite_blockBetReaches] with ω hω n
  rw [hω n]
  exact if_congr (blockBetReaches_congr fun i hi ↦ by
    rw [dite_eq_left hi, Bandits.ArrayModel.armObs_action_reward]) rfl rfl

/-- **The pulls of the informative arm at `κ`.** For `a ≠ b`, a block length `m ≠ 0` and
increasing levels, along a run of `blockBetAlgorithm` on the bandit `κ`, the expected number of
pulls of `a` before round `n` is at most `m` times the expectation, under i.i.d. observations of
`κ a`, of the first number of blocks over which the product of the bets reaches `c n`. -/
theorem lintegral_pullCount_blockBetAlgorithm_le [IsProbabilityMeasure P] {κ : Kernel α 𝓧}
    [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A Y (blockBetAlgorithm a b x₀ hV c) (Environment.bandit κ) P)
    (hm : m ≠ 0) (hab : a ≠ b) (hc : Monotone c) (n : ℕ) :
    ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P ≤ m * ∫⁻ x, ENat.toENNReal
      (hittingAfter (seqBlockProd m V) (Set.Ici (c n)) 0 x) ∂Measure.infinitePi fun _ ↦ κ a := by
  have : Nonempty α := ⟨a⟩
  have hA := ArrayModel.isAlgEnvSeq_bandit (blockBetAlgorithm a b x₀ hV c) κ
  have hrow := Bandits.ArrayModel.hasLaw_row_arrayMeasure κ a
  set K : (ℕ → 𝓧) → ℝ≥0∞ := fun x ↦
    ENat.toENNReal (hittingAfter (seqBlockProd m V) (Set.Ici (c n)) 0 x) with hK
  have hKm : Measurable K := measurable_from_top.comp
    (Adapted.isStoppingTime_hittingAfter (f := Filtration.const ℕ _ le_rfl)
      (fun k ↦ measurable_seqBlockProd hV k) measurableSet_Ici).measurable_enat
  -- the expected number of pulls depends only on the laws of the actions: pass to the array model
  rw [lintegral_pullCount_eq_sum h.measurable_action]
  simp_rw [h.measure_action_preimage _ (measurableSet_singleton a),
    ← hA.measure_action_preimage _ (measurableSet_singleton a),
    ← lintegral_pullCount_eq_sum hA.measurable_action, ← hrow.lintegral_comp hKm.aemeasurable]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_action_eq_ite_row (a := a) (b := b) (x₀ := x₀) (hV := hV) (c := c) κ]
    with ω hω
  -- once `a` has been pulled `m k` times, with `k` the hitting time of `c n` by the row of `a`,
  -- the product of the bets has reached every level `c t ≤ c n`, and `a` is no longer played
  rcases eq_or_ne (hittingAfter (seqBlockProd m V) (Set.Ici (c n)) 0 fun i ↦ ω.2 i a) ⊤
    with htop | htop
  · simp only [hK, htop]
    -- the top of `WithTop ℕ` is the top of `ℕ∞`
    change _ ≤ (m : ℝ≥0∞) * ENat.toENNReal (⊤ : ℕ∞)
    rw [ENat.toENNReal_top, ENNReal.mul_top (by exact_mod_cast hm)]
    exact le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
  have hreach : BlockBetReaches V (c n) (m * k) fun i ↦ ω.2 i a := by
    rw [blockBetReaches_iff_hittingAfter_le, ← hk,
      Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm)]
    -- the two casts of `k` to `ℕ∞` agree by definition
    exact le_rfl
  have hle : pullCount (Bandits.ArrayModel.action (blockBetAlgorithm a b x₀ hV c)) a n ω ≤
      m * k := pullCount_le_of_forall_lt_imp fun t ht hta ↦ by
    by_contra! hkt
    rw [hω t, ite_eq_left (hreach.mono (hc ht.le) hkt)] at hta
    exact hab hta.symm
  simp only [hK, ← hk, ENat.toENNReal_coe]
  exact_mod_cast hle

/-- **The rounds that do not play the informative arm at an alternative.** For a bet of
expectation at most `1` under the `m`-fold product of `ν a`, along a run of `blockBetAlgorithm`
on the bandit `ν`, round `t` plays an arm other than `a` with probability at most `(c t)⁻¹`. -/
theorem measure_action_preimage_compl_blockBetAlgorithm_le [IsProbabilityMeasure P]
    {ν : Kernel α 𝓧} [IsMarkovKernel ν]
    (h : IsAlgEnvSeq O A Y (blockBetAlgorithm a b x₀ hV c) (Environment.bandit ν) P)
    (hνV : ∫⁻ x, V x ∂Measure.pi (fun _ : Fin m ↦ ν a) ≤ 1) (t : ℕ) :
    P (A t ⁻¹' {a}ᶜ) ≤ (c t)⁻¹ := by
  have : Nonempty α := ⟨a⟩
  have hA := ArrayModel.isAlgEnvSeq_bandit (blockBetAlgorithm a b x₀ hV c) ν
  have hrow := Bandits.ArrayModel.hasLaw_row_arrayMeasure ν a
  have hS : MeasurableSet {x : ℕ → 𝓧 | ∃ k, c t ≤ seqBlockProd m V k x} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k ↦ measurableSet_le measurable_const
      (measurable_seqBlockProd hV k)
  rw [h.measure_action_preimage _ (measurableSet_singleton a).compl,
    ← hA.measure_action_preimage _ (measurableSet_singleton a).compl]
  -- playing another arm needs the product of the bets on the row of `a` to reach `c t`, which
  -- has probability at most `(c t)⁻¹` by Ville's inequality
  refine (measure_mono_ae ?_).trans ((Measure.map_apply_of_aemeasurable hrow.aemeasurable hS).symm
    |>.trans_le ?_)
  · filter_upwards [ae_action_eq_ite_row (a := a) (b := b) (x₀ := x₀) (hV := hV) (c := c) ν]
      with ω hω hne
    rw [Set.mem_preimage, hω t] at hne
    split_ifs at hne with hr
    · obtain ⟨j, -, hj⟩ := hr
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨j, hj⟩
    · simp at hne
  · rw [hrow.map_eq]
    exact measure_exists_le_seqBlockProd_le (ν a) hV hνV (c t)

end Learning.IsAlgEnvSeq

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α] [StandardBorelSpace α]
  {m𝓧 : MeasurableSpace 𝓧}

/-- **The bipolar rate is attained within any factor** [EVR26, Note 47, Corollary 3, part 1].
Let `κ` be a bandit with at least two arms, countably many and forming a standard Borel space, `Λ`
a set of bandits and `d` the bipolar rate of the law `κ a` of the arm `a` against its laws `ν a`
under the bandits `ν ∈ Λ`. For every real `c` with `1 < c d`, there is an algorithm that pulls `a`
at most `c log n` times in expectation at `κ` for every large `n`, and a constant `C` such that at
every `ν ∈ Λ` and for every `n` it pulls the other arms at most `C` times in expectation before
round `n`. -/
theorem exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le [Nontrivial α]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ] {Λ : Set (Kernel α 𝓧)} (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (a : α) {c : ℝ} (hc : 1 < (c : EReal) * bipolarRate (κ a) ((fun ν ↦ ν a) '' Λ)) :
    ∃ alg : Algorithm Unit α 𝓧,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      ∃ C, ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν], ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C := by
  -- Step 1: a real `L > 0` below the rate with `1 < c L`, and an exponent `1 < q < c L`
  obtain ⟨L, hL0, hcL', hLd⟩ := EReal.exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul
    (bipolarRate_nonneg _ (Set.forall_mem_image.2 fun ν hν ↦ haveI := hΛ ν hν; prob_le_one)) hc
  have hc0 : 0 < c := by nlinarith
  set q := (1 + c * L) / 2 with hq
  have hq1 : 1 < q := by linarith
  have hqL : q < c * L := by linarith
  -- Step 2: a bet `exp v` on blocks of `m` observations, with `m L < ∫ v` under `κ a`
  obtain ⟨m, hm, v, hv, ⟨C₀, hvC₀⟩, hvP, hmv⟩ := exists_bounded_bet (κ a) hLd
  set C := max C₀ 0
  have hvC (x : Fin m → 𝓧) : v x ≤ C := (hvC₀ x).trans (le_max_left _ _)
  set μ := ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ κ a
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hμ : 0 < μ := (mul_pos hm0 hL0).trans hmv
  -- Step 3: the algorithm, with the levels `(t + 1) ^ q`
  obtain ⟨b, hab⟩ := exists_ne a
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (κ a)
  have hV : Measurable fun x ↦ ENNReal.ofReal (exp (v x)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp hv)
  set ct : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((t + 1 : ℝ) ^ q)
  have hct : Monotone ct := fun s t hst ↦ ENNReal.ofReal_le_ofReal
    (rpow_le_rpow (by positivity) (by gcongr) (by linarith))
  refine ⟨blockBetAlgorithm a b x₀ hV ct, ?_, ∑' t : ℕ, ((t + 1 : ℝ) ^ q)⁻¹,
    fun ν hν _ n ↦ ?_⟩
  · -- Step 4: at `κ`, `E[N_a(n)] ≤ m (q log (n + 1) + C) / μ`, with `m q / μ < c`
    set r := m / μ
    have hrq : r * q < c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hμ]
      calc m * q < m * (c * L) := mul_lt_mul_of_pos_left hqL hm0
        _ = c * (m * L) := by ring
        _ < c * μ := mul_lt_mul_of_pos_left hmv hc0
    have hlog := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (sub_pos.2 hrq)).eventually_ge_atTop (r * q * log 2 + r * C)
    filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_apply] at hn
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    have hb : ENNReal.log (ct n) = (q * log (n + 1) : ℝ) := by
      rw [ENNReal.log_ofReal_of_pos (by positivity), log_rpow (by positivity)]
    have hle := ((IT.isAlgEnvSeq_trajMeasure (blockBetAlgorithm a b x₀ hV ct)
      (Environment.bandit κ)).lintegral_pullCount_blockBetAlgorithm_le hm hab.symm hct n).trans
      (mul_le_mul_of_nonneg_left
        (lintegral_hittingAfter_seqBlockProd_le (κ a) hv hvC hμ hb) zero_le)
    rw [lintegral_pullCount_eq_ofReal_integral IT.measurable_action, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm0.le
        (div_nonneg (add_nonneg (mul_nonneg (by linarith) (log_nonneg (by linarith)))
        (le_max_right _ _)) hμ.le))] at hle
    have hlog2 : log (n + 1) ≤ log n + log 2 := by
      rw [← log_mul hn0.ne' two_ne_zero]
      exact log_le_log (by positivity) (by linarith)
    calc _ ≤ m * ((q * log (n + 1) + C) / μ) := hle
      _ = r * q * log (n + 1) + r * C := by ring
      _ ≤ r * q * (log n + log 2) + r * C := by gcongr
      _ ≤ c * log n := by nlinarith
  · -- Step 5: at `ν ∈ Λ`, round `t` plays another arm with probability at most `(t + 1) ^ (-q)`
    have hνV := hvP (ν a) ⟨ν, hν, rfl⟩ inferInstance
    have hsum : Summable fun t : ℕ ↦ ((t + 1 : ℝ) ^ q)⁻¹ := by
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq1)
    rw [integral_sub (integrable_const _) (integrable_pullCount IT.measurable_action a n)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← sum_probReal_preimage_compl_eq_sub_integral_pullCount IT.measurable_action]
    refine (sum_le_sum fun t _ ↦ ?_).trans (hsum.sum_le_tsum _ fun t _ ↦ by positivity)
    have ht := (IT.isAlgEnvSeq_trajMeasure (blockBetAlgorithm a b x₀ hV ct)
      (Environment.bandit ν)).measure_action_preimage_compl_blockBetAlgorithm_le hνV t
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)] at ht
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ht

end LMLExplore.Bandits
