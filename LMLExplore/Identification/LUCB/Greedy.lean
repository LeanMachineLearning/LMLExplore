/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.LUCB.Basic
public import LeanMachineLearning.SequentialLearning.Deterministic
import LMLExplore.SequentialLearning.FiniteActions

/-!
# LUCB1: the greedy sampling rule of LUCB

LUCB [KTAS12] stops when the upper confidence bound of every arm of `Low` is less than the lower
confidence bound of every arm of `High` plus the tolerance `ε`, where `High` is the set of the `m`
arms with the largest empirical means and `Low` the other arms (`LUCB.StopRule`). Its greedy
sampling rule pulls the two arms that are the closest to violating this rule: the arm `h*` of
`High` with the smallest lower bound and the arm `l*` of `Low` with the largest upper bound.
The sampling rule is defined here for all confidence bounds, as the stopping rule is. LUCB1
[KTAS12, Section 3.3] is LUCB with this sampling rule and the confidence bounds `μ̂_a ∓ β(N_a, n)`,
where `N_a` and `μ̂_a` are the number of pulls and the empirical mean of the arm `a` after `n`
rounds.

Here an algorithm pulls one arm per round. The greedy sampling rule first pulls each arm once, in
the rounds `0, …, K - 1`. Then the rounds go by pairs: the round `K + 2 r` pulls the arm `h*` and
the round `K + 2 r + 1` the arm `l*` of the history of the first `K + 2 r` rounds. These pairs of
rounds are the rounds of LUCB1 in [KTAS12] that follow its initialization, each of which pulls two
arms.

The analysis of the sample complexity of LUCB1 [KTAS12, Section 3.3] rests on the following
deterministic facts, for a tolerance `ε ≥ 0`. Fix a set `t` of `m` arms (the `m` arms with the
largest means, in [KTAS12]) and a level `c` (between the `m`-th and the `(m + 1)`-th largest means,
in [KTAS12]). An arm *crosses* `c` if it is in `t` and its upper bound is less than `c`, or outside
`t` and its lower bound is more than `c`. An arm is *needy* (`LUCB.IsNeedy`) if its confidence
interval contains `c` and has width at least `ε`. If `0 < m < K`, no arm crosses `c` and the lower
bound of `h*` plus `ε` is at most the upper bound of `l*`, so that LUCB does not stop, then `h*` or
`l*` is needy [KTAS12, Lemma 2]. Since LUCB1 pulls both, each pair of rounds in which LUCB does not
stop pulls a needy arm, unless an arm crosses `c`. An arm `b` can be pulled at most `U b` times with
fewer than `U b` previous pulls. Hence, over more than `∑ b, U b` pairs of rounds in which no arm
crosses `c` and every needy arm `b` has fewer than `U b` pulls, LUCB stops [KTAS12, proof of
Lemma 5]. The counting part of this argument holds for all confidence bounds
(`LUCB.exists_stopRule_of_forall_pullCount_lt`). The file
`LMLExplore/Identification/LUCB/SampleComplexity.lean` bounds the probabilities of these two kinds
of events for the exploration rate of [KTAS12], and the expected stopping time of LUCB1.

## Main definitions

In the namespace `LMLExplore.Identification.LUCB`:

* `highArm lcb m n h`, `lowArm ucb m n h`: the arms `h*` and `l*` after `n` rounds with history `h`,
  for the confidence bounds `lcb` and `ucb`.
* `IsNeedy β ε c n h b`: the arm `b` is needy for the level `c` and the tolerance `ε`, with the
  confidence bounds `μ̂_a ∓ β(N_a, n)`.
* `greedyArm lcb ucb m n h`: the arm pulled by the greedy sampling rule after `n` rounds with
  history `h`.
* `greedyAlgorithm lcb ucb hlcb hucb m`: the greedy sampling rule, as a deterministic algorithm.

In the namespace `LMLExplore.Identification`:

* `lucb1 β ε m`: LUCB1, as an identification algorithm.

## Main statements

* `LUCB.stopRule_iff_ucb_lowArm_lt`: for `0 < m < K`, the stopping rule of LUCB holds iff every arm
  has been pulled and `U_{l*} < L_{h*} + ε`.
* `LUCB.lcb_highArm_le_or_lcb_lowArm_le`, `LUCB.le_ucb_highArm_or_le_ucb_lowArm`: for all
  confidence bounds and `0 < m < K` (`m < K` for the first one), if the lower bounds of all arms but
  `m` are at most `c`, so is that of `h*` or `l*`, and if the upper bounds of `m` arms are at least
  `c`, so is that of `h*` or `l*`.
* `LUCB.lcb_highArm_add_le_of_not_stopRule`: for all confidence bounds and `m ≤ K`, along a sequence
  of arms chosen by the greedy sampling rule, if the stopping rule of LUCB does not hold at the
  start of a pair of rounds, then `0 < m < K` and `L_{h*} + ε ≤ U_{l*}`.
* `LUCB.isNeedy_highArm_or_isNeedy_lowArm`: [KTAS12, Lemma 2] for `ε ≥ 0` and `0 < m < K`, if no arm
  crosses `c` and `L_{h*} + ε ≤ U_{l*}`, then `h*` or `l*` is needy.
* `LUCB.exists_stopRule_of_forall_pullCount_lt`: for all confidence bounds and `m ≤ K`, along a
  sequence of arms chosen by the greedy sampling rule, if on more than `∑ b, U b` pairs of rounds
  `h*` or `l*` is an arm `b` with fewer than `U b` pulls whenever the stopping rule of LUCB does not
  hold, then the stopping rule holds at the start of one of them.
* `LUCB.exists_stopRule_of_forall`: [KTAS12, proof of Lemma 5] for `ε ≥ 0`, along a sequence of arms
  chosen by LUCB1, if on more than `∑ b, U b` pairs of rounds no arm crosses `c` and every needy arm
  `b` has fewer than `U b` pulls, then the stopping rule of LUCB holds at the start of one of them.
* `measure_le_stoppingTime_lucb1_le`: [KTAS12, proof of Lemma 5] for `ε ≥ 0`, along every sequence
  of the sampling rule of LUCB1, the probability that LUCB1 has not stopped before round `K + 2 r₁`
  (`K + 2 r₁ ≤ τ` for its stopping time `τ`) is at most the probability that, at the start of some
  pair of rounds `K + 2 r`, `r₀ ≤ r < r₁`, an arm crosses `c` or an arm `b` with at least `U b`
  pulls is needy, when `∑ b, U b < r₁ - r₀`.

## Implementation notes

The tolerance `ε` enters the stopping rule through the strict inequality `U_{l*} < L_{h*} + ε`, so
that LUCB does not stop when `L_{h*} + ε ≤ U_{l*}`. Accordingly, an arm is needy here when
`ε ≤ 2 β(N_b, n)`, where [KTAS12] asks for `ε < 2 β(N_b, n)`. The exploration rate `β(u, n)` is a
function of the number of pulls `u` and of the number of rounds `n` played, while the rate
`β(u, t) = √(log (5 K t⁴ / (4 δ)) / (2 u))` of [KTAS12] is a function of the round `t` of LUCB1 in
[KTAS12], in which a pair of our rounds counts as one round.

## References

* [KTAS12] S. Kalyanakrishnan, A. Tewari, P. Auer and P. Stone, *PAC subset selection in
  stochastic multi-armed bandits*, ICML 2012, Sections 3.2 and 3.3, Lemma 2 and Lemma 5.
-/

public section

open MeasureTheory Learning Finset

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

namespace LUCB

/-! ### The arms `h*` and `l*` -/

section Arms

variable (lcb ucb : (n : ℕ) → Hist Unit α ℝ n → α → ℝ) (m : ℕ)

/-- The arm `h*` of LUCB1 [KTAS12, Section 3.2], for the lower confidence bounds `lcb`, after `n`
rounds with history `h`: among the `m` arms with the largest empirical means, the arm with the
smallest lower confidence bound (an arbitrary arm if `m = 0`). -/
noncomputable def highArm (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  argminOfReal (topArms (empMean' n h) m) (lcb n h)

lemma highArm_def (n : ℕ) (h : Hist Unit α ℝ n) :
    highArm lcb m n h = argminOfReal (topArms (empMean' n h) m) (lcb n h) := (rfl)

/-- The arm `l*` of LUCB1 [KTAS12, Section 3.2], for the upper confidence bounds `ucb`, after `n`
rounds with history `h`: among the arms outside the `m` arms with the largest empirical means, the
arm with the largest upper confidence bound (an arbitrary arm if every arm is among these `m` arms,
as for `m = K`). -/
noncomputable def lowArm (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  argmax fun a ↦ if a ∈ topArms (empMean' n h) m then (⊥ : EReal) else ucb n h a

lemma lowArm_def (n : ℕ) (h : Hist Unit α ℝ n) :
    lowArm ucb m n h =
      argmax fun a ↦ if a ∈ topArms (empMean' n h) m then (⊥ : EReal) else ucb n h a :=
  (rfl)

variable {lcb ucb m} {n : ℕ} {h : Hist Unit α ℝ n}

/-- For `0 < m ≤ K`, the arm `h*` is one of the `m` arms with the largest empirical means. -/
lemma highArm_mem_topArms (hm : m ≠ 0) (hmK : m ≤ Fintype.card α) :
    highArm lcb m n h ∈ topArms (empMean' n h) m := by
  rw [highArm_def]
  refine argminOfReal_mem ?_ _
  rw [← card_pos, card_topArms _ hmK]
  omega

/-- The arm `h*` has the smallest lower bound among the `m` arms with the largest empirical
means. -/
lemma lcb_highArm_le {b : α} (hb : b ∈ topArms (empMean' n h) m) :
    lcb n h (highArm lcb m n h) ≤ lcb n h b := by
  rw [highArm_def]
  exact le_of_argminOfReal_mem (argminOfReal_mem ⟨b, hb⟩ _) hb

/-- For `m < K`, the arm `l*` is not one of the `m` arms with the largest empirical means. -/
lemma lowArm_notMem_topArms (hmK : m < Fintype.card α) :
    lowArm ucb m n h ∉ topArms (empMean' n h) m := by
  obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card (s := topArms (empMean' n h) m)
    (t := univ) (by rwa [card_topArms _ hmK.le, card_univ])
  rw [lowArm_def]
  exact (argmax_notMem_and_le hb).1

/-- The arm `l*` has the largest upper bound among the arms outside the `m` arms with the largest
empirical means. -/
lemma ucb_le_ucb_lowArm {b : α} (hb : b ∉ topArms (empMean' n h) m) :
    ucb n h b ≤ ucb n h (lowArm ucb m n h) := by
  rw [lowArm_def]
  exact (argmax_notMem_and_le hb).2

/-- For `0 < m < K`, the arms `h*` and `l*` are distinct. -/
lemma highArm_ne_lowArm (hm : m ≠ 0) (hmK : m < Fintype.card α) :
    highArm lcb m n h ≠ lowArm ucb m n h := fun heq ↦
  lowArm_notMem_topArms hmK (heq ▸ highArm_mem_topArms hm hmK.le)

/-- For `0 < m < K`, the empirical mean of `l*` is at most that of `h*`. -/
lemma empMean'_lowArm_le_empMean'_highArm (hm : m ≠ 0) (hmK : m < Fintype.card α) :
    empMean' n h (lowArm ucb m n h) ≤ empMean' n h (highArm lcb m n h) :=
  le_of_mem_topArms_of_notMem_topArms _ (highArm_mem_topArms hm hmK.le)
    (lowArm_notMem_topArms hmK)

/-- For `0 < m < K`, the stopping rule of LUCB with the confidence bounds `lcb` and `ucb` holds iff
every arm has been pulled and the upper bound of `l*` is less than the lower bound of `h*` plus `ε`:
the arms `h*` and `l*` decide the stopping rule. -/
lemma stopRule_iff_ucb_lowArm_lt {ε : ℝ} (hm : m ≠ 0) (hmK : m < Fintype.card α) :
    StopRule lcb ucb ε m n h ↔ (∀ a, pullCount' n h a ≠ 0) ∧
      ucb n h (lowArm ucb m n h) < lcb n h (highArm lcb m n h) + ε := by
  rw [stopRule_iff]
  refine and_congr_right fun _ ↦ ⟨fun hs ↦ hs _ (highArm_mem_topArms hm hmK.le) _
    (lowArm_notMem_topArms hmK), fun hlt a ha b hb ↦ ?_⟩
  calc ucb n h b ≤ ucb n h (lowArm ucb m n h) := ucb_le_ucb_lowArm hb
  _ < lcb n h (highArm lcb m n h) + ε := hlt
  _ ≤ lcb n h a + ε := by grw [lcb_highArm_le (lcb := lcb) ha]

/-- If every arm outside a set `t` of `m < K` arms has lower bound at most `c`, then `h*` or `l*`
has lower bound at most `c`. -/
lemma lcb_highArm_le_or_lcb_lowArm_le (hmK : m < Fintype.card α)
    {t : Finset α} (ht : #t = m) {c : ℝ} (hcross : ∀ a ∉ t, lcb n h a ≤ c) :
    lcb n h (highArm lcb m n h) ≤ c ∨ lcb n h (lowArm ucb m n h) ≤ c := by
  by_contra! hlt
  -- Otherwise `l*` and the `m` arms with the largest empirical means, whose lower bounds are at
  -- least that of `h*`, would be `m + 1` arms with lower bound above `c`, hence in `t`.
  have hsub : insert (lowArm ucb m n h) (topArms (empMean' n h) m) ⊆ t := by
    intro a ha
    by_contra hat
    have hle := hcross a hat
    rcases mem_insert.1 ha with rfl | ha
    · linarith [hlt.2]
    · linarith [hlt.1, lcb_highArm_le (lcb := lcb) ha]
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (lowArm_notMem_topArms hmK), card_topArms _ hmK.le, ht] at hcard
  omega

/-- If every arm of a set `t` of `m` arms, `0 < m < K`, has upper bound at least `c`, then `h*` or
`l*` has upper bound at least `c`. -/
lemma le_ucb_highArm_or_le_ucb_lowArm (hm : m ≠ 0)
    (hmK : m < Fintype.card α) {t : Finset α} (ht : #t = m) {c : ℝ}
    (hcross : ∀ a ∈ t, c ≤ ucb n h a) :
    c ≤ ucb n h (highArm lcb m n h) ∨ c ≤ ucb n h (lowArm ucb m n h) := by
  by_contra! hlt
  -- Otherwise `h*` and the `K - m` arms outside the `m` arms with the largest empirical means,
  -- whose upper bounds are at most that of `l*`, would be `K - m + 1` arms with upper bound below
  -- `c`, hence outside `t`.
  have hsub : insert (highArm lcb m n h) (topArms (empMean' n h) m)ᶜ ⊆ tᶜ := by
    intro a ha
    rw [mem_compl]
    intro hat
    have hle := hcross a hat
    rcases mem_insert.1 ha with rfl | ha
    · linarith [hlt.1]
    · linarith [hlt.2, ucb_le_ucb_lowArm (ucb := ucb) (mem_compl.1 ha)]
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by rw [mem_compl, not_not]; exact highArm_mem_topArms hm hmK.le),
    card_compl, card_compl, card_topArms _ hmK.le, ht] at hcard
  omega

variable [MeasurableSpace α] [MeasurableSingletonClass α]

variable (m) in
lemma measurable_highArm (hlcb : ∀ a, Measurable fun h ↦ lcb n h a) :
    Measurable fun h : Hist Unit α ℝ n ↦ highArm lcb m n h := by
  simp only [highArm_def]
  exact measurable_argminOfReal.comp
    ((measurable_topArms_empMean' n m).prodMk (Measurable.of_eval hlcb))

variable (m) in
lemma measurable_lowArm (hucb : ∀ a, Measurable fun h ↦ ucb n h a) :
    Measurable fun h : Hist Unit α ℝ n ↦ lowArm ucb m n h := by
  simp only [lowArm_def]
  exact measurable_argmax_ite_mem.comp
    ((measurable_topArms_empMean' n m).prodMk (Measurable.of_eval hucb))

end Arms

/-! ### Needy arms -/

section Needy

/-- The arm `b` is *needy* after `n` rounds with history `h` [KTAS12, Section 3.2], for the
exploration rate `β`, the tolerance `ε` and the level `c`: its confidence interval
`[μ̂_b - β(N_b, n), μ̂_b + β(N_b, n)]` contains `c` and `ε ≤ 2 β(N_b, n)`. -/
def IsNeedy (β : ℕ → ℕ → ℝ) (ε c : ℝ) (n : ℕ) (h : Hist Unit α ℝ n) (b : α) : Prop :=
  lowerBound β n h b ≤ c ∧ c ≤ upperBound β n h b ∧ ε ≤ 2 * β (pullCount' n h b) n

variable {β : ℕ → ℕ → ℝ} {m : ℕ} {ε c : ℝ} {n : ℕ} {h : Hist Unit α ℝ n}

omit [Fintype α] [Nonempty α] in
lemma isNeedy_iff {b : α} : IsNeedy β ε c n h b ↔
    lowerBound β n h b ≤ c ∧ c ≤ upperBound β n h b ∧ ε ≤ 2 * β (pullCount' n h b) n :=
  Iff.rfl

omit [Fintype α] [Nonempty α] in
variable [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurableSet_isNeedy (β : ℕ → ℕ → ℝ) (ε c : ℝ) (n : ℕ) (b : α) :
    MeasurableSet {h : Hist Unit α ℝ n | IsNeedy β ε c n h b} := by
  simp_rw [isNeedy_iff]
  exact (measurableSet_le (measurable_lowerBound β n b) measurable_const).inter
    ((measurableSet_le measurable_const (measurable_upperBound β n b)).inter
      (measurableSet_le measurable_const (measurable_const.mul
        ((measurable_of_countable fun u ↦ β u n).comp (measurable_pullCount' n b)))))

/-- **A needy arm among `h*` and `l*`** [KTAS12, Lemma 2]. Let `ε ≥ 0`, `0 < m < K`, let `t` be a
set of `m` arms and `c` a real number. After `n` rounds with history `h`, suppose that no arm
crosses `c`: every arm of `t` has upper bound at least `c` and every arm outside `t` has lower bound
at most `c`. If the lower bound of `h*` plus `ε` is at most the upper bound of `l*`, so that LUCB
does not stop, then `h*` or `l*` is needy. -/
theorem isNeedy_highArm_or_isNeedy_lowArm (hε : 0 ≤ ε) (hm : m ≠ 0)
    (hmK : m < Fintype.card α) {t : Finset α} (ht : #t = m)
    (hcross : ∀ a, (a ∈ t → c ≤ upperBound β n h a) ∧ (a ∉ t → lowerBound β n h a ≤ c))
    (hterm : lowerBound β n h (highArm (lowerBound β) m n h) + ε ≤
      upperBound β n h (lowArm (upperBound β) m n h)) :
    IsNeedy β ε c n h (highArm (lowerBound β) m n h) ∨
      IsNeedy β ε c n h (lowArm (upperBound β) m n h) := by
  set i := highArm (lowerBound β) m n h
  set j := lowArm (upperBound β) m n h
  have hp : empMean' n h j ≤ empMean' n h i := empMean'_lowArm_le_empMean'_highArm hm hmK
  have hli := lowerBound_def β n h i
  have hui := upperBound_def β n h i
  have hlj := lowerBound_def β n h j
  have huj := upperBound_def β n h j
  -- `h*` and `l*` are not both above `c`, nor both below `c`.
  have hAA : lowerBound β n h i ≤ c ∨ lowerBound β n h j ≤ c :=
    lcb_highArm_le_or_lcb_lowArm_le hmK ht fun a ha ↦ (hcross a).2 ha
  have hBB : c ≤ upperBound β n h i ∨ c ≤ upperBound β n h j :=
    le_ucb_highArm_or_le_ucb_lowArm hm hmK ht fun a ha ↦ (hcross a).1 ha
  -- The other cases follow from the positions of the bounds of `h*` and `l*` with respect to `c`.
  rw [isNeedy_iff, isNeedy_iff]
  rcases le_or_gt (lowerBound β n h i) c with hi1 | hi1 <;>
    rcases le_or_gt c (upperBound β n h i) with hi2 | hi2 <;>
    rcases le_or_gt (lowerBound β n h j) c with hj1 | hj1 <;>
    rcases le_or_gt c (upperBound β n h j) with hj2 | hj2 <;>
    first
    | (exfalso; rcases hAA with h' | h' <;> linarith)
    | (exfalso; rcases hBB with h' | h' <;> linarith)
    | exact Or.inl ⟨hi1, hi2, by linarith⟩
    | exact Or.inr ⟨hj1, hj2, by linarith⟩
    | (by_cases hb : ε ≤ 2 * β (pullCount' n h i) n
       · exact Or.inl ⟨hi1, hi2, hb⟩
       · exact Or.inr ⟨hj1, hj2, by linarith⟩)

end Needy

/-! ### The greedy sampling rule -/

section Sampling

variable (lcb ucb : (n : ℕ) → Hist Unit α ℝ n → α → ℝ) (m : ℕ)

/-- The arm pulled by the greedy sampling rule of LUCB1 [KTAS12, Section 3.2], for the confidence
bounds `lcb` and `ucb`, after `n` rounds with history `h`. The first `K` rounds pull each arm once,
in the order of `Fintype.equivFin α`. Then the rounds go by pairs: the round `K + 2 r` pulls the arm
`h*` and the round `K + 2 r + 1` the arm `l*` of the history of the first `K + 2 r` rounds. -/
noncomputable def greedyArm (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  if hn : n < Fintype.card α then (Fintype.equivFin α).symm ⟨n, hn⟩
  else if Even (n - Fintype.card α) then highArm lcb m n h
  else lowArm ucb m (n - 1) fun i ↦ h (Fin.castLE (Nat.sub_le n 1) i)

variable {lcb ucb m}

/-- The round `n < K` of the greedy sampling rule pulls the arm of index `n` in
`Fintype.equivFin α`. -/
lemma greedyArm_of_lt {n : ℕ} (h : Hist Unit α ℝ n) (hn : n < Fintype.card α) :
    greedyArm lcb ucb m n h = (Fintype.equivFin α).symm ⟨n, hn⟩ := by
  simp only [greedyArm, hn, ↓reduceDIte]

/-- The round `K + 2 r` of the greedy sampling rule pulls the arm `h*`. -/
lemma greedyArm_card_add_two_mul (r : ℕ) (h : Hist Unit α ℝ (Fintype.card α + 2 * r)) :
    greedyArm lcb ucb m (Fintype.card α + 2 * r) h =
      highArm lcb m (Fintype.card α + 2 * r) h := by
  have hn : ¬ Fintype.card α + 2 * r < Fintype.card α := by omega
  have he : Even (Fintype.card α + 2 * r - Fintype.card α) := by
    rw [Nat.add_sub_cancel_left]
    exact even_two_mul r
  simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]

/-- The round `K + 2 r + 1` of the greedy sampling rule pulls the arm `l*` of the history of the
first `K + 2 r` rounds. -/
lemma greedyArm_card_add_two_mul_add_one (r : ℕ)
    (h : Hist Unit α ℝ (Fintype.card α + 2 * r + 1)) :
    greedyArm lcb ucb m (Fintype.card α + 2 * r + 1) h =
      lowArm ucb m (Fintype.card α + 2 * r) fun i ↦ h (Fin.castLE (Nat.le_succ _) i) := by
  have hn : ¬ Fintype.card α + 2 * r + 1 < Fintype.card α := by omega
  have he : ¬ Even (Fintype.card α + 2 * r + 1 - Fintype.card α) := by
    rw [add_assoc, Nat.add_sub_cancel_left]
    exact Nat.not_even_two_mul_add_one r
  simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]
  -- `Fintype.card α + 2 * r + 1 - 1` reduces to `Fintype.card α + 2 * r`.
  rfl

variable [MeasurableSpace α] [MeasurableSingletonClass α]

variable (m) in
lemma measurable_greedyArm (hlcb : ∀ n a, Measurable fun h ↦ lcb n h a)
    (hucb : ∀ n a, Measurable fun h ↦ ucb n h a) (n : ℕ) :
    Measurable fun h : Hist Unit α ℝ n ↦ greedyArm lcb ucb m n h := by
  by_cases hn : n < Fintype.card α
  · simp only [greedyArm, hn, ↓reduceDIte]
    exact measurable_const
  by_cases he : Even (n - Fintype.card α)
  · simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]
    exact measurable_highArm m (hlcb n)
  · simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]
    exact (measurable_lowArm m (hucb (n - 1))).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply _)

/-- **The greedy sampling rule of LUCB** [KTAS12, Section 3.2], for the confidence bounds `lcb` and
`ucb`: the deterministic algorithm that pulls `greedyArm lcb ucb m n h` after `n` rounds with
history `h`. -/
noncomputable def greedyAlgorithm (lcb ucb : (n : ℕ) → Hist Unit α ℝ n → α → ℝ)
    (hlcb : ∀ n a, Measurable fun h ↦ lcb n h a) (hucb : ∀ n a, Measurable fun h ↦ ucb n h a)
    (m : ℕ) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ greedyArm lcb ucb m n x.1)
    fun n ↦ (measurable_greedyArm m hlcb hucb n).comp measurable_fst

lemma greedyAlgorithm_def (lcb ucb : (n : ℕ) → Hist Unit α ℝ n → α → ℝ)
    (hlcb : ∀ n a, Measurable fun h ↦ lcb n h a) (hucb : ∀ n a, Measurable fun h ↦ ucb n h a)
    (m : ℕ) : greedyAlgorithm lcb ucb hlcb hucb m =
    Algorithm.deterministic (fun n x ↦ greedyArm lcb ucb m n x.1)
      fun n ↦ (measurable_greedyArm m hlcb hucb n).comp measurable_fst := (rfl)

end Sampling

/-! ### Sequences of arms chosen by the greedy sampling rule -/

section Sequence

variable {lcb ucb : (n : ℕ) → Hist Unit α ℝ n → α → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ} {ε c : ℝ}
  {Ω : Type*} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- Along an algorithm-environment sequence of the greedy sampling rule, almost surely, every round
`n` pulls the arm `greedyArm lcb ucb m n` of the history of the first `n` rounds. -/
lemma action_ae_all_eq_greedyArm [MeasurableSpace α] [MeasurableSingletonClass α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {env : Environment Unit α ℝ}
    {hlcb : ∀ n a, Measurable fun h ↦ lcb n h a} {hucb : ∀ n a, Measurable fun h ↦ ucb n h a}
    (hseq : IsAlgEnvSeq O X Y (greedyAlgorithm lcb ucb hlcb hucb m) env P) :
    ∀ᵐ ω ∂P, ∀ n, X n ω = greedyArm lcb ucb m n (history O X Y n ω) := by
  rw [greedyAlgorithm_def] at hseq
  exact hseq.action_ae_all_eq_deterministic

/-- Along a sequence of arms chosen by the greedy sampling rule, every arm has been pulled after `K`
rounds. -/
lemma pullCount_ne_zero_of_card_le
    (hX : ∀ n, X n ω = greedyArm lcb ucb m n (history O X Y n ω)) {n : ℕ}
    (hn : Fintype.card α ≤ n) (a : α) : pullCount X a n ω ≠ 0 := by
  intro h0
  refine pullCount_eq_zero_iff.1 h0 _ ((Fintype.equivFin α a).isLt.trans_le hn) ?_
  rw [hX, greedyArm_of_lt _ (Fintype.equivFin α a).isLt, Fin.eta, Equiv.symm_apply_apply]

/-- Along a sequence of arms chosen by the greedy sampling rule, the round `K + 2 r` pulls the arm
`h*`. -/
lemma action_card_add_two_mul (hX : ∀ n, X n ω = greedyArm lcb ucb m n (history O X Y n ω))
    (r : ℕ) : X (Fintype.card α + 2 * r) ω =
      highArm lcb m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω) := by
  rw [hX, greedyArm_card_add_two_mul]

/-- Along a sequence of arms chosen by the greedy sampling rule, the round `K + 2 r + 1` pulls the
arm `l*` of the history of the first `K + 2 r` rounds. -/
lemma action_card_add_two_mul_add_one
    (hX : ∀ n, X n ω = greedyArm lcb ucb m n (history O X Y n ω)) (r : ℕ) :
    X (Fintype.card α + 2 * r + 1) ω =
      lowArm ucb m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω) := by
  rw [hX, greedyArm_card_add_two_mul_add_one,
    history_eq_comp_history (Nat.le_succ (Fintype.card α + 2 * r)), Function.comp_apply]

/-- Along a sequence of arms chosen by the greedy sampling rule with `m ≤ K`, if the stopping rule
of LUCB does not hold at the start `K + 2 r` of a pair of rounds, then `0 < m < K` and the lower
bound of `h*` plus `ε` is at most the upper bound of `l*`. -/
lemma lcb_highArm_add_le_of_not_stopRule
    (hX : ∀ n, X n ω = greedyArm lcb ucb m n (history O X Y n ω)) (hmK : m ≤ Fintype.card α)
    {r : ℕ} (hstop : ¬ StopRule lcb ucb ε m (Fintype.card α + 2 * r)
      (history O X Y (Fintype.card α + 2 * r) ω)) :
    m ≠ 0 ∧ m < Fintype.card α ∧
      lcb (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω)
          (highArm lcb m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω)) + ε ≤
        ucb (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω)
          (lowArm ucb m (Fintype.card α + 2 * r)
            (history O X Y (Fintype.card α + 2 * r) ω)) := by
  have hpull (a : α) : pullCount' (Fintype.card α + 2 * r)
      (history O X Y (Fintype.card α + 2 * r) ω) a ≠ 0 := by
    rw [← pullCount_eq_pullCount']
    exact pullCount_ne_zero_of_card_le hX (by omega) a
  -- For `m = 0` or `m = K`, the stopping rule holds as soon as every arm has been pulled.
  have hm : m ≠ 0 := by
    rintro rfl
    exact hstop ((stopRule_iff _ _ _ _).2 ⟨hpull, by simp⟩)
  have hmK : m < Fintype.card α := by
    refine hmK.lt_of_ne fun hmK' ↦ hstop ((stopRule_iff _ _ _ _).2 ⟨hpull, fun a _ b hb ↦ ?_⟩)
    rw [eq_univ_of_card _ ((card_topArms _ hmK).trans hmK')] at hb
    exact absurd (mem_univ b) hb
  rw [stopRule_iff_ucb_lowArm_lt hm hmK, not_and, not_lt] at hstop
  exact ⟨hm, hmK, hstop hpull⟩

/-- **A pair of rounds of the greedy sampling rule pulls `h*` and `l*`.** Let `0 < m < K`. Along a
sequence of arms chosen by the greedy sampling rule, if `b` is the arm `h*` or `l*` at the start
`K + 2 r` of a pair of rounds, then one of the rounds `K + 2 r`, `K + 2 r + 1` pulls `b`, and the
number of pulls of `b` before this round is its number of pulls at the start of the pair. -/
lemma exists_mem_Ico_action_eq (hX : ∀ n, X n ω = greedyArm lcb ucb m n (history O X Y n ω))
    (hm : m ≠ 0) (hmK : m < Fintype.card α) {r : ℕ} {b : α}
    (hb : b = highArm lcb m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω) ∨
      b = lowArm ucb m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω)) :
    ∃ s ∈ Ico (Fintype.card α + 2 * r) (Fintype.card α + 2 * r + 2), X s ω = b ∧
      pullCount X b s ω = pullCount X b (Fintype.card α + 2 * r) ω := by
  rcases hb with rfl | rfl
  · -- The round `K + 2 r` pulls the arm `h*`.
    exact ⟨Fintype.card α + 2 * r, by simp, action_card_add_two_mul hX r, rfl⟩
  · -- The round `K + 2 r + 1` pulls the arm `l*`, not pulled in the round `K + 2 r`.
    refine ⟨Fintype.card α + 2 * r + 1, by simp, action_card_add_two_mul_add_one hX r,
      pullCount_eq_pullCount_of_action_ne ?_⟩
    rw [action_card_add_two_mul hX r]
    exact highArm_ne_lowArm hm hmK

/-- **LUCB with the greedy sampling rule stops after enough pulls of arms with few pulls.** Let
`m ≤ K` and `U : α → ℕ`. Along a sequence of arms chosen by the greedy sampling rule, for all
confidence bounds, consider more than `∑ b, U b` pairs of rounds `K + 2 r`, `K + 2 r + 1`,
`r₀ ≤ r < r₁`. Suppose that at the start `K + 2 r` of each of them at which the stopping rule of
LUCB does not hold, `h*` or `l*` is an arm `b` that has been pulled fewer than `U b` times. Then the
stopping rule of LUCB holds at the start of one of these pairs of rounds. -/
theorem exists_stopRule_of_forall_pullCount_lt
    (hX : ∀ n, X n ω = greedyArm lcb ucb m n (history O X Y n ω)) (hmK : m ≤ Fintype.card α)
    {U : α → ℕ} {r₀ r₁ : ℕ} (hU : ∑ b, U b < r₁ - r₀)
    (hfew : ∀ r ∈ Ico r₀ r₁, ¬ StopRule lcb ucb ε m (Fintype.card α + 2 * r)
        (history O X Y (Fintype.card α + 2 * r) ω) →
      ∃ b, (b = highArm lcb m (Fintype.card α + 2 * r)
          (history O X Y (Fintype.card α + 2 * r) ω) ∨
        b = lowArm ucb m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω)) ∧
          pullCount X b (Fintype.card α + 2 * r) ω < U b) :
    ∃ r ∈ Ico r₀ r₁, StopRule lcb ucb ε m (Fintype.card α + 2 * r)
      (history O X Y (Fintype.card α + 2 * r) ω) := by
  by_contra! hstop
  -- Step 1: each pair of rounds pulls an arm with fewer previous pulls than its bound `U`.
  have key (r : ℕ) (hr : r ∈ Ico r₀ r₁) :
      ∃ s ∈ Ico (Fintype.card α + 2 * r) (Fintype.card α + 2 * r + 2),
        pullCount X (X s ω) s ω < U (X s ω) := by
    obtain ⟨hm, hmK, -⟩ := lcb_highArm_add_le_of_not_stopRule hX hmK (hstop r hr)
    obtain ⟨b, hb, hlt⟩ := hfew r hr (hstop r hr)
    obtain ⟨s, hs, rfl, hcount⟩ := exists_mem_Ico_action_eq hX hm hmK hb
    exact ⟨s, hs, hcount ▸ hlt⟩
  -- Step 2: these rounds are distinct, and at most `∑ b, U b` rounds pull such an arm.
  choose! f hf hfU using key
  have hcard := card_le_card_of_injOn f (s := Ico r₀ r₁)
    (t := {s ∈ range (Fintype.card α + 2 * r₁) | pullCount X (X s ω) s ω < U (X s ω)})
    (fun r hr ↦ by
      have hfr := mem_Ico.1 (hf r hr)
      rw [coe_filter, Set.mem_ofPred_eq, mem_range]
      exact ⟨by grind, hfU r hr⟩)
    fun r hr r' hr' heq ↦ by
      have h1 := mem_Ico.1 (hf r hr)
      have h2 := mem_Ico.1 (hf r' hr')
      omega
  have hsum := card_filter_pullCount_action_lt_le_sum (A := X) U (Fintype.card α + 2 * r₁) ω
  rw [Nat.card_Ico] at hcard
  omega

/-- **LUCB1 stops after enough rounds with good confidence bounds** [KTAS12, proof of Lemma 5].
Let `ε ≥ 0`, let `t` be a set of `m` arms, `c` a real number and `U : α → ℕ`. Along a sequence of
arms chosen by LUCB1, consider more than `∑ b, U b` pairs of rounds `K + 2 r`, `K + 2 r + 1`,
`r₀ ≤ r < r₁`. Suppose that at the start `K + 2 r` of each of them, no arm crosses `c` (every arm
of `t` has upper bound at least `c` and every arm outside `t` has lower bound at most `c`) and every
needy arm `b` has been pulled fewer than `U b` times. Then the stopping rule of LUCB holds at the
start of one of these pairs of rounds. -/
theorem exists_stopRule_of_forall
    (hX : ∀ n, X n ω = greedyArm (lowerBound β) (upperBound β) m n (history O X Y n ω))
    (hε : 0 ≤ ε) {t : Finset α} (ht : #t = m) {U : α → ℕ} {r₀ r₁ : ℕ}
    (hU : ∑ b, U b < r₁ - r₀)
    (hcross : ∀ r ∈ Ico r₀ r₁, ∀ a,
      (a ∈ t → c ≤ upperBound β (Fintype.card α + 2 * r)
        (history O X Y (Fintype.card α + 2 * r) ω) a) ∧
      (a ∉ t → lowerBound β (Fintype.card α + 2 * r)
        (history O X Y (Fintype.card α + 2 * r) ω) a ≤ c))
    (hneedy : ∀ r ∈ Ico r₀ r₁, ∀ b, IsNeedy β ε c (Fintype.card α + 2 * r)
      (history O X Y (Fintype.card α + 2 * r) ω) b →
        pullCount X b (Fintype.card α + 2 * r) ω < U b) :
    ∃ r ∈ Ico r₀ r₁, StopRule (lowerBound β) (upperBound β) ε m (Fintype.card α + 2 * r)
      (history O X Y (Fintype.card α + 2 * r) ω) := by
  have hmK : m ≤ Fintype.card α := ht ▸ card_le_univ t
  refine exists_stopRule_of_forall_pullCount_lt hX hmK hU fun r hr hstop ↦ ?_
  obtain ⟨hm, hmK, hterm⟩ := lcb_highArm_add_le_of_not_stopRule hX hmK hstop
  rcases isNeedy_highArm_or_isNeedy_lowArm hε hm hmK ht (hcross r hr) hterm with hi | hj
  · exact ⟨_, Or.inl rfl, hneedy r hr _ hi⟩
  · exact ⟨_, Or.inr rfl, hneedy r hr _ hj⟩

end Sequence

end LUCB

/-! ### LUCB1 -/

section LUCB1

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **LUCB1** [KTAS12, Section 3.3] with exploration rate `β`, tolerance `ε` and `m` arms to
select: LUCB with the confidence bounds `μ̂_a ∓ β(N_a, n)` after `n` rounds and the greedy sampling
rule `LUCB.greedyAlgorithm` for these bounds, which pulls the arms `h*` and `l*`. -/
noncomputable def lucb1 (β : ℕ → ℕ → ℝ) (ε : ℝ) (m : ℕ) : IdentAlg Unit α ℝ (Finset α) :=
  lucbOfRate (LUCB.greedyAlgorithm (lowerBound β) (upperBound β) (measurable_lowerBound β)
    (measurable_upperBound β) m) β ε m

variable (β : ℕ → ℕ → ℝ) (ε : ℝ) (m : ℕ)

lemma lucb1_def : lucb1 (α := α) β ε m =
    lucbOfRate (LUCB.greedyAlgorithm (lowerBound β) (upperBound β) (measurable_lowerBound β)
      (measurable_upperBound β) m) β ε m := (rfl)

@[simp]
lemma alg_lucb1 : (lucb1 (α := α) β ε m).alg =
    LUCB.greedyAlgorithm (lowerBound β) (upperBound β) (measurable_lowerBound β)
      (measurable_upperBound β) m := by
  rw [lucb1_def, lucbOfRate_def, alg_lucb]

@[simp]
lemma mem_stopSet_lucb1 {h : Σ n, Hist Unit α ℝ n} : h ∈ (lucb1 β ε m).stopSet ↔
    LUCB.StopRule (lowerBound β) (upperBound β) ε m h.1 h.2 := by
  rw [lucb1_def, lucbOfRate_def, mem_stopSet_lucb]

@[simp]
lemma output_lucb1 (h : Σ n, Hist Unit α ℝ n) :
    (lucb1 β ε m).output h = Measure.dirac (topArms (empMean' h.1 h.2) m) := by
  rw [lucb1_def, lucbOfRate_def, output_lucb]

/-- LUCB1 has stopped after `n` rounds if the stopping rule of LUCB holds after `n` rounds. -/
lemma stoppingTime_lucb1_le {Ω : Type*} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    {ω : Ω} {n : ℕ}
    (hn : LUCB.StopRule (lowerBound β) (upperBound β) ε m n (history O X Y n ω)) :
    (lucb1 β ε m).stoppingTime O X Y ω ≤ n :=
  IdentAlg.stoppingTime_le_of_mem_stopSet ((mem_stopSet_lucb1 β ε m).2 hn)

variable {β ε m} {c : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {env : Environment Unit α ℝ}

/-- **The probability that LUCB1 has not stopped** [KTAS12, proof of Lemma 5]. Let `ε ≥ 0`, let `t`
be a set of `m` arms, `c` a real number and `U : α → ℕ` with `∑ b, U b < r₁ - r₀`. Along every
algorithm-environment sequence of the sampling rule of LUCB1, in any environment, the probability
that LUCB1 has not stopped before round `K + 2 r₁` is at most the probability that, at the start
`K + 2 r` of some pair of rounds with `r₀ ≤ r < r₁`, some arm crosses `c` (an arm of `t` has upper
bound less than `c`, or an arm outside `t` has lower bound more than `c`) or some arm `b` that has
been pulled at least `U b` times is needy. -/
theorem measure_le_stoppingTime_lucb1_le
    (hseq : IsAlgEnvSeq O X Y (lucb1 β ε m).alg env P) (hε : 0 ≤ ε)
    {t : Finset α} (ht : #t = m) {U : α → ℕ} {r₀ r₁ : ℕ} (hU : ∑ b, U b < r₁ - r₀) :
    P {ω | ((Fintype.card α + 2 * r₁ : ℕ) : WithTop ℕ) ≤ (lucb1 β ε m).stoppingTime O X Y ω} ≤
      P {ω | ∃ r ∈ Ico r₀ r₁,
        (∃ a, a ∈ t ∧ upperBound β (Fintype.card α + 2 * r)
            (history O X Y (Fintype.card α + 2 * r) ω) a < c ∨
          a ∉ t ∧ c < lowerBound β (Fintype.card α + 2 * r)
            (history O X Y (Fintype.card α + 2 * r) ω) a) ∨
        ∃ b, U b ≤ pullCount X b (Fintype.card α + 2 * r) ω ∧
          LUCB.IsNeedy β ε c (Fintype.card α + 2 * r)
            (history O X Y (Fintype.card α + 2 * r) ω) b} := by
  rw [alg_lucb1] at hseq
  refine measure_mono_ae ?_
  filter_upwards [LUCB.action_ae_all_eq_greedyArm hseq] with ω hX hτ
  by_contra hbad
  simp only [not_exists, not_or, not_and, not_lt] at hbad
  obtain ⟨r, hr, hstop⟩ := LUCB.exists_stopRule_of_forall hX hε ht hU
    (fun r hr ↦ (hbad r hr).1)
    fun r hr b hb ↦ lt_of_not_ge fun hle ↦ (hbad r hr).2 b hle hb
  have hlt := hτ.trans (stoppingTime_lucb1_le β ε m hstop)
  have hr₁ := (mem_Ico.1 hr).2
  have hle' : Fintype.card α + 2 * r₁ ≤ Fintype.card α + 2 * r := by exact_mod_cast hlt
  omega

end LUCB1

end LMLExplore.Identification
