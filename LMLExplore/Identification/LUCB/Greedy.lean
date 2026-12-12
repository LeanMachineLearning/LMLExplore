/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.LUCB.Basic
public import LeanMachineLearning.SequentialLearning.Deterministic
public import LMLExplore.Identification.SuccessiveRejects
import LMLExplore.SequentialLearning.FiniteActions

/-!
# LUCB1: the greedy sampling rule of LUCB

LUCB [KTAS12] stops when the upper confidence bound of every arm of `Low` is less than the lower
confidence bound of every arm of `High` plus the tolerance `ε`, where `High` is the set of the `m`
arms with the largest empirical means and `Low` the other arms (`LUCB.StopRule`). Its greedy
sampling rule pulls the two arms that are the closest to violating this rule: the arm `h*` of
`High` with the smallest lower bound and the arm `l*` of `Low` with the largest upper bound.
LUCB1 [KTAS12, Section 3.3] is LUCB with this sampling rule and the confidence bounds
`μ̂_a ∓ β(N_a, n)`, where `N_a` and `μ̂_a` are the number of pulls and the empirical mean of the arm
`a` after `n` rounds.

Here an algorithm pulls one arm per round. LUCB1 first pulls each arm once, in the rounds
`0, …, K - 1`. Then the rounds go by pairs: the round `K + 2 r` pulls the arm `h*` and the round
`K + 2 r + 1` the arm `l*` of the history of the first `K + 2 r` rounds. These pairs of rounds are
the rounds of LUCB1 in [KTAS12] that follow its initialization, each of which pulls two arms.

The analysis of the sample complexity of LUCB1 [KTAS12, Section 3.3] rests on the following
deterministic facts. Fix a set `t` of `m` arms (the `m` arms with the largest means, in [KTAS12])
and a level `c` (between the `m`-th and the `(m + 1)`-th largest means, in [KTAS12]). An arm
*crosses* `c` if it is in `t` and its upper bound is less than `c`, or outside `t` and its lower
bound is more than `c`. An arm is *needy* (`LUCB.IsNeedy`) if its confidence interval contains `c`
and has width at least `ε`. If no arm crosses `c` and LUCB does not stop, then `h*` or `l*` is
needy [KTAS12, Lemma 2]. Since LUCB1 pulls both, each pair of rounds in which LUCB does not stop
pulls a needy arm, unless an arm crosses `c`. An arm `b` can be pulled at most `U b` times with
fewer than `U b` previous pulls. Hence, over more than `∑ b, U b` pairs of rounds in which no arm
crosses `c` and every needy arm `b` has fewer than `U b` pulls, LUCB stops [KTAS12, proof of
Lemma 5]. For the exploration rate of [KTAS12], the probabilities of these two kinds of events are
small (the crossing events by Hoeffding's inequality, and the needy arms with many pulls for `U b`
of order `log (1 / δ) / max(Δ_b, ε / 2)²`), which gives the expected sample complexity
`O(H^{ε/2} log (H^{ε/2} / δ))` of [KTAS12, Theorem 6].

## Main definitions

In the namespace `LMLExplore.Identification.LUCB`:

* `highArm β m n h`, `lowArm β m n h`: the arms `h*` and `l*` after `n` rounds with history `h`.
* `IsNeedy β ε c n h b`: the arm `b` is needy for the level `c` and the tolerance `ε`.
* `greedyArm β m n h`: the arm pulled by LUCB1 after `n` rounds with history `h`.
* `greedyAlgorithm β m`: the sampling rule of LUCB1, as a deterministic algorithm.

In the namespace `LMLExplore.Identification`:

* `lucb1 β ε m`: LUCB1, as an identification algorithm.

## Main statements

* `LUCB.stopRule_iff_upperBound_lowArm_lt`: for `0 < m < K`, the stopping rule of LUCB holds iff
  every arm has been pulled and `U_{l*} < L_{h*} + ε`.
* `LUCB.isNeedy_highArm_or_isNeedy_lowArm`: [KTAS12, Lemma 2] if no arm crosses `c` and
  `L_{h*} + ε ≤ U_{l*}`, then `h*` or `l*` is needy.
* `LUCB.exists_stopRule_of_forall`: [KTAS12, proof of Lemma 5] along a sequence of arms chosen by
  LUCB1, if on more than `∑ b, U b` pairs of rounds no arm crosses `c` and every needy arm `b` has
  fewer than `U b` pulls, then the stopping rule of LUCB holds at the start of one of them.
* `measure_le_stoppingTime_lucb1_le`: [KTAS12, proof of Lemma 5] along every sequence of the
  sampling rule of LUCB1, the probability that LUCB1 has not stopped after `K + 2 r₁` rounds is at
  most the probability that, at the start of some pair of rounds `K + 2 r`, `r₀ ≤ r < r₁`, an arm
  crosses `c` or an arm `b` with at least `U b` pulls is needy, when `∑ b, U b < r₁ - r₀`.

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
open LMLExplore.Identification.SuccessiveRejects (eliminated eliminated_mem le_of_eliminated_mem
  measurable_eliminated)

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

namespace LUCB

/-! ### The arms `h*` and `l*` -/

section Arms

variable (β : ℕ → ℕ → ℝ) (m : ℕ)

/-- The arm `h*` of LUCB1 [KTAS12, Section 3.2] after `n` rounds with history `h`: among the `m`
arms with the largest empirical means, the arm with the smallest lower confidence bound
`μ̂_a - β(N_a, n)`. -/
noncomputable def highArm (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  eliminated (topArms (empMean' n h) m) (lowerBound β n h)

lemma highArm_def (n : ℕ) (h : Hist Unit α ℝ n) :
    highArm β m n h = eliminated (topArms (empMean' n h) m) (lowerBound β n h) := (rfl)

/-- The arm `l*` of LUCB1 [KTAS12, Section 3.2] after `n` rounds with history `h`: among the arms
outside the `m` arms with the largest empirical means, the arm with the largest upper confidence
bound `μ̂_a + β(N_a, n)`. -/
noncomputable def lowArm (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  argmax fun a ↦ if a ∈ topArms (empMean' n h) m then (⊥ : EReal) else upperBound β n h a

lemma lowArm_def (n : ℕ) (h : Hist Unit α ℝ n) :
    lowArm β m n h =
      argmax fun a ↦ if a ∈ topArms (empMean' n h) m then (⊥ : EReal) else upperBound β n h a :=
  (rfl)

variable {β m} {n : ℕ} {h : Hist Unit α ℝ n}

/-- For `0 < m ≤ K`, the arm `h*` is one of the `m` arms with the largest empirical means. -/
lemma highArm_mem_topArms (hm : m ≠ 0) (hmK : m ≤ Fintype.card α) :
    highArm β m n h ∈ topArms (empMean' n h) m := by
  rw [highArm_def]
  refine eliminated_mem ?_ _
  rw [← card_pos, card_topArms _ hmK]
  omega

/-- The arm `h*` has the smallest lower bound among the `m` arms with the largest empirical
means. -/
lemma lowerBound_highArm_le {b : α} (hb : b ∈ topArms (empMean' n h) m) :
    lowerBound β n h (highArm β m n h) ≤ lowerBound β n h b := by
  rw [highArm_def]
  exact le_of_eliminated_mem (eliminated_mem ⟨b, hb⟩ _) hb

/-- For `m < K`, the arm `l*` is not one of the `m` arms with the largest empirical means. -/
lemma lowArm_notMem_topArms (hmK : m < Fintype.card α) :
    lowArm β m n h ∉ topArms (empMean' n h) m := by
  obtain ⟨b, hb⟩ : ∃ b, b ∉ topArms (empMean' n h) m := by
    by_contra! hall
    have hcard := card_topArms (empMean' n h) hmK.le
    rw [eq_univ_of_forall hall, card_univ] at hcard
    omega
  rw [lowArm_def]
  exact (argmax_notMem_and_le hb).1

/-- The arm `l*` has the largest upper bound among the arms outside the `m` arms with the largest
empirical means. -/
lemma upperBound_le_upperBound_lowArm {b : α} (hb : b ∉ topArms (empMean' n h) m) :
    upperBound β n h b ≤ upperBound β n h (lowArm β m n h) := by
  rw [lowArm_def]
  exact (argmax_notMem_and_le hb).2

/-- For `0 < m < K`, the arms `h*` and `l*` are distinct. -/
lemma highArm_ne_lowArm (hm : m ≠ 0) (hmK : m < Fintype.card α) :
    highArm β m n h ≠ lowArm β m n h := fun heq ↦
  lowArm_notMem_topArms hmK (heq ▸ highArm_mem_topArms hm hmK.le)

/-- For `0 < m < K`, the empirical mean of `l*` is at most that of `h*`. -/
lemma empMean'_lowArm_le_empMean'_highArm (hm : m ≠ 0) (hmK : m < Fintype.card α) :
    empMean' n h (lowArm β m n h) ≤ empMean' n h (highArm β m n h) :=
  le_of_mem_topArms_of_notMem_topArms _ (highArm_mem_topArms hm hmK.le)
    (lowArm_notMem_topArms hmK)

/-- For `0 < m < K`, the stopping rule of LUCB with the confidence bounds `μ̂_a ∓ β(N_a, n)` holds
iff every arm has been pulled and the upper bound of `l*` is less than the lower bound of `h*` plus
`ε`: the arms `h*` and `l*` decide the stopping rule. -/
lemma stopRule_iff_upperBound_lowArm_lt {ε : ℝ} (hm : m ≠ 0) (hmK : m < Fintype.card α) :
    StopRule (lowerBound β) (upperBound β) ε m n h ↔ (∀ a, pullCount' n h a ≠ 0) ∧
      upperBound β n h (lowArm β m n h) < lowerBound β n h (highArm β m n h) + ε := by
  rw [stopRule_iff]
  refine and_congr_right fun _ ↦ ⟨fun hs ↦ hs _ (highArm_mem_topArms hm hmK.le) _
    (lowArm_notMem_topArms hmK), fun hlt a ha b hb ↦ ?_⟩
  calc upperBound β n h b ≤ upperBound β n h (lowArm β m n h) :=
        upperBound_le_upperBound_lowArm hb
  _ < lowerBound β n h (highArm β m n h) + ε := hlt
  _ ≤ lowerBound β n h a + ε := by grw [lowerBound_highArm_le ha]

/-- If every arm outside a set `t` of `m < K` arms has lower bound at most `c`, then `h*` or `l*`
has lower bound at most `c`. -/
private lemma lowerBound_highArm_le_or_lowerBound_lowArm_le (hmK : m < Fintype.card α)
    {t : Finset α} (ht : #t = m) {c : ℝ} (hcross : ∀ a ∉ t, lowerBound β n h a ≤ c) :
    lowerBound β n h (highArm β m n h) ≤ c ∨ lowerBound β n h (lowArm β m n h) ≤ c := by
  by_contra! hlt
  -- Otherwise `l*` and the `m` arms with the largest empirical means, whose lower bounds are at
  -- least that of `h*`, would be `m + 1` arms with lower bound above `c`, hence in `t`.
  have hsub : insert (lowArm β m n h) (topArms (empMean' n h) m) ⊆ t := by
    intro a ha
    by_contra hat
    have hle := hcross a hat
    rcases mem_insert.1 ha with rfl | ha
    · linarith [hlt.2]
    · linarith [hlt.1, lowerBound_highArm_le (β := β) ha]
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (lowArm_notMem_topArms hmK), card_topArms _ hmK.le, ht] at hcard
  omega

/-- If every arm of a set `t` of `m` arms, `0 < m < K`, has upper bound at least `c`, then `h*` or
`l*` has upper bound at least `c`. -/
private lemma le_upperBound_highArm_or_le_upperBound_lowArm (hm : m ≠ 0)
    (hmK : m < Fintype.card α) {t : Finset α} (ht : #t = m) {c : ℝ}
    (hcross : ∀ a ∈ t, c ≤ upperBound β n h a) :
    c ≤ upperBound β n h (highArm β m n h) ∨ c ≤ upperBound β n h (lowArm β m n h) := by
  by_contra! hlt
  -- Otherwise `h*` and the `K - m` arms outside the `m` arms with the largest empirical means,
  -- whose upper bounds are at most that of `l*`, would be `K - m + 1` arms with upper bound below
  -- `c`, hence outside `t`.
  have hsub : insert (highArm β m n h) (topArms (empMean' n h) m)ᶜ ⊆ tᶜ := by
    intro a ha
    rw [mem_compl]
    intro hat
    have hle := hcross a hat
    rcases mem_insert.1 ha with rfl | ha
    · linarith [hlt.1]
    · linarith [hlt.2, upperBound_le_upperBound_lowArm (β := β) (mem_compl.1 ha)]
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by rw [mem_compl, not_not]; exact highArm_mem_topArms hm hmK.le),
    card_compl, card_compl, card_topArms _ hmK.le, ht] at hcard
  omega

variable [MeasurableSpace α] [MeasurableSingletonClass α]

variable (β m) in
lemma measurable_highArm (n : ℕ) : Measurable fun h : Hist Unit α ℝ n ↦ highArm β m n h := by
  simp only [highArm_def]
  exact measurable_eliminated.comp ((measurable_topArms_empMean' n m).prodMk
    (Measurable.of_eval fun a ↦ measurable_lowerBound β n a))

variable (β m) in
lemma measurable_lowArm (n : ℕ) : Measurable fun h : Hist Unit α ℝ n ↦ lowArm β m n h := by
  simp only [lowArm_def]
  have hS := measurable_topArms_empMean' (α := α) n m
  refine (measurable_argmax (ι := α) (α := EReal)).comp (Measurable.of_eval fun a ↦ ?_)
  exact Measurable.ite ((measurableSet_mem_finset a).preimage hS) measurable_const
    (measurable_coe_real_ereal.comp (measurable_upperBound β n a))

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
    (hterm : lowerBound β n h (highArm β m n h) + ε ≤ upperBound β n h (lowArm β m n h)) :
    IsNeedy β ε c n h (highArm β m n h) ∨ IsNeedy β ε c n h (lowArm β m n h) := by
  set i := highArm β m n h
  set j := lowArm β m n h
  have hp : empMean' n h j ≤ empMean' n h i := empMean'_lowArm_le_empMean'_highArm hm hmK
  have hli := lowerBound_def β n h i
  have hui := upperBound_def β n h i
  have hlj := lowerBound_def β n h j
  have huj := upperBound_def β n h j
  -- `h*` and `l*` are not both above `c`, nor both below `c`.
  have hAA := lowerBound_highArm_le_or_lowerBound_lowArm_le hmK ht fun a ha ↦ (hcross a).2 ha
  have hBB := le_upperBound_highArm_or_le_upperBound_lowArm hm hmK ht fun a ha ↦ (hcross a).1 ha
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

/-! ### The sampling rule of LUCB1 -/

section Sampling

variable (β : ℕ → ℕ → ℝ) (m : ℕ)

/-- The arm pulled by LUCB1 [KTAS12, Section 3.2] after `n` rounds with history `h`. The first `K`
rounds pull each arm once, in the order of `Fintype.equivFin α`. Then the rounds go by pairs: the
round `K + 2 r` pulls the arm `h*` and the round `K + 2 r + 1` the arm `l*` of the history of the
first `K + 2 r` rounds. -/
noncomputable def greedyArm (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  if hn : n < Fintype.card α then (Fintype.equivFin α).symm ⟨n, hn⟩
  else if Even (n - Fintype.card α) then highArm β m n h
  else lowArm β m (n - 1) fun i ↦ h (Fin.castLE (Nat.sub_le n 1) i)

variable {β m}

/-- The round `n < K` of LUCB1 pulls the arm of index `n` in `Fintype.equivFin α`. -/
lemma greedyArm_of_lt {n : ℕ} (h : Hist Unit α ℝ n) (hn : n < Fintype.card α) :
    greedyArm β m n h = (Fintype.equivFin α).symm ⟨n, hn⟩ := by
  simp only [greedyArm, hn, ↓reduceDIte]

/-- The round `K + 2 r` of LUCB1 pulls the arm `h*`. -/
lemma greedyArm_card_add_two_mul (r : ℕ) (h : Hist Unit α ℝ (Fintype.card α + 2 * r)) :
    greedyArm β m (Fintype.card α + 2 * r) h = highArm β m (Fintype.card α + 2 * r) h := by
  have hn : ¬ Fintype.card α + 2 * r < Fintype.card α := by omega
  have he : Even (Fintype.card α + 2 * r - Fintype.card α) := by
    rw [Nat.add_sub_cancel_left]
    exact even_two_mul r
  simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]

/-- The round `K + 2 r + 1` of LUCB1 pulls the arm `l*` of the history of the first `K + 2 r`
rounds. -/
lemma greedyArm_card_add_two_mul_add_one (r : ℕ)
    (h : Hist Unit α ℝ (Fintype.card α + 2 * r + 1)) :
    greedyArm β m (Fintype.card α + 2 * r + 1) h =
      lowArm β m (Fintype.card α + 2 * r) fun i ↦ h (Fin.castLE (Nat.le_succ _) i) := by
  have hn : ¬ Fintype.card α + 2 * r + 1 < Fintype.card α := by omega
  have he : ¬ Even (Fintype.card α + 2 * r + 1 - Fintype.card α) := by
    rw [add_assoc, Nat.add_sub_cancel_left]
    exact Nat.not_even_two_mul_add_one r
  simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]
  -- `Fintype.card α + 2 * r + 1 - 1` reduces to `Fintype.card α + 2 * r`.
  rfl

variable [MeasurableSpace α] [MeasurableSingletonClass α]

variable (β m) in
lemma measurable_greedyArm (n : ℕ) : Measurable fun h : Hist Unit α ℝ n ↦ greedyArm β m n h := by
  by_cases hn : n < Fintype.card α
  · simp only [greedyArm, hn, ↓reduceDIte]
    exact measurable_const
  by_cases he : Even (n - Fintype.card α)
  · simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]
    exact measurable_highArm β m n
  · simp only [greedyArm, hn, he, ↓reduceDIte, ↓reduceIte]
    exact (measurable_lowArm β m (n - 1)).comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)

variable (β m) in
/-- **The sampling rule of LUCB1** [KTAS12, Section 3.2]: the deterministic algorithm that pulls
`greedyArm β m n h` after `n` rounds with history `h`. -/
noncomputable def greedyAlgorithm : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ greedyArm β m n x.1)
    fun n ↦ (measurable_greedyArm β m n).comp measurable_fst

variable (β m) in
lemma greedyAlgorithm_def : greedyAlgorithm (α := α) β m =
    Algorithm.deterministic (fun n x ↦ greedyArm β m n x.1)
      fun n ↦ (measurable_greedyArm β m n).comp measurable_fst := (rfl)

end Sampling

/-! ### Sequences of arms chosen by LUCB1 -/

section Sequence

variable {β : ℕ → ℕ → ℝ} {m : ℕ} {ε c : ℝ} {Ω : Type*} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α}
  {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- Along a sequence of arms chosen by LUCB1, every arm has been pulled after `K` rounds. -/
lemma pullCount_ne_zero_of_card_le
    (hX : ∀ n, X n ω = greedyArm β m n (history O X Y n ω)) {n : ℕ}
    (hn : Fintype.card α ≤ n) (a : α) : pullCount X a n ω ≠ 0 := by
  intro h0
  refine pullCount_eq_zero_iff.1 h0 _ ((Fintype.equivFin α a).isLt.trans_le hn) ?_
  rw [hX, greedyArm_of_lt _ (Fintype.equivFin α a).isLt, Fin.eta, Equiv.symm_apply_apply]

/-- Along a sequence of arms chosen by LUCB1, the round `K + 2 r` pulls the arm `h*`. -/
lemma action_card_add_two_mul (hX : ∀ n, X n ω = greedyArm β m n (history O X Y n ω))
    (r : ℕ) : X (Fintype.card α + 2 * r) ω =
      highArm β m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω) := by
  rw [hX, greedyArm_card_add_two_mul]

/-- Along a sequence of arms chosen by LUCB1, the round `K + 2 r + 1` pulls the arm `l*` of the
history of the first `K + 2 r` rounds. -/
lemma action_card_add_two_mul_add_one
    (hX : ∀ n, X n ω = greedyArm β m n (history O X Y n ω)) (r : ℕ) :
    X (Fintype.card α + 2 * r + 1) ω =
      lowArm β m (Fintype.card α + 2 * r) (history O X Y (Fintype.card α + 2 * r) ω) := by
  rw [hX, greedyArm_card_add_two_mul_add_one,
    history_eq_comp_history (Nat.le_succ (Fintype.card α + 2 * r)), Function.comp_apply]

/-- **A pair of rounds of LUCB1 that does not stop pulls an arm with few pulls.** Let `ε ≥ 0`,
`0 < m < K`, let `t` be a set of `m` arms, `c` a real number and `U : α → ℕ`. Along a sequence of
arms chosen by LUCB1, suppose that at the start `K + 2 r` of a pair of rounds no arm crosses `c`,
every needy arm `b` has been pulled fewer than `U b` times and the stopping rule of LUCB does not
hold. Then one of the rounds `K + 2 r`, `K + 2 r + 1` pulls an arm `b` that has been pulled fewer
than `U b` times before. -/
private lemma exists_mem_Ico_pullCount_action_lt
    (hX : ∀ n, X n ω = greedyArm β m n (history O X Y n ω)) (hε : 0 ≤ ε) (hm : m ≠ 0)
    (hmK : m < Fintype.card α) {t : Finset α} (ht : #t = m) {U : α → ℕ} {r : ℕ}
    (hcross : ∀ a,
      (a ∈ t → c ≤ upperBound β (Fintype.card α + 2 * r)
        (history O X Y (Fintype.card α + 2 * r) ω) a) ∧
      (a ∉ t → lowerBound β (Fintype.card α + 2 * r)
        (history O X Y (Fintype.card α + 2 * r) ω) a ≤ c))
    (hneedy : ∀ b, IsNeedy β ε c (Fintype.card α + 2 * r)
      (history O X Y (Fintype.card α + 2 * r) ω) b →
        pullCount X b (Fintype.card α + 2 * r) ω < U b)
    (hstop : ¬ StopRule (lowerBound β) (upperBound β) ε m (Fintype.card α + 2 * r)
      (history O X Y (Fintype.card α + 2 * r) ω)) :
    ∃ s ∈ Ico (Fintype.card α + 2 * r) (Fintype.card α + 2 * r + 2),
      pullCount X (X s ω) s ω < U (X s ω) := by
  set K := Fintype.card α
  set H := history O X Y (K + 2 * r) ω
  -- Every arm has been pulled, so LUCB does not stop on the comparison of `h*` and `l*`.
  have hterm : lowerBound β (K + 2 * r) H (highArm β m (K + 2 * r) H) + ε ≤
      upperBound β (K + 2 * r) H (lowArm β m (K + 2 * r) H) := by
    rw [stopRule_iff_upperBound_lowArm_lt hm hmK, not_and] at hstop
    refine not_lt.1 (hstop fun a ↦ ?_)
    rw [← pullCount_eq_pullCount']
    exact pullCount_ne_zero_of_card_le hX (by omega) a
  rcases isNeedy_highArm_or_isNeedy_lowArm hε hm hmK ht hcross hterm with hi | hj
  · -- The round `K + 2 r` pulls the needy arm `h*`.
    refine ⟨K + 2 * r, by simp, ?_⟩
    rw [action_card_add_two_mul hX r]
    exact hneedy _ hi
  · -- The round `K + 2 r + 1` pulls the needy arm `l*`, not pulled in the round `K + 2 r`.
    refine ⟨K + 2 * r + 1, by simp, ?_⟩
    rw [action_card_add_two_mul_add_one hX r, pullCount_eq_pullCount_of_action_ne]
    · exact hneedy _ hj
    · rw [action_card_add_two_mul hX r]
      exact highArm_ne_lowArm hm hmK

/-- **LUCB1 stops after enough rounds with good confidence bounds** [KTAS12, proof of Lemma 5].
Let `ε ≥ 0`, let `t` be a set of `m` arms, `c` a real number and `U : α → ℕ`. Along a sequence of
arms chosen by LUCB1, consider more than `∑ b, U b` pairs of rounds `K + 2 r`, `K + 2 r + 1`,
`r₀ ≤ r < r₁`. Suppose that at the start `K + 2 r` of each of them, no arm crosses `c` (every arm
of `t` has upper bound at least `c` and every arm outside `t` has lower bound at most `c`) and every
needy arm `b` has been pulled fewer than `U b` times. Then the stopping rule of LUCB holds at the
start of one of these pairs of rounds. -/
theorem exists_stopRule_of_forall (hX : ∀ n, X n ω = greedyArm β m n (history O X Y n ω))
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
  set K := Fintype.card α
  have hr : r₀ ∈ Ico r₀ r₁ := mem_Ico.2 ⟨le_rfl, by omega⟩
  have hpull (r : ℕ) (a : α) : pullCount' (K + 2 * r) (history O X Y (K + 2 * r) ω) a ≠ 0 := by
    rw [← pullCount_eq_pullCount']
    exact pullCount_ne_zero_of_card_le hX (by omega) a
  have hmK : m ≤ K := ht ▸ card_le_univ t
  -- Step 1: for `m = 0` or `m = K`, the stopping rule holds as soon as every arm has been pulled.
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨r₀, hr, (stopRule_iff _ _ _ _).2 ⟨hpull r₀, by simp⟩⟩
  obtain rfl | hmK := hmK.eq_or_lt
  · refine ⟨r₀, hr, (stopRule_iff _ _ _ _).2 ⟨hpull r₀, fun a _ b hb ↦ absurd ?_ hb⟩⟩
    rw [eq_univ_of_card _ (card_topArms _ le_rfl)]
    exact mem_univ b
  by_contra! hstop
  -- Step 2: each pair of rounds pulls an arm with fewer previous pulls than its bound `U`.
  have key (r : ℕ) (hr : r ∈ Ico r₀ r₁) : ∃ s ∈ Ico (K + 2 * r) (K + 2 * r + 2),
      pullCount X (X s ω) s ω < U (X s ω) :=
    exists_mem_Ico_pullCount_action_lt hX hε hm hmK ht (hcross r hr) (hneedy r hr) (hstop r hr)
  -- Step 3: these rounds are distinct, and at most `∑ b, U b` rounds pull such an arm.
  choose! f hf hfU using key
  have hcard := card_le_card_of_injOn f
    (s := Ico r₀ r₁) (t := {s ∈ range (K + 2 * r₁) | pullCount X (X s ω) s ω < U (X s ω)})
    (fun r hr ↦ by
      have hfr := mem_Ico.1 (hf r hr)
      rw [coe_filter, Set.mem_ofPred_eq, mem_range]
      exact ⟨by grind, hfU r hr⟩)
    fun r hr r' hr' heq ↦ by
      have h1 := mem_Ico.1 (hf r hr)
      have h2 := mem_Ico.1 (hf r' hr')
      omega
  have hsum := card_filter_pullCount_action_lt_le_sum (A := X) U (K + 2 * r₁) ω
  rw [Nat.card_Ico] at hcard
  omega

end Sequence

end LUCB

/-! ### LUCB1 -/

section LUCB1

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **LUCB1** [KTAS12, Section 3.3] with exploration rate `β`, tolerance `ε` and `m` arms to
select: LUCB with the confidence bounds `μ̂_a ∓ β(N_a, n)` after `n` rounds and the greedy sampling
rule `LUCB.greedyAlgorithm β m`, which pulls the arms `h*` and `l*`. -/
noncomputable def lucb1 (β : ℕ → ℕ → ℝ) (ε : ℝ) (m : ℕ) : IdentAlg Unit α ℝ (Finset α) :=
  lucbOfRate (LUCB.greedyAlgorithm β m) β ε m

lemma lucb1_def (β : ℕ → ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    lucb1 (α := α) β ε m = lucbOfRate (LUCB.greedyAlgorithm β m) β ε m := (rfl)

@[simp]
lemma alg_lucb1 (β : ℕ → ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    (lucb1 (α := α) β ε m).alg = LUCB.greedyAlgorithm β m := by
  rw [lucb1_def, lucbOfRate_def, alg_lucb]

variable {β : ℕ → ℕ → ℝ} {m : ℕ} {ε c : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [SFinite P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α}
  {Y : ℕ → Ω → ℝ} {env : Environment Unit α ℝ}

/-- Along an algorithm-environment sequence of the sampling rule of LUCB1, almost surely, every
round `n` pulls the arm `LUCB.greedyArm β m n` of the history of the first `n` rounds. -/
lemma LUCB.ae_forall_action_eq_greedyArm
    (hseq : IsAlgEnvSeq O X Y (LUCB.greedyAlgorithm β m) env P) :
    ∀ᵐ ω ∂P, ∀ n, X n ω = LUCB.greedyArm β m n (history O X Y n ω) := by
  rw [ae_all_iff]
  intro n
  rw [LUCB.greedyAlgorithm_def] at hseq
  filter_upwards [hseq.action_ae_eq_deterministic n] with ω hω using hω

/-- **The probability that LUCB1 has not stopped** [KTAS12, proof of Lemma 5]. Let `ε ≥ 0`, let `t`
be a set of `m` arms, `c` a real number and `U : α → ℕ` with `∑ b, U b < r₁ - r₀`. Along every
algorithm-environment sequence of the sampling rule of LUCB1, in any environment, the probability
that LUCB1 has not stopped before round `K + 2 r₁` is at most the probability that, at the start
`K + 2 r` of some pair of rounds with `r₀ ≤ r < r₁`, some arm crosses `c` (an arm of `t` has upper
bound less than `c`, or an arm outside `t` has lower bound more than `c`) or some arm `b` that has
been pulled at least `U b` times is needy. -/
theorem measure_le_stoppingTime_lucb1_le
    (hseq : IsAlgEnvSeq O X Y (LUCB.greedyAlgorithm β m) env P) (hε : 0 ≤ ε)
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
  refine measure_mono_ae ?_
  filter_upwards [LUCB.ae_forall_action_eq_greedyArm hseq] with ω hX hτ
  by_contra hbad
  simp only [not_exists, not_or, not_and, not_lt] at hbad
  obtain ⟨r, hr, hstop⟩ := LUCB.exists_stopRule_of_forall hX hε ht hU
    (fun r hr ↦ (hbad r hr).1)
    fun r hr b hb ↦ lt_of_not_ge fun hle ↦ (hbad r hr).2 b hle hb
  have hle := stoppingTime_lucb_le (LUCB.greedyAlgorithm β m) _ _ (measurable_lowerBound β)
    (measurable_upperBound β) ε m hstop
  rw [← lucbOfRate_def, ← lucb1_def] at hle
  have hlt := hτ.trans hle
  have hr₁ := (mem_Ico.1 hr).2
  have hle' : Fintype.card α + 2 * r₁ ≤ Fintype.card α + 2 * r := by exact_mod_cast hlt
  omega

end LUCB1

end LMLExplore.Identification
