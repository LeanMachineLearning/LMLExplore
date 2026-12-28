/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.WithBotTop
public import TauCeti.Data.Fin.Tuple.OrderStatistic
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions

/-!
# Order statistics with infinite values at the ranks `0` and above `n`

Tau Ceti's `TauCeti.orderStatistic k x` is the entry in position `k : Fin n` once the entries of the
tuple `x : Fin n → α` are sorted increasingly. Here the order statistics are extended to all the
ranks `a : ℕ`, counted from `1`, with values in `α` with a bottom `⊥` and a top `⊤` added: the order
statistic of rank `a` is `⊥` for `a = 0`, the `a`-th smallest entry for `1 ≤ a ≤ n`, and `⊤` for
`n < a`. The counting characterizations then hold for every rank, without any hypothesis, and so do
the monotonicity in the rank and the bound on the number of entries between two order statistics.

## Main definitions

* `LMLExplore.extendedOrderStatistic x a`: the order statistic of rank `a` of the tuple `x`, `⊥` for
  `a = 0` and `⊤` for `a` larger than the length of the tuple.

## Main statements

* `LMLExplore.extendedOrderStatistic_le_coe_iff`, `LMLExplore.extendedOrderStatistic_lt_coe_iff`:
  the order statistic of rank `a` is at most `y` (less than `y`) if and only if at least `a` entries
  are.
* `LMLExplore.monotone_extendedOrderStatistic`: the order statistics are nondecreasing in the rank.
* `LMLExplore.card_filter_extendedOrderStatistic_lt_and_lt_le`: at most `b - a - 1` entries are
  strictly between the order statistics of ranks `a` and `b`.
* `LMLExplore.measurableSet_extendedOrderStatistic_lt`,
  `LMLExplore.measurableSet_extendedOrderStatistic_le`: for measurable random variables in a second
  countable space with a closed order, the comparison of an order statistic with another random
  variable is measurable.

## Implementation notes

The definition is adapted from `EValuesResearch/Results/DistributionBands/Tree.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where it is stated for real sequences.
-/

public section

open MeasureTheory TauCeti
open scoped Finset

namespace LMLExplore

variable {α : Type*} [LinearOrder α] {n : ℕ} {x : Fin n → α} {a b : ℕ} {y : α}

/-- The **order statistic of rank `a`** of a tuple `x` of length `n`, for all the ranks `a : ℕ`: `⊥`
for `a = 0`, the `a`-th smallest entry of `x` for `1 ≤ a ≤ n`, repeated values being kept with their
multiplicity, and `⊤` for `n < a`. The ranks are counted from `1`, while the positions of
`TauCeti.orderStatistic` are counted from `0`. -/
noncomputable def extendedOrderStatistic (x : Fin n → α) : ℕ → WithBotTop α
  | 0 => ⊥
  | a + 1 => if h : a < n then ((orderStatistic ⟨a, h⟩ x : α) : WithBotTop α) else ⊤

/-- The order statistic of rank `0` is `⊥`. -/
@[simp]
lemma extendedOrderStatistic_zero (x : Fin n → α) : extendedOrderStatistic x 0 = ⊥ := (rfl)

/-- The order statistic of rank `k + 1` is the entry in position `k` of the sorted tuple. -/
@[simp]
lemma extendedOrderStatistic_val_add_one (x : Fin n → α) (k : Fin n) :
    extendedOrderStatistic x (k + 1) = (orderStatistic k x : α) := by
  simp [extendedOrderStatistic]

/-- The order statistics of ranks larger than the length of the tuple are `⊤`. -/
lemma extendedOrderStatistic_of_lt (x : Fin n → α) (ha : n < a) :
    extendedOrderStatistic x a = ⊤ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ha.ne_bot
  simp [extendedOrderStatistic, Nat.lt_add_one_iff.1 ha]

/-- The order statistic of a rank `1 ≤ a ≤ n` is one of the entries of the tuple. -/
lemma exists_extendedOrderStatistic_eq_coe (x : Fin n → α) (ha : a ≠ 0) (han : a ≤ n) :
    ∃ i, extendedOrderStatistic x a = x i := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ha
  exact ⟨_, (extendedOrderStatistic_val_add_one x ⟨a, han⟩).trans
    (congrArg _ (orderStatistic_def _ x))⟩

/-- The rank `0` is the only one with order statistic `⊥`. -/
@[simp]
lemma extendedOrderStatistic_eq_bot_iff : extendedOrderStatistic x a = ⊥ ↔ a = 0 := by
  refine ⟨fun h ↦ by_contra fun ha ↦ ?_, fun h ↦ by simp [h]⟩
  rcases le_or_gt a n with han | han
  · obtain ⟨i, hi⟩ := exists_extendedOrderStatistic_eq_coe x ha han
    simp [hi] at h
  · simp [extendedOrderStatistic_of_lt x han] at h

/-- The ranks larger than the length of the tuple are the only ones with order statistic `⊤`. -/
@[simp]
lemma extendedOrderStatistic_eq_top_iff : extendedOrderStatistic x a = ⊤ ↔ n < a := by
  refine ⟨fun h ↦ not_le.1 fun han ↦ ?_, extendedOrderStatistic_of_lt x⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp at h
  · obtain ⟨i, hi⟩ := exists_extendedOrderStatistic_eq_coe x ha han
    simp [hi] at h

/-- **Counting characterization**: the order statistic of rank `a` is at most `y` if and only if at
least `a` entries are. -/
@[simp]
lemma extendedOrderStatistic_le_coe_iff : extendedOrderStatistic x a ≤ y ↔ a ≤ #{i | x i ≤ y} := by
  rcases a with - | a
  · simp
  rcases lt_or_ge a n with ha | ha
  · rw [extendedOrderStatistic_val_add_one x ⟨a, ha⟩, WithBotTop.coe_le_coe, orderStatistic_le_iff,
      Nat.succ_le_iff]
  · simp [extendedOrderStatistic_of_lt x (Nat.lt_add_one_of_le ha), (card_finset_fin_le _).trans ha]

/-- **Strict counting characterization**: the order statistic of rank `a` is less than `y` if and
only if at least `a` entries are. -/
@[simp]
lemma extendedOrderStatistic_lt_coe_iff : extendedOrderStatistic x a < y ↔ a ≤ #{i | x i < y} := by
  rcases a with - | a
  · simp [bot_lt_iff_ne_bot]
  rcases lt_or_ge a n with ha | ha
  · rw [extendedOrderStatistic_val_add_one x ⟨a, ha⟩, WithBotTop.coe_lt_coe, orderStatistic_lt_iff,
      Nat.succ_le_iff]
  · simp [extendedOrderStatistic_of_lt x (Nat.lt_add_one_of_le ha), (card_finset_fin_le _).trans ha]

/-- The order statistics are nondecreasing in the rank. -/
lemma monotone_extendedOrderStatistic (x : Fin n → α) : Monotone (extendedOrderStatistic x) := by
  intro a b hab
  rcases eq_or_ne b 0 with rfl | hb
  · rw [Nat.le_zero.1 hab]
  rcases le_or_gt b n with hbn | hbn
  · obtain ⟨i, hi⟩ := exists_extendedOrderStatistic_eq_coe x hb hbn
    rw [hi, extendedOrderStatistic_le_coe_iff]
    exact hab.trans (extendedOrderStatistic_le_coe_iff.1 hi.le)
  · simp [extendedOrderStatistic_of_lt x hbn]

/-- At most `b - a - 1` entries of a tuple are strictly between the order statistics of ranks `a`
and `b`, also if some entries are equal. -/
lemma card_filter_extendedOrderStatistic_lt_and_lt_le (x : Fin n → α) (a b : ℕ) :
    #{i | extendedOrderStatistic x a < x i ∧ x i < extendedOrderStatistic x b} ≤ b - a - 1 := by
  -- the entries at the positions `k` with `a < k + 1 < b` of the sorted tuple
  have hx (i : Fin n) : (x i : WithBotTop α) =
      extendedOrderStatistic x (((Tuple.sort x).symm i : ℕ) + 1) := by
    simp [orderStatistic_def]
  rw [← Nat.card_Ioo]
  refine Finset.card_le_card_of_injOn (fun i ↦ ((Tuple.sort x).symm i : ℕ) + 1) (fun i hi ↦ ?_)
    fun i _ k _ hik ↦ (Tuple.sort x).symm.injective (Fin.val_injective (Nat.succ_injective hik))
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hx i] at hi
  have hmono := monotone_extendedOrderStatistic x
  exact Finset.mem_coe.2 (Finset.mem_Ioo.2 ⟨hmono.reflect_lt hi.1, hmono.reflect_lt hi.2⟩)

section Measurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {X : Fin n → Ω → α}
  {Y : Ω → α}

/-- For measurable random variables, the event that an order statistic is less than another random
variable is measurable. -/
lemma measurableSet_extendedOrderStatistic_lt (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (a : ℕ) : MeasurableSet {ω | extendedOrderStatistic (X · ω) a < Y ω} := by
  simp only [extendedOrderStatistic_lt_coe_iff]
  exact measurableSet_le measurable_const (measurable_card_filter fun i ↦ (hX i).lt hY)

/-- For measurable random variables, the event that an order statistic is at most another random
variable is measurable. -/
lemma measurableSet_extendedOrderStatistic_le (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (a : ℕ) : MeasurableSet {ω | extendedOrderStatistic (X · ω) a ≤ Y ω} := by
  simp only [extendedOrderStatistic_le_coe_iff]
  exact measurableSet_le measurable_const (measurable_card_filter fun i ↦ (hX i).le' hY)

end Measurability

end LMLExplore
