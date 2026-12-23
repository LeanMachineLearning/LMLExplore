/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Order.Interval.Finset.Fin
import LMLExplore.Basic.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# The mean of a value and the first values of a tuple

For `a : ℝ≥0∞` and a tuple `x : Fin n → ℝ≥0∞`, the prefix mean
`ENNReal.prefixMean a x i = (a + ∑ j < i, x j) / (i + 1)` is the mean of `a` and of the first `i`
values of `x`. When `x` is nondecreasing, the smallest of the prefix means over `i ≤ m` is the
smallest mean of `a` and of some of the values `x 0, …, x (m - 1)`; this is how the arithmetic
means of e-values are adjusted for multiple testing
(`ProbabilityTheory.adjustedEValue_meanECollection_eq_iInf_prefixMean`).

For a nondecreasing tuple, the prefix means do not increase as long as the next value `x i` is at
most the current mean, and never go below the current mean once `x i` is at least that mean. The
smallest prefix mean over the indices `i ≤ m` is therefore the one at the first index where the next
value is at least the current mean, or the one at `m` if there is no such index before `m`.

## Main definitions

* `ENNReal.prefixMean a x i`: the mean of `a` and of the first `i` values of `x`.

## Main statements

* `ENNReal.prefixMean_self`: the prefix mean of `x i` and `x` at `i` is the mean of the first
  `i + 1` values of `x`.
* `ENNReal.prefixMean_le_prefixMean_of_le_apply`: for `x` nondecreasing, if the prefix mean at `i`
  is at most `x i`, it is at most the prefix means at all later indices.
* `ENNReal.prefixMean_le_prefixMean_of_apply_le`: if `x j` is at most the prefix mean at `j` for
  `l ≤ j < i`, the prefix mean at `i` is at most the one at `l`.
* `ENNReal.monotone_prefixMean_self`: for `x` nondecreasing, the mean of the first `i + 1` values of
  `x` is nondecreasing in `i`.
* `ENNReal.iInf_prefixMean_eq`: for `x` nondecreasing, the smallest prefix mean over the indices
  `l ≤ m` is the one at `i ≤ m` if `x l` is at most the prefix mean at `l` for `l < i`, and the
  prefix mean at `i` is at most `x i` when `i < m`.
-/

public section

open Finset
open scoped ENNReal

namespace ENNReal

variable {n : ℕ} {a b : ℝ≥0∞} {x y : Fin n → ℝ≥0∞} {i l m : Fin n}

/-- The **prefix mean** `(a + ∑ j < i, x j) / (i + 1)`: the mean of `a` and of the first `i` values
of the tuple `x`. -/
noncomputable def prefixMean (a : ℝ≥0∞) (x : Fin n → ℝ≥0∞) (i : Fin n) : ℝ≥0∞ :=
  (a + ∑ j ∈ Iio i, x j) / ((i : ℕ) + 1)

theorem prefixMean_def (a : ℝ≥0∞) (x : Fin n → ℝ≥0∞) (i : Fin n) :
    prefixMean a x i = (a + ∑ j ∈ Iio i, x j) / ((i : ℕ) + 1) := (rfl)

@[simp]
theorem prefixMean_zero [NeZero n] (a : ℝ≥0∞) (x : Fin n → ℝ≥0∞) : prefixMean a x 0 = a := by
  simp [prefixMean_def, Iio_eq_empty.2 fun _ _ ↦ Fin.zero_le _]

/-- The prefix mean of `x i` and `x` at `i` is the mean of the first `i + 1` values of `x`. -/
theorem prefixMean_self (x : Fin n → ℝ≥0∞) (i : Fin n) :
    prefixMean (x i) x i = (∑ j ∈ Iic i, x j) / ((i : ℕ) + 1) := by
  rw [prefixMean_def, ← insert_Iio, sum_insert (by simp)]

@[gcongr]
theorem prefixMean_mono (hab : a ≤ b) (hxy : x ≤ y) : prefixMean a x i ≤ prefixMean b y i := by
  rw [prefixMean_def, prefixMean_def]
  gcongr
  exact hxy _

/-- If `a` and the first `i` values of `x` are at most `b`, so is their mean. -/
theorem prefixMean_le (ha : a ≤ b) (hx : ∀ j < i, x j ≤ b) : prefixMean a x i ≤ b := by
  rw [prefixMean_def]
  refine div_le_of_le_mul ?_
  rw [mul_add_one, add_comm]
  gcongr
  simpa [mul_comm] using sum_le_card_nsmul (Iio i) x b fun j hj ↦ hx j (mem_Iio.1 hj)

/-- The prefix mean as the mean over a finite set, whose member `none` stands for the value `a`. -/
private lemma prefixMean_eq_sum_insertNone_div_card (a : ℝ≥0∞) (x : Fin n → ℝ≥0∞) (i : Fin n) :
    prefixMean a x i = (∑ o ∈ insertNone (Iio i), o.elim a x) / #(insertNone (Iio i)) := by
  simp [prefixMean_def, sum_insertNone]

/-- For a nondecreasing tuple `x`, a prefix mean at most the next value `x i` is at most all the
later prefix means. -/
theorem prefixMean_le_prefixMean_of_le_apply (hx : Monotone x) (hi : prefixMean a x i ≤ x i)
    (hil : i ≤ l) : prefixMean a x i ≤ prefixMean a x l := by
  rw [prefixMean_eq_sum_insertNone_div_card] at hi ⊢
  rw [prefixMean_eq_sum_insertNone_div_card]
  refine sum_div_card_le_sum_div_card_of_forall_le
    (insertNone.monotone (Iio_subset_Iio hil)) fun o _ ho ↦ ?_
  cases o with
  | none => simp at ho
  | some j => exact hi.trans (hx (by simpa using ho))

/-- The mean of the first `i + 1` values of a nondecreasing tuple is nondecreasing in `i`. -/
theorem monotone_prefixMean_self (hx : Monotone x) : Monotone fun i ↦ prefixMean (x i) x i :=
  fun _ _ hil ↦ (prefixMean_le_prefixMean_of_le_apply hx
    (prefixMean_le le_rfl fun _ hj ↦ hx hj.le) hil).trans (prefixMean_mono (hx hil) le_rfl)

/-- If each value `x j` with `l ≤ j < i` is at most the prefix mean at `j`, the prefix mean at `i`
is at most the prefix mean at `l`. -/
theorem prefixMean_le_prefixMean_of_apply_le (hli : l ≤ i)
    (h : ∀ j, l ≤ j → j < i → x j ≤ prefixMean a x j) : prefixMean a x i ≤ prefixMean a x l := by
  refine antitoneOn_of_succ_le (f := prefixMean a x) (Set.ordConnected_Icc (a := l) (b := i))
    (fun j hj hjs hjs' ↦ ?_) (Set.left_mem_Icc.2 hli) (Set.right_mem_Icc.2 hli) hli
  have hji := h j hjs.1 ((Order.lt_succ_of_not_isMax hj).trans_le hjs'.2)
  rw [prefixMean_eq_sum_insertNone_div_card] at hji
  rw [prefixMean_eq_sum_insertNone_div_card, prefixMean_eq_sum_insertNone_div_card]
  refine sum_div_card_le_sum_div_card_of_forall_ge
    (insertNone.monotone (Iio_subset_Iio (Order.le_succ j))) fun o ho ho' ↦ ?_
  cases o with
  | none => simp at ho'
  | some k =>
    -- the only new index is `j`
    have hk : k ≤ j := (Order.lt_succ_iff_of_not_isMax hj).1 (by simpa using ho)
    obtain rfl : k = j := hk.antisymm (by simpa using ho')
    exact hji

/-- **Where the smallest prefix mean is reached**: for a nondecreasing tuple `x`, if `i ≤ m`, each
value `x l` with `l < i` is at most the prefix mean at `l`, and the prefix mean at `i` is at most
`x i` unless `i = m`, then the smallest prefix mean over the indices `l ≤ m` is the one at `i`. The
first index `i ≤ m` that is `m` or has a prefix mean at most `x i` satisfies these conditions. -/
theorem iInf_prefixMean_eq (hx : Monotone x) (him : i ≤ m)
    (hlt : ∀ l < i, x l ≤ prefixMean a x l) (hi : i < m → prefixMean a x i ≤ x i) :
    ⨅ l ≤ m, prefixMean a x l = prefixMean a x i := by
  refine le_antisymm (iInf₂_le i him) (le_iInf₂ fun l hl ↦ ?_)
  rcases le_or_gt l i with hli | hil
  · exact prefixMean_le_prefixMean_of_apply_le hli fun j _ ↦ hlt j
  · exact prefixMean_le_prefixMean_of_le_apply hx (hi (hil.trans_le hl)) hil.le

end ENNReal
