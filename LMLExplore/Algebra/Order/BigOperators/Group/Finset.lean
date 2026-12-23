/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs

/-!
# Absolute values of a family with zero sum

If `∑ b ∈ s, u b = 0` in a linearly ordered additive group, the positive and the nonpositive
entries of `u` have opposite sums, so `∑ b ∈ s, |u b|` is twice the sum of the positive entries.
For the difference `u = q - p` of two probability vectors, this is the identity between the `ℓ¹`
distance and twice the largest difference `q(B) - p(B)` over sets `B`, which reduces deviation
bounds in `ℓ¹` to bounds on the sets `B`.

If moreover the entries of `u` are at most `B`, each of them is minus the sum of the others,
hence at least `-(#s - 1) B`: an upper bound on every entry bounds the absolute values of the
entries. For two probability vectors `p` and `q`, this turns `q ≤ p + B` into a bound on `|q - p|`.

## Main statements

* `Finset.sum_abs_eq_two_nsmul_sum_filter_pos`: `∑ b ∈ s, |u b| = 2 • ∑ b ∈ s with 0 < u b, u b`
  when `∑ b ∈ s, u b = 0`.
* `Finset.abs_le_card_sub_one_nsmul_of_sum_eq_zero`: `|u a| ≤ (#s - 1) • B` for `a ∈ s` when
  `∑ b ∈ s, u b = 0` and `u b ≤ B` for every `b ∈ s`.
-/

public section

namespace Finset

variable {β M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

/-- A family with zero sum has absolute values summing to twice the sum of its positive
entries. -/
theorem sum_abs_eq_two_nsmul_sum_filter_pos {s : Finset β} {u : β → M}
    (hu : ∑ b ∈ s, u b = 0) : ∑ b ∈ s, |u b| = 2 • ∑ b ∈ s with 0 < u b, u b := by
  rw [← sum_filter_add_sum_filter_not s (fun b ↦ 0 < u b)] at hu ⊢
  rw [sum_congr rfl fun b hb ↦ abs_of_pos (mem_filter.1 hb).2,
    sum_congr rfl fun b hb ↦ abs_of_nonpos (not_lt.1 (mem_filter.1 hb).2), sum_neg_distrib,
    eq_neg_of_add_eq_zero_right hu, neg_neg, two_nsmul]

/-- A family with zero sum over a finite set `s` whose entries are at most `B` has entries of
absolute value at most `(#s - 1) • B`. -/
theorem abs_le_card_sub_one_nsmul_of_sum_eq_zero {s : Finset β} {u : β → M} {B : M}
    (hu : ∑ b ∈ s, u b = 0) (hB : ∀ b ∈ s, u b ≤ B) {a : β} (ha : a ∈ s) :
    |u a| ≤ (#s - 1) • B := by
  classical
  have hrest : u a = -∑ b ∈ s.erase a, u b :=
    eq_neg_of_add_eq_zero_left ((add_sum_erase s u ha).trans hu)
  -- the other entries sum to at most `(#s - 1) • B`
  have hle : ∑ b ∈ s.erase a, u b ≤ (#s - 1) • B :=
    (sum_le_card_nsmul _ _ _ fun b hb ↦ hB b (mem_of_mem_erase hb)).trans_eq
      (by rw [card_erase_of_mem ha])
  refine abs_le.2 ⟨by rw [hrest]; exact neg_le_neg hle, ?_⟩
  rcases (s.erase a).eq_empty_or_nonempty with h | h
  · rw [hrest, h, sum_empty, neg_zero, ← card_erase_of_mem ha, h, card_empty, zero_nsmul]
  · -- `0 ≤ B`, since the entries sum to `0`
    have hB0 : 0 ≤ B := by
      by_contra! hneg
      exact (sum_neg (fun b hb ↦ (hB b hb).trans_lt hneg) ⟨a, ha⟩).ne hu
    calc u a ≤ B := hB a ha
      _ ≤ (#s - 1) • B := le_self_nsmul hB0 (by rw [← card_erase_of_mem ha]; exact h.card_ne_zero)

end Finset
