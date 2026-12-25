/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# The cycle lemma

A finite sequence with a product at most `1` in a linearly ordered commutative monoid has a cyclic
rotation whose partial products are all at most `1`. In additive notation, a finite sequence with a
nonpositive sum has a cyclic rotation whose partial sums are all nonpositive.

The monoid is not assumed to be cancellative, so the lemma applies to products in `ℝ≥0∞` and to sums
in `EReal`, as well as to sums in `ℝ`.

## Main statements

* `List.exists_forall_prod_take_rotate_le_one`, `List.exists_forall_sum_take_rotate_nonpos`: **the
  cycle lemma**.

## Implementation notes

The rotation starts from the last index `k` at which the partial product is maximal. In a group, any
index `k` at which it is maximal is suitable, because the partial products of the rotation up to the
end of the sequence are quotients by the partial product at `k`. Without cancellation this fails for
the first maximum: from the second index of `(∞, 2, 0)`, the partial products are `2`, `0`, `0`.

Adapted from `EValuesResearch/ForLMLExplore/Probability/Independence/CycleLemma.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the statements are for a linearly ordered
group and for `ℝ≥0∞`.
-/

public section

namespace List

/-- **The cycle lemma**: a finite sequence with a product at most `1` in a linearly ordered
commutative monoid has a cyclic rotation with all its partial products at most `1`. -/
@[to_additive
/-- **The cycle lemma**: a finite sequence with a nonpositive sum in a linearly ordered commutative
additive monoid has a cyclic rotation with all its partial sums nonpositive. -/]
theorem exists_forall_prod_take_rotate_le_one {M : Type*} [CommMonoid M] [LinearOrder M]
    [IsOrderedMonoid M] {l : List M} (h : l.prod ≤ 1) :
    ∃ k, ∀ n, ((l.rotate k).take n).prod ≤ 1 := by
  -- `k` is the last index at which the partial product is maximal
  obtain ⟨k, hk, hmax⟩ := (Finset.range (l.length + 1)).exists_max_image
    (fun m ↦ toLex ((l.take m).prod, m)) ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff, Prod.Lex.toLex_le_toLex] at hk hmax
  refine ⟨k, fun n ↦ ?_⟩
  rw [rotate_eq_drop_append_take hk, take_append, prod_append, length_drop]
  rcases le_total n (l.length - k) with hn | hn
  · -- a partial product larger than `1` would give a later maximum
    rw [Nat.sub_eq_zero_of_le hn, take_zero, prod_nil, mul_one]
    by_contra! h1
    have hle : (l.take k).prod ≤ (l.take (k + n)).prod := by
      rw [take_add, prod_append]
      exact le_mul_of_one_le_right' h1.le
    obtain rfl : n = 0 := by
      have := hmax (k + n) (by omega)
      grind
    simp at h1
  · -- the partial product is at most the product of the whole sequence
    rw [take_of_length_le (by simpa using hn), take_take]
    calc (l.drop k).prod * (l.take (min (n - (l.length - k)) k)).prod
        ≤ (l.drop k).prod * (l.take k).prod := by
          gcongr
          exact (hmax _ (by omega)).elim le_of_lt fun h ↦ h.1.le
      _ = l.prod := by rw [mul_comm, prod_take_mul_prod_drop]
      _ ≤ 1 := h

end List
