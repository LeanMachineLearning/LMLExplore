/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Nth

/-!
# The counts and the `k`-th numbers of two predicates that agree below a bound

For a predicate `p` on `ℕ`, `Nat.count p n` is the number of `s < n` satisfying `p`, and
`Nat.nth p k` the `k`-th of all the numbers satisfying `p`. This file compares the counts and the
`k`-th numbers of two predicates that agree below `n`. These facts are used to index the
subsequence of the rounds `s < n` satisfying `p`, such as the rounds of nonzero feedback of an
online learner, by `k < Nat.count p n`.

## Main statements

* `Nat.count_eq_count_of_forall_lt_iff`, `Nat.nth_eq_nth_of_forall_lt_iff`: two predicates that
  agree below `n` have the same count at `n` and the same `k`-th number for `k` below this count.
-/

public section

namespace Nat

variable {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n k : ℕ}

/-- Two predicates that agree below `n` have the same number of `s < n` satisfying them. -/
theorem count_eq_count_of_forall_lt_iff (hpq : ∀ s < n, p s ↔ q s) : count p n = count q n :=
  (count_mono_left fun s hs ↦ (hpq s hs).1).antisymm (count_mono_left fun s hs ↦ (hpq s hs).2)

omit [DecidablePred p] in
/-- Two predicates that agree below `n` have the same `k`-th number, for `k` below the number of
`s < n` satisfying them. -/
theorem nth_eq_nth_of_forall_lt_iff (hpq : ∀ s < n, p s ↔ q s) (hk : k < count q n) :
    nth p k = nth q k := by
  classical
  -- the `k`-th number satisfying `q` is below `n`, so it satisfies `p`, with `k` numbers
  -- satisfying `p` below it
  have h_lt : nth q k < n := nth_lt_of_lt_count hk
  have h_card (hf : (Set.ofPred q).Finite) : k < hf.toFinset.card :=
    hk.trans_le (count_le_card hf n)
  have hp : p (nth q k) := (hpq _ h_lt).mpr (nth_mem k h_card)
  have h_count : count p (nth q k) = k := by
    rw [count_eq_count_of_forall_lt_iff fun s hs ↦ hpq s (hs.trans h_lt), count_nth h_card]
  rw [← nth_count hp, h_count]

end Nat
