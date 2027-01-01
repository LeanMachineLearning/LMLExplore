/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Floor.Div

/-!
# Ceiling division of natural numbers: sums and large numerators

The ceiling division `n ⌈/⌉ q` of natural numbers is the number of blocks of size `q` that cover
`n` objects. For `0 < q`, the covering wastes less than one block: `(n ⌈/⌉ q) * q < n + q`, from
Tau Ceti's `Nat.le_ceilDiv_iff_mul_lt`. This file sums this bound over a finite family, and gives
the behavior of `n ⌈/⌉ q` for large `n`.

The sums are used to round a family `f` of counts with sum at most `n`: with `m = n ⌈/⌉ q`, the
family is at most `m` times the family `f i ⌈/⌉ m`, whose sum is at most `q + #s`, a bound that does
not depend on `n`.

## Main statements

* `Nat.mul_sum_ceilDiv_le`: `b * ∑ i ∈ s, f i ⌈/⌉ b ≤ ∑ i ∈ s, f i + #s * b`.
* `Nat.sum_ceilDiv_ceilDiv_le`: if `∑ i ∈ s, f i ≤ n` and `0 < q`, then
  `∑ i ∈ s, f i ⌈/⌉ (n ⌈/⌉ q) ≤ q + #s`.
* `Nat.tendsto_ceilDiv_atTop`: `n ⌈/⌉ q → ∞` as `n → ∞`, for `0 < q`.
* `LMLExplore.ceilDiv_ne_zero`: `b ⌈/⌉ a ≠ 0` for `0 < a` and `b ≠ 0` in a canonically ordered
  monoid.
* `LMLExplore.exists_add_mul_lt_and_eventually_mul_ceilDiv_le`: if `0 ≤ D < c`, there are `q` and
  `s` with `(q + K) * D < s` and `s * (n ⌈/⌉ q) ≤ c * n` for all large `n`.

## Implementation notes

`LMLExplore.exists_add_mul_lt_and_eventually_mul_ceilDiv_le` is adapted from `exists_precision` in
`EValuesResearch/Results/SeveralAnswers/StrongConverse.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open Filter

namespace Nat

variable {ι : Type*}

/-- The sum over `i ∈ s` of the ceiling divisions `f i ⌈/⌉ b`, multiplied by `b`, exceeds the sum
of `f` by at most `b` for each element of `s`. -/
lemma mul_sum_ceilDiv_le (s : Finset ι) (f : ι → ℕ) (b : ℕ) :
    b * ∑ i ∈ s, f i ⌈/⌉ b ≤ ∑ i ∈ s, f i + s.card * b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  calc b * ∑ i ∈ s, f i ⌈/⌉ b
  _ = ∑ i ∈ s, (f i ⌈/⌉ b) * b := by rw [mul_comm, Finset.sum_mul]
  _ ≤ ∑ i ∈ s, (f i + b) :=
    Finset.sum_le_sum fun i _ ↦ ((le_ceilDiv_iff_mul_lt hb).1 le_rfl).le
  _ = ∑ i ∈ s, f i + s.card * b := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

/-- **Rounding a family of counts.** If the sum of `f` over `s` is at most `n` and `0 < q`, the sum
over `s` of the ceiling divisions of `f` by `n ⌈/⌉ q` is at most `q + #s`, whatever `n` is. -/
lemma sum_ceilDiv_ceilDiv_le {s : Finset ι} {f : ι → ℕ} {n q : ℕ} (hq : 0 < q)
    (h : ∑ i ∈ s, f i ≤ n) : ∑ i ∈ s, f i ⌈/⌉ (n ⌈/⌉ q) ≤ q + s.card := by
  rcases Nat.eq_zero_or_pos (n ⌈/⌉ q) with h0 | h0
  · simp [h0]
  refine Nat.le_of_mul_le_mul_left ?_ h0
  calc (n ⌈/⌉ q) * ∑ i ∈ s, f i ⌈/⌉ (n ⌈/⌉ q)
  _ ≤ ∑ i ∈ s, f i + s.card * (n ⌈/⌉ q) := mul_sum_ceilDiv_le s f _
  _ ≤ q * (n ⌈/⌉ q) + s.card * (n ⌈/⌉ q) := by
    gcongr
    exact h.trans (le_smul_ceilDiv hq)
  _ = (n ⌈/⌉ q) * (q + s.card) := by ring

/-- For `0 < q`, the ceiling division `n ⌈/⌉ q` tends to infinity with `n`. -/
lemma tendsto_ceilDiv_atTop {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ n ⌈/⌉ q) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨q * b, fun _ hn ↦
    Nat.le_of_mul_le_mul_left (hn.trans (le_smul_ceilDiv hq)) hq⟩

end Nat

namespace LMLExplore

/-- In a canonically ordered monoid, the ceiling division of `b ≠ 0` by `a > 0` is not `0`. -/
lemma ceilDiv_ne_zero {α β : Type*} [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β]
    [PartialOrder β] [CanonicallyOrderedAdd β] [SMulZeroClass α β] [CeilDiv α β] {a : α} {b : β}
    (ha : 0 < a) (hb : b ≠ 0) : b ⌈/⌉ a ≠ 0 := fun h ↦
  hb (nonpos_iff_eq_zero.1 (by simpa [h] using le_smul_ceilDiv (b := b) ha))

/-- **Constants for blocks of size `q`.** Let `0 ≤ D < c` and let `K` be a natural number. There are
a block size `q > 0` and a real `s > (q + K) * D` such that `s` times the number `n ⌈/⌉ q` of blocks
is at most `c * n` for all large `n`: the `K` additional units of each block, and the last block,
cost less than the margin between `D` and `c`. -/
lemma exists_add_mul_lt_and_eventually_mul_ceilDiv_le {D c : ℝ} (hD : 0 ≤ D) (hDc : D < c)
    (K : ℕ) : ∃ (q : ℕ) (s : ℝ), 0 < q ∧ (q + K) * D < s ∧
      ∀ᶠ n : ℕ in atTop, s * (n ⌈/⌉ q : ℕ) ≤ c * n := by
  obtain ⟨q, hq⟩ := exists_nat_gt (K * D / (c - D))
  rw [div_lt_iff₀ (sub_pos.2 hDc)] at hq
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [h, Nat.cast_zero, zero_mul] at hq
    exact absurd hq (not_lt.2 (by positivity))
  obtain ⟨s, hs1, hs2⟩ := exists_between (show (q + K) * D < c * q by linarith)
  have hs0 : 0 ≤ s := (by positivity : 0 ≤ (q + K) * D).trans hs1.le
  refine ⟨q, s, hq0, hs1, ?_⟩
  -- `q` times the bound: `s * ((n ⌈/⌉ q) * q) ≤ s * (n + q) ≤ c * q * n` for large `n`
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (s * q / (c * q - s))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h1 : s * q < n * (c * q - s) :=
    (div_lt_iff₀ (sub_pos.2 hs2)).1 (hn₀.trans_le (by exact_mod_cast hn))
  have h2 : ((n ⌈/⌉ q : ℕ) * q : ℝ) ≤ n + q := by
    exact_mod_cast ((Nat.le_ceilDiv_iff_mul_lt hq0).1 le_rfl).le
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hq0 : (0 : ℝ) < q)
  linarith [mul_le_mul_of_nonneg_left h2 hs0]

end LMLExplore
