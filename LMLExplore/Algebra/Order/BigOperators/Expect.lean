/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Bounds on the mean of a finite family

The mean `(∑ i ∈ s, f i) / #s` of a family over a nonempty finite set `s` lies between any bounds
of its entries. This is `Finset.le_expect` and `Finset.expect_le` for the average `𝔼 i ∈ s, f i`,
stated for the quotient of the sum by the cardinality, the form in which the empirical means of
samples are written. An average that reaches a bound of the entries forces every entry to equal
it, and the deviations of the entries from their average sum to `0`.

If the entries `p i` are the means of Bernoulli variables, the sum of the variances `p i (1 - p i)`
is at most the value `b (1 - b / #s)` at any other candidate `b ∈ [0, #s]` for the sum of the
means, plus the distance from `b` to this sum.

## Main statements

* `Finset.sum_div_card_mem_Icc`: if `f i ∈ [a, b]` for every `i ∈ s`, with `s` nonempty, then
  `(∑ i ∈ s, f i) / #s ∈ [a, b]`.
* `Finset.sum_one_sub_div_card`: the mean of the `1 - f i` is `1` minus the mean of the `f i`.
* `Finset.le_add_of_sum_div_card_le`: an entry within `D` of every entry is at most `D` plus any
  upper bound of the mean.
* `Finset.eq_of_forall_le_of_expect_le`, `Finset.eq_of_forall_le_of_le_expect`: if every entry is
  at least `a` and the average is at most `a`, every entry is `a`; and dually for an upper bound.
* `Finset.eq_expect_of_expect_notMem_Ioo`, `Fintype.eq_const_expect_of_expect_notMem_Ioo`: if the
  entries lie in `[a, b]` and their average does not lie in `(a, b)`, every entry is equal to the
  average.
* `Finset.sum_sub_expect`: the deviations of the entries from their average sum to `0`.
* `Finset.sum_mul_one_sub_le_add_abs_sub`: `∑ i ∈ s, p i (1 - p i)` is at most
  `b (1 - b / #s) + |b - ∑ i ∈ s, p i|` if `b` and `∑ i ∈ s, p i` are in `[0, #s]`.
-/

public section

open scoped BigOperators NNRat

namespace Finset

variable {ι K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The mean of the entries of a family over a nonempty finite set lies in every interval
`[a, b]` that contains these entries. -/
theorem sum_div_card_mem_Icc {s : Finset ι} (hs : s.Nonempty) {f : ι → K} {a b : K}
    (hf : ∀ i ∈ s, f i ∈ Set.Icc a b) : (∑ i ∈ s, f i) / #s ∈ Set.Icc a b := by
  rw [← expect_eq_sum_div_card]
  exact ⟨le_expect hs fun i hi ↦ (hf i hi).1, expect_le hs fun i hi ↦ (hf i hi).2⟩

/-- If `f j ≤ f i + D` for every `i ∈ s`, where `j ∈ s`, and the mean of the `f i` over `s` is at
most `B`, then `f j ≤ B + D`: an entry that is smallest up to `D` is at most the mean up to `D`. -/
theorem le_add_of_sum_div_card_le {s : Finset ι} {f : ι → K} {j : ι} (hj : j ∈ s) {B D : K}
    (hf : ∀ i ∈ s, f j ≤ f i + D) (hB : (∑ i ∈ s, f i) / #s ≤ B) : f j ≤ B + D :=
  calc f j = 𝔼 _i ∈ s, f j := (expect_const ⟨j, hj⟩ _).symm
    _ ≤ 𝔼 i ∈ s, (f i + D) := expect_le_expect hf
    _ = (∑ i ∈ s, f i) / #s + D := by
      rw [expect_add_distrib, expect_const ⟨j, hj⟩, expect_eq_sum_div_card]
    _ ≤ B + D := by gcongr

/-- The mean of the `1 - f i` over a nonempty finite set is `1` minus the mean of the `f i`. -/
theorem sum_one_sub_div_card {R : Type*} [DivisionRing R] [CharZero R] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → R) :
    (∑ i ∈ s, (1 - f i)) / #s = 1 - (∑ i ∈ s, f i) / #s := by
  have hs0 : (#s : R) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hs0]

section OrderedCancelAddCommMonoid

variable {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedCancelAddMonoid α]
  [Module ℚ≥0 α] [PosSMulStrictMono ℚ≥0 α]

/-- If every entry of a family over a finite set is at least `a` and their average is at most `a`,
then every entry is `a`. -/
theorem eq_of_forall_le_of_expect_le {s : Finset ι} {f : ι → α} {a : α} (hf : ∀ i ∈ s, a ≤ f i)
    (h : 𝔼 i ∈ s, f i ≤ a) {i : ι} (hi : i ∈ s) : f i = a :=
  (hf i hi).eq_or_lt.elim Eq.symm fun hlt ↦ ((lt_expect hf ⟨i, hi, hlt⟩).not_ge h).elim

/-- If every entry of a family over a finite set is at most `b` and their average is at least `b`,
then every entry is `b`. -/
theorem eq_of_forall_le_of_le_expect {s : Finset ι} {f : ι → α} {b : α} (hf : ∀ i ∈ s, f i ≤ b)
    (h : b ≤ 𝔼 i ∈ s, f i) {i : ι} (hi : i ∈ s) : f i = b :=
  (hf i hi).eq_or_lt.elim id fun hlt ↦ ((expect_lt hf ⟨i, hi, hlt⟩).not_ge h).elim

end OrderedCancelAddCommMonoid

section LinearOrderedCancelAddCommMonoid

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
  [Module ℚ≥0 α] [PosSMulStrictMono ℚ≥0 α]

/-- If the entries of a family over a finite set lie in `[a, b]` and their average does not lie in
`(a, b)`, then every entry is equal to the average. -/
theorem eq_expect_of_expect_notMem_Ioo {s : Finset ι} {f : ι → α} {a b : α}
    (hf : ∀ i ∈ s, f i ∈ Set.Icc a b) (h : 𝔼 i ∈ s, f i ∉ Set.Ioo a b) {i : ι} (hi : i ∈ s) :
    f i = 𝔼 j ∈ s, f j := by
  have ha := le_expect ⟨i, hi⟩ fun j hj ↦ (hf j hj).1
  have hb := expect_le ⟨i, hi⟩ fun j hj ↦ (hf j hj).2
  rcases le_or_gt (𝔼 j ∈ s, f j) a with h' | h'
  · rw [le_antisymm h' ha]
    exact eq_of_forall_le_of_expect_le (fun j hj ↦ (hf j hj).1) h' hi
  · have h' : b ≤ 𝔼 j ∈ s, f j := not_lt.1 fun hlt ↦ h ⟨h', hlt⟩
    rw [le_antisymm hb h']
    exact eq_of_forall_le_of_le_expect (fun j hj ↦ (hf j hj).2) h' hi

end LinearOrderedCancelAddCommMonoid

/-- The deviations of the entries of a family over a finite set from their average sum to `0`. -/
theorem sum_sub_expect {M : Type*} [AddCommGroup M] [Module ℚ≥0 M] (s : Finset ι) (f : ι → M) :
    ∑ i ∈ s, (f i - 𝔼 j ∈ s, f j) = 0 := by
  rw [sum_sub_distrib, sum_const, card_smul_expect, sub_self]

/-- **A sum of Bernoulli variances is at most the variance at any other average, plus the
deviation.** If the sum `∑ i ∈ s, p i` and a number `b` are in `[0, #s]`, then
`∑ i ∈ s, p i (1 - p i) ≤ b (1 - b / #s) + |b - ∑ i ∈ s, p i|`. -/
theorem sum_mul_one_sub_le_add_abs_sub {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset ι} {p : ι → R} {b : R}
    (hp : ∑ i ∈ s, p i ∈ Set.Icc 0 (#s : R)) (hb : b ∈ Set.Icc 0 (#s : R)) :
    ∑ i ∈ s, p i * (1 - p i) ≤ b * (1 - b / #s) + |b - ∑ i ∈ s, p i| := by
  set a := ∑ i ∈ s, p i with ha
  have hsum : ∑ i ∈ s, p i * (1 - p i) = a - ∑ i ∈ s, p i ^ 2 := by
    rw [ha, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  -- the Cauchy–Schwarz inequality
  have hsq : a ^ 2 / #s ≤ ∑ i ∈ s, p i ^ 2 := by
    simpa using sq_sum_div_le_sum_sq_div s p (g := 1) fun _ _ ↦ one_pos
  have hab0 : 0 ≤ (a + b) / #s := div_nonneg (add_nonneg hp.1 hb.1) (by positivity)
  have hab : (a + b) / #s ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith [hp.2, hb.2])
  calc ∑ i ∈ s, p i * (1 - p i)
    _ ≤ a - a ^ 2 / #s := by linarith
    _ = b * (1 - b / #s) + (b - a) * ((a + b) / #s - 1) := by ring
    _ ≤ b * (1 - b / #s) + |b - a| := by
      gcongr
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

end Finset

namespace Fintype

variable {ι α : Type*} [Fintype ι] [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
  [Module ℚ≥0 α] [PosSMulStrictMono ℚ≥0 α]

/-- If the entries of a family over a finite type lie in `[a, b]` and their average does not lie in
`(a, b)`, then the family is constant, equal to its average. -/
theorem eq_const_expect_of_expect_notMem_Ioo {f : ι → α} {a b : α} (hf : ∀ i, f i ∈ Set.Icc a b)
    (h : 𝔼 i, f i ∉ Set.Ioo a b) : f = fun _ ↦ 𝔼 i, f i :=
  funext fun i ↦
    Finset.eq_expect_of_expect_notMem_Ioo (fun i _ ↦ hf i) h (Finset.mem_univ i)

end Fintype
