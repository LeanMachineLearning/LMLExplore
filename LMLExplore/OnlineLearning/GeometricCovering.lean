/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric covering intervals

Strongly adaptive online learning algorithms restart copies of a learner on a family of intervals
of rounds, and combine the copies with a sleeping-experts algorithm [DGS15; Ora, §14.2.2]. To run
only a logarithmic number of copies at each round, the family consists of the **geometric covering
intervals**: for each level `k`, the consecutive intervals `[i * 2 ^ k, (i + 1) * 2 ^ k)` of length
`2 ^ k`, with index `i ≠ 0`. Their analysis rests on the decomposition of an arbitrary interval of
rounds into covering intervals whose lengths first increase and then decrease
[DGS15; Ora, Lemma 14.10]: summed over the decomposition, the regret bounds of the copies give the
regret bound on the interval.

The rounds are the positive integers, as in [Ora]: the covering intervals of index `i ≠ 0` do not
contain the round `0`. A learner whose rounds start at `0` uses them on the rounds `t + 1`.

## Main definitions

* `LMLExplore.OnlineLearning.coveringInterval k i`: the rounds `[i * 2 ^ k, (i + 1) * 2 ^ k)`, the
  covering interval of level `k` and index `i`.
* `LMLExplore.OnlineLearning.activeCovering t`: the pairs `(k, i)` of a level and a nonzero index
  whose covering interval contains the round `t`.

## Main statements

* `mem_coveringInterval_iff_div_eq`: the round `t` lies in the covering interval of level `k` and
  index `i` if and only if `t / 2 ^ k = i`.
* `mem_activeCovering`, `card_activeCovering`: the covering intervals of nonzero index containing
  a round `t ≠ 0` are those of index `t / 2 ^ k` with `2 ^ k ≤ t`, and there are `Nat.log 2 t + 1`
  of them [Ora, §14.2.2].
* `exists_unimodal_biUnion_coveringInterval_eq_Ico` [DGS15; Ora, Lemma 14.10]: for `s ≠ 0`, there
  is a cut point `m ∈ [s, s + τ]` such that the rounds `[s, m)` are the union of covering intervals
  of nonzero index whose lengths strictly increase from left to right, and the rounds
  `[m, s + τ)` the union of covering intervals of nonzero index whose lengths strictly decrease
  from left to right.
* `exists_pairwiseDisjoint_biUnion_coveringInterval_eq_Ico`: for `s ≠ 0`, the rounds
  `[s, s + τ)` are the disjoint union of covering intervals of nonzero index and of length at most
  `τ`, with at most two of each length.
* `sum_apply_fst_le_two_mul_sum_range`: a sum over such a decomposition of a nonnegative function of
  the levels is at most twice its sum over the levels `0, …, Nat.log 2 τ`.

## Implementation notes

The decomposition of [Ora] starts from the leftmost longest covering interval inside the interval.
Here the cut point `m` is the multiple of the largest power `2 ^ j` of `2` that has a multiple in
`[s, s + τ]`, and both `m - s` and `s + τ - m` are less than `2 ^ j`. The covering intervals on
each side of `m` then follow the binary digits of `m - s` and of `s + τ - m`.

## References

* [DGS15] A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly adaptive online learning*,
  ICML 2015.
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset

namespace LMLExplore.OnlineLearning

variable {a b k i k' i' t s : ℕ}

section CoveringInterval

/-- The **covering interval** of level `k` and index `i`: the `2 ^ k` rounds
`i * 2 ^ k, …, (i + 1) * 2 ^ k - 1` [DGS15; Ora, §14.2.2]. The geometric covering intervals are
those of nonzero index: those of level `k` partition the rounds `t ≥ 2 ^ k` into consecutive
intervals of length `2 ^ k`. -/
def coveringInterval (k i : ℕ) : Finset ℕ := Ico (i * 2 ^ k) ((i + 1) * 2 ^ k)

lemma coveringInterval_def (k i : ℕ) :
    coveringInterval k i = Ico (i * 2 ^ k) ((i + 1) * 2 ^ k) := (rfl)

@[simp]
lemma mem_coveringInterval : t ∈ coveringInterval k i ↔ i * 2 ^ k ≤ t ∧ t < (i + 1) * 2 ^ k := by
  rw [coveringInterval_def, mem_Ico]

/-- The round `t` lies in the covering interval of level `k` and index `t / 2 ^ k`, and in no other
covering interval of level `k`. -/
lemma mem_coveringInterval_iff_div_eq : t ∈ coveringInterval k i ↔ t / 2 ^ k = i := by
  rw [mem_coveringInterval, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos k),
    ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
  omega

@[simp]
lemma card_coveringInterval (k i : ℕ) : #(coveringInterval k i) = 2 ^ k := by
  rw [coveringInterval_def, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

@[simp]
lemma coveringInterval_nonempty (k i : ℕ) : (coveringInterval k i).Nonempty := by
  rw [← card_pos, card_coveringInterval]
  exact Nat.two_pow_pos k

lemma coveringInterval_subset_Ico_iff :
    coveringInterval k i ⊆ Ico a b ↔ a ≤ i * 2 ^ k ∧ (i + 1) * 2 ^ k ≤ b := by
  rw [coveringInterval_def,
    Ico_subset_Ico_iff (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one i) (Nat.two_pow_pos k))]

/-- If the covering intervals of a family of pairs of a level and an index have union `[a, b)`,
then the covering interval of each pair of the family starts at or after `a` and ends at or
before `b`. -/
lemma le_and_le_of_mem_of_biUnion_coveringInterval_eq_Ico {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ S) (h : S.biUnion (fun p ↦ coveringInterval p.1 p.2) = Ico a b) :
    a ≤ p.2 * 2 ^ p.1 ∧ (p.2 + 1) * 2 ^ p.1 ≤ b :=
  coveringInterval_subset_Ico_iff.1 ((subset_biUnion_of_mem _ hp).trans h.subset)

/-- Two covering intervals are disjoint when the first one ends before the second one starts. -/
lemma disjoint_coveringInterval_of_le (h : (i + 1) * 2 ^ k ≤ i' * 2 ^ k') :
    Disjoint (coveringInterval k i) (coveringInterval k' i') := by
  rw [disjoint_left]
  intro t ht ht'
  rw [mem_coveringInterval] at ht ht'
  omega

end CoveringInterval

section Active

/-- The **active covering intervals** at the round `t`: the pairs `(k, t / 2 ^ k)` of a level and
an index, for the levels `k` with `2 ^ k ≤ t`. They are the pairs of a level and a nonzero index
whose covering interval contains `t` (`mem_activeCovering`), and there are `Nat.log 2 t + 1` of them
for `t ≠ 0` (`card_activeCovering`) [Ora, §14.2.2]. -/
def activeCovering (t : ℕ) : Finset (ℕ × ℕ) := (range t.size).image fun k ↦ (k, t / 2 ^ k)

lemma activeCovering_def (t : ℕ) :
    activeCovering t = (range t.size).image fun k ↦ (k, t / 2 ^ k) := (rfl)

@[simp]
lemma mem_activeCovering {p : ℕ × ℕ} :
    p ∈ activeCovering t ↔ p.2 ≠ 0 ∧ t ∈ coveringInterval p.1 p.2 := by
  obtain ⟨k, i⟩ := p
  simp only [activeCovering_def, mem_image, mem_range, Nat.lt_size, Prod.mk.injEq,
    mem_coveringInterval_iff_div_eq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [ne_eq, Nat.div_eq_zero_iff, not_or, not_lt]
    exact ⟨(Nat.two_pow_pos k).ne', hk⟩
  · rintro ⟨hi, rfl⟩
    rw [ne_eq, Nat.div_eq_zero_iff, not_or, not_lt] at hi
    exact ⟨k, hi.2, rfl, rfl⟩

lemma card_activeCovering (ht : t ≠ 0) : #(activeCovering t) = Nat.log 2 t + 1 := by
  rw [activeCovering_def, card_image_of_injective _ fun k k' h ↦ (Prod.mk.inj h).1, card_range]
  refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self Nat.one_lt_two t)) ?_
  exact Nat.lt_size.2 (Nat.pow_log_le_self 2 ht)

end Active

section Decomposition

/-- The rounds `[m, m + r)`, for `m ≠ 0` a multiple of `2 ^ j` and `r < 2 ^ j`, are the union of
covering intervals of nonzero index and of level less than `j`, one for each binary digit of `r`,
the longest first. -/
private lemma exists_biUnion_coveringInterval_eq_Ico_add (j : ℕ) :
    ∀ m r : ℕ, m ≠ 0 → 2 ^ j ∣ m → r < 2 ^ j →
      ∃ R : Finset (ℕ × ℕ), (∀ p ∈ R, p.2 ≠ 0 ∧ p.1 < j) ∧
        R.biUnion (fun p ↦ coveringInterval p.1 p.2) = Ico m (m + r) ∧
        ∀ p ∈ R, ∀ p' ∈ R, p.1 ≤ p'.1 → p ≠ p' → (p'.2 + 1) * 2 ^ p'.1 ≤ p.2 * 2 ^ p.1 := by
  induction j with
  | zero =>
    intro m r _ _ hr
    obtain rfl : r = 0 := by simpa using hr
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    intro m r hm hdvd hr
    have hdvd' : 2 ^ j ∣ m := (pow_dvd_pow 2 j.le_succ).trans hdvd
    by_cases hrj : r < 2 ^ j
    · obtain ⟨R, h1, h2, h3⟩ := ih m r hm hdvd' hrj
      exact ⟨R, fun p hp ↦ ⟨(h1 p hp).1, (h1 p hp).2.trans j.lt_succ_self⟩, h2, h3⟩
    -- The longest covering interval is `[m, m + 2 ^ j)`, followed by those of `[m + 2 ^ j, m + r)`.
    obtain ⟨c, rfl⟩ := hdvd'
    rw [pow_succ] at hr
    obtain ⟨R, h1, h2, h3⟩ := ih (2 ^ j * c + 2 ^ j) (r - 2 ^ j) (by positivity)
      (dvd_add (dvd_mul_right _ _) dvd_rfl) (by omega)
    have hR : ∀ p ∈ R, 2 ^ j * c + 2 ^ j ≤ p.2 * 2 ^ p.1 := fun p hp ↦
      (le_and_le_of_mem_of_biUnion_coveringInterval_eq_Ico hp h2).1
    have hc : (c + 1) * 2 ^ j = 2 ^ j * c + 2 ^ j := by ring
    refine ⟨insert (j, c) R, ?_, ?_, ?_⟩
    · simp only [mem_insert, forall_eq_or_imp]
      refine ⟨⟨?_, j.lt_succ_self⟩, fun p hp ↦ ⟨(h1 p hp).1, (h1 p hp).2.trans j.lt_succ_self⟩⟩
      rintro rfl
      exact hm (mul_zero _)
    · have hblock : coveringInterval j c = Ico (2 ^ j * c) (2 ^ j * c + 2 ^ j) := by
        rw [coveringInterval_def, hc, mul_comm c]
      simp only [biUnion_insert, h2, hblock]
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      omega
    · simp only [mem_insert]
      rintro p (rfl | hp) p' (rfl | hp') hle hne
      · exact absurd rfl hne
      · dsimp only at hle
        exact absurd hle (not_le.2 (h1 p' hp').2)
      · simpa only [hc] using hR p hp
      · exact h3 p hp p' hp' hle hne

/-- The rounds `[m - r, m)`, for `m` a multiple of `2 ^ j` and `r < min m (2 ^ j)`, are the union
of covering intervals of nonzero index and of level less than `j`, one for each binary digit of
`r`, the longest last. -/
private lemma exists_biUnion_coveringInterval_eq_Ico_sub (j : ℕ) :
    ∀ m r : ℕ, r < m → 2 ^ j ∣ m → r < 2 ^ j →
      ∃ L : Finset (ℕ × ℕ), (∀ p ∈ L, p.2 ≠ 0 ∧ p.1 < j) ∧
        L.biUnion (fun p ↦ coveringInterval p.1 p.2) = Ico (m - r) m ∧
        ∀ p ∈ L, ∀ p' ∈ L, p.1 ≤ p'.1 → p ≠ p' → (p.2 + 1) * 2 ^ p.1 ≤ p'.2 * 2 ^ p'.1 := by
  induction j with
  | zero =>
    intro m r _ _ hr
    obtain rfl : r = 0 := by simpa using hr
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    intro m r hrm hdvd hr
    have hdvd' : 2 ^ j ∣ m := (pow_dvd_pow 2 j.le_succ).trans hdvd
    by_cases hrj : r < 2 ^ j
    · obtain ⟨L, h1, h2, h3⟩ := ih m r hrm hdvd' hrj
      exact ⟨L, fun p hp ↦ ⟨(h1 p hp).1, (h1 p hp).2.trans j.lt_succ_self⟩, h2, h3⟩
    -- The longest covering interval is `[m - 2 ^ j, m)`, preceded by those of `[m - r, m - 2 ^ j)`.
    obtain ⟨c, rfl⟩ := hdvd'
    rw [pow_succ] at hr
    -- `c ≥ 2`, since `2 ^ j * c > r ≥ 2 ^ j`
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero (by
      rintro rfl
      omega))
    have hd : d ≠ 0 := by
      rintro rfl
      omega
    have hm : 2 ^ j * (d + 1) = 2 ^ j * d + 2 ^ j := by ring
    obtain ⟨L, h1, h2, h3⟩ := ih (2 ^ j * d) (r - 2 ^ j) (by omega) (dvd_mul_right _ _)
      (by omega)
    have hL : ∀ p ∈ L, (p.2 + 1) * 2 ^ p.1 ≤ 2 ^ j * d := fun p hp ↦
      (le_and_le_of_mem_of_biUnion_coveringInterval_eq_Ico hp h2).2
    refine ⟨insert (j, d) L, ?_, ?_, ?_⟩
    · simp only [mem_insert, forall_eq_or_imp]
      exact ⟨⟨hd, j.lt_succ_self⟩, fun p hp ↦ ⟨(h1 p hp).1, (h1 p hp).2.trans j.lt_succ_self⟩⟩
    · have hblock : coveringInterval j d = Ico (2 ^ j * d) (2 ^ j * (d + 1)) := by
        rw [coveringInterval_def, mul_comm d, mul_comm (d + 1)]
      simp only [biUnion_insert, h2, hblock]
      rw [union_comm, Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      omega
    · simp only [mem_insert]
      rintro p (rfl | hp) p' (rfl | hp') hle hne
      · exact absurd rfl hne
      · dsimp only at hle
        exact absurd hle (not_le.2 (h1 p' hp').2)
      · simpa only [mul_comm d] using hL p hp
      · exact h3 p hp p' hp' hle hne

/-- For `s ≠ 0`, there is a multiple `m ∈ [s, s + τ]` of a power `2 ^ j` of `2` with
`m - s < 2 ^ j` and `s + τ - m < 2 ^ j`: the multiple of the largest power of `2` that has a
multiple in `[s, s + τ]`. -/
private lemma exists_two_pow_dvd_sub_lt (hs : s ≠ 0) (τ : ℕ) :
    ∃ m j, s ≤ m ∧ m ≤ s + τ ∧ 2 ^ j ∣ m ∧ m - s < 2 ^ j ∧ s + τ - m < 2 ^ j := by
  -- `j` is the largest exponent such that the largest multiple of `2 ^ j` below `s + τ` is at
  -- least `s`.
  let P : ℕ → Prop := fun j ↦ s ≤ (s + τ) / 2 ^ j * 2 ^ j
  set j := Nat.findGreatest P (s + τ)
  have hP : s ≤ (s + τ) / 2 ^ j * 2 ^ j :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) (by simp [P])
  have hdiv := Nat.div_add_mod (s + τ) (2 ^ j)
  have hmod := Nat.mod_lt (s + τ) (Nat.two_pow_pos j)
  rw [mul_comm] at hdiv
  refine ⟨(s + τ) / 2 ^ j * 2 ^ j, j, hP, Nat.div_mul_le_self _ _, dvd_mul_left _ _, ?_,
    by omega⟩
  by_contra! h
  -- Otherwise the multiple `(s + τ) / 2 ^ j * 2 ^ j - 2 ^ j` is also at least `s`, and one of the
  -- two is a multiple of `2 ^ (j + 1)`.
  have hP' : s ≤ (s + τ) / 2 ^ (j + 1) * 2 ^ (j + 1) := by
    have hq : (s + τ) / 2 ^ j - 1 ≤ (s + τ) / 2 ^ j / 2 * 2 := by omega
    calc s ≤ (s + τ) / 2 ^ j * 2 ^ j - 2 ^ j := by omega
      _ = ((s + τ) / 2 ^ j - 1) * 2 ^ j := (Nat.sub_one_mul _ _).symm
      _ ≤ (s + τ) / 2 ^ j / 2 * 2 * 2 ^ j := Nat.mul_le_mul_right _ hq
      _ = (s + τ) / 2 ^ (j + 1) * 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        ring
  have hjs : j + 1 ≤ s + τ := by
    have hq : (s + τ) / 2 ^ (j + 1) ≠ 0 := by
      intro hq
      rw [hq, zero_mul] at hP'
      omega
    have := Nat.div_mul_le_self (s + τ) (2 ^ (j + 1))
    have := Nat.le_mul_of_pos_left (2 ^ (j + 1)) (Nat.pos_of_ne_zero hq)
    have := (j + 1).lt_two_pow_self
    omega
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self j) hjs hP'

/-- **Geometric covering of an interval** [DGS15; Ora, Lemma 14.10]. For `s ≠ 0`, there is a cut
point `m ∈ [s, s + τ]` and two families `L` and `R` of pairs of a level and a nonzero index such
that:
* the covering intervals of `L` have union `[s, m)`, and their lengths strictly increase from left
  to right: of two distinct pairs of `L`, the one of smaller or equal level ends before the other
  starts;
* the covering intervals of `R` have union `[m, s + τ)`, and their lengths strictly decrease from
  left to right: of two distinct pairs of `R`, the one of larger or equal level ends before the
  other starts.

In particular the covering intervals of `L` and `R` are pairwise disjoint, with at most two of
each length (`exists_pairwiseDisjoint_biUnion_coveringInterval_eq_Ico`). -/
theorem exists_unimodal_biUnion_coveringInterval_eq_Ico (hs : s ≠ 0) (τ : ℕ) :
    ∃ m ∈ Icc s (s + τ), ∃ L R : Finset (ℕ × ℕ), (∀ p ∈ L ∪ R, p.2 ≠ 0) ∧
      L.biUnion (fun p ↦ coveringInterval p.1 p.2) = Ico s m ∧
      R.biUnion (fun p ↦ coveringInterval p.1 p.2) = Ico m (s + τ) ∧
      (∀ p ∈ L, ∀ p' ∈ L, p.1 ≤ p'.1 → p ≠ p' → (p.2 + 1) * 2 ^ p.1 ≤ p'.2 * 2 ^ p'.1) ∧
      ∀ p ∈ R, ∀ p' ∈ R, p.1 ≤ p'.1 → p ≠ p' → (p'.2 + 1) * 2 ^ p'.1 ≤ p.2 * 2 ^ p.1 := by
  obtain ⟨m, j, hsm, hmn, hdvd, hl, hr⟩ := exists_two_pow_dvd_sub_lt hs τ
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_biUnion_coveringInterval_eq_Ico_sub j m (m - s) (by omega)
    hdvd hl
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_biUnion_coveringInterval_eq_Ico_add j m (s + τ - m)
    (by omega) hdvd hr
  refine ⟨m, mem_Icc.2 ⟨hsm, hmn⟩, L, R, ?_, ?_, ?_, hL3, hR3⟩
  · simp only [mem_union]
    rintro p (hp | hp)
    exacts [(hL1 p hp).1, (hR1 p hp).1]
  · rwa [Nat.sub_sub_self hsm] at hL2
  · rwa [Nat.add_sub_cancel' hmn] at hR2

/-- For `s ≠ 0`, the rounds `[s, s + τ)` are the disjoint union of covering intervals of nonzero
index and of length at most `τ`, with at most two of each length [DGS15; Ora, Lemma 14.10]. -/
theorem exists_pairwiseDisjoint_biUnion_coveringInterval_eq_Ico (hs : s ≠ 0) (τ : ℕ) :
    ∃ C : Finset (ℕ × ℕ), (∀ p ∈ C, p.2 ≠ 0 ∧ 2 ^ p.1 ≤ τ) ∧ (∀ k, #{p ∈ C | p.1 = k} ≤ 2) ∧
      (C : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ coveringInterval p.1 p.2) ∧
      C.biUnion (fun p ↦ coveringInterval p.1 p.2) = Ico s (s + τ) := by
  obtain ⟨m, hm, L, R, h0, hL, hR, hLo, hRo⟩ :=
    exists_unimodal_biUnion_coveringInterval_eq_Ico hs τ
  rw [mem_Icc] at hm
  have hLm : ∀ p ∈ L, (p.2 + 1) * 2 ^ p.1 ≤ m := fun p hp ↦
    (le_and_le_of_mem_of_biUnion_coveringInterval_eq_Ico hp hL).2
  have hRm : ∀ p ∈ R, m ≤ p.2 * 2 ^ p.1 := fun p hp ↦
    (le_and_le_of_mem_of_biUnion_coveringInterval_eq_Ico hp hR).1
  have hU : (L ∪ R).biUnion (fun p ↦ coveringInterval p.1 p.2) = Ico s (s + τ) := by
    rw [union_biUnion, hL, hR, Ico_union_Ico_eq_Ico hm.1 hm.2]
  -- Two distinct covering intervals of the decomposition are one after the other.
  have hsep : ∀ p ∈ L ∪ R, ∀ p' ∈ L ∪ R, p ≠ p' →
      (p.2 + 1) * 2 ^ p.1 ≤ p'.2 * 2 ^ p'.1 ∨ (p'.2 + 1) * 2 ^ p'.1 ≤ p.2 * 2 ^ p.1 := by
    simp only [mem_union]
    rintro p (hp | hp) p' (hp' | hp') hne
    · rcases le_total p.1 p'.1 with h | h
      exacts [Or.inl (hLo p hp p' hp' h hne), Or.inr (hLo p' hp' p hp h hne.symm)]
    · exact Or.inl ((hLm p hp).trans (hRm p' hp'))
    · exact Or.inr ((hLm p' hp').trans (hRm p hp))
    · rcases le_total p.1 p'.1 with h | h
      exacts [Or.inr (hRo p hp p' hp' h hne), Or.inl (hRo p' hp' p hp h hne.symm)]
  -- On each side of the cut point, there is at most one covering interval of each level.
  have hone : ∀ C, C ⊆ L ∨ C ⊆ R → ∀ k, #{p ∈ C | p.1 = k} ≤ 1 := by
    intro C hC k
    rw [card_le_one]
    intro p hp p' hp'
    rw [mem_filter] at hp hp'
    by_contra hne
    have h1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one p.2) (Nat.two_pow_pos p.1)
    have h2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one p'.2) (Nat.two_pow_pos p'.1)
    have hle : p.1 ≤ p'.1 := (hp.2.trans hp'.2.symm).le
    have hle' : p'.1 ≤ p.1 := (hp'.2.trans hp.2.symm).le
    rcases hC with hC | hC
    · have := hLo p (hC hp.1) p' (hC hp'.1) hle hne
      have := hLo p' (hC hp'.1) p (hC hp.1) hle' (Ne.symm hne)
      omega
    · have := hRo p (hC hp.1) p' (hC hp'.1) hle hne
      have := hRo p' (hC hp'.1) p (hC hp.1) hle' (Ne.symm hne)
      omega
  refine ⟨L ∪ R, fun p hp ↦ ⟨h0 p hp, ?_⟩, fun k ↦ ?_, fun p hp p' hp' hne ↦ ?_, hU⟩
  · have := le_and_le_of_mem_of_biUnion_coveringInterval_eq_Ico hp hU
    rw [add_one_mul] at this
    omega
  · rw [filter_union]
    exact (card_union_le _ _).trans (add_le_add (hone L (Or.inl le_rfl) k)
      (hone R (Or.inr le_rfl) k))
  · rcases hsep p hp p' hp' hne with h | h
    exacts [disjoint_coveringInterval_of_le h, (disjoint_coveringInterval_of_le h).symm]

/-- A sum over covering intervals of length at most `τ`, with at most two of each length, of a
nonnegative function of their levels is at most twice the sum of this function over the levels
`0, …, Nat.log 2 τ`. With `exists_pairwiseDisjoint_biUnion_coveringInterval_eq_Ico`, this bounds
sums over the decomposition of an interval of `τ` rounds. -/
lemma sum_apply_fst_le_two_mul_sum_range {C : Finset (ℕ × ℕ)} {τ : ℕ} (hτ : ∀ p ∈ C, 2 ^ p.1 ≤ τ)
    (hC : ∀ k, #{p ∈ C | p.1 = k} ≤ 2) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ p ∈ C, f p.1 ≤ 2 * ∑ k ∈ range (Nat.log 2 τ + 1), f k := by
  have hmaps : ∀ p ∈ C, p.1 ∈ range (Nat.log 2 τ + 1) := fun p hp ↦
    mem_range_succ_iff.2 (Nat.le_log_of_pow_le Nat.one_lt_two (hτ p hp))
  rw [← sum_fiberwise_of_maps_to' hmaps, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mod_cast hC k) (hf k)

end Decomposition

end LMLExplore.OnlineLearning
