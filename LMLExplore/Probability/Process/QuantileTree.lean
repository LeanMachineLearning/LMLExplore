/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Data.Fin.Tuple.OrderStatistic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The tree of the quantiles of a sample

Let `y₍₁₎ ≤ … ≤ y₍ₙ₎` be the ordered values of the first `n` terms of a sequence `x` in a linear
order, with `y₍₀₎ = ⊥`. For a level `j`, let `r = n / 2 ^ j`. The points of the level `j` of the
tree are the `y₍ᵢᵣ₎` for the indices `i < 2 ^ j`, followed by `⊤` for the indices `i ≥ 2 ^ j`. If
`2 ^ (j + 1)` divides `n`, the points of the level `j` are the points of even index of the level
`j + 1`.

A value `v` is between two consecutive points of the level `j`, `v_j ≤ v < v_j⁺`. If `2 ^ J` divides
`n`, the half-line `(-∞, v]` is the disjoint union of the *links* `(v_{j-1}, v_j]`, `1 ≤ j ≤ J`, and
of `(v_J, v]`, which is a part of the *cell* `(v_J, v_J⁺)`. A cell of a level `j ≤ J` contains at
most `n / 2 ^ j` of the first `n` terms, also if some of them are equal, since it does not contain
its ends.

This is the partition used to bound the deviations of an empirical distribution function by a
chaining over the quantiles of past observations. The links and the cells are defined by their level
and their index, which do not depend on the data: the link of index `i` is a random set, known when
the first `n` observations are, and a union bound over the values `v` is a union bound over the
indices. The level `j` has at most `2 ^ j` nonempty cells and at most `2 ^ (j - 1)` nonempty links.
The index `quantileIndex x n j v` gives the link and the cell of a value `v`.

The deviations are bounded for the next `N` terms, of index `s ∈ [n, n + N)`. The tree is *balanced*
for these terms if each cell of a level `j ≤ J` contains at most `c N / 2 ^ j` of them, for a
constant `c`. If `2 ^ (j + 1)` divides `n`, the link of a value `v` of a level `j + 1 ≤ J + 1` then
contains at most `c N / 2 ^ j` of them.

## Main definitions

* `ProbabilityTheory.quantilePoint x n j i`: the point of index `i` of the level `j`, in the linear
  order with `⊥` and `⊤` added.
* `ProbabilityTheory.quantileIndex x n j v`: the largest index of a point of the level `j` that is
  at most `v`.
* `ProbabilityTheory.quantileFloor x n j v`: the largest point `v_j` of the level `j` that is at
  most `v`.
* `ProbabilityTheory.quantileLink x n j i`: the link of index `i` of the level `j`, from the last
  point of even index `≤ i` (excluded) to the point of index `i` (included).
* `ProbabilityTheory.quantileCell x n j i`: the cell of index `i` of the level `j`, the open
  interval between the points of indices `i` and `i + 1`.
* `ProbabilityTheory.quantileRemainder x n j v`: the interval `(v_j, v]`, which is what the links of
  `v` of the levels `1, …, j` do not cover of the half-line below `v`.
* `ProbabilityTheory.IsBalancedQuantileTree x n J N c`: each cell of each level `j ≤ J` contains at
  most `c N / 2 ^ j` of the terms of index `s ∈ [n, n + N)`.

## Main statements

* `ProbabilityTheory.le_quantileIndex_iff`: an index is at most `quantileIndex x n j v` if and only
  if its point is at most `v`.
* `ProbabilityTheory.biUnion_quantileLink_union_quantileRemainder`,
  `ProbabilityTheory.pairwiseDisjoint_quantileLink`,
  `ProbabilityTheory.disjoint_quantileLink_quantileRemainder`: if `2 ^ J` divides `n` and `r ≤ J`,
  then `(v_r, v]` is the disjoint union of the links of `v` of the levels `r + 1, …, J` and of
  `(v_J, v]`. For `r = 0` it is the half-line below `v`.
* `ProbabilityTheory.exists_eq_two_mul_add_one_of_nonempty_quantileLink`: a nonempty link of the
  level `j` has the index `2 * k + 1` for some `k < 2 ^ (j - 1)`.
* `ProbabilityTheory.nonempty_quantileLink_iff`: a link of the level `j` of index `i < 2 ^ j` is
  nonempty if and only if it contains one of the first `n` terms.
* `ProbabilityTheory.nonempty_quantileLink_quantileIndex_iff`: if `2 ^ (j + 1)` divides `n`, the
  link of `v` of the level `j + 1` is nonempty if and only if `v_j < v_{j+1}`.
* `ProbabilityTheory.quantileLink_quantileIndex_subset_quantileCell`: if `2 ^ (j + 1)` divides `n`,
  the link of `v` of the level `j + 1` is contained in the cell of `v` of the level `j`.
* `ProbabilityTheory.card_filter_mem_quantileCell_le`: if `2 ^ j` divides `n`, a cell of the level
  `j` contains at most `n / 2 ^ j` of the first `n` terms.
* `ProbabilityTheory.quantileIndex_congr`, `ProbabilityTheory.mem_quantileLink_congr`,
  `ProbabilityTheory.mem_quantileCell_congr`: the index of a value, and whether a value is in a link
  or in a cell, only depend on its comparisons with the first `n` terms. So they are invariant under
  strictly increasing maps.
* `ProbabilityTheory.measurable_quantileIndex`, `ProbabilityTheory.measurableSet_mem_quantileLink`,
  `ProbabilityTheory.measurableSet_mem_quantileCell`: for random variables with values in a second
  countable space with a closed order, these are measurable for every σ-algebra for which the value
  and the first `n` observations are.
* `ProbabilityTheory.measureReal_quantileRemainder_eq_sum_add`: in a space with a closed order, if
  `2 ^ J` divides `n` and `r ≤ J`, the measure of `(v_r, v]` for a finite measure is the sum of
  those of the links of `v` of the levels `r + 1, …, J` and of `(v_J, v]`.
* `ProbabilityTheory.isBalancedQuantileTree_add_one_iff`: the tree with the levels `j ≤ J + 1` is
  balanced if and only if the tree with the levels `j ≤ J` is, and the cells of the level `J + 1`
  contain at most `c N / 2 ^ (J + 1)` of the next `N` terms.
* `ProbabilityTheory.IsBalancedQuantileTree.sum_indicator_quantileLink_le`: if the tree is balanced,
  `j ≤ J`, `2 ^ (j + 1)` divides `n` and `t ≤ n + N`, then the link of `v` of the level `j + 1`
  contains at most `c N / 2 ^ j` of the terms of index `s ∈ [n, t)`.
* `ProbabilityTheory.isBalancedQuantileTree_congr`: whether a tree is balanced only depends on the
  order of the first `n + N` terms.
* `ProbabilityTheory.measurableSet_isBalancedQuantileTree`: for random variables with values in a
  second countable space with a closed order, the event that the tree is balanced is measurable.

## Implementation notes

The points are in `WithBotTop α`, which is `[-∞, +∞]` for real observations, and the links and the
cells are sets of `α`. The results are for the index of a value, the largest one if several points
are equal: with this choice the index at the level `j` is half of the index at the level `j + 1`,
and the repeated values need no special treatment.

This file is adapted from `EValuesResearch/Results/DistributionBands/Tree.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the sequence is real and the links and the
cells are defined by the value `v`. The lemma on the measure of the partition is adapted from
`EValuesResearch/Results/DistributionBands/Chaining.lean` there.

The definition and the lemmas on balanced trees are adapted from `Balanced.lean`,
`BalancedWidth.lean` and `Width.lean` in `EValuesResearch/Results/DistributionBands/`, in the same
repository at commit `d64e10e`. There the number of terms in the links is a part of the definition.
Here it is a consequence for the links of the values `v`, since the link of a value is contained in
the cell of this value at the previous level. If some of the first `n` terms are equal, this can be
false for a link that is not the link of a value.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 66, *Confidence bands for distribution functions: arbitrary dependence
  does not cost a logarithm*.
-/

public section

open LMLExplore MeasureTheory
open scoped Finset

namespace ProbabilityTheory

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {x : ℕ → α} {n i j k r J : ℕ} {u v : α}

/-! ### The points of a level -/

/-- The **point of index `i` of the level `j`** of the tree of the quantiles of the first `n` terms
of `x`: `⊥` for `i = 0`, the value of rank `i * (n / 2 ^ j)` among these terms for `i < 2 ^ j`, and
`⊤` for `2 ^ j ≤ i`. -/
noncomputable def quantilePoint (x : ℕ → α) (n j i : ℕ) : WithBotTop α :=
  if i < 2 ^ j then extendedOrderStatistic (fun s : Fin n ↦ x s) (i * (n / 2 ^ j)) else ⊤

/-- The points of index `i < 2 ^ j` of the level `j` are the values of ranks `i * (n / 2 ^ j)`. -/
lemma quantilePoint_of_lt (x : ℕ → α) (n : ℕ) (hi : i < 2 ^ j) :
    quantilePoint x n j i = extendedOrderStatistic (fun s : Fin n ↦ x s) (i * (n / 2 ^ j)) :=
  ite_eq_left hi

/-- The points of index `i ≥ 2 ^ j` of the level `j` are `⊤`. -/
lemma quantilePoint_of_le (x : ℕ → α) (n : ℕ) (hi : 2 ^ j ≤ i) : quantilePoint x n j i = ⊤ :=
  ite_eq_right hi.not_gt

/-- The point of index `0` is `⊥`. -/
@[simp]
lemma quantilePoint_zero (x : ℕ → α) (n j : ℕ) : quantilePoint x n j 0 = ⊥ := by
  simp [quantilePoint_of_lt]

/-- The point of index `i` is at most `v` if and only if `i < 2 ^ j` and at least `i * (n / 2 ^ j)`
of the first `n` terms are at most `v`. -/
lemma quantilePoint_le_coe_iff :
    quantilePoint x n j i ≤ v ↔ i < 2 ^ j ∧ i * (n / 2 ^ j) ≤ #{s ∈ Finset.range n | x s ≤ v} := by
  rcases lt_or_ge i (2 ^ j) with hi | hi
  · simp only [quantilePoint_of_lt x n hi, hi, true_and, extendedOrderStatistic_le_coe_iff,
      Finset.card_filter, Finset.sum_range]
  · simp [quantilePoint_of_le, hi]

/-- The point of index `i` is less than `v` if and only if `i < 2 ^ j` and at least
`i * (n / 2 ^ j)` of the first `n` terms are less than `v`. -/
lemma quantilePoint_lt_coe_iff :
    quantilePoint x n j i < v ↔ i < 2 ^ j ∧ i * (n / 2 ^ j) ≤ #{s ∈ Finset.range n | x s < v} := by
  rcases lt_or_ge i (2 ^ j) with hi | hi
  · simp only [quantilePoint_of_lt x n hi, hi, true_and, extendedOrderStatistic_lt_coe_iff,
      Finset.card_filter, Finset.sum_range]
  · simp [quantilePoint_of_le, hi]

/-- The points of a level are nondecreasing in the index. -/
lemma monotone_quantilePoint (x : ℕ → α) (n j : ℕ) : Monotone (quantilePoint x n j) := by
  intro i k hik
  rcases lt_or_ge k (2 ^ j) with hk | hk
  · rw [quantilePoint_of_lt x n hk, quantilePoint_of_lt x n (hik.trans_lt hk)]
    exact monotone_extendedOrderStatistic _ (Nat.mul_le_mul_right _ hik)
  · simp [quantilePoint_of_le x n hk]

/-- The point of index `i` is `⊥` if and only if `i < 2 ^ j` and its rank `i * (n / 2 ^ j)` is
`0`. -/
lemma quantilePoint_eq_bot_iff :
    quantilePoint x n j i = ⊥ ↔ i < 2 ^ j ∧ i * (n / 2 ^ j) = 0 := by
  rcases lt_or_ge i (2 ^ j) with hi | hi
  · simp [quantilePoint_of_lt x n hi, hi]
  · simp [quantilePoint_of_le x n hi, hi.not_gt]

/-- A point of index `i < 2 ^ j` that is not `⊥` is one of the first `n` terms. -/
lemma exists_quantilePoint_eq_coe (hi : i < 2 ^ j) (h : quantilePoint x n j i ≠ ⊥) :
    ∃ s < n, quantilePoint x n j i = x s := by
  rw [quantilePoint_of_lt x n hi] at h ⊢
  obtain ⟨s, hs⟩ := exists_extendedOrderStatistic_eq_coe (fun s : Fin n ↦ x s)
    (extendedOrderStatistic_eq_bot_iff.not.1 h)
    ((Nat.mul_le_mul_right _ hi.le).trans (Nat.mul_div_le n _))
  exact ⟨s, s.isLt, hs⟩

/-- If `2 ^ (j + 1)` divides `n`, the points of the level `j` are the points of even index of the
level `j + 1`. -/
lemma quantilePoint_add_one_two_mul (x : ℕ → α) (hn : 2 ^ (j + 1) ∣ n) (i : ℕ) :
    quantilePoint x n (j + 1) (2 * i) = quantilePoint x n j i := by
  rcases lt_or_ge i (2 ^ j) with hi | hi
  · obtain ⟨m, rfl⟩ := hn
    have h1 : 2 ^ (j + 1) * m / 2 ^ (j + 1) = m := Nat.mul_div_cancel_left _ (by positivity)
    have h2 : 2 ^ (j + 1) * m / 2 ^ j = 2 * m := by
      rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    rw [quantilePoint_of_lt x _ hi, quantilePoint_of_lt x _ (by omega), h1, h2]
    congr 1
    ring
  · rw [quantilePoint_of_le x n hi, quantilePoint_of_le x n (by omega)]

/-! ### The index of a value, and the largest point below it -/

/-- The **index of the value `v`** at the level `j` of the tree of the quantiles of the first `n`
terms of `x`: the largest index of a point that is at most `v`. -/
noncomputable def quantileIndex (x : ℕ → α) (n j : ℕ) (v : α) : ℕ :=
  Nat.findGreatest (fun i ↦ quantilePoint x n j i ≤ v) (2 ^ j)

/-- An index is at most the index of `v` if and only if its point is at most `v`. -/
lemma le_quantileIndex_iff : i ≤ quantileIndex x n j v ↔ quantilePoint x n j i ≤ v := by
  refine ⟨fun h ↦ (monotone_quantilePoint x n j h).trans ?_, fun h ↦
    Nat.le_findGreatest (quantilePoint_le_coe_iff.1 h).1.le h⟩
  exact Nat.findGreatest_spec (P := fun i ↦ quantilePoint x n j i ≤ v) (Nat.zero_le _) (by simp)

/-- An index is larger than the index of `v` if and only if its point is larger than `v`. -/
lemma quantileIndex_lt_iff : quantileIndex x n j v < i ↔ v < quantilePoint x n j i :=
  lt_iff_lt_of_le_iff_le le_quantileIndex_iff

/-- The index of a value at the level `j` is less than `2 ^ j`. -/
lemma quantileIndex_lt (x : ℕ → α) (n j : ℕ) (v : α) : quantileIndex x n j v < 2 ^ j := by
  simp [quantileIndex_lt_iff, quantilePoint_of_le, lt_top_iff_ne_top]

/-- The index of a value at the level `0` is `0`. -/
@[simp]
lemma quantileIndex_level_zero (x : ℕ → α) (n : ℕ) (v : α) : quantileIndex x n 0 v = 0 :=
  Nat.lt_one_iff.1 (quantileIndex_lt x n 0 v)

/-- The index of a value is nondecreasing in the value. -/
lemma monotone_quantileIndex (x : ℕ → α) (n j : ℕ) : Monotone (quantileIndex x n j) := fun _ _ h ↦
  le_quantileIndex_iff.2 ((le_quantileIndex_iff.1 le_rfl).trans (WithBotTop.coe_le_coe.2 h))

/-- If `2 ^ (j + 1)` divides `n`, the index of a value at the level `j` is half of its index at the
level `j + 1`, rounded down. -/
lemma quantileIndex_add_one_div_two (x : ℕ → α) (hn : 2 ^ (j + 1) ∣ n) (v : α) :
    quantileIndex x n (j + 1) v / 2 = quantileIndex x n j v := by
  refine eq_of_forall_le_iff fun i ↦ ?_
  rw [Nat.le_div_iff_mul_le two_pos, mul_comm, le_quantileIndex_iff,
    quantilePoint_add_one_two_mul x hn, le_quantileIndex_iff]

/-- The **largest point of the level `j` that is at most `v`**, in the tree of the quantiles of the
first `n` terms of `x`. -/
noncomputable def quantileFloor (x : ℕ → α) (n j : ℕ) (v : α) : WithBotTop α :=
  quantilePoint x n j (quantileIndex x n j v)

/-- The largest point that is at most `v` is the point whose index is the index of `v`. -/
lemma quantileFloor_def (x : ℕ → α) (n j : ℕ) (v : α) :
    quantileFloor x n j v = quantilePoint x n j (quantileIndex x n j v) := (rfl)

/-- The point `quantileFloor x n j v` is at most `v`. -/
lemma quantileFloor_le (x : ℕ → α) (n j : ℕ) (v : α) : quantileFloor x n j v ≤ v :=
  le_quantileIndex_iff.1 le_rfl

/-- A point of the level `j` is at most `quantileFloor x n j v` if and only if it is at most `v`. -/
lemma quantilePoint_le_quantileFloor_iff :
    quantilePoint x n j i ≤ quantileFloor x n j v ↔ quantilePoint x n j i ≤ v :=
  ⟨fun h ↦ h.trans (quantileFloor_le x n j v), fun h ↦
    monotone_quantilePoint x n j (le_quantileIndex_iff.2 h)⟩

/-- The only point of the level `0` that is at most `v` is `⊥`. -/
@[simp]
lemma quantileFloor_level_zero (x : ℕ → α) (n : ℕ) (v : α) : quantileFloor x n 0 v = ⊥ := by
  simp [quantileFloor_def]

/-- If `2 ^ k` divides `n`, the largest point that is at most `v` is nondecreasing in the level, up
to the level `k`. -/
lemma quantileFloor_le_quantileFloor (x : ℕ → α) (hjk : j ≤ k) (hk : 2 ^ k ∣ n) (v : α) :
    quantileFloor x n j v ≤ quantileFloor x n k v := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    refine (ih ((pow_dvd_pow 2 k.le_succ).trans hk)).trans ?_
    rw [quantileFloor_def x n k, ← quantilePoint_add_one_two_mul x hk,
      quantilePoint_le_quantileFloor_iff, quantilePoint_add_one_two_mul x hk]
    exact quantileFloor_le x n k v

/-! ### The links and the cells -/

/-- The **link of index `i` of the level `j`** of the tree of the quantiles of the first `n` terms
of `x`: the values larger than the point of index `2 * (i / 2)`, which is a point of the level
`j - 1` if `2 ^ j` divides `n`, and at most the point of index `i`. It is empty if `i` is even. -/
def quantileLink (x : ℕ → α) (n j i : ℕ) : Set α :=
  {y | quantilePoint x n j (2 * (i / 2)) < y ∧ y ≤ quantilePoint x n j i}

/-- The **cell of index `i` of the level `j`** of the tree of the quantiles of the first `n` terms
of `x`: the values strictly between the points of indices `i` and `i + 1`. -/
def quantileCell (x : ℕ → α) (n j i : ℕ) : Set α :=
  {y | quantilePoint x n j i < y ∧ y < quantilePoint x n j (i + 1)}

/-- The interval `(v_j, v]` from the largest point `v_j` of the level `j` that is at most `v`
(excluded) to `v` (included), in the tree of the quantiles of the first `n` terms of `x`. If `2 ^ j`
divides `n`, it is what remains of the values that are at most `v` without the links of `v` of the
levels `1, …, j`. -/
def quantileRemainder (x : ℕ → α) (n j : ℕ) (v : α) : Set α :=
  {y | quantileFloor x n j v < y ∧ y ≤ v}

/-- A value is in the link of index `i` if it is larger than the point of index `2 * (i / 2)` and at
most the point of index `i`. -/
@[simp]
lemma mem_quantileLink :
    u ∈ quantileLink x n j i ↔ quantilePoint x n j (2 * (i / 2)) < u ∧ u ≤ quantilePoint x n j i :=
  Iff.rfl

/-- A value is in the cell of index `i` if it is strictly between the points of indices `i` and
`i + 1`. -/
@[simp]
lemma mem_quantileCell :
    u ∈ quantileCell x n j i ↔ quantilePoint x n j i < u ∧ u < quantilePoint x n j (i + 1) :=
  Iff.rfl

/-- A value is in `quantileRemainder x n j v` if it is at most `v` and larger than the largest point
of the level `j` that is at most `v`. -/
@[simp]
lemma mem_quantileRemainder : u ∈ quantileRemainder x n j v ↔ quantileFloor x n j v < u ∧ u ≤ v :=
  Iff.rfl

/-- At the level `0`, `quantileRemainder x n 0 v` is the half-line below `v`. -/
@[simp]
lemma quantileRemainder_level_zero (x : ℕ → α) (n : ℕ) (v : α) :
    quantileRemainder x n 0 v = Set.Iic v := by
  ext y
  simp [bot_lt_iff_ne_bot]

/-- The links are intervals. -/
lemma ordConnected_quantileLink (x : ℕ → α) (n j i : ℕ) : (quantileLink x n j i).OrdConnected :=
  -- a link is the preimage of an interval of `WithBotTop α` under the inclusion of `α`
  Set.ordConnected_Ioc.preimage_mono WithBotTop.coe_monotone

/-- The cells are intervals. -/
lemma ordConnected_quantileCell (x : ℕ → α) (n j i : ℕ) : (quantileCell x n j i).OrdConnected :=
  -- a cell is the preimage of an interval of `WithBotTop α` under the inclusion of `α`
  Set.ordConnected_Ioo.preimage_mono WithBotTop.coe_monotone

/-- The sets `quantileRemainder x n j v` are intervals. -/
lemma ordConnected_quantileRemainder (x : ℕ → α) (n j : ℕ) (v : α) :
    (quantileRemainder x n j v).OrdConnected :=
  -- the first condition is the preimage of an interval of `WithBotTop α` under the inclusion of `α`
  (Set.ordConnected_Ioi.preimage_mono WithBotTop.coe_monotone).inter Set.ordConnected_Iic

/-- **The number of links** [EVR26, Note 66, Lemma 2 (i)]: a nonempty link of the level `j` has the
index `2 * k + 1` for some `k < 2 ^ (j - 1)`. So the level `j` has at most `2 ^ (j - 1)` nonempty
links. -/
lemma exists_eq_two_mul_add_one_of_nonempty_quantileLink (h : (quantileLink x n j i).Nonempty) :
    ∃ k < 2 ^ (j - 1), i = 2 * k + 1 := by
  obtain ⟨y, hy, hy'⟩ := h
  have hi : 2 * (i / 2) ≠ i := fun h ↦ (hy.trans_le hy').ne (congrArg _ h)
  have hlt := (quantilePoint_lt_coe_iff.1 hy).1
  refine ⟨i / 2, ?_, by omega⟩
  rcases j with - | j
  · simpa using hlt
  · rw [pow_succ] at hlt
    simpa using (by omega : i / 2 < 2 ^ j)

/-- The cells of index `i ≥ 2 ^ j` of the level `j` are empty. -/
lemma quantileCell_eq_empty_of_le (x : ℕ → α) (n : ℕ) (hi : 2 ^ j ≤ i) :
    quantileCell x n j i = ∅ := by
  ext y
  simp [quantilePoint_of_le x n hi]

/-- A link of index `i < 2 ^ j` is nonempty if and only if it contains one of the first `n`
terms. -/
lemma nonempty_quantileLink_iff (hi : i < 2 ^ j) :
    (quantileLink x n j i).Nonempty ↔ ∃ s < n, x s ∈ quantileLink x n j i := by
  refine ⟨fun ⟨y, hy, hy'⟩ ↦ ?_, fun ⟨s, _, hs⟩ ↦ ⟨x s, hs⟩⟩
  have hlt := hy.trans_le hy'
  obtain ⟨s, hsn, hs⟩ := exists_quantilePoint_eq_coe hi hlt.ne_bot
  exact ⟨s, hsn, hlt.trans_eq hs, hs.ge⟩

/-- If `2 ^ (j + 1)` divides `n`, the link of the value `v` of the level `j + 1` is the interval
between the largest points of the levels `j` and `j + 1` that are at most `v`. -/
lemma mem_quantileLink_quantileIndex_iff (hn : 2 ^ (j + 1) ∣ n) :
    u ∈ quantileLink x n (j + 1) (quantileIndex x n (j + 1) v) ↔
      quantileFloor x n j v < u ∧ u ≤ quantileFloor x n (j + 1) v := by
  simp only [mem_quantileLink, quantileIndex_add_one_div_two x hn,
    quantilePoint_add_one_two_mul x hn, quantileFloor_def]

/-- If `2 ^ (j + 1)` divides `n`, the link of the value `v` of the level `j + 1` is nonempty if and
only if `v_j < v_{j+1}`, where `v_j` is the largest point of the level `j` that is at most `v`. -/
lemma nonempty_quantileLink_quantileIndex_iff (hn : 2 ^ (j + 1) ∣ n) :
    (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)).Nonempty ↔
      quantileFloor x n j v < quantileFloor x n (j + 1) v := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_quantileLink_quantileIndex_iff hn] at hy
    exact hy.1.trans_le hy.2
  · obtain ⟨s, -, hs⟩ := exists_quantilePoint_eq_coe (quantileIndex_lt x n (j + 1) v)
      (by simpa only [quantileFloor_def] using h.ne_bot)
    rw [← quantileFloor_def] at hs
    exact ⟨x s, (mem_quantileLink_quantileIndex_iff hn).2 ⟨h.trans_eq hs, hs.ge⟩⟩

/-- The interval `(v_j, v]`, where `v_j` is the largest point of the level `j` that is at most `v`,
is contained in the cell of `v` of the level `j`. -/
lemma quantileRemainder_subset_quantileCell (x : ℕ → α) (n j : ℕ) (v : α) :
    quantileRemainder x n j v ⊆ quantileCell x n j (quantileIndex x n j v) :=
  fun _ hy ↦ ⟨hy.1, (WithBotTop.coe_le_coe.2 hy.2).trans_lt
    (quantileIndex_lt_iff.1 (Nat.lt_succ_self _))⟩

/-- If `2 ^ (j + 1)` divides `n`, the link of `v` of the level `j + 1` is contained in the interval
`(v_j, v]`, where `v_j` is the largest point of the level `j` that is at most `v`. -/
lemma quantileLink_quantileIndex_subset_quantileRemainder (hn : 2 ^ (j + 1) ∣ n) (v : α) :
    quantileLink x n (j + 1) (quantileIndex x n (j + 1) v) ⊆ quantileRemainder x n j v := by
  intro y hy
  rw [mem_quantileLink_quantileIndex_iff hn] at hy
  exact ⟨hy.1, WithBotTop.coe_le_coe.1 (hy.2.trans (quantileFloor_le x n _ v))⟩

/-- **The link of a value is contained in its cell of the previous level** [EVR26, Note 66,
Lemma 2 (ii)]: if `2 ^ (j + 1)` divides `n`, the link of the value `v` of the level `j + 1` is
contained in the cell of `v` of the level `j`. -/
lemma quantileLink_quantileIndex_subset_quantileCell (hn : 2 ^ (j + 1) ∣ n) (v : α) :
    quantileLink x n (j + 1) (quantileIndex x n (j + 1) v) ⊆
      quantileCell x n j (quantileIndex x n j v) :=
  (quantileLink_quantileIndex_subset_quantileRemainder hn v).trans
    (quantileRemainder_subset_quantileCell x n j v)

/-- **The number of terms in a cell** [EVR26, Note 66, Lemma 2 (iii)]: if `2 ^ j` divides `n`, a
cell of the level `j` contains at most `n / 2 ^ j` of the first `n` terms of the sequence, counted
with their multiplicity. -/
theorem card_filter_mem_quantileCell_le (hn : 2 ^ j ∣ n) (i : ℕ)
    [DecidablePred (· ∈ quantileCell x n j i)] :
    #{s ∈ Finset.range n | x s ∈ quantileCell x n j i} ≤ n / 2 ^ j := by
  rcases le_or_gt (2 ^ j) i with hi | hi
  · simp [quantileCell_eq_empty_of_le x n hi]
  -- the right end is at most the value of the next rank, which is `⊤` for the last cell
  have hright : quantilePoint x n j (i + 1) ≤
      extendedOrderStatistic (fun s : Fin n ↦ x s) ((i + 1) * (n / 2 ^ j) + 1) := by
    rcases lt_or_ge (i + 1) (2 ^ j) with hi' | hi'
    · rw [quantilePoint_of_lt x n hi']
      exact monotone_extendedOrderStatistic _ (Nat.le_succ _)
    · have h : (i + 1) * (n / 2 ^ j) = n := by
        rw [show i + 1 = 2 ^ j by omega, Nat.mul_div_cancel' hn]
      rw [extendedOrderStatistic_of_lt _ (by omega)]
      exact le_top
  rw [Finset.card_filter, Finset.sum_range, ← Finset.card_filter]
  refine (Finset.card_le_card (Finset.monotone_filter_right _ fun s _ hs ↦ ?_)).trans
    ((card_filter_extendedOrderStatistic_lt_and_lt_le (fun s : Fin n ↦ x s) (i * (n / 2 ^ j))
      ((i + 1) * (n / 2 ^ j) + 1)).trans_eq ?_)
  · exact ⟨(quantilePoint_of_lt x n hi).ge.trans_lt hs.1, hs.2.trans_le hright⟩
  · generalize n / 2 ^ j = m
    rw [add_mul, one_mul]
    omega

/-! ### The partition below a value -/

/-- **One step of the partition**: if `2 ^ (j + 1)` divides `n`, the interval `(v_j, v]` is the
union of the link `(v_j, v_{j+1}]` of `v` of the level `j + 1` and of `(v_{j+1}, v]`. -/
lemma quantileLink_union_quantileRemainder (hn : 2 ^ (j + 1) ∣ n) (v : α) :
    quantileLink x n (j + 1) (quantileIndex x n (j + 1) v) ∪ quantileRemainder x n (j + 1) v =
      quantileRemainder x n j v := by
  refine Set.Subset.antisymm
    (Set.union_subset (quantileLink_quantileIndex_subset_quantileRemainder hn v)
      fun y hy ↦ ⟨(quantileFloor_le_quantileFloor x j.le_succ hn v).trans_lt hy.1, hy.2⟩)
    fun y hy ↦ ?_
  rcases lt_or_ge (quantileFloor x n (j + 1) v) y with h | h
  · exact Or.inr ⟨h, hy.2⟩
  · exact Or.inl ((mem_quantileLink_quantileIndex_iff hn).2 ⟨hy.1, h⟩)

/-- **The partition below a value** [EVR26, Note 66, (1)]. Let `v_j` be the largest point of the
level `j` that is at most `v`, let `2 ^ J` divide `n` and let `r ≤ J`. The interval `(v_r, v]` is
the union of the links `(v_{j-1}, v_j]` of the levels `r + 1, …, J` and of `(v_J, v]`. For `r = 0`
it is the half-line below `v`, by `ProbabilityTheory.quantileRemainder_level_zero`. The union is
disjoint, by `ProbabilityTheory.pairwiseDisjoint_quantileLink` and
`ProbabilityTheory.disjoint_quantileLink_quantileRemainder`. -/
theorem biUnion_quantileLink_union_quantileRemainder (hJ : 2 ^ J ∣ n) (hrJ : r ≤ J) (v : α) :
    (⋃ j ∈ Finset.Ico r J, quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)) ∪
      quantileRemainder x n J v = quantileRemainder x n r v := by
  induction J, hrJ using Nat.le_induction with
  | base => simp
  | succ J hrJ ih =>
    rw [← ih ((pow_dvd_pow 2 J.le_succ).trans hJ), ← quantileLink_union_quantileRemainder hJ,
      ← Finset.insert_Ico_right_eq_Ico_add_one hrJ, Finset.set_biUnion_insert]
    exact (Set.union_assoc _ _ _).trans (Set.union_left_comm _ _ _)

/-- If `2 ^ J` divides `n`, the links of `v` of the levels `1, …, J` are disjoint from `(v_J, v]`,
where `v_J` is the largest point of the level `J` that is at most `v`. -/
lemma disjoint_quantileLink_quantileRemainder (x : ℕ → α) (hJ : 2 ^ J ∣ n) (hj : j < J) (v : α) :
    Disjoint (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v))
      (quantileRemainder x n J v) := by
  refine Set.disjoint_left.2 fun y hy hyJ ↦ hyJ.1.not_ge ?_
  rw [mem_quantileLink_quantileIndex_iff ((pow_dvd_pow 2 hj).trans hJ)] at hy
  exact hy.2.trans (quantileFloor_le_quantileFloor x hj hJ v)

/-- If `2 ^ J` divides `n`, the links of `v` of the levels `1, …, J` are pairwise disjoint. -/
lemma pairwiseDisjoint_quantileLink (x : ℕ → α) (hJ : 2 ^ J ∣ n) (v : α) :
    (Set.Iio J).PairwiseDisjoint fun j ↦
      quantileLink x n (j + 1) (quantileIndex x n (j + 1) v) := by
  have key {j k : ℕ} (hk : k < J) (hjk : j < k) :
      Disjoint (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v))
        (quantileLink x n (k + 1) (quantileIndex x n (k + 1) v)) :=
    (disjoint_quantileLink_quantileRemainder x ((pow_dvd_pow 2 hk.le).trans hJ) hjk v).mono_right
      (quantileLink_quantileIndex_subset_quantileRemainder ((pow_dvd_pow 2 hk).trans hJ) v)
  intro j hj k hk hjk
  rcases hjk.lt_or_gt with h | h
  · exact key hk h
  · exact (key hj h).symm

/-! ### Dependence on the comparisons only

The index of a value, and whether a value is in a link or in a cell, are the same for two sequences,
possibly in two different linear orders, and two values that compare in the same way with the first
`n` terms of their sequence. This applies to a sequence and its image under a strictly increasing
map. It also applies to two sequences whose first `t ≥ n` terms are in the same order: their terms
of the same index `s < t` are in the links and in the cells of the same indices. -/

section Congr

variable {y : ℕ → β} {w : β}

/-- The index of a value only depends on the set of the first `n` terms that are at most this
value. -/
lemma quantileIndex_congr (h : ∀ s < n, x s ≤ v ↔ y s ≤ w) (j : ℕ) :
    quantileIndex x n j v = quantileIndex y n j w :=
  eq_of_forall_le_iff fun i ↦ by
    simp only [le_quantileIndex_iff, quantilePoint_le_coe_iff,
      Finset.filter_congr fun s hs ↦ h s (Finset.mem_range.1 hs)]

/-- Whether a value is in a link only depends on the set of the first `n` terms that are less than
this value. -/
lemma mem_quantileLink_congr (h : ∀ s < n, x s < u ↔ y s < w) (j i : ℕ) :
    u ∈ quantileLink x n j i ↔ w ∈ quantileLink y n j i := by
  simp only [mem_quantileLink, ← not_lt (a := quantilePoint _ _ _ _), quantilePoint_lt_coe_iff,
    Finset.filter_congr fun s hs ↦ h s (Finset.mem_range.1 hs)]

/-- Whether a value is in a cell only depends on the comparisons of the first `n` terms with this
value. -/
lemma mem_quantileCell_congr (hlt : ∀ s < n, x s < u ↔ y s < w)
    (hle : ∀ s < n, x s ≤ u ↔ y s ≤ w) (j i : ℕ) :
    u ∈ quantileCell x n j i ↔ w ∈ quantileCell y n j i := by
  simp only [mem_quantileCell, ← not_le (a := quantilePoint _ _ _ (i + 1)),
    quantilePoint_lt_coe_iff, quantilePoint_le_coe_iff,
    Finset.filter_congr fun s hs ↦ hlt s (Finset.mem_range.1 hs),
    Finset.filter_congr fun s hs ↦ hle s (Finset.mem_range.1 hs)]

end Congr

/-! ### Measurability

The links and the cells of fixed index are random sets that are known when the first `n`
observations are: in the statements below, the σ-algebra on `Ω` can be the product of a σ-algebra
for which these observations are measurable and of the σ-algebra of `α`, with `Y` the second
projection. -/

section Measurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {X : ℕ → Ω → α}
  {Y : Ω → α}

/-- The event that a point of the tree of the first `n` observations is less than a random variable
is measurable. -/
lemma measurableSet_quantilePoint_lt (hX : ∀ s < n, Measurable (X s)) (hY : Measurable Y)
    (j i : ℕ) : MeasurableSet {ω | quantilePoint (X · ω) n j i < Y ω} := by
  rcases lt_or_ge i (2 ^ j) with hi | hi
  · simp only [quantilePoint_of_lt _ _ hi]
    exact measurableSet_extendedOrderStatistic_lt (fun s : Fin n ↦ hX s s.isLt) hY _
  · simp [quantilePoint_of_le _ _ hi]

/-- The event that a point of the tree of the first `n` observations is at most a random variable is
measurable. -/
lemma measurableSet_quantilePoint_le (hX : ∀ s < n, Measurable (X s)) (hY : Measurable Y)
    (j i : ℕ) : MeasurableSet {ω | quantilePoint (X · ω) n j i ≤ Y ω} := by
  rcases lt_or_ge i (2 ^ j) with hi | hi
  · simp only [quantilePoint_of_lt _ _ hi]
    exact measurableSet_extendedOrderStatistic_le (fun s : Fin n ↦ hX s s.isLt) hY _
  · simp [quantilePoint_of_le _ _ hi]

/-- The index of a random variable in the tree of the first `n` observations is measurable. -/
lemma measurable_quantileIndex (hX : ∀ s < n, Measurable (X s)) (hY : Measurable Y) (j : ℕ) :
    Measurable fun ω ↦ quantileIndex (X · ω) n j (Y ω) :=
  measurable_of_Ici fun i ↦ by
    simpa only [Set.preimage, Set.mem_Ici, le_quantileIndex_iff] using
      measurableSet_quantilePoint_le hX hY j i

/-- The event that a random variable is in the link of index `i` of the level `j` of the tree of the
first `n` observations is measurable. -/
lemma measurableSet_mem_quantileLink (hX : ∀ s < n, Measurable (X s)) (hY : Measurable Y)
    (j i : ℕ) : MeasurableSet {ω | Y ω ∈ quantileLink (X · ω) n j i} := by
  simp only [mem_quantileLink, ← not_lt (a := quantilePoint _ n j i)]
  exact (measurableSet_quantilePoint_lt hX hY j _).inter
    (measurableSet_quantilePoint_lt hX hY j i).compl

/-- The event that a random variable is in the cell of index `i` of the level `j` of the tree of the
first `n` observations is measurable. -/
lemma measurableSet_mem_quantileCell (hX : ∀ s < n, Measurable (X s)) (hY : Measurable Y)
    (j i : ℕ) : MeasurableSet {ω | Y ω ∈ quantileCell (X · ω) n j i} := by
  simp only [mem_quantileCell, ← not_le (a := quantilePoint _ n j (i + 1))]
  exact (measurableSet_quantilePoint_lt hX hY j i).inter
    (measurableSet_quantilePoint_le hX hY j (i + 1)).compl

end Measurability

/-! ### The measure of the partition below a value

For a sequence that is not random, the links and the intervals `(v_j, v]` are intervals, hence
measurable sets, and the partition below a value gives a sum of measures. -/

/-- **The measure of the partition below a value**: if `2 ^ J` divides `n` and `r ≤ J`, the measure
of `(v_r, v]` for a finite measure is the sum of the measures of the links `(v_{j-1}, v_j]` of the
levels `r + 1, …, J` and of `(v_J, v]`, where `v_j` is the largest point of the level `j` that is at
most `v`. -/
lemma measureReal_quantileRemainder_eq_sum_add [TopologicalSpace α] [OrderClosedTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (x : ℕ → α) (hJ : 2 ^ J ∣ n) (hrJ : r ≤ J) (v : α)
    (ν : Measure α) [IsFiniteMeasure ν] :
    ν.real (quantileRemainder x n r v) =
      ∑ j ∈ Finset.Ico r J, ν.real (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)) +
        ν.real (quantileRemainder x n J v) := by
  have hdisj := Set.disjoint_iUnion₂_left.2 fun j (hj : j ∈ Finset.Ico r J) ↦
    disjoint_quantileLink_quantileRemainder x hJ (Finset.mem_Ico.1 hj).2 v
  have hpair := (pairwiseDisjoint_quantileLink x hJ v).subset
    fun j (hj : j ∈ Finset.Ico r J) ↦ (Finset.mem_Ico.1 hj).2
  rw [← biUnion_quantileLink_union_quantileRemainder hJ hrJ,
    measureReal_union hdisj (ordConnected_quantileRemainder x n J v).measurableSet
      (measure_ne_top ν _),
    measureReal_biUnion_finset hpair fun j _ ↦ (ordConnected_quantileLink x n _ _).measurableSet]

/-! ### Balanced trees -/

section Balanced

variable {y : ℕ → β} {N t : ℕ} {c c' : ℝ}

/-- The tree of the quantiles of the first `n` terms of `x`, with the levels `j ≤ J`, is
**balanced** for the next `N` terms, with the constant `c`, if each cell of each level `j ≤ J`
contains at most `c N / 2 ^ j` of the terms of index `s ∈ [n, n + N)`. -/
def IsBalancedQuantileTree (x : ℕ → α) (n J N : ℕ) (c : ℝ) : Prop :=
  ∀ j ≤ J, ∀ i, ∑ s ∈ Finset.Ico n (n + N), (quantileCell x n j i).indicator 1 (x s) ≤
    c * N / 2 ^ j

/-- The definition of a balanced tree: each cell of each level `j ≤ J` contains at most
`c N / 2 ^ j` of the terms of index `s ∈ [n, n + N)`. -/
lemma isBalancedQuantileTree_iff : IsBalancedQuantileTree x n J N c ↔ ∀ j ≤ J, ∀ i,
    ∑ s ∈ Finset.Ico n (n + N), (quantileCell x n j i).indicator 1 (x s) ≤ c * N / 2 ^ j :=
  Iff.rfl

/-- The tree with one more level is balanced if and only if the tree is balanced and the cells of
the new level `J + 1` contain at most `c N / 2 ^ (J + 1)` of the next `N` terms. -/
lemma isBalancedQuantileTree_add_one_iff : IsBalancedQuantileTree x n (J + 1) N c ↔
    IsBalancedQuantileTree x n J N c ∧ ∀ i, ∑ s ∈ Finset.Ico n (n + N),
      (quantileCell x n (J + 1) i).indicator 1 (x s) ≤ c * N / 2 ^ (J + 1) := by
  simp only [isBalancedQuantileTree_iff, Nat.le_succ_iff, or_imp, forall_and, forall_eq]

namespace IsBalancedQuantileTree

/-- A tree that is balanced with a constant `c` is balanced with every larger constant. -/
lemma mono (h : IsBalancedQuantileTree x n J N c) (hc : c ≤ c') :
    IsBalancedQuantileTree x n J N c' := fun j hj i ↦ (h j hj i).trans (by gcongr)

/-- If the tree is balanced, a cell of a level `j ≤ J` contains at most `c N / 2 ^ j` of the terms
of index `s ∈ [n, t)`, for every `t ≤ n + N`. -/
lemma sum_indicator_quantileCell_le (h : IsBalancedQuantileTree x n J N c) (hj : j ≤ J)
    (ht : t ≤ n + N) (i : ℕ) :
    ∑ s ∈ Finset.Ico n t, (quantileCell x n j i).indicator 1 (x s) ≤ c * N / 2 ^ j :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right ht)
    fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _).trans (h j hj i)

/-- If the tree is balanced and `2 ^ (j + 1)` divides `n`, the link of a value `v` of the level
`j + 1 ≤ J + 1` contains at most `c N / 2 ^ j` of the terms of index `s ∈ [n, t)`, for every
`t ≤ n + N`. -/
lemma sum_indicator_quantileLink_le (h : IsBalancedQuantileTree x n J N c) (hj : j ≤ J)
    (hn : 2 ^ (j + 1) ∣ n) (ht : t ≤ n + N) (v : α) :
    ∑ s ∈ Finset.Ico n t, (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)).indicator 1
      (x s) ≤ c * N / 2 ^ j :=
  (Finset.sum_le_sum fun s _ ↦ Set.indicator_le_indicator_of_subset
    (quantileLink_quantileIndex_subset_quantileCell hn v) (fun _ ↦ zero_le_one) (x s)).trans
      (h.sum_indicator_quantileCell_le hj ht _)

/-- If a tree is balanced for the next `N ≠ 0` terms, its constant is at least `1`. -/
lemma one_le (h : IsBalancedQuantileTree x n J N c) (hN : N ≠ 0) : 1 ≤ c := by
  -- the cell of the level `0` contains all the terms
  have h0 : ∑ s ∈ Finset.Ico n (n + N), (quantileCell x n 0 0).indicator (1 : α → ℝ) (x s) = N := by
    simp [quantilePoint_of_le, bot_lt_iff_ne_bot, lt_top_iff_ne_top]
  have h1 := h 0 J.zero_le 0
  rw [h0, pow_zero, div_one] at h1
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (by positivity : (0 : ℝ) < N)

end IsBalancedQuantileTree

/-- Whether a tree is balanced for the next `N` terms only depends on the order of the first `n + N`
terms: it is the same for two sequences, possibly in two different linear orders, whose first
`n + N` terms are in the same order. -/
lemma isBalancedQuantileTree_congr
    (hxy : ∀ i < n + N, ∀ k < n + N, x i ≤ x k ↔ y i ≤ y k) :
    IsBalancedQuantileTree x n J N c ↔ IsBalancedQuantileTree y n J N c := by
  have hsum (j i : ℕ) : ∑ s ∈ Finset.Ico n (n + N), (quantileCell x n j i).indicator 1 (x s) =
      ∑ s ∈ Finset.Ico n (n + N), (quantileCell y n j i).indicator (1 : β → ℝ) (y s) := by
    -- the two indicators have the same value `1`, by definition of the constant functions `1`
    refine Finset.sum_congr rfl fun s hs ↦ Set.indicator_eq_indicator ?_ rfl
    have hs' := (Finset.mem_Ico.1 hs).2
    exact mem_quantileCell_congr (fun i hi ↦ lt_iff_lt_of_le_iff_le (hxy s hs' i (by lia)))
      (fun i hi ↦ hxy i (by lia) s hs') j i
  simp only [isBalancedQuantileTree_iff, hsum]

/-- The event that the tree of `n` random variables is balanced for the next `N` ones is
measurable. -/
lemma measurableSet_isBalancedQuantileTree {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {X : ℕ → Ω → α} (hX : ∀ s < n + N, Measurable (X s)) (J : ℕ) (c : ℝ) :
    MeasurableSet {ω | IsBalancedQuantileTree (X · ω) n J N c} := by
  simp only [isBalancedQuantileTree_iff, Set.ofPred_forall]
  refine .iInter fun j ↦ .iInter fun _ ↦ .iInter fun i ↦ measurableSet_le
    (Finset.measurable_fun_sum _ fun s hs ↦ ?_) measurable_const
  exact measurable_const.indicator (measurableSet_mem_quantileCell
    (fun s hs ↦ hX s (by omega)) (hX s (Finset.mem_Ico.1 hs).2) j i)

end Balanced

end ProbabilityTheory
