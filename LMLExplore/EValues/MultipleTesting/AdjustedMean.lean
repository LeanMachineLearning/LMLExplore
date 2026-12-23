/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Basic.ENNReal.PrefixMean
public import LMLExplore.EValues.MultipleTesting.ClosedTesting
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Adjusting the means of e-values by sorting

The e-closed test of the mean e-collection rejects the hypothesis `k` at level `α` when the
adjusted e-value `⨅ S ∋ k, (∑ i ∈ S, E i) / #S` reaches `α⁻¹`. This is an infimum over the
`2 ^ (K - 1)` sets of hypotheses that contain `k`. Algorithm 1 of [VW21] computes it from the
sorted e-values `E_(0) ≤ ⋯ ≤ E_(K - 1)`: if `k` has the position `m` in this order, its adjusted
e-value is
`min_{i ≤ m} (E k + E_(0) + ⋯ + E_(i - 1)) / (i + 1)`,
the smallest mean of `E k` and of the `i` smallest e-values, for `i ≤ m`. The sorted e-values are
given by any enumeration `σ` of the hypotheses along which the e-values are nondecreasing, so that
ties may be broken in any way, or by Mathlib's `Tuple.sort`.

The means in this formula are the prefix means `ENNReal.prefixMean` of the sorted e-values, and
`ENNReal.iInf_prefixMean_eq` tells which of them is the smallest: the first one that is at most the
next sorted e-value, or the one at `m` if there is none before.

## Main statements

* `ProbabilityTheory.adjustedEValue_meanECollection_eq_iInf_prefixMean`: the adjusted mean of the
  hypothesis at position `m` in a nondecreasing enumeration of the e-values
  [VW21, §5, Algorithm 1 and (13)].
* `ProbabilityTheory.adjustedEValue_meanECollection_eq_iInf_prefixMean_sort`: the same formula with
  `Tuple.sort`, for the hypotheses `Fin K`.

## References

* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), arXiv:1912.06116v4.
-/

public section

open Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {n : ℕ} {E : ι → Ω → ℝ≥0∞} {ω : Ω} {S : Finset ι}

/-- For nondecreasing e-values along `σ`, a set `A` of positions has a mean e-value at most that of
every set `S` of as many hypotheses, if the positions of `A` whose hypothesis is not in `S` are
at most the positions outside `A` whose hypothesis is in `S`. -/
private lemma meanECollection_map_le (σ : Fin n ≃ ι)
    (hσ : Monotone fun j ↦ E (σ j) ω) {A : Finset (Fin n)} (hA : #A = #S)
    (h : ∀ j ∈ A, σ j ∉ S → ∀ k ∉ A, σ k ∈ S → j ≤ k) :
    meanECollection E (A.map σ.toEmbedding) ω ≤ meanECollection E S ω := by
  classical
  refine (exchangeMonotone_meanECollection E ω).le_of_card_eq (by simpa using hA)
    fun a ha b hb ↦ ?_
  obtain ⟨j, rfl⟩ := σ.surjective a
  obtain ⟨k, rfl⟩ := σ.surjective b
  simp only [mem_sdiff, mem_map_equiv, Equiv.symm_apply_apply] at ha hb
  exact hσ (h j ha.1 ha.2 k hb.2 hb.1)

/-- For `i ≤ m`, the prefix mean at `i` is the mean e-value of the hypothesis at position `m` and
of those at the positions before `i`. -/
private lemma prefixMean_eq_meanECollection (E : ι → Ω → ℝ≥0∞) (σ : Fin n ≃ ι) {i m : Fin n}
    (him : i ≤ m) (ω : Ω) :
    ENNReal.prefixMean (E (σ m) ω) (fun j ↦ E (σ j) ω) i =
      meanECollection E ((insert m (Iio i)).map σ.toEmbedding) ω := by
  have hm : m ∉ Iio i := by simpa using him
  simp [meanECollection_def, ENNReal.prefixMean_def, sum_insert hm, card_insert_of_notMem hm]

/-- Every set `S` that contains the hypothesis at position `m` has a mean e-value at least one of
the prefix means at the positions `i ≤ m`. -/
private lemma exists_prefixMean_le_meanECollection (σ : Fin n ≃ ι)
    (hσ : Monotone fun j ↦ E (σ j) ω) {m : Fin n} (hS : σ m ∈ S) :
    ∃ i ≤ m, ENNReal.prefixMean (E (σ m) ω) (fun j ↦ E (σ j) ω) i ≤ meanECollection E S ω := by
  classical
  -- `l + 1` is the size of `S`
  obtain ⟨l, hl⟩ : ∃ l : Fin n, #S = l + 1 := by
    have h1 : 0 < #S := card_pos.2 ⟨_, hS⟩
    have h2 : #S ≤ n := by simpa using card_le_card (subset_univ (S.map σ.symm.toEmbedding))
    exact ⟨⟨#S - 1, by omega⟩, (Nat.sub_add_cancel h1).symm⟩
  -- `S` is compared with the first `l` positions and one more: `m` if `l ≤ m`, and `l` otherwise
  rcases le_total l m with hlm | hml
  · exact ⟨l, hlm, (prefixMean_eq_meanECollection E σ hlm ω).trans_le
      (meanECollection_map_le σ hσ (by simp [card_insert_of_notMem, hlm, hl]) (by grind))⟩
  · -- the mean of the first `m + 1` e-values is at most that of the first `l + 1`
    exact ⟨m, le_rfl, (ENNReal.monotone_prefixMean_self hσ hml).trans
      ((prefixMean_eq_meanECollection E σ le_rfl ω).trans_le
        (meanECollection_map_le σ hσ (by simp [hl]) (by grind)))⟩

/-- **The adjusted means by sorting** [VW21, §5, Algorithm 1 and (13)]: if the e-values are
nondecreasing along the enumeration `σ` of the hypotheses, the adjusted e-value of the mean
e-collection at the hypothesis `σ m` is the smallest of the means
`(E (σ m) + ∑ j < i, E (σ j)) / (i + 1)`, `i ≤ m`, of its e-value and of the `i` smallest
e-values. -/
theorem adjustedEValue_meanECollection_eq_iInf_prefixMean (σ : Fin n ≃ ι)
    (hσ : Monotone fun j ↦ E (σ j) ω) (m : Fin n) :
    adjustedEValue (meanECollection E) (σ m) ω =
      ⨅ i ≤ m, ENNReal.prefixMean (E (σ m) ω) (fun j ↦ E (σ j) ω) i := by
  refine le_antisymm (le_iInf₂ fun i him ↦ ?_) (le_adjustedEValue_iff.2 fun S hS ↦ ?_)
  · rw [prefixMean_eq_meanECollection E σ him]
    exact adjustedEValue_le (by simp)
  · obtain ⟨i, him, hi⟩ := exists_prefixMean_le_meanECollection σ hσ hS
    exact iInf₂_le_of_le i him hi

/-- **The adjusted means by sorting, with `Tuple.sort`** [VW21, §5, Algorithm 1 and (13)]: for the
hypotheses `Fin K`, sorted by the permutation `σ = Tuple.sort (E · ω)` of their e-values, the
adjusted e-value of the mean e-collection at `k` is the smallest of the means
`(E k + ∑ j < i, E (σ j)) / (i + 1)` over `i ≤ m`, where `m = σ⁻¹ k` is the sorted position
of `k`. -/
theorem adjustedEValue_meanECollection_eq_iInf_prefixMean_sort {K : ℕ} (E : Fin K → Ω → ℝ≥0∞)
    (k : Fin K) (ω : Ω) :
    adjustedEValue (meanECollection E) k ω =
      ⨅ i ≤ (Tuple.sort (E · ω)).symm k,
        ENNReal.prefixMean (E k ω) (fun j ↦ E (Tuple.sort (E · ω) j) ω) i := by
  simpa using adjustedEValue_meanECollection_eq_iInf_prefixMean (Tuple.sort (E · ω))
    (Tuple.monotone_sort (E · ω)) ((Tuple.sort (E · ω)).symm k)

end ProbabilityTheory
