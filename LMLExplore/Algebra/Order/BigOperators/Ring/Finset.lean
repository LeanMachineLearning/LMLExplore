/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums of products and ratios of sums

A sum `∑ i ∈ s, c i * v i` with `0 ≤ c i` and `v i ≤ 0` for `i ∈ s` is nonpositive, so it is
nonnegative only when every product `c i * v i` vanishes. With `c` a vector of Lagrange multipliers
and `v` the values of the constraints at a feasible point, the second statement is complementary
slackness.

The ratio of two sums of a linearly ordered semifield is at most the largest ratio of their terms,
when the terms of the denominator are nonnegative and the numerator vanishes where the denominator
does: this is the mediant inequality.

## Main statements

* `Finset.sum_mul_nonpos`: `∑ i ∈ s, c i * v i ≤ 0`.
* `Finset.mul_eq_zero_of_sum_mul_nonneg`: if moreover `0 ≤ ∑ i ∈ s, c i * v i`, then
  `c i * v i = 0` for every `i ∈ s`.
* `Finset.sum_div_sum_le_sup'_div`: the mediant inequality
  `(∑ i ∈ s, a i) / ∑ i ∈ s, b i ≤ s.sup' hs (fun i ↦ a i / b i)`.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

namespace Finset

variable {ι R : Type*} [NonUnitalNonAssocSemiring R] [PartialOrder R] [IsOrderedAddMonoid R]
  [PosMulMono R] {s : Finset ι} {c v : ι → R}

/-- A sum of products of nonnegative and nonpositive terms is nonpositive. -/
theorem sum_mul_nonpos (hc : ∀ i ∈ s, 0 ≤ c i) (hv : ∀ i ∈ s, v i ≤ 0) :
    ∑ i ∈ s, c i * v i ≤ 0 :=
  sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hc i hi) (hv i hi)

/-- Products of nonnegative and nonpositive terms with a nonnegative sum all vanish. -/
theorem mul_eq_zero_of_sum_mul_nonneg (hc : ∀ i ∈ s, 0 ≤ c i) (hv : ∀ i ∈ s, v i ≤ 0)
    (hs : 0 ≤ ∑ i ∈ s, c i * v i) {i : ι} (hi : i ∈ s) : c i * v i = 0 :=
  (sum_eq_zero_iff_of_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hc i hi) (hv i hi)).1
    ((sum_mul_nonpos hc hv).antisymm hs) i hi

/-- **The mediant inequality** [Ora, Lemma 10.5]: for nonnegative `b i`, with `a i = 0` whenever
`b i = 0`, the ratio `(∑ i ∈ s, a i) / ∑ i ∈ s, b i` is at most the largest of the ratios
`a i / b i` over `i ∈ s`. The hypothesis `b i = 0 → a i = 0` replaces the convention `a / 0 = ∞` of
[Ora]. -/
theorem sum_div_sum_le_sup'_div {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : ι → K} (hs : s.Nonempty) (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) / ∑ i ∈ s, b i ≤ s.sup' hs fun i ↦ a i / b i := by
  rcases (sum_nonneg hb).eq_or_lt with h | h
  · -- every `b i` vanishes, and so do the sum and the ratios
    obtain ⟨i, hi⟩ := hs
    rw [← h, div_zero]
    refine le_trans (le_of_eq ?_) (le_sup' (fun i ↦ a i / b i) hi)
    rw [(sum_eq_zero_iff_of_nonneg hb).1 h.symm i hi, div_zero]
  · rw [div_le_iff₀ h, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rcases (hb i hi).eq_or_lt with hbi | hbi
    · rw [hab i hi hbi.symm, ← hbi, mul_zero]
    · rw [← div_le_iff₀ hbi]
      exact le_sup' (fun i ↦ a i / b i) hi

end Finset
