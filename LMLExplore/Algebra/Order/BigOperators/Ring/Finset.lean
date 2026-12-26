/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Canonical

/-!
# Inequalities for sums of products

A sum `∑ i ∈ s, c i * v i` with `0 ≤ c i` and `v i ≤ 0` for `i ∈ s` is nonpositive, so it is
nonnegative only when every product `c i * v i` vanishes. With `c` a vector of Lagrange multipliers
and `v` the values of the constraints at a feasible point, the second statement is complementary
slackness.

Over a linearly ordered semifield, an inequality `∑ i ∈ s, w i * φ i ≤ 0` that holds for the weights
`w ≥ 0` of total mass `1` satisfying homogeneous constraints `∑ i ∈ s, w i * g i ≤ 0` holds for all
the weights `w ≥ 0` satisfying them, by normalization.

A backward recursion `u i ≤ c i + q * u (i + 1)` with `q ≥ 0` over `n` steps unrolls to
`u 0 ≤ ∑ i < n, q ^ i * c i + q ^ n * u n`. This is how the values of a policy are compared over the
steps of an episode, from the last one to the first one.

In a canonically ordered commutative semiring such as `ℝ≥0∞`, a product of sums
`∏ i ∈ s, (f i + g i)` is at least the sum of the terms of its expansion with at most one factor
`g i`.

## Main statements

* `Finset.sum_mul_nonpos`: `∑ i ∈ s, c i * v i ≤ 0`.
* `Finset.mul_eq_zero_of_sum_mul_nonneg`: if moreover `0 ≤ ∑ i ∈ s, c i * v i`, then
  `c i * v i = 0` for every `i ∈ s`.
* `Finset.sum_mul_nonpos_of_forall_sum_eq_one`: a homogeneous linear inequality under homogeneous
  linear constraints extends from the weights of total mass `1` to all nonnegative weights.
* `Finset.prod_add_sum_mul_prod_erase_le_prod_add`:
  `∏ i ∈ s, f i + ∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j ≤ ∏ i ∈ s, (f i + g i)`.
* `Fin.le_sum_pow_mul_add_pow_mul`: a backward recursion over `n` steps, unrolled.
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

/-- **Normalization of weights.** If `∑ i ∈ s, w i * φ i ≤ 0` for all the weights `w`, nonnegative
on `s` and of total mass `1`, with `∑ i ∈ s, w i * g i ≤ 0` for every `g ∈ G`, then the same holds
for all such weights of any total mass. -/
theorem sum_mul_nonpos_of_forall_sum_eq_one {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {G : Set (ι → 𝕜)} {φ w : ι → 𝕜}
    (h : ∀ v : ι → 𝕜, (∀ i ∈ s, 0 ≤ v i) → ∑ i ∈ s, v i = 1 →
      (∀ g ∈ G, ∑ i ∈ s, v i * g i ≤ 0) → ∑ i ∈ s, v i * φ i ≤ 0)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwG : ∀ g ∈ G, ∑ i ∈ s, w i * g i ≤ 0) :
    ∑ i ∈ s, w i * φ i ≤ 0 := by
  rcases (sum_nonneg hw).eq_or_lt with hW | hW
  · -- all the weights vanish
    have hw0 := (sum_eq_zero_iff_of_nonneg hw).1 hW.symm
    exact (sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]).le
  -- apply the hypothesis to the normalized weights
  have hmul (ψ : ι → 𝕜) : ∑ i ∈ s, (∑ j ∈ s, w j)⁻¹ * w i * ψ i =
      (∑ j ∈ s, w j)⁻¹ * ∑ i ∈ s, w i * ψ i := by
    simp only [mul_sum, mul_assoc]
  have h1 := h (fun i ↦ (∑ j ∈ s, w j)⁻¹ * w i)
    (fun i hi ↦ mul_nonneg (inv_nonneg.2 hW.le) (hw i hi))
    (by rw [← mul_sum, inv_mul_cancel₀ hW.ne'])
    fun g hg ↦ (hmul g).trans_le (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hW.le) (hwG g hg))
  rw [hmul] at h1
  exact nonpos_of_mul_nonpos_right h1 (inv_pos.2 hW)

/-- In a canonically ordered commutative semiring, a product of sums is at least the sum of the
terms of its expansion with at most one factor `g i`. -/
theorem prod_add_sum_mul_prod_erase_le_prod_add {R : Type*} [CommSemiring R] [PartialOrder R]
    [CanonicallyOrderedAdd R] [DecidableEq ι] (s : Finset ι) (f g : ι → R) :
    ∏ i ∈ s, f i + ∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j ≤ ∏ i ∈ s, (f i + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h (i : ι) (hi : i ∈ s) : g i * ∏ j ∈ (insert k s).erase i, f j =
        f k * (g i * ∏ j ∈ s.erase i, f j) := by
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hk).symm,
        prod_insert fun h ↦ hk (mem_of_mem_erase h), mul_left_comm]
    rw [prod_insert hk, prod_insert hk, sum_insert hk, erase_insert hk]
    calc f k * ∏ i ∈ s, f i +
          (g k * ∏ i ∈ s, f i + ∑ i ∈ s, g i * ∏ j ∈ (insert k s).erase i, f j)
    _ = f k * (∏ i ∈ s, f i + ∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j) + g k * ∏ i ∈ s, f i := by
      rw [sum_congr rfl h, ← mul_sum, add_comm (g k * _)]
      rw [mul_add, add_assoc]
    _ ≤ f k * ∏ i ∈ s, (f i + g i) + g k * ∏ i ∈ s, (f i + g i) := by
      gcongr
      exact le_self_add
    _ = (f k + g k) * ∏ i ∈ s, (f i + g i) := by rw [add_mul]

end Finset

/-- **Unrolling a backward recursion.** If `u i ≤ c i + q * u (i + 1)` for the `n` steps `i`, with
`q ≥ 0`, then `u 0 ≤ ∑ i, q ^ i * c i + q ^ n * u n`. -/
theorem Fin.le_sum_pow_mul_add_pow_mul {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {n : ℕ} {q : R} (hq : 0 ≤ q) {u : Fin (n + 1) → R} {c : Fin n → R}
    (h : ∀ i : Fin n, u i.castSucc ≤ c i + q * u i.succ) :
    u 0 ≤ ∑ i : Fin n, q ^ (i : ℕ) * c i + q ^ n * u (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_tail := ih (u := fun i ↦ u i.succ) (c := fun i ↦ c i.succ) fun i ↦ h i.succ
    calc u 0 ≤ c 0 + q * u (Fin.succ 0) := h 0
      _ ≤ c 0 + q * (∑ i : Fin n, q ^ (i : ℕ) * c i.succ + q ^ n * u (Fin.last n).succ) := by
        gcongr
      _ = _ := by
        simp [Fin.sum_univ_succ, mul_add, Finset.mul_sum, pow_succ', mul_assoc, add_assoc]
