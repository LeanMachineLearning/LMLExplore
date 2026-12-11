/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Perm

/-!
# Sums over all permutations of the values of a function

For `w : ι → M` and `j : ι`, the sum `∑ σ : Perm ι, w (σ j)` over all permutations of a finite
type does not depend on `j`, and `K` times it is `(K!)` times `∑ i, w i`, for `K` the cardinality
of `ι`. In a semifield of characteristic zero: averaging the `w (σ j)` over the permutations `σ`
gives the average `(∑ i, w i) / K` of the `w i`. This is how a weighting is symmetrized. For a
function `w` of `x : ι → α`, the sum `∑ σ, w (x ∘ σ)` over the orderings of the arguments of `x`
does not change when the arguments of `x` are permuted.

## Main statements

* `Equiv.Perm.sum_apply_eq_sum_apply`: `∑ σ, w (σ j) = ∑ σ, w (σ k)`.
* `Equiv.Perm.sum_comp_mul_left`: `∑ σ, w (x ∘ τ ∘ σ) = ∑ σ, w (x ∘ σ)`.
* `Equiv.Perm.card_nsmul_sum_apply`: `K • ∑ σ, w (σ j) = card (Perm ι) • ∑ i, w i`.
* `Equiv.Perm.sum_apply_div_card`: `(∑ σ, w (σ j)) / card (Perm ι) = (∑ i, w i) / K`.
* `Equiv.Perm.prod_comp_swap`, `Equiv.Perm.sum_comp_swap`:
  `∏ x ∈ s, w (swap a b x) = ∏ x ∈ s, w x` for `a, b ∈ s`, and its additive version.
-/

public section

namespace Equiv.Perm

variable {ι M : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of `w (σ j)` over all permutations `σ` does not depend on `j`. -/
theorem sum_apply_eq_sum_apply [AddCommMonoid M] (w : ι → M) (j k : ι) :
    ∑ σ : Perm ι, w (σ j) = ∑ σ : Perm ι, w (σ k) :=
  -- Composing with the swap of `j` and `k` permutes the permutations.
  Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j k)) _ _ fun σ ↦ by simp

/-- Permuting the arguments of `x` by `τ` does not change the sum of `w` over the orderings of the
arguments of `x`: `∑ σ, w (x ∘ τ ∘ σ) = ∑ σ, w (x ∘ σ)`. -/
theorem sum_comp_mul_left [AddCommMonoid M] {α : Type*} (w : (ι → α) → M) (x : ι → α)
    (τ : Perm ι) :
    ∑ σ : Perm ι, w (fun i ↦ x (τ (σ i))) = ∑ σ : Perm ι, w (fun i ↦ x (σ i)) :=
  -- `τ (σ i) = (τ * σ) i`, and `σ ↦ τ * σ` permutes the permutations
  Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by simp [mul_apply]

/-- `K` times the sum of `w (σ j)` over all permutations `σ` is the number of permutations times
`∑ i, w i`, for `K` the cardinality of `ι`. -/
theorem card_nsmul_sum_apply [AddCommMonoid M] (w : ι → M) (j : ι) :
    Fintype.card ι • ∑ σ : Perm ι, w (σ j) = Fintype.card (Perm ι) • ∑ i, w i := by
  have h : ∑ k, ∑ σ : Perm ι, w (σ k) = Fintype.card (Perm ι) • ∑ i, w i := by
    rw [Finset.sum_comm]
    simp_rw [fun σ : Perm ι ↦ Equiv.sum_comp σ w]
    rw [Finset.sum_const, Finset.card_univ]
  simpa [sum_apply_eq_sum_apply w _ j, Finset.sum_const, Finset.card_univ] using h

/-- **Averaging over all permutations**: the average of `w (σ j)` over the permutations `σ` is the
average `(∑ i, w i) / K` of the `w i`, for `K` the cardinality of `ι`. -/
theorem sum_apply_div_card [Semifield M] [CharZero M] (w : ι → M) (j : ι) :
    (∑ σ : Perm ι, w (σ j)) / Fintype.card (Perm ι) = (∑ i, w i) / Fintype.card ι := by
  have hN : (Fintype.card (Perm ι) : M) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hK : (Fintype.card ι : M) ≠ 0 := Nat.cast_ne_zero.2 (@Fintype.card_ne_zero ι _ ⟨j⟩)
  have h := card_nsmul_sum_apply w j
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  rw [div_eq_div_iff hN hK, mul_comm, h, mul_comm]

/-- Composing with the swap of two elements of a finset does not change the product over it. -/
@[to_additive /-- Composing with the swap of two elements of a finset does not change the sum
over it. -/]
theorem prod_comp_swap [CommMonoid M] {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (w : α → M) : ∏ x ∈ s, w (Equiv.swap a b x) = ∏ x ∈ s, w x :=
  prod_comp (Equiv.swap a b) s w fun x hx ↦ by
    obtain ⟨_, rfl | rfl⟩ := Equiv.swap_apply_ne_self_iff.1 hx <;> assumption

end Equiv.Perm
