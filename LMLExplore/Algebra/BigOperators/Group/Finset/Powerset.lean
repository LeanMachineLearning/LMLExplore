/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset

/-!
# Adding one element to the subsets of a given size

The pairs `(t, i)` of a subset `t ⊆ s` with `n` elements and an element `i ∈ s \ t` are in
bijection with the pairs `(u, i)` of a subset `u ⊆ s` with `n + 1` elements and an element
`i ∈ u`, through `t = u.erase i` and `u = insert i t`. So a product over the first pairs is a
product over the second ones. This double counting relates the elementary symmetric polynomials
of consecutive degrees, which are sums over the subsets of a given size.

## Main statements

* `Finset.prod_powersetCard_prod_sdiff`, `Finset.sum_powersetCard_sum_sdiff`: a product (a sum)
  over the pairs `(t, i)` with `#t = n` and `i ∈ s \ t` is a product (a sum) over the pairs
  `(u, i)` with `#u = n + 1` and `i ∈ u`, with `t = u.erase i`.
-/

public section

namespace Finset

variable {α β : Type*} [DecidableEq α] [CommMonoid β]

/-- **Adding one element to the subsets of size `n`.** A product over the subsets `t ⊆ s` with
`n` elements and the elements `i ∈ s \ t` is the product over the subsets `u ⊆ s` with `n + 1`
elements and the elements `i ∈ u`, of the same factor at `t = u.erase i`. -/
@[to_additive /-- **Adding one element to the subsets of size `n`.** A sum over the subsets
`t ⊆ s` with `n` elements and the elements `i ∈ s \ t` is the sum over the subsets `u ⊆ s` with
`n + 1` elements and the elements `i ∈ u`, of the same term at `t = u.erase i`. -/]
theorem prod_powersetCard_prod_sdiff (s : Finset α) (n : ℕ) (f : Finset α → α → β) :
    ∏ t ∈ powersetCard n s, ∏ i ∈ s \ t, f t i =
      ∏ u ∈ powersetCard (n + 1) s, ∏ i ∈ u, f (u.erase i) i := by
  rw [prod_sigma', prod_sigma']
  refine prod_bij' (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hp ⊢
    exact ⟨⟨insert_subset hp.2.1 hp.1.1, by rw [card_insert_of_notMem hp.2.2, hp.1.2]⟩,
      mem_insert_self _ _⟩
  · simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hp ⊢
    refine ⟨⟨(erase_subset _ _).trans hp.1.1,
      by rw [card_erase_of_mem hp.2, hp.1.2, Nat.add_sub_cancel]⟩, hp.1.1 hp.2, notMem_erase _ _⟩
  · simp only [mem_sigma, mem_sdiff] at hp
    simp [erase_insert hp.2.2]
  · simp only [mem_sigma] at hp
    simp [insert_erase hp.2]
  · simp only [mem_sigma, mem_sdiff] at hp
    simp [erase_insert hp.2.2]

end Finset
