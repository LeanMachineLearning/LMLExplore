/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Logic.Equiv.Fintype

/-!
# Permutations that extend a pair of injections and preserve classes

Mathlib's `Equiv.Perm.exists_extending_pair` gives a permutation that sends an injective finite
family to another one. If the elements are divided into classes and the two families have the same
classes, there is such a permutation that preserves the classes.

## Main statements

* `Equiv.Perm.exists_extending_pair_of_comp_eq`: for injective finite families `f` and `g` with
  `c ∘ f = c ∘ g`, there is a permutation `σ` with `c ∘ σ = c` and `σ ∘ f = g`.
-/

public section

namespace Equiv.Perm

variable {κ ι α : Type*} {c : ι → α}

/-- Let `c` give the class of each element of `ι`. If `f` and `g` are two injective finite families
of elements with the same classes, then there is a permutation of `ι` that preserves the classes and
sends `f` to `g`. -/
theorem exists_extending_pair_of_comp_eq [Finite κ] {f g : κ → ι} (hf : f.Injective)
    (hg : g.Injective) (h : c ∘ f = c ∘ g) :
    ∃ σ : Equiv.Perm ι, c ∘ σ = c ∧ σ ∘ f = g := by
  have h' (k : κ) : c (f k) = c (g k) := congrFun h k
  -- extend the two families in each class
  choose τ hτ using fun a ↦ exists_extending_pair
    (fun k : {k // c (f k) = a} ↦ (⟨f k, k.property⟩ : {i // c i = a}))
    (fun k ↦ ⟨g k, (h' k).symm.trans k.property⟩)
    (fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)))
    (fun _ _ h ↦ Subtype.ext (hg (congrArg Subtype.val h)))
  exact ⟨ofFiberEquiv τ, funext (ofFiberEquiv_map τ),
    funext fun k ↦ congrArg Subtype.val (hτ (c (f k)) ⟨k, rfl⟩)⟩

end Equiv.Perm
