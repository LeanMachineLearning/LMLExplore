/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic

/-!
# Infima in complete lattices

When the only elements of a type are `a ≠ b`, an infimum over the elements `c ≠ a` is the value at
`b`.

An antitone map `f` between complete lattices satisfies `⨆ i, f (s i) ≤ f (⨅ i, s i)`. If one of the
`s i` is `⊥`, this is an equality.

## Main statements

* `iInf_ne_eq_of_forall_eq_or_eq`: if the only elements are `a ≠ b`, then `⨅ c ≠ a, f c = f b`.
* `Antitone.map_iInf_eq_iSup_of_eq_bot`: the equality `f (⨅ i, s i) = ⨆ i, f (s i)`, if some `s i`
  is `⊥`.
-/

public section

variable {ι β : Type*} [CompleteLattice β] {a b : ι}

/-- An infimum over the elements other than `a`, when the only other element is `b`. -/
theorem iInf_ne_eq_of_forall_eq_or_eq (hba : b ≠ a) (h : ∀ c, c = a ∨ c = b) (f : ι → β) :
    ⨅ (c) (_ : c ≠ a), f c = f b :=
  le_antisymm (iInf₂_le b hba) (le_iInf₂ fun c hc ↦ ((h c).resolve_left hc).symm ▸ le_rfl)

/-- If one of the `s i` is `⊥`, an antitone map `f` between complete lattices satisfies
`f (⨅ i, s i) = ⨆ i, f (s i)`. -/
theorem Antitone.map_iInf_eq_iSup_of_eq_bot {α : Type*} {ι : Sort*} [CompleteLattice α]
    {f : α → β} (hf : Antitone f) {s : ι → α} {i : ι} (hi : s i = ⊥) :
    f (⨅ i, s i) = ⨆ i, f (s i) := by
  refine le_antisymm ?_ hf.le_map_iInf
  calc f (⨅ i, s i) ≤ f (s i) := hf (by simp [hi])
    _ ≤ ⨆ i, f (s i) := le_iSup (fun i ↦ f (s i)) i
