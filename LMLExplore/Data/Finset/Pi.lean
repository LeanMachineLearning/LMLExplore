/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Finset.Pi

/-!
# Restriction of a dependent function to a finite set

Mathlib has two restrictions of a function `f : ∀ i, π i` to the points of a finite set `s`:
`Finset.restrict s f`, and `Set.domRestrict (s : Set ι) f` for the coercion of `s` to a set. This
file states that they are the same function, to transfer results on sets to finite sets.

## Main statements

* `Finset.restrict_eq_domRestrict`: `s.restrict` is `(s : Set ι).domRestrict`.
-/

public section

namespace Finset

variable {ι : Type*} {π : ι → Type*}

/-- The restriction to a finite set `s` is the restriction to `s` seen as a set. -/
theorem restrict_eq_domRestrict (s : Finset ι) :
    s.restrict (π := π) = (s : Set ι).domRestrict := rfl

end Finset
