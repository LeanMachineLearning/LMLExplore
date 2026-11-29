/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.EReal.BigOperators
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Finite sums in `EReal`

A finite sum in `EReal` is `⊥` exactly when one of its terms is, since `⊥ + x = ⊥` for every `x`
and a sum of terms above `⊥` stays above `⊥`. This is Mathlib's
`WithBot.sum_eq_bot_iff` and `WithBot.sum_lt_bot` for `EReal = WithBot (WithTop ℝ)`, recorded
with the `⊥` of `EReal` so that it applies to sums of extended integrals. The coercion from
`ℝ≥0∞` to `EReal` commutes with finite sums, as Mathlib's `EReal.coe_finsetSum` records for the
coercion from `ℝ`.

## Main statements

* `EReal.sum_ne_bot`: `∑ i ∈ s, f i ≠ ⊥ ↔ ∀ i ∈ s, f i ≠ ⊥`.
* `EReal.coe_ennreal_finsetSum`: the coercion of a finite sum in `ℝ≥0∞` is the sum of the
  coercions.
-/

public section

namespace EReal

variable {ι : Type*} {s : Finset ι} {f : ι → EReal}

/-- A finite sum in `EReal` is not `⊥` exactly when none of its terms is: `EReal` is
`WithBot (WithTop ℝ)`, and this is `WithBot.sum_eq_bot_iff` and `WithBot.sum_lt_bot`. -/
lemma sum_ne_bot : ∑ i ∈ s, f i ≠ ⊥ ↔ ∀ i ∈ s, f i ≠ ⊥ :=
  ⟨fun h i hi hb ↦ h (WithBot.sum_eq_bot_iff.2 ⟨i, hi, hb⟩), fun h ↦ (WithBot.sum_lt_bot h).ne'⟩

open scoped ENNReal in
/-- The coercion from `ℝ≥0∞` to `EReal` commutes with finite sums. -/
@[simp, norm_cast]
lemma coe_ennreal_finsetSum (s : Finset ι) (g : ι → ℝ≥0∞) :
    ((∑ i ∈ s, g i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (g i : EReal) :=
  map_sum (⟨⟨(↑), coe_ennreal_zero⟩, coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) g s

end EReal
