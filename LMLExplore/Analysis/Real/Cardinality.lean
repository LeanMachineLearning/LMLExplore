/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Families indexed by the real numbers

A nonempty type with at most continuum many elements is the range of a function on the real numbers.
This file proves that the function can take each of its values at arbitrarily large real numbers.

## Main statements

* `Cardinal.exists_forall_frequently_eq_of_mk_le_continuum`: for a nonempty type `β` with at most
  continuum many elements, some function from `ℝ` to `β` takes every element of `β` as a value at
  arbitrarily large real numbers.

## Implementation notes

The elements of `β` have codes in `[0, 1)`, and the value at `γ` is the element whose code is the
fractional part of `γ`. This proof is adapted from a step of
`exists_lordenDelay_eq_one_not_hasSureCertificate` in
`EValuesResearch/Results/DelayCertificates.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, where `β` is the type of the probability measures on `[0, 1]`.
-/

public section

open Filter Function Set

namespace Cardinal

/-- For a nonempty type `β` with at most continuum many elements, there is a family `f γ`, `γ : ℝ`,
of elements of `β` such that every element of `β` is equal to `f γ` for arbitrarily large `γ`. -/
theorem exists_forall_frequently_eq_of_mk_le_continuum {β : Type*} [Nonempty β] (h : #β ≤ 𝔠) :
    ∃ f : ℝ → β, ∀ b, ∃ᶠ γ in atTop, f γ = b := by
  -- a code of the elements of `β` by the numbers of `[0, 1)`
  obtain ⟨c⟩ : Nonempty (β ↪ Ico (0 : ℝ) 1) := lift_mk_le'.1 (by simpa [mk_Ico_real] using h)
  have hc : Injective fun b ↦ (c b : ℝ) := Subtype.val_injective.comp c.injective
  -- `f γ` is the element whose code is the fractional part of `γ`
  refine ⟨fun γ ↦ invFun (fun b ↦ (c b : ℝ)) (Int.fract γ), fun b ↦ frequently_atTop.2 fun a ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge a
  refine ⟨m + c b, hm.trans (le_add_of_nonneg_right (c b).property.1), ?_⟩
  beta_reduce
  rw [Int.fract_natCast_add, Int.fract_eq_self.2 (c b).property, leftInverse_invFun hc b]

end Cardinal
