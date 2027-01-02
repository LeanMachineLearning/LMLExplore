/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Sparse sequences of natural numbers

If a property holds for arbitrarily large natural numbers, then it holds along a sequence that
grows as fast as any given geometric sequence.

## Main statements

* `Filter.Frequently.exists_seq_natCast_le_mul`: if `p n` holds for arbitrarily large `n` and
  `κ > 0`, then `p` holds along some sequence `m` with `1 ≤ κ m 0` and `m k ≤ κ m (k + 1)` for
  all `k`.

## Implementation notes

The construction is adapted from the proof of `tendsto_bestPower_atTop_zero` in
`EValuesResearch/Results/SeveralAnswers/StrongConverse.lean` in `RemyDegenne/evalues_research` at
commit `d64e10e`.
-/

public section

open Filter

/-- **Sparse sequences.** If `p n` holds for arbitrarily large natural numbers `n` and `κ > 0`, then
there are numbers `m k` that satisfy `p`, with `1 ≤ κ m 0` and `m k ≤ κ m (k + 1)` for all `k`. -/
theorem Filter.Frequently.exists_seq_natCast_le_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {p : ℕ → Prop} (h : ∃ᶠ n in atTop, p n) {κ : K}
    (hκ : 0 < κ) :
    ∃ m : ℕ → ℕ, (∀ k, p (m k)) ∧ 1 ≤ κ * m 0 ∧ ∀ k, (m k : K) ≤ κ * m (k + 1) := by
  have hex (n : ℕ) : ∃ j, p j ∧ (n : K) ≤ κ * j :=
    (h.and_eventually ((tendsto_natCast_atTop_atTop.const_mul_atTop hκ).eventually_ge_atTop
      (n : K))).exists
  choose G hGp hG using hex
  -- the sequence `G 1, G (G 1), …`
  exact ⟨fun k ↦ G (G^[k] 1), fun k ↦ hGp _, by simpa using hG 1, fun k ↦ by
    simpa only [Function.iterate_succ_apply'] using hG (G (G^[k] 1))⟩
