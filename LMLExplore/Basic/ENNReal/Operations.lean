/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations

/-!
# Approximate minimizers of functions with values in `ℝ≥0∞`

## Main statements

* `ENNReal.exists_forall_le_add`: a function on a nonempty type with values in `ℝ≥0∞` has a
  minimizer up to any `ε ≠ 0`.

## Implementation notes

`exists_forall_le_add` is a step of the proof of `exists_forall_and_limsup_div_log_le` in
`EValuesResearch/ForLMLExplore/EValues/EDetector/LogDelay.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- A function `f` on a nonempty type, with values in `ℝ≥0∞`, has a minimizer up to `ε`, for every
`ε ≠ 0`: some `y` satisfies `f y ≤ f z + ε` for every `z`. The function may be infinite
everywhere. -/
theorem exists_forall_le_add {β : Type*} [Nonempty β] (f : β → ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ y, ∀ z, f y ≤ f z + ε := by
  rcases eq_or_ne (⨅ z, f z) ∞ with htop | htop
  · exact ⟨Classical.arbitrary β, fun z ↦ by simp [iInf_eq_top.1 htop z]⟩
  · obtain ⟨y, hy⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right htop hε)
    exact ⟨y, fun z ↦ hy.le.trans (by gcongr; exact iInf_le f z)⟩

end ENNReal
