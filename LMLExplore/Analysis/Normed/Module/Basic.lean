/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.MulAction

/-!
# Norms of scalar multiples in finite products

## Main statements

* `Pi.mul_norm_le_norm_smul`: `b * ‖y‖ ≤ ‖(r i • y i)_i‖` in a finite product, for scalars `r i` of
  norm at least `b`.

## Implementation notes

The statement is adapted from
`EValuesResearch/Results/SecondOrderIdentification/TrackingError.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where it is a step of two proofs about empirical
means.
-/

public section

/-- In a finite product with the maximum norm, multiplying each coordinate by a scalar of norm at
least `b` multiplies the norm by at least `b`: `b * ‖y‖ ≤ ‖(r i • y i)_i‖`. -/
theorem Pi.mul_norm_le_norm_smul {ι 𝕜 : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] [Norm 𝕜] [∀ i, SMul 𝕜 (E i)] [∀ i, NormSMulClass 𝕜 (E i)]
    {b : ℝ} {r : ι → 𝕜} (hr : ∀ i, b ≤ ‖r i‖) (y : ∀ i, E i) :
    b * ‖y‖ ≤ ‖fun i ↦ r i • y i‖ := by
  rcases le_or_gt b 0 with hb | hb
  · exact (mul_nonpos_of_nonpos_of_nonneg hb (norm_nonneg _)).trans (norm_nonneg _)
  rw [← le_div_iff₀' hb, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [le_div_iff₀' hb]
  calc b * ‖y i‖ ≤ ‖r i‖ * ‖y i‖ := by gcongr; exact hr i
    _ = ‖r i • y i‖ := (norm_smul _ _).symm
    _ ≤ ‖fun i ↦ r i • y i‖ := norm_le_pi_norm (fun i ↦ r i • y i) i
