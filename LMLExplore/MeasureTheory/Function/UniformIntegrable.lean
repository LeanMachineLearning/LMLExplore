/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Uniformly small tails and bounds in `L¹`

Functions `X i` on different measure spaces are uniformly integrable when their tails are uniformly
small: for every `ε > 0` there is a level `R` such that eventually `∫⁻ ‖X i‖ₑ ≤ ε` on
`{R ≤ ‖X i‖}`. If the masses of the measures are bounded, a finite bound of the tails at one level
already bounds the norms of the `X i` in `L¹`.

## Main statements

* `MeasureTheory.exists_eventually_lintegral_eNorm_le_of_eventually_setLIntegral_eNorm_le`: a
  uniform bound of the tails at one level gives a uniform bound of the norms in `L¹`.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

/-- Let the functions `X i` be defined on measure spaces whose masses are eventually at most a
finite constant `M`. If the integrals of `‖X i‖` on the tails `{R ≤ ‖X i‖}`, for one level `R`, are
eventually at most a finite `ε`, then the norms of the `X i` in `L¹` are eventually at most a finite
constant. This applies to uniformly integrable functions, whose tails are small at some level. -/
theorem exists_eventually_lintegral_eNorm_le_of_eventually_setLIntegral_eNorm_le
    {ι E : Type*} [SeminormedAddCommGroup E] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : ∀ i, Measure (Ω i)} {l : Filter ι} {X : ∀ i, Ω i → E} {M ε : ℝ≥0∞} {R : ℝ≥0}
    (hM : M ≠ ∞) (hμ : ∀ᶠ i in l, μ i Set.univ ≤ M) (hε : ε ≠ ∞)
    (htail : ∀ᶠ i in l, ∫⁻ ω in {ω | R ≤ ‖X i ω‖₊}, ‖X i ω‖ₑ ∂μ i ≤ ε) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∫⁻ ω, ‖X i ω‖ₑ ∂μ i ≤ C := by
  lift M to ℝ≥0 using hM
  lift ε to ℝ≥0 using hε
  refine ⟨R * M + ε, ?_⟩
  push_cast
  filter_upwards [hμ, htail] with i hμi hi
  calc ∫⁻ ω, ‖X i ω‖ₑ ∂μ i
  _ ≤ ∫⁻ ω, R + {ω | R ≤ ‖X i ω‖₊}.indicator (fun ω ↦ ‖X i ω‖ₑ) ω ∂μ i := by
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : R ≤ ‖X i ω‖₊
    · simp [hω]
    · exact le_add_right (by simpa [eNorm_eq_nnNorm] using (not_le.1 hω).le)
  _ ≤ R * M + ε := by
    rw [lintegral_add_left measurable_const, lintegral_const]
    gcongr
    exact (lintegral_indicator_le _ _).trans hi

end MeasureTheory
