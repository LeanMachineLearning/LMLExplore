/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Bounds on conditional expectations of products

Let `m` be a sub-σ-algebra and `g` a nonnegative `m`-measurable real function. By the pull-out
property `μ[f * g | m] = μ[f | m] * g`, an upper bound on the conditional expectation of `f` gives
one on that of `f * g`. For instance, if `g` is a predictable weight and the conditional second
moment of a noise is at most `σ²`, then the conditional expectation of the weighted squared noise
is at most `σ² g`.

## Main statements

* `LMLExplore.condExp_mul_le_mul_of_condExp_le`: if `μ[f | m] ≤ h` and `0 ≤ g` almost everywhere,
  with `g` almost everywhere `m`-measurable and `f` and `f * g` integrable, then
  `μ[f * g | m] ≤ h * g` almost everywhere.
-/

public section

open MeasureTheory

namespace LMLExplore

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g h : Ω → ℝ}

/-- If the conditional expectation of `f` given `m` is at most `h` almost everywhere, then that of
`f * g` is at most `h * g` almost everywhere, for every almost everywhere nonnegative and almost
everywhere strongly `m`-measurable `g`, when `f` and `f * g` are integrable. -/
lemma condExp_mul_le_mul_of_condExp_le (hg : AEStronglyMeasurable[m] g μ) (hg0 : 0 ≤ᵐ[μ] g)
    (hfg : Integrable (f * g) μ) (hf : Integrable f μ) (hfh : μ[f | m] ≤ᵐ[μ] h) :
    μ[f * g | m] ≤ᵐ[μ] h * g := by
  filter_upwards [condExp_mul_of_aestronglyMeasurable_right hg hfg hf, hg0, hfh] with ω h₁ h₂ h₃
  rw [h₁, Pi.mul_apply, Pi.mul_apply]
  exact mul_le_mul_of_nonneg_right h₃ h₂

end LMLExplore
