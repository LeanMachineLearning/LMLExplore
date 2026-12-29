/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import LMLExplore.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Log-linear densities

Let `ζ : 𝓧 → E` be a statistic with values in a real inner product space and `a : 𝓧 → ℝ` a
function. The log-linear density with the parameter `w : E` is `x ↦ exp (⟪w, ζ x⟫ - a x)`. Unlike in
an exponential family, where a constant that depends on the parameter normalizes the density, the
function `a` is the same for all the parameters, and the total mass is not required to be `1`.
Examples are the densities of the Gaussian laws with the identity covariance and a mean on the unit
sphere, with respect to the standard Gaussian law.

## Main definitions

* `ProbabilityTheory.logLinearDensity a ζ w`: the density `x ↦ exp (⟪w, ζ x⟫ - a x)`, with values in
  `ℝ≥0∞`.

## Main statements

* `ProbabilityTheory.prod_logLinearDensity`: the likelihood of `w` for finitely many observations
  depends on them through the sums of `ζ` and of `a` only.
* `ProbabilityTheory.measurable_logLinearDensity`: the density is measurable when `a` and `ζ` are,
  if the open sets of `E` are measurable.

## Implementation notes

The setting is adapted from `EValuesResearch/Results/Atlas/CurveInference.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the parameters are on a curve in the
complex plane.
-/

public section

open MeasureTheory Finset Real
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : 𝓧 → ℝ} {ζ : 𝓧 → E}

/-- The **log-linear density** `x ↦ exp (⟪w, ζ x⟫ - a x)`, with the parameter `w` in an inner
product space, the statistic `ζ` and the function `a`, which does not depend on `w`. -/
noncomputable def logLinearDensity (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (⟪w, ζ x⟫ - a x))

/-- The value of the log-linear density at `x`. -/
lemma logLinearDensity_apply (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) :
    logLinearDensity a ζ w x = ENNReal.ofReal (exp (⟪w, ζ x⟫ - a x)) := (rfl)

/-- A log-linear density does not vanish. -/
@[simp]
lemma logLinearDensity_ne_zero (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) :
    logLinearDensity a ζ w x ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos _)).ne'

/-- A log-linear density is finite. -/
@[simp]
lemma logLinearDensity_ne_top (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) :
    logLinearDensity a ζ w x ≠ ∞ := ENNReal.ofReal_ne_top

/-- **The likelihood of a parameter** `w` depends on the observations through the sums of `ζ` and of
`a` only. -/
lemma prod_logLinearDensity {ι : Type*} (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (s : Finset ι)
    (x : ι → 𝓧) : ∏ i ∈ s, logLinearDensity a ζ w (x i) =
      ENNReal.ofReal (exp (⟪w, ∑ i ∈ s, ζ (x i)⟫ - ∑ i ∈ s, a (x i))) := by
  simp only [logLinearDensity_apply]
  rw [← ENNReal.ofReal_exp_sum, sum_sub_distrib, inner_sum]

/-- A log-linear density is measurable when `a` and the statistic `ζ` are. -/
@[fun_prop]
lemma measurable_logLinearDensity {m𝓧 : MeasurableSpace 𝓧} [MeasurableSpace E]
    [OpensMeasurableSpace E] (ha : Measurable a) (hζ : Measurable ζ) (w : E) :
    Measurable (logLinearDensity a ζ w) := by
  unfold logLinearDensity
  have h : Measurable fun x ↦ ⟪w, ζ x⟫ :=
    (continuous_const.inner continuous_id).measurable.comp hζ
  fun_prop

end ProbabilityTheory
