/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi

/-!
# The tables of a design in total variation

The law `designLaw μ n` of the table of a design `n` under an instance `μ` of probability
measures is continuous in total variation: the tables of `n` under two instances `μ` and `ν` are
at distance at most `∑ a, n a * etvDist (μ a) (ν a)`, a sum of the distances between the factors
of the product. So the means under the two tables of a function bounded in norm by `C` differ by
at most `C` times that sum.

## Main statements

* `ProbabilityTheory.etvDist_designLaw_le`: the tables of a design under two instances are at
  total variation distance at most `∑ a, n a * etvDist (μ a) (ν a)`.
* `ProbabilityTheory.tvDist_designLaw_le`: the same for the real distance `tvDist`.
* `ProbabilityTheory.norm_integral_designLaw_sub_le`: the means of a function bounded by `C` under
  the tables of a design at two instances differ by at most `C * ∑ a, n a * tvDist (μ a) (ν a)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [Fintype α] {m𝓧 : MeasurableSpace 𝓧} (μ ν : α → Measure 𝓧)
  [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)] (n : α → ℕ)

/-- The tables of the design `n` under two instances of probability measures `μ` and `ν` are at
total variation distance at most `∑ a, n a * etvDist (μ a) (ν a)`. -/
theorem etvDist_designLaw_le :
    etvDist (designLaw μ n) (designLaw ν n) ≤ ∑ a, n a * etvDist (μ a) (ν a) := by
  rw [designLaw_def, designLaw_def]
  refine (etvDist_pi_le_sum _ _).trans_eq ?_
  rw [Fintype.sum_sigma]
  simp

/-- The tables of the design `n` under two instances of probability measures `μ` and `ν` are at
real total variation distance at most `∑ a, n a * tvDist (μ a) (ν a)`. -/
theorem tvDist_designLaw_le :
    tvDist (designLaw μ n) (designLaw ν n) ≤ ∑ a, n a * tvDist (μ a) (ν a) := by
  rw [designLaw_def, designLaw_def]
  refine (tvDist_pi_le_sum _ _).trans_eq ?_
  rw [Fintype.sum_sigma]
  simp

/-- **The means under the tables of a design are continuous in total variation.** For a function
`f` of the tables of the design `n`, bounded in norm by `C`, the means of `f` under the tables at
two instances of probability measures `μ` and `ν` differ by at most
`C * ∑ a, n a * tvDist (μ a) (ν a)`. -/
theorem norm_integral_designLaw_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ((Σ a, Fin (n a)) → 𝓧) → E} (hfμ : AEStronglyMeasurable f (designLaw μ n))
    (hfν : AEStronglyMeasurable f (designLaw ν n)) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    ‖∫ y, f y ∂designLaw μ n - ∫ y, f y ∂designLaw ν n‖ ≤
      C * ∑ a, n a * tvDist (μ a) (ν a) := by
  obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure (designLaw μ n)
  refine (norm_integral_sub_integral_le_mul_tvDist hfμ hfν (ae_of_all _ hC)
    (ae_of_all _ hC)).trans ?_
  exact mul_le_mul_of_nonneg_left (tvDist_designLaw_le μ ν n) ((norm_nonneg _).trans (hC y))

end ProbabilityTheory
