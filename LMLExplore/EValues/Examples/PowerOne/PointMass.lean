/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.PowerOne.FiniteBlock
public import LMLExplore.EValues.PVariable
import LMLExplore.MeasureTheory.Constructions.Pi

/-!
# Testing the point masses needs two observations

On a measurable space `𝓧` with measurable diagonal, take the null `range dirac` of the point masses
and, as alternatives, the probability measures that are not point masses [Ram26, Example 3.11].

* One observation does not separate anything from the null: a test of one observation whose
  mean is at most `α` under every point mass is at most `α` everywhere, so its mean under every
  probability measure is at most `α`.
* Two observations do: the event `{y | y 0 ≠ y 1}` that they differ has probability `0` under
  every point mass and positive probability under every alternative
  (`MeasureTheory.Measure.pi_setOf_ne_ne_zero_iff`). By the finite-block
  characterization of power-one testing, applied to this one event
  (`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_pi_eq_zero`), for every level
  `α ≠ 0` some level-`α` sequential test is finite almost surely under the i.i.d. law of every
  alternative.

## Main statements

* `ProbabilityTheory.lintegral_le_of_isTest_range_dirac`: no test of one observation separates a
  probability measure from the point masses.
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_ne_dirac`: power-one sequential
  tests of the point masses against the other laws.

## Implementation notes

[Ram26] takes `𝓧 = [0, 1]`; only the measurability of the diagonal is used. The statements and
proofs are adapted from `Ramdas2026Complete/Ram2026/Example3_11.lean` (commit `e49f1dd`) in the
paper project `RemyDegenne/Ramdas2026Complete`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- **No test of one observation against the point masses** (part of [Ram26, Example 3.11]). A
test of level `α` of one observation for the null of the point masses has a mean at most `α` under
every probability measure, and under the zero measure. -/
theorem lintegral_le_of_isTest_range_dirac {φ : 𝓧 → ℝ≥0∞} {α : ℝ≥0∞}
    (hφ : IsTest φ (range Measure.dirac) α) (Q : Measure 𝓧) [IsZeroOrProbabilityMeasure Q] :
    ∫⁻ x, φ x ∂Q ≤ α := by
  have hle (x : 𝓧) : φ x ≤ α := by
    simpa only [lintegral_dirac' x hφ.measurable] using hφ.lintegral_le _ ⟨x, rfl⟩
  calc ∫⁻ x, φ x ∂Q ≤ ∫⁻ _, α ∂Q := lintegral_mono hle
    _ = α * Q univ := lintegral_const α
    _ ≤ α := mul_le_of_le_one_right' prob_le_one

/-- **Power one against the laws that are not point masses** (part of [Ram26, Example 3.11]). On
a space with measurable diagonal, for every `α ≠ 0`, some level-`α` sequential test for the i.i.d.
null of the point masses is finite almost surely under the i.i.d. law of every probability measure
that is not a point mass. -/
theorem exists_isLevelStoppingTime_ae_lt_top_of_ne_dirac [MeasurableEq 𝓧] {α : ℝ≥0∞}
    (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull (range Measure.dirac)) α ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], (∀ x, Q ≠ Measure.dirac x) →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤ := by
  have hS₁ : ∀ P ∈ range (Measure.dirac : 𝓧 → Measure 𝓧), IsProbabilityMeasure P := by
    rintro _ ⟨x, rfl⟩
    infer_instance
  -- the event `{y | y 0 ≠ y 1}` of two observations is null for the point masses and charged by
  -- every other law
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_ae_lt_top_of_pi_eq_zero hS₁
    (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
    (by
      rintro _ ⟨x, rfl⟩
      exact not_not.1 fun h ↦ (Measure.pi_setOf_ne_ne_zero_iff _).1 h x rfl) hα
  exact ⟨τ, hτ, fun Q _ hQ ↦ hτQ Q ((Measure.pi_setOf_ne_ne_zero_iff Q).2 hQ)⟩

end ProbabilityTheory
