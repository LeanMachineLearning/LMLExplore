/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.EValues.BipolarRate.Countable
import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic
import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.PointwiseClosure

/-!
# The i.i.d. saturation of the weakly closed null on `ℕ`

Let `Q` be a probability measure on `ℕ` and, for `j : ℕ`, let
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`. When `Q` charges every point, the bipolar rate of `Q`
against the i.i.d. null of the laws `P_j` is `log 2`, while the smallest relative entropy from `Q`
to the null is infinite, and the null is weakly closed
(`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic` and
`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.PointwiseClosure`).

The bipolar rate is the smallest divergence from the alternative to the i.i.d. saturation of the
null (`ProbabilityTheory.bipolarRate_eq_klInf_iidSaturation`), whose members can have mass less than
one. For this null, the probability measures of the saturation are the laws `P_j` themselves, at
infinite relative entropy from `Q`: the bipolar rate is not the smallest relative entropy from `Q`
to the probability measures of the saturation [EVR26, Note 43, Example 3]. The saturation contains
the member `Q / 2` of the pointwise closure, of mass `1 / 2`, at which the divergence from `Q` is
the bipolar rate `log 2` (`ProbabilityTheory.bipolarRate_cond_dirac_mixtures_eq_klIntegral`).

## Main statements

* `ProbabilityTheory.setOf_isProbabilityMeasure_iidSaturation_cond_dirac_mixtures`: when `Q` is
  not a point mass, the probability measures of the i.i.d. saturation of the null are the laws of
  the null [EVR26, Note 43, Example 3].

## Implementation notes

On a countable space, a probability measure is in the saturation of a null of probability
measures exactly when it is in the pointwise closure of the null
(`ProbabilityTheory.mem_iidSaturation_iff_mem_pointwiseClosure`), and the pointwise closure of
this null is the null with `Q / 2` added (`ProbabilityTheory.pointwiseClosure_cond_dirac_mixtures`).
The statement is adapted from `iidSaturation_gapNull` in `EValuesResearch/Results/Saturation.lean`
(commit `83205cb`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore. The source states it for the law `Q {x} = 2 ^ (-(x + 1))` only, with the laws `P_j`
for `j ≥ 1`, together with the infinite smallest relative entropy to the probability measures of
the saturation; it is stated here for every `Q` that is not a point mass, for the null of
`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic`, and the smallest relative entropy is
`ProbabilityTheory.klInf_cond_dirac_mixtures` once the set is rewritten.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*,
  Example 3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Q : Measure ℕ}

/-- **The probability measures of the saturation of the weakly closed null on `ℕ` are the null
itself** [EVR26, Note 43, Example 3]. If `Q` is a probability measure on `ℕ` that is not a point
mass, the probability measures of the i.i.d. saturation of the laws
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` are these laws. -/
theorem setOf_isProbabilityMeasure_iidSaturation_cond_dirac_mixtures [IsProbabilityMeasure Q]
    (hQ : ∀ j, Q {j}ᶜ ≠ 0) :
    {R | R ∈ iidSaturation (range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) ∧
        IsProbabilityMeasure R} =
      range fun j : ℕ ↦ (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1) := by
  have hS : ∀ P ∈ range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1), IsProbabilityMeasure P := by
    rintro _ ⟨j, rfl⟩
    exact isProbabilityMeasure_cond_dirac_mixture (hQ j)
  have hS1 := fun P hP ↦ (hS P hP).measure_univ.le
  ext R
  refine ⟨fun ⟨hR, hRp⟩ ↦ ?_, fun hR ↦ ⟨?_, hS R hR⟩⟩
  · rw [mem_iidSaturation_iff_mem_pointwiseClosure hS1, pointwiseClosure_cond_dirac_mixtures,
      mem_insert_iff] at hR
    -- the other member `Q / 2` of the pointwise closure has mass `1 / 2`
    exact hR.resolve_left fun h ↦ by simpa [h] using hRp.measure_univ
  · have := hS R hR
    exact (mem_iidSaturation_iff_mem_pointwiseClosure hS1).2 (subset_pointwiseClosure hR)

end ProbabilityTheory
