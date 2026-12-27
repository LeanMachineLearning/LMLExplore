/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LMLExplore.Analysis.Normed.Operator.Supremum
import LMLExplore.MeasureTheory.Measure.Support
import LMLExplore.Probability.Distributions.Gaussian.Maximum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The supremum of linear functionals under a Gaussian measure

Let `μ` be a Gaussian measure on a separable Banach space `E`, and let `L i` be continuous linear
functionals on `E`, for `i` in any index type, such that `i ↦ L i x` is bounded above for every `x`.
The supremum `x ↦ ⨆ i, L i x` is Lipschitz, so it is integrable. If the functionals have the same
mean `m`, the mean of the supremum is at least `m`, with equality if and only if the functionals are
almost surely equal, which holds if and only if the supremum has a Gaussian law.

`LMLExplore.Probability.Distributions.Gaussian.Maximum` has these statements for the maximum of
finitely many random variables. Here the index type may be uncountable: two continuous functions
that are almost surely equal are equal on the support of `μ`, and this set does not depend on the
functions.

## Main statements

* `ProbabilityTheory.IsGaussian.integrable_iSup_strongDual`: the supremum is integrable.
* `ProbabilityTheory.IsGaussian.le_integral_iSup_strongDual`,
  `ProbabilityTheory.IsGaussian.integral_iSup_strongDual_eq_iff`: for functionals of mean `m`, over
  a nonempty index type, the mean of the supremum is at least `m`, with equality if and only if the
  functionals are almost surely equal.
* `ProbabilityTheory.IsGaussian.hasGaussianLaw_iSup_strongDual_iff`: for functionals of mean `m`,
  the supremum is Gaussian if and only if the functionals are almost surely equal.

## Implementation notes

The statements are the general form of results of
`EValuesResearch/Results/SecondOrderRate/AlphabetGaussian.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, on the supremum of the scalar products with the vectors of a compact set.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory.IsGaussian

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] {mE : MeasurableSpace E} [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {L : ι → StrongDual ℝ E} {m : ℝ}

/-- The supremum of continuous linear functionals, over any index type, is integrable under a
Gaussian measure on a separable Banach space if it is bounded above at every point. -/
theorem integrable_iSup_strongDual (hL : ∀ x, BddAbove (range fun i ↦ L i x)) :
    Integrable (fun x ↦ ⨆ i, L i x) μ := by
  obtain ⟨K, hK⟩ := ContinuousLinearMap.exists_lipschitzWith_iSup hL
  refine ((integrable_id (μ := μ)).norm.const_mul (K : ℝ)).mono'
    hK.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simpa using hK.dist_le_mul x 0

/-- The mean of the supremum of a nonempty family of continuous linear functionals of mean `m`,
bounded above at every point, is at least `m` under a Gaussian measure on a separable Banach
space. -/
theorem le_integral_iSup_strongDual [Nonempty ι] (hL : ∀ x, BddAbove (range fun i ↦ L i x))
    (hm : ∀ i, μ[L i] = m) : m ≤ ∫ x, ⨆ i, L i x ∂μ := by
  rw [← hm (Classical.arbitrary ι)]
  exact integral_mono (integrable_dual μ _) (integrable_iSup_strongDual hL)
    fun x ↦ le_ciSup (hL x) _

/-- **The mean of the supremum of linear functionals under a Gaussian measure.** Let `L i` be a
nonempty family of continuous linear functionals of mean `m`, bounded above at every point, over any
index type. Under a Gaussian measure on a separable Banach space, the mean of the supremum is `m` if
and only if the functionals are almost surely equal. -/
theorem integral_iSup_strongDual_eq_iff [Nonempty ι] (hL : ∀ x, BddAbove (range fun i ↦ L i x))
    (hm : ∀ i, μ[L i] = m) : ∫ x, ⨆ i, L i x ∂μ = m ↔ ∀ i j, L i =ᵐ[μ] L j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h_eq (i : ι) : L i =ᵐ[μ] fun x ↦ ⨆ i, L i x :=
      (integral_eq_iff_of_ae_le (integrable_dual μ _) (integrable_iSup_strongDual hL)
        (ae_of_all _ fun x ↦ le_ciSup (hL x) i)).1 ((hm i).trans h.symm)
    exact fun i j ↦ (h_eq i).trans (h_eq j).symm
  · rw [← hm (Classical.arbitrary ι)]
    refine integral_congr_ae ?_
    filter_upwards [ae_forall_eq_of_continuous (fun i ↦ (L i).continuous)
      (fun _ ↦ (L (Classical.arbitrary ι)).continuous) fun i ↦ h i _] with x hx
    simp [hx]

omit [CompleteSpace E] in
/-- **When the supremum of linear functionals is Gaussian.** Let `L i` be continuous linear
functionals of mean `m`, bounded above at every point, over any index type. Under a Gaussian measure
on a separable normed space, which need not be complete, the supremum has a Gaussian law if and only
if the functionals are almost surely equal. -/
theorem hasGaussianLaw_iSup_strongDual_iff (hL : ∀ x, BddAbove (range fun i ↦ L i x))
    (hm : ∀ i, μ[L i] = m) :
    HasGaussianLaw (fun x ↦ ⨆ i, L i x) μ ↔ ∀ i j, L i =ᵐ[μ] L j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · exact (hasGaussianLaw_id.map_fun ((L i).prod (L j))).ae_eq_of_ae_le h
      ((hm i).trans (hm j).symm) (ae_of_all _ fun x ↦ le_ciSup (hL x) i)
      (ae_of_all _ fun x ↦ le_ciSup (hL x) j)
  · rcases isEmpty_or_nonempty ι with hι | hι
    · simpa only [Real.iSup_of_isEmpty, zero_apply] using
        hasGaussianLaw_id.map_fun (0 : StrongDual ℝ E)
    · refine (hasGaussianLaw_id.map_fun (L (Classical.arbitrary ι))).congr ?_
      filter_upwards [ae_forall_eq_of_continuous (fun i ↦ (L i).continuous)
        (fun _ ↦ (L (Classical.arbitrary ι)).continuous) fun i ↦ h i _] with x hx
      simp [hx]

end ProbabilityTheory.IsGaussian
