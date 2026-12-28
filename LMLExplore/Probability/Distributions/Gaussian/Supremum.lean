/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LMLExplore.MeasureTheory.Measure.Support
import LMLExplore.Probability.Distributions.Gaussian.Maximum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The supremum of linear functionals under a Gaussian measure

Let `μ` be a Gaussian measure on a separable normed space `E`, and let `L i` be continuous linear
functionals on `E` with the same mean, for `i` in any index type, such that `i ↦ L i x` is bounded
above for every `x`. The supremum `x ↦ ⨆ i, L i x` has a Gaussian law if and only if the functionals
are almost surely equal.

`LMLExplore.Probability.Distributions.Gaussian.Maximum` has this statement for the maximum of
finitely many random variables. Here the index type may be uncountable. If `E` is complete, `μ` has
a finite first moment (`ProbabilityTheory.IsGaussian.integrable_id`), and the mean of the supremum
is studied, for every measure with this property, in
`LMLExplore.MeasureTheory.Integral.Bochner.ContinuousLinearMap`.

## Main statements

* `ProbabilityTheory.IsGaussian.hasGaussianLaw_iSup_strongDual_iff`: for functionals of mean `m`,
  the supremum is Gaussian if and only if the functionals are almost surely equal.

## Implementation notes

The statement is the general form of a result of
`EValuesResearch/Results/SecondOrderRate/AlphabetGaussian.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, on the supremum of the scalar products with the vectors of a compact set.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory.IsGaussian

/-- **When the supremum of linear functionals is Gaussian.** Let `L i` be continuous linear
functionals of mean `m`, bounded above at every point, over any index type. Under a Gaussian measure
on a separable normed space, which need not be complete, the supremum has a Gaussian law if and only
if the functionals are almost surely equal. -/
theorem hasGaussianLaw_iSup_strongDual_iff {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {mE : MeasurableSpace E} [BorelSpace E] {μ : Measure E}
    [IsGaussian μ] {L : ι → StrongDual ℝ E} {m : ℝ} (hL : ∀ x, BddAbove (range fun i ↦ L i x))
    (hm : ∀ i, μ[L i] = m) :
    HasGaussianLaw (fun x ↦ ⨆ i, L i x) μ ↔ ∀ i j, L i =ᵐ[μ] L j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · exact (hasGaussianLaw_id.map_fun ((L i).prod (L j))).ae_eq_of_ae_le h
      ((hm i).trans (hm j).symm) (ae_of_all _ fun x ↦ le_ciSup (hL x) i)
      (ae_of_all _ fun x ↦ le_ciSup (hL x) j)
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simpa only [Real.iSup_of_isEmpty, zero_apply] using
        hasGaussianLaw_id.map_fun (0 : StrongDual ℝ E)
    · exact (hasGaussianLaw_id.map_fun (L i)).congr
        (ae_eq_iSup_of_continuous (fun i ↦ (L i).continuous) h i)

end ProbabilityTheory.IsGaussian
