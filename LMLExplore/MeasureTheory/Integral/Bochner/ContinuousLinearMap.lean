/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Analysis.Normed.Operator.Supremum
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Measure.Support

/-!
# The mean of the supremum of continuous linear functionals

Let `μ` be a measure on a Banach space `E` with a finite first moment, `Integrable id μ`, and let
`L i` be continuous linear functionals on `E`, for `i` in any index type, such that `i ↦ L i x` is
bounded above for every `x`. The supremum `x ↦ ⨆ i, L i x` is Lipschitz and vanishes at `0`, so it
is integrable. If the family is nonempty and the functionals have the same mean `m`, the mean of the
supremum is at least `m`. If moreover `E` is separable, the two are equal if and only if the
functionals are almost everywhere equal.

The index type may be uncountable: two continuous functions that are almost everywhere equal are
equal on the support of `μ`, and this set does not depend on the functions.

## Main statements

* `MeasureTheory.Integrable.iSup_strongDual`: the supremum is integrable.
* `MeasureTheory.Integrable.le_integral_iSup_strongDual`: for a nonempty family of functionals of
  mean `m`, the mean of the supremum is at least `m`.
* `MeasureTheory.Integrable.integral_iSup_strongDual_eq_iff`: on a separable space, for a nonempty
  family of functionals of mean `m`, the mean of the supremum is `m` if and only if the functionals
  are almost everywhere equal.

## Implementation notes

The statements are the general form of results of
`EValuesResearch/Results/SecondOrderRate/AlphabetGaussian.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, on the supremum of the scalar products with the vectors of a compact set, under a
Gaussian measure.
-/

public section

open Set

namespace MeasureTheory.Integrable

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mE : MeasurableSpace E} {μ : Measure E} {L : ι → StrongDual ℝ E} {m : ℝ}

/-- The supremum of continuous linear functionals on a Banach space, over any index type, is
integrable under a measure with a finite first moment if it is bounded above at every point. -/
theorem iSup_strongDual (hμ : Integrable id μ) (hL : ∀ x, BddAbove (range fun i ↦ L i x)) :
    Integrable (fun x ↦ ⨆ i, L i x) μ := by
  obtain ⟨K, hK⟩ := ContinuousLinearMap.exists_lipschitzWith_iSup hL
  exact memLp_one_iff_integrable.1 (hK.comp_memLp (by simp) (memLp_one_iff_integrable.2 hμ))

/-- The mean of the supremum of a nonempty family of continuous linear functionals of mean `m` on a
Banach space, bounded above at every point, is at least `m` under a measure with a finite first
moment. -/
theorem le_integral_iSup_strongDual [Nonempty ι] (hμ : Integrable id μ)
    (hL : ∀ x, BddAbove (range fun i ↦ L i x)) (hm : ∀ i, ∫ x, L i x ∂μ = m) :
    m ≤ ∫ x, ⨆ i, L i x ∂μ := by
  rw [← hm (Classical.arbitrary ι)]
  exact integral_mono ((L _).integrable_comp hμ) (hμ.iSup_strongDual hL) fun x ↦ le_ciSup (hL x) _

/-- **The mean of the supremum of linear functionals.** Let `L i` be a nonempty family of continuous
linear functionals of mean `m`, bounded above at every point, over any index type. Under a measure
with a finite first moment on a separable Banach space, the mean of the supremum is `m` if and only
if the functionals are almost everywhere equal. -/
theorem integral_iSup_strongDual_eq_iff [SecondCountableTopology E] [Nonempty ι]
    (hμ : Integrable id μ) (hL : ∀ x, BddAbove (range fun i ↦ L i x))
    (hm : ∀ i, ∫ x, L i x ∂μ = m) :
    ∫ x, ⨆ i, L i x ∂μ = m ↔ ∀ i j, L i =ᵐ[μ] L j := by
  have hint (i : ι) : Integrable (L i) μ := (L i).integrable_comp hμ
  rw [integral_iSup_eq_iff_forall_ae_eq_iSup hint (hμ.iSup_strongDual hL) (ae_of_all _ hL) hm]
  exact ⟨fun h i j ↦ (h i).trans (h j).symm,
    fun h ↦ ae_eq_iSup_of_continuous (fun i ↦ (L i).continuous) h⟩

end MeasureTheory.Integrable
