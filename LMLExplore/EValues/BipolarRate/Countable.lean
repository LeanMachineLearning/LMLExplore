/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.Null.PointwiseClosure
import LMLExplore.EValues.BipolarRate.Design.Saturation.PointwiseClosure
import LMLExplore.EValues.EffectiveSet.CountableSample
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic

/-!
# The bipolar rate on a countable alphabet

Let `𝓧` be a countable space with measurable singletons, `Q₁` a probability measure on `𝓧` (the
alternative) and `S₁` a set of probability measures on `𝓧` (the null). The bipolar rate
`d = bipolarRate Q₁ S₁` is the smallest divergence `klIntegral Q₁ R` from `Q₁` to the pointwise
closure of `S₁`, the measures `R` whose masses of points are pointwise limits of those of members
of `S₁`, and the smallest divergence is attained when `S₁` is nonempty [DS26, Theorem 4.14]. The
members of the pointwise closure have mass at most one, and can have mass less than one: mass may
escape to infinity. The divergence is Statlib's `klIntegral`, with no correction for the mass of
`R`. Nothing else is asked of `S₁`, and `d` may be infinite. With the probability measures of the
pointwise closure only, the statement is false, for the weakly closed null on `ℕ` of
`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic`
(`ProbabilityTheory.bipolarRate_cond_dirac_mixtures_lt_klInf`). It is false with Mathlib's `klDiv`,
smaller than `klIntegral` by the missing mass `1 - R univ`, too: for that null and its alternative
`Q`, the smallest divergence to the pointwise closure is attained at `Q / 2`, where `klIntegral Q`
is the bipolar rate `log 2` and `klDiv Q` is `log 2 - 1 / 2` [EVR26, Note 43, Section 1].

* **Upper bound.** The `n`-fold products of a member `R` of the pointwise closure are in the
  effective null of the `n`-sample null, by Fatou's lemma for sums, so `R` is in the i.i.d.
  saturation of `S₁` (`ProbabilityTheory.pointwiseClosure_subset_iidSaturation`) and
  `d ≤ klIntegral Q₁ R` (`ProbabilityTheory.bipolarRate_le_klIntegral_of_mem_iidSaturation`).
* **Lower bound and attainment.** The growth of the designs is attained in the pointwise closure of
  a set of instances
  (`ProbabilityTheory.exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth`), and
  with one source this growth is at most `d`.

## Main statements

* `ProbabilityTheory.bipolarRate_eq_klInf_pointwiseClosure`: the bipolar rate is the smallest
  divergence from the alternative to the pointwise closure of the null [DS26, Theorem 4.14].
* `ProbabilityTheory.exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral`: for a nonempty null,
  the smallest divergence is attained [DS26, Theorem 4.14].
* `ProbabilityTheory.maxLogGrowth_pointwiseClosure`: a null and its pointwise closure have the same
  largest expected logarithm of an e-variable of `n` observations, for every `n`.
* `ProbabilityTheory.mem_iidSaturation_iff_mem_pointwiseClosure`: a probability measure is in the
  i.i.d. saturation of the null exactly when it is in its pointwise closure.

## Implementation notes

[EVR26, Note 43] states the result with the divergence written informally as the series
`∑ x, Q₁ {x} log (Q₁ {x} / R {x})`, read as `+∞` when `R {x} = 0 < Q₁ {x}` for some `x`; the
statements here use `klIntegral Q₁ R` instead, and the series form is neither proved nor used.
The note takes a convergent subsequence of minimizers for the lower bound; here the lower bound and
the attainment are the case of one source of the growth of the designs, whose minimizer is above
the member of the design saturation that attains the growth on every measurable space. The
statements are adapted from `EValuesResearch/Results/CountableAlphabetRate.lean`
(commit `83205cb`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore, with the upper bound through the i.i.d. saturation. The statement of the last section is
the general form of a step of the proof of the example of the weakly closed null on `ℕ` in
`EValuesResearch/Results/Saturation.lean` (commit `83205cb`) of the same paper project.
`ProbabilityTheory.maxLogGrowth_pointwiseClosure` is adapted from
`EValuesResearch/Results/Atlas/FiniteAlphabet.lean` (commit `d64e10e`) of the same paper project.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*,
  Theorem 2.
-/

public section

open MeasureTheory InformationTheory Set

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} [Countable 𝓧] [MeasurableSingletonClass 𝓧]
  {S₁ : Set (Measure 𝓧)}

/-! ### The bipolar rate on a countable alphabet -/

/-- On a countable space with measurable singletons, a null of measures of mass at most one and its
pointwise closure have the same largest expected logarithm of an e-variable of `n` observations. -/
theorem maxLogGrowth_pointwiseClosure (Q₁ : Measure 𝓧) (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (n : ℕ) :
    maxLogGrowth Q₁ (pointwiseClosure S₁) n = maxLogGrowth Q₁ S₁ n := by
  rw [maxLogGrowth_def, maxLogGrowth_def, ← maxEPower_effectiveSet,
    effectiveSet_sampleNull_pointwiseClosure hS₁, maxEPower_effectiveSet]

/-- **The smallest divergence to the pointwise closure is attained at the bipolar rate**
[DS26, Theorem 4.14]. On a countable space with measurable singletons, for a probability
measure `Q₁` and a nonempty null `S₁` of probability measures, some member `R` of the pointwise
closure of `S₁` has `klIntegral Q₁ R` equal to the bipolar rate. The measure `R` has mass at most
one, and can have mass less than one. -/
theorem exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hne : S₁.Nonempty) :
    ∃ R ∈ pointwiseClosure S₁, bipolarRate Q₁ S₁ = klIntegral Q₁ R := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  -- one source, with observations of law `Q₁`, against the instances of one source with law in `S₁`
  have hΛ : ∀ ν ∈ (fun P (_ : Unit) ↦ P) '' S₁, ∀ a, IsProbabilityMeasure (ν a) :=
    forall_mem_image.2 fun P hP _ ↦ hS₁ P hP
  obtain ⟨ν, hν, h⟩ := exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth
    (fun _ : Unit ↦ Q₁) hΛ (hne.image _) 1
  have hR : ν () ∈ pointwiseClosure S₁ := by
    simpa [image_image] using apply_mem_pointwiseClosure_of_mem_instancePointwiseClosure hν ()
  refine ⟨ν (), hR, le_antisymm (bipolarRate_le_klIntegral_of_mem_iidSaturation Q₁ hS₁'
    (pointwiseClosure_subset_iidSaturation hS₁' hR)) ?_⟩
  simpa [image_image] using h.trans_le (designGrowth_le_mul_bipolarRate_of_forall_ne (a := ())
    (forall_mem_image.2 hS₁') (hne.image _) (by simp) 1)

/-- **The bipolar rate on a countable alphabet** [DS26, Theorem 4.14]. On a countable space
with measurable singletons, the bipolar rate of a probability measure `Q₁` against the i.i.d. null
generated by a set `S₁` of probability measures is the smallest divergence `klIntegral Q₁ R` from
`Q₁` to the pointwise closure of `S₁`, whose members are measures of mass at most one. Nothing
else is asked of `S₁`, and the common value may be infinite; the smallest divergence is attained
when `S₁` is nonempty (`exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral`). -/
theorem bipolarRate_eq_klInf_pointwiseClosure (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    bipolarRate Q₁ S₁ = klInf Q₁ (pointwiseClosure S₁) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · simp [klInf_empty]
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  obtain ⟨R, hR, hRd⟩ := exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral Q₁ hS₁ hne
  exact le_antisymm ((bipolarRate_le_klInf_iidSaturation Q₁ hS₁').trans
    (klInf_anti (pointwiseClosure_subset_iidSaturation hS₁')))
    ((klInf_le_klIntegral hR).trans_eq hRd.symm)

/-! ### The i.i.d. saturation on a countable alphabet -/

/-- **The probability measures of the saturation are those of the pointwise closure.** On a
countable space with measurable singletons, for a null `S₁` of probability measures, a probability
measure `R` is in the i.i.d. saturation of `S₁` exactly when it is in the pointwise closure of
`S₁`. -/
theorem mem_iidSaturation_iff_mem_pointwiseClosure (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {R : Measure 𝓧} [IsProbabilityMeasure R] :
    R ∈ iidSaturation S₁ ↔ R ∈ pointwiseClosure S₁ := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  refine ⟨fun hR ↦ ?_, fun hR ↦ pointwiseClosure_subset_iidSaturation hS₁' hR⟩
  -- the bipolar rate of `R` is zero, and it is the divergence to a member of the pointwise
  -- closure, which is then `R`
  have hd := (bipolarRate_eq_zero_iff_mem_iidSaturation R hS₁').2 hR
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · simp [bipolarRate_empty] at hd
  obtain ⟨T, hT, hRT⟩ := exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral R hS₁ hne
  rw [hRT] at hd
  have : IsFiniteMeasure T := isFiniteMeasure_of_mem_pointwiseClosure hS₁' ENNReal.one_ne_top hT
  rwa [eq_of_klIntegral_eq_zero ((measure_univ_le_of_mem_pointwiseClosure hS₁' hT).trans_eq
    measure_univ.symm) hd]

end ProbabilityTheory
