/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Statlib.EValues.EVariable

/-!
# Bayes factors with a prior on a composite null

The Bayes factor of an alternative `Q` against a null hypothesis with a prior is the density of `Q`
with respect to the mixture of the members of the null under the prior. Against a simple null `{P}`
it is a likelihood ratio, hence an e-variable. This file records that the same fails for composite
nulls: the expectation of the Bayes factor is at most `1` under the mixture, but it can exceed `1`
under a member of the null [RW, §6.6].

## Main statements

* `ProbabilityTheory.not_isEVar_rnDeriv_boolKernel_comp`: for the null `{dirac false, dirac true}`
  on `Bool` with the uniform prior, the Bayes factor of the alternative `dirac true` is not an
  e-variable for the null.

## References

* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

open Measure in
/-- **A Bayes factor with a prior on a composite null need not be an e-variable** [RW, §6.6]. On
`Bool`, for the null `{dirac false, dirac true}` with the uniform prior, whose mixture is
`Kernel.boolKernel (dirac false) (dirac true) ∘ₘ π`, the Bayes factor of the alternative
`dirac true` is `2` at `true`, so that its expectation under the member `dirac true` of the null
is `2`: it is not an e-variable for the null, although it is the likelihood ratio of two
probability measures and its expectation under the mixture of the null is `1`. -/
theorem not_isEVar_rnDeriv_boolKernel_comp :
    ¬ IsEVar ((dirac true).rnDeriv (Kernel.boolKernel (dirac false) (dirac true) ∘ₘ
      ((2⁻¹ : ℝ≥0∞) • (dirac false + dirac true)))) {dirac false, dirac true} := by
  set N : Measure Bool := Kernel.boolKernel (dirac false) (dirac true) ∘ₘ
    ((2⁻¹ : ℝ≥0∞) • (dirac false + dirac true))
  set f : Bool → ℝ≥0∞ := fun b ↦ if b then 2 else 0
  have hN (b : Bool) : N {b} = 2⁻¹ := by
    simp only [N, boolKernel_comp_measure]
    cases b <;> simp
  have : IsFiniteMeasure N := by
    have hU : (univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
    refine ⟨?_⟩
    rw [hU, measure_union (by simp) (measurableSet_singleton true), hN, hN]
    simp
  -- the alternative has the density `f` with respect to the mixture of the null
  have hQ : (dirac true : Measure Bool) = N.withDensity f := by
    refine ext_iff_singleton.2 fun b ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton, hN]
    cases b <;> simp [f, ENNReal.mul_inv_cancel]
  have hB : (dirac true).rnDeriv N =ᵐ[N] f := by
    rw [hQ]
    exact rnDeriv_withDensity N .of_discrete
  have hBtrue : (dirac true).rnDeriv N true = 2 := by
    by_contra hne
    have h0 : N {b | (dirac true).rnDeriv N b ≠ f b} = 0 := ae_iff.1 hB
    exact (by simp [hN] : N {true} ≠ 0) (measure_mono_null (by simpa [f] using hne) h0)
  intro hE
  have h := hE.lintegral_le_one (μ := dirac true) (by simp)
  rw [lintegral_dirac, hBtrue] at h
  norm_num at h

end ProbabilityTheory
