/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.MeasureTheory.Measure.LikelihoodRatio

/-!
# The numeraire of a simple null as a likelihood ratio

The numeraire of a simple null `{P}`, for a σ-finite measure `P`, against a finite measure `Q` is
the likelihood ratio `MeasureTheory.likelihoodRatio Q P`, divided by the mass that `Q` gives to the
set where it is finite. This needs no absolute continuity, and no choice of a `P`-null set that
carries the singular part of `Q`, unlike `ProbabilityTheory.isNumeraire_piecewise_rnDeriv_cond`: the
likelihood ratio is infinite on such a set.

## Main statements

* `ProbabilityTheory.isEVar_likelihoodRatio`: for a measure `Q` of mass at most one and a σ-finite
  measure `P`, the likelihood ratio of `Q` against `P` is an e-variable for `{P}`.
* `ProbabilityTheory.isNumeraire_likelihoodRatio_div`: the numeraire of a simple null [LRR25,
  Corollary 3.15].
* `ProbabilityTheory.isNumeraire_likelihoodRatio`: for a probability measure `Q` and a σ-finite
  measure `P` with `Q ≪ P`, it is the likelihood ratio [RW, Theorem 3.20].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q P : Measure Ω}

/-- The likelihood ratio of a measure `Q` of mass at most one against a σ-finite measure `P` is an
e-variable for the simple null `{P}`. This is the statement of `isEVar_rnDeriv` for the likelihood
ratio in place of the Radon–Nikodym derivative. -/
theorem isEVar_likelihoodRatio (hQ : Q Set.univ ≤ 1) [SigmaFinite P] :
    IsEVar (likelihoodRatio Q P) {P} := by
  have : IsFiniteMeasure Q := ⟨hQ.trans_lt ENNReal.one_lt_top⟩
  refine ⟨measurable_likelihoodRatio Q P, fun _ h ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 h, ← withDensity_apply_univ]
  exact (withDensity_likelihoodRatio_le Q P _).trans hQ

/-- **The numeraire of a simple null** [LRR25, Corollary 3.15], as a function of the likelihood
ratio: for a finite measure `Q` and a σ-finite measure `P`, it is the likelihood ratio of `Q`
against `P` divided by the mass that `Q` gives to the set where this ratio is finite. No absolute
continuity is assumed. If `Q` and `P` are mutually singular, that mass is `0`, and the numeraire is
`∞` almost everywhere under `Q`. -/
theorem isNumeraire_likelihoodRatio_div (Q P : Measure Ω) [IsFiniteMeasure Q] [SigmaFinite P] :
    IsNumeraire (fun ω ↦ likelihoodRatio Q P ω / Q {ω | likelihoodRatio Q P ω ≠ ∞}) {P} Q := by
  set c := Q {ω | likelihoodRatio Q P ω ≠ ∞} with hc
  set X : Ω → ℝ≥0∞ := fun ω ↦ likelihoodRatio Q P ω / c with hX_def
  have hc_top : c ≠ ∞ := measure_ne_top _ _
  have hX : IsEVar X {P} := by
    refine ⟨by fun_prop, ?_⟩
    rintro _ rfl
    simp only [hX_def, div_eq_mul_inv]
    rw [lintegral_mul_const _ (measurable_likelihoodRatio Q _), ← withDensity_apply_univ,
      withDensity_likelihoodRatio, Measure.restrict_apply_univ, ← hc]
    exact ENNReal.mul_inv_le_one c
  -- the set where `X` is positive and finite carries the mass of `Q` where the ratio is finite
  have hc_le : c ≤ Q X.fsupport := by
    rcases eq_or_ne c 0 with h0 | h0
    · simp [h0]
    refine measure_mono_ae ?_
    filter_upwards [ae_likelihoodRatio_ne_zero Q P] with ω hω hω'
    exact ⟨(ENNReal.div_lt_top hω' h0).ne, (ENNReal.div_pos hω hc_top).ne'⟩
  refine isNumeraire_of_withDensity_inv_le_smul hX (subset_effectiveSet (mem_singleton P)) hc_le ?_
  have h_inv : (fun ω ↦ (X ω)⁻¹) =ᵐ[Q] c • fun ω ↦ (likelihoodRatio Q P ω)⁻¹ := by
    filter_upwards [ae_likelihoodRatio_ne_zero Q P] with ω hω
    simp only [hX_def, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.inv_div (.inl hc_top) (.inr hω), div_eq_mul_inv]
  rw [withDensity_congr_ae h_inv, withDensity_smul c (measurable_likelihoodRatio Q P).fun_inv]
  grw [withDensity_inv_likelihoodRatio_le Q P]

/-- **Likelihood ratios are numeraires** [RW, Theorem 3.20], stated there for probability measures:
for a probability measure `Q` and a σ-finite measure `P` with `Q ≪ P`, the likelihood ratio of `Q`
against `P` is the numeraire of the simple null `{P}`. -/
theorem isNumeraire_likelihoodRatio [IsProbabilityMeasure Q] [SigmaFinite P]
    (hQP : Q ≪ P) : IsNumeraire (likelihoodRatio Q P) {P} Q := by
  have h1 : Q {ω | likelihoodRatio Q P ω ≠ ∞} = 1 :=
    (ae_iff_prob_eq_one (by fun_prop)).1
      (absolutelyContinuous_iff_ae_likelihoodRatio_ne_top.1 hQP)
  simpa [h1] using isNumeraire_likelihoodRatio_div Q P

end ProbabilityTheory
