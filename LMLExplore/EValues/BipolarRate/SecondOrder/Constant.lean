/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.LeastFavorable
public import LMLExplore.Probability.Distributions.Gaussian.MeanSupremum
import LMLExplore.MeasureTheory.Integral.Bochner.Basic

/-!
# The constant of the second-order term of the growth, and when it is zero

Let `S` be a null, `Q` a probability measure (the alternative) and `d = klInf Q S` the smallest
relative entropy from `Q` to a member of `S`. The least favorable laws of `S` are its members at the
relative entropy `d`. This file defines the constant `c = secondOrderConst Q S`, the mean of
`sup_P Z P` over the least favorable laws `P`, where `Z` is the centered Gaussian process with the
covariances under `Q` of the log-likelihood ratios `llr Q P`. If `0 < d < ∞`, for a finite null
whose log-likelihood ratios against the least favorable laws have a variance and for a closed null
on a finite alphabet, the expected logarithm of the numeraire of `n` independent observations of law
`Q` is `n * d - c * √n + o(√n)` [EVR26, Note 60, Theorems 6 and 9]. These expansions are not proved
here.

The definition has no hypothesis on `S`, which may be infinite. It gives two expressions.

* **Finite nulls.** The constant is `E[max_P Z P]`, with `Z` the Gaussian vector of law
  `gaussianOfCov Q fun P ↦ llr Q P`.
* **Finite alphabets.** The constant is `E[sup_P ⟨G, log (q / p)⟩]`, with `G` the centered Gaussian
  vector with the covariances of the indicators of the letters, which form the matrix
  `diag q - q qᵀ`
  (`ProbabilityTheory.covariance_indicator_singleton_eq_diagonal_sub_vecMulVec`). Here `S` is the
  closure `pointwiseClosure S₁` of a null `S₁`, which has a least favorable law if `S₁` is not empty
  (`ProbabilityTheory.nonempty_leastFavorable_pointwiseClosure`) and whose members have masses at
  most `C` if those of `S₁` do.

## Main definitions

* `ProbabilityTheory.secondOrderConst Q S`: the constant, in `EReal`.

## Main statements

Let `klInf Q S < ∞` and let the log-likelihood ratios against the least favorable laws be square
integrable under the probability measure `Q`.

* `ProbabilityTheory.secondOrderConst_nonneg`: the constant is nonnegative, without hypotheses.
* `ProbabilityTheory.secondOrderConst_eq_zero_iff`: it is `0` if and only if the log-likelihood
  ratios against the least favorable laws are `Q`-almost surely equal.
* `ProbabilityTheory.secondOrderConst_eq_zero_iff_forall_measure_singleton_eq`: on a countable space
  and if the least favorable laws are σ-finite, it is `0` if and only if they give the same masses
  to the points charged by `Q`.
* `ProbabilityTheory.secondOrderConst_eq_sqrt_variance_div`: if `P` and `P'` are least favorable and
  the log-likelihood ratio against every least favorable law is almost surely equal to one of the
  two against `P` and `P'`, it is `s / √(2 π)`, with `s²` the variance of `llr Q P - llr Q P'`. Here
  `klInf Q S` may be infinite.
* `ProbabilityTheory.secondOrderConst_of_finite`,
  `ProbabilityTheory.hasGaussianLaw_iSup_eval_gaussianOfCov_llr_iff`: for finitely many least
  favorable laws, the expression by a maximum, and the maximum has a Gaussian law if and only if the
  constant is `0`. Here `klInf Q S` may be infinite, and `Q` any finite measure.
* `ProbabilityTheory.secondOrderConst_of_fintype`,
  `ProbabilityTheory.hasGaussianLaw_iSup_singletonLLR_dotProduct_iff`: on a finite space with
  measurable singletons, if the least favorable laws have masses at most `C < ∞`, the expression by
  a supremum of scalar products, and the supremum has a Gaussian law if and only if the constant
  is `0`. Here `Q` may be any finite measure, and all functions are square integrable.

## Implementation notes

The constant is the supremum over the finite sets of least favorable laws, as in
[EVR26, Note 60, Proposition 3]: see `ProbabilityTheory.meanSupGaussianOfCov`. With values in
`EReal`, it is meaningful without integrability of the supremum.

This file is adapted from `EValuesResearch/Results/SecondOrderRate/Basic.lean`,
`EValuesResearch/Results/SecondOrderRate/Finite.lean`,
`EValuesResearch/Results/SecondOrderRate/AlphabetGaussian.lean` and
`EValuesResearch/Results/SecondOrderRate/AlphabetLetters.lean` in `RemyDegenne/evalues_research` at
commit `5f516c4`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q P P' : Measure 𝓧} {S : Set (Measure 𝓧)}

/-- The **constant of the second-order term** of the growth of the evidence of `Q` against the null
`S`: the mean of the supremum of the centered Gaussian process indexed by the least favorable laws
`P` of `S` against `Q`, with the covariances under `Q` of the log-likelihood ratios `llr Q P`. It is
the supremum over the finite sets of least favorable laws of the means of the maxima
[EVR26, Note 60, Proposition 3]. -/
noncomputable def secondOrderConst (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : EReal :=
  meanSupGaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P

lemma secondOrderConst_def (Q : Measure 𝓧) (S : Set (Measure 𝓧)) :
    secondOrderConst Q S = meanSupGaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P := (rfl)

/-- The constant of the second-order term is nonnegative, for every null and every measure. -/
lemma secondOrderConst_nonneg (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : 0 ≤ secondOrderConst Q S :=
  meanSupGaussianOfCov_nonneg Q _

/-- **When the constant of the second-order term is zero.** Let `Q` be a probability measure such
that `klInf Q S` is finite and the log-likelihood ratios of `Q` against the least favorable laws of
`S` are square integrable. The constant is `0` if and only if these log-likelihood ratios are
`Q`-almost surely equal. For a finite null this is a part of [EVR26, Note 60, Theorem 6]. -/
theorem secondOrderConst_eq_zero_iff [IsProbabilityMeasure Q] (hd : klInf Q S ≠ ⊤)
    (h2 : ∀ P ∈ leastFavorable Q S, MemLp (llr Q P) 2 Q) :
    secondOrderConst Q S = 0 ↔
      ∀ P ∈ leastFavorable Q S, ∀ P' ∈ leastFavorable Q S, llr Q P =ᵐ[Q] llr Q P' := by
  rw [secondOrderConst_def,
    meanSupGaussianOfCov_eq_zero_iff fun P : leastFavorable Q S ↦ h2 P P.property]
  simp only [Subtype.forall]
  -- the log-likelihood ratios have the same mean, so they are equal if their difference is constant
  exact forall₂_congr fun P hP ↦ forall₂_congr fun P' hP' ↦
    (ae_eq_iff_exists_ae_sub_eq (integrable_llr_of_mem_leastFavorable hd hP)
      (integrable_llr_of_mem_leastFavorable hd hP')
      ((integral_llr_of_mem_leastFavorable hd hP).trans
        (integral_llr_of_mem_leastFavorable hd hP').symm)).symm

/-- **The constant of the second-order term for two likelihood ratios.** Let `P` and `P'` be least
favorable laws of `S` against a probability measure `Q`, with square integrable log-likelihood
ratios, such that the log-likelihood ratio of `Q` against every least favorable law is almost surely
equal to one of these two. Then the constant is `s / √(2 π)`, with `s²` the variance of
`llr Q P - llr Q P'`. For a finite null this is a part of [EVR26, Note 60, Theorem 6]. -/
theorem secondOrderConst_eq_sqrt_variance_div [IsProbabilityMeasure Q]
    (hP : P ∈ leastFavorable Q S) (hP' : P' ∈ leastFavorable Q S) (h2 : MemLp (llr Q P) 2 Q)
    (h2' : MemLp (llr Q P') 2 Q)
    (h : ∀ R ∈ leastFavorable Q S, llr Q R =ᵐ[Q] llr Q P ∨ llr Q R =ᵐ[Q] llr Q P') :
    secondOrderConst Q S = ((√Var[llr Q P - llr Q P'; Q] / √(2 * Real.pi) : ℝ) : EReal) := by
  have h0 {R R' : Measure 𝓧} (h : llr Q R =ᵐ[Q] llr Q R') :
      ∃ c, ∀ᵐ x ∂Q, llr Q R x - llr Q R' x = c := ⟨0, h.mono fun x hx ↦ sub_eq_zero.2 hx⟩
  exact meanSupGaussianOfCov_eq_sqrt_variance_div (i := (⟨P, hP⟩ : leastFavorable Q S))
    (j := ⟨P', hP'⟩) h2 h2' fun R ↦ (h R R.property).imp h0 h0

section Finite

variable [IsFiniteMeasure Q] [Finite (leastFavorable Q S)]
  (h2 : ∀ P ∈ leastFavorable Q S, MemLp (llr Q P) 2 Q)
include h2

/-- For a finite measure `Q` and finitely many least favorable laws, with square integrable
log-likelihood ratios, the constant of the second-order term is the mean of the largest coordinate
of the centered Gaussian vector with the covariances of these log-likelihood ratios. -/
theorem secondOrderConst_of_finite :
    secondOrderConst Q S =
      ((∫ z, ⨆ P, z P ∂gaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P : ℝ) : EReal) :=
  meanSupGaussianOfCov_of_finite fun P ↦ h2 P P.property

/-- For a finite measure `Q` and finitely many least favorable laws, with square integrable
log-likelihood ratios, the largest coordinate of the centered Gaussian vector with the covariances
of these log-likelihood ratios has a Gaussian law if and only if the constant of the second-order
term is `0`. -/
theorem hasGaussianLaw_iSup_eval_gaussianOfCov_llr_iff :
    HasGaussianLaw (fun z ↦ ⨆ P, z P) (gaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P) ↔
      secondOrderConst Q S = 0 :=
  hasGaussianLaw_iSup_eval_gaussianOfCov_iff fun P ↦ h2 P P.property

end Finite

section Alphabet

/-- On a countable space, if `klInf Q S` is finite and the least favorable laws are σ-finite, the
constant of the second-order term is given by the log-likelihood ratios `log (Q {x} / P {x})` of
the points. -/
lemma secondOrderConst_eq_meanSupGaussianOfCov_singletonLLR [Countable 𝓧] (hd : klInf Q S ≠ ⊤)
    (hS : ∀ P ∈ leastFavorable Q S, SigmaFinite P) :
    secondOrderConst Q S = meanSupGaussianOfCov Q fun P : leastFavorable Q S ↦ singletonLLR Q P :=
  meanSupGaussianOfCov_congr_ae fun P ↦
    have := hS P P.property
    llr_ae_eq_singletonLLR (absolutelyContinuous_of_mem_leastFavorable hd P.property)

/-- **When the constant of the second-order term is zero, on a countable space.** Let `Q` be a
probability measure on a countable space such that `klInf Q S` is finite, and let the least
favorable laws of `S` be σ-finite with square integrable log-likelihood ratios, which holds for all
functions on a finite space with measurable singletons. The constant is `0` if and only if the least
favorable laws give the same mass to every point charged by `Q`. For the closure of a null on a
finite space this is a part of [EVR26, Note 60, Theorem 9]. -/
theorem secondOrderConst_eq_zero_iff_forall_measure_singleton_eq [Countable 𝓧]
    [IsProbabilityMeasure Q] (hd : klInf Q S ≠ ⊤)
    (h2 : ∀ P ∈ leastFavorable Q S, MemLp (llr Q P) 2 Q)
    (hS : ∀ P ∈ leastFavorable Q S, SigmaFinite P) :
    secondOrderConst Q S = 0 ↔
      ∀ P ∈ leastFavorable Q S, ∀ P' ∈ leastFavorable Q S, ∀ x, Q {x} ≠ 0 → P {x} = P' {x} := by
  rw [secondOrderConst_eq_zero_iff hd h2]
  refine forall₂_congr fun P hP ↦ forall₂_congr fun P' hP' ↦ ?_
  have := hS P hP
  have := hS P' hP'
  exact llr_ae_eq_llr_iff (absolutelyContinuous_of_mem_leastFavorable hd hP)
    (absolutelyContinuous_of_mem_leastFavorable hd hP')

variable [Fintype 𝓧] [MeasurableSingletonClass 𝓧] [IsFiniteMeasure Q] {C : ℝ≥0∞} (hC : C ≠ ∞)
  (hS : ∀ P ∈ leastFavorable Q S, P univ ≤ C) (hd : klInf Q S ≠ ⊤)
include hC hS hd

/-- **The constant of the second-order term on a finite alphabet.** On a finite space with
measurable singletons, let `Q` be a finite measure such that `klInf Q S` is finite, and let the
least favorable laws `P` of `S` have masses at most `C < ∞`. Then the constant is the mean of the
supremum over `P` of `∑ x, log (Q {x} / P {x}) * G x`, with `G` the centered Gaussian vector with
the covariances of the indicators of the points. -/
theorem secondOrderConst_of_fintype :
    secondOrderConst Q S = ((∫ z, ⨆ P : leastFavorable Q S, singletonLLR Q P ⬝ᵥ z
      ∂gaussianOfCov Q fun x : 𝓧 ↦ ({x} : Set 𝓧).indicator 1 : ℝ) : EReal) := by
  rw [secondOrderConst_eq_meanSupGaussianOfCov_singletonLLR hd fun P hP ↦
    (IsFiniteMeasure.mk ((hS P hP).trans_lt hC.lt_top)).toSigmaFinite]
  exact meanSupGaussianOfCov_eq_integral_iSup_dotProduct
    (bddAbove_range_singletonLLR_dotProduct hC hS hd)

/-- On a finite space with measurable singletons, let `Q` be a finite measure such that `klInf Q S`
is finite, and let the least favorable laws `P` of `S` have masses at most `C < ∞`. With `G` the
centered Gaussian vector with the covariances of the indicators of the points, the supremum over `P`
of `∑ x, log (Q {x} / P {x}) * G x` has a Gaussian law if and only if the constant of the
second-order term is `0`. -/
theorem hasGaussianLaw_iSup_singletonLLR_dotProduct_iff :
    HasGaussianLaw (fun z ↦ ⨆ P : leastFavorable Q S, singletonLLR Q P ⬝ᵥ z)
      (gaussianOfCov Q fun x : 𝓧 ↦ ({x} : Set 𝓧).indicator 1) ↔ secondOrderConst Q S = 0 := by
  rw [secondOrderConst_eq_meanSupGaussianOfCov_singletonLLR hd fun P hP ↦
    (IsFiniteMeasure.mk ((hS P hP).trans_lt hC.lt_top)).toSigmaFinite]
  exact hasGaussianLaw_iSup_dotProduct_iff_meanSupGaussianOfCov_eq_zero
    (bddAbove_range_singletonLLR_dotProduct hC hS hd)

end Alphabet

end ProbabilityTheory
