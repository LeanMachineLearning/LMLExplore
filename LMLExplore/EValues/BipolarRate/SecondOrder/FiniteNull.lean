/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Numeraire.Price
public import LMLExplore.EValues.KLInf.LeastFavorable
public import LMLExplore.Probability.Distributions.Gaussian.OfCovariance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.LikelihoodRatio
import LMLExplore.MeasureTheory.Function.ConvergenceInMeasure
import LMLExplore.Probability.CentralLimitTheorem.Multivariate
import LMLExplore.Probability.StrongLaw
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import Mathlib.Algebra.Order.Group.CompleteLattice
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Order.Lattice

/-!
# The second-order term of the numeraires of a finite null, in law

Let `S` be a finite set of measures of mass at most one on `𝓧` (the null), `Q` a probability measure
(the alternative), and let `d = klInf Q S` be the smallest relative entropy from `Q` to a law of
`S`. Under the i.i.d. law of `Q`, the logarithm of the numeraire `E* n = seqNumeraire Q S n` of the
first `n` observations is `n d` at the first order, when `d` is finite. This file gives its
fluctuations, of order `√n`, when the log-likelihood ratios of `Q` against the least favorable laws
of `S`, the `P ∈ S` at relative entropy `d`, have a variance under `Q`. Nothing is assumed on the
other laws of `S`, which may be at infinite relative entropy.

The central limit theorem gives a centered Gaussian vector `Z`, indexed by the least favorable laws,
with the covariances under `Q` of their log-likelihood ratios (`ProbabilityTheory.gaussianOfCov`).
Then `(log (E* n) - n d) / √n` converges in law to `⨅ P, Z P`, which is not Gaussian in general. As
`Z` and `-Z` have the same law, `(n d - log (E* n)) / √n` converges in law to `⨆ P, Z P`. This is
the hypothesis of the results of `LMLExplore.EValues.BipolarRate.SecondOrder.LimitLaw` on the number
of observations of the sequential tests of the null, with the normalizing sequence `√n`.

The proof goes through the generalized likelihood ratio `glrProcess Q S n`, the smallest of the
likelihood ratios of the observations against the laws of `S`. The difference between its logarithm
and that of `E* n` is bounded in every `ℒᵖ`, `p < ∞`, independently of `n`
(`ProbabilityTheory.eLpNorm_toReal_log_seqNumeraire_sub_toReal_log_glrProcess_le`). Almost surely,
the laws of `S` that are not least favorable do not contribute to this minimum for large `n`, by the
strong law of large numbers. What remains is the minimum of finitely many random walks with the same
drift `d`.

## Main statements

* `ProbabilityTheory.ae_eventually_prod_likelihoodRatio_lt`: for finite measures `P` and `P'` with
  `klIntegral Q P < klIntegral Q P'`, almost surely under the i.i.d. law of the probability measure
  `Q`, the likelihood ratio of `n` observations against `P` is less than that against `P'` for large
  `n`.
* `ProbabilityTheory.ae_eventually_glrProcess_eq_glrProcess_leastFavorable`: for a finite null of
  finite measures, the generalized likelihood ratios against the null and against its least
  favorable laws are almost surely equal for large `n`.
* `ProbabilityTheory.tendstoInDistribution_toReal_log_glrProcess_sub_div_sqrt`,
  `ProbabilityTheory.tendstoInDistribution_toReal_log_seqNumeraire_sub_div_sqrt`: for a finite null,
  of finite measures for the first one and of measures of mass at most one for the second one, with
  `klInf Q S < ∞`, if the log-likelihood ratios against the least favorable laws are in `L²(Q)`, the
  logarithms of the generalized likelihood ratios and of the numeraires of `n` observations, minus
  `n d` and divided by `√n`, converge in law to `⨅ P, Z P`.
* `ProbabilityTheory.tendstoInDistribution_sub_toReal_log_seqNumeraire_div_sqrt`: under the same
  hypotheses, for the numeraires, the opposite sequence converges in law to `⨆ P, Z P`.

## Implementation notes

The logarithms are those of `ENNReal.log`, read in `ℝ`, where the logarithms of `0` and `∞` are `0`.
The numeraires and the generalized likelihood ratios are almost surely positive and finite when
`klInf Q S < ∞`.

This file is adapted from `EValuesResearch/Results/SecondOrderRate/FiniteLimit.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`. There, the minimum of the walks of truncated
log-likelihood ratios takes the place of the generalized likelihood ratio, and the null is made of
probability measures.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} [IsProbabilityMeasure Q]
  {S : Set (Measure 𝓧)}

/-! ### The laws that are not least favorable -/

/-- If the relative entropy of the probability measure `Q` with respect to a finite measure `P` is
less than that with respect to a finite measure `P'`, then almost surely under the i.i.d. law of
`Q`, for large `n`, the likelihood ratio of `n` observations against `P` is less than that against
`P'`. -/
theorem ae_eventually_prod_likelihoodRatio_lt {P P' : Measure 𝓧} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] (h : klIntegral Q P < klIntegral Q P') :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ᶠ n in atTop,
      ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k) <
        ∏ k ∈ Finset.range n, likelihoodRatio Q P' (ω k) := by
  have hlim (R : Measure 𝓧) [IsFiniteMeasure R] :
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n : ℕ ↦
        ENNReal.log (∏ k ∈ Finset.range n, likelihoodRatio Q R (ω k)) / (n : EReal)) atTop
        (𝓝 (klIntegral Q R)) := by
    rw [klIntegral_eq_eintegral_log_likelihoodRatio]
    exact ae_tendsto_log_prod_div_infinitePi (measurable_likelihoodRatio Q R).aemeasurable
      (.inr (ne_top_of_le_ne_top (measure_ne_top R univ)
        (lintegral_toENNReal_neg_log_likelihoodRatio_le Q R)))
  filter_upwards [hlim P, hlim P'] with ω hω hω'
  filter_upwards [hω.eventually_lt hω' h] with n hn
  contrapose! hn
  exact EReal.div_le_div_right_of_nonneg (by positivity) (ENNReal.log_le_log hn)

/-- **Only the least favorable laws of a finite null matter for many observations.** For a finite
null `S` of finite measures and a probability measure `Q`, almost surely under the i.i.d. law of
`Q`, the generalized likelihood ratio of `n` observations against `S` is for large `n` that against
the least favorable laws of `S`. -/
theorem ae_eventually_glrProcess_eq_glrProcess_leastFavorable (hfin : S.Finite)
    (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ᶠ n in atTop,
      glrProcess Q S n ω = glrProcess Q (leastFavorable Q S) n ω := by
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simp
  obtain ⟨P₀, hP₀⟩ := nonempty_leastFavorable_of_finite (Q := Q) hfin hne
  have := hS P₀ (leastFavorable_subset hP₀)
  have hfin' : (S \ leastFavorable Q S).Finite := hfin.sdiff
  have h (P) (hP : P ∈ S \ leastFavorable Q S) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      ∀ᶠ n in atTop, ∏ k ∈ Finset.range n, likelihoodRatio Q P₀ (ω k) <
        ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k) := by
    have := hS P hP.1
    exact ae_eventually_prod_likelihoodRatio_lt ((mem_leastFavorable_iff.1 hP₀).2.trans_lt
      (klInf_lt_klIntegral_of_notMem_leastFavorable hP.1 hP.2))
  filter_upwards [(ae_ball_iff hfin'.countable).2 h] with ω hω
  filter_upwards [(eventually_all_finite hfin').2 hω] with n hn
  refine (glrProcess_anti leastFavorable_subset).antisymm (le_glrProcess_iff.2 fun P hP ↦ ?_)
  by_cases hPS : P ∈ leastFavorable Q S
  · exact glrProcess_le_prod Q hPS n ω
  · exact (glrProcess_le_prod Q hP₀ n ω).trans (hn P ⟨hP, hPS⟩).le

/-! ### The limit laws -/

section LimitLaw

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  [Finite S] {Z : Ω' → leastFavorable Q S → ℝ}

/-- **The limit law of the generalized likelihood ratios of a finite null** [EVR26, Note 60,
Theorem 6]. Let `S` be a finite null of finite measures and `Q` a probability measure with
`d = klInf Q S < ∞`, such that the log-likelihood ratios of `Q` against the least favorable laws of
`S` are in `L²(Q)`. Let `Z` be a centered Gaussian vector with the covariances under `Q` of these
log-likelihood ratios. Under the i.i.d. law of `Q`, `(log (G n) - n d) / √n` converges in law to
`⨅ P, Z P`, where `G n = glrProcess Q S n`. -/
theorem tendstoInDistribution_toReal_log_glrProcess_sub_div_sqrt
    (hS : ∀ P ∈ S, IsFiniteMeasure P) (hd : klInf Q S ≠ ⊤)
    (h2 : ∀ P ∈ leastFavorable Q S, MemLp (llr Q P) 2 Q)
    (hZ : HasLaw Z (gaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((ENNReal.log (glrProcess Q S n ω)).toReal - n * (klInf Q S).toReal) / √n)
      atTop (fun ω' ↦ ⨅ P, Z ω' P) (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Q) P' := by
  have hfin : S.Finite := S.toFinite
  have hne := nonempty_leastFavorable_of_klInf_ne_top hfin hd
  have := hne.to_subtype
  have hm (n : ℕ) : Measurable fun ω ↦
      ((ENNReal.log (glrProcess Q S n ω)).toReal - n * (klInf Q S).toReal) / √n :=
    ((measurable_glrProcess Q hfin.countable n).ennreal_log.ereal_toReal.sub_const _).div_const _
  -- the smallest coordinate in the central limit theorem for the log-likelihood ratios
  have hmin := (hZ.tendstoInDistribution_inv_sqrt_mul_sum_sub_gaussianOfCov
    (hasLaw_eval_infinitePi fun _ : ℕ ↦ Q)
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ Q)
    fun P ↦ h2 P P.property).continuous_comp
      (TauCeti.continuous_ciInf_of_finite fun P ↦ continuous_apply P)
  -- it is almost surely equal to the normalized logarithm for large `n`
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hmin
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_) fun n ↦ (hm n).aemeasurable
  · exact ((hm n).aemeasurable.sub (hmin.forall_aemeasurable n)).aestronglyMeasurable
  filter_upwards [ae_eventually_glrProcess_eq_glrProcess_leastFavorable hfin hS,
    ae_forall_glrProcess_eq_ofReal_exp_iInf_sum_llr (hfin.subset leastFavorable_subset) hne
      (fun P hP ↦ have := hS P (leastFavorable_subset hP); inferInstance)
      fun P hP ↦ absolutelyContinuous_of_mem_leastFavorable hd hP] with ω hω hω'
  refine tendsto_const_nhds.congr' (hω.mono fun n hn ↦ ?_)
  simp only [Pi.zero_apply, Pi.sub_apply, Function.comp_apply, Function.eval]
  simp_rw [hn, hω' n, ENNReal.log_ofReal_exp, EReal.toReal_coe,
    integral_llr_of_mem_leastFavorable hd (Subtype.property _)]
  rw [← Real.mul_iInf_of_nonneg (by positivity), ← ciInf_sub (finite_range _).bddBelow,
    div_eq_inv_mul, sub_self]

/-- **The limit law of the numeraires of a finite null** [EVR26, Note 60, Theorem 6]. Let `S` be a
finite null of measures of mass at most one and `Q` a probability measure with
`d = klInf Q S < ∞`, such that the log-likelihood ratios of `Q` against the least favorable laws of
`S` are in `L²(Q)`. Let `Z` be a centered Gaussian vector with the covariances under `Q` of these
log-likelihood ratios. Under the i.i.d. law of `Q`, `(log (E* n) - n d) / √n` converges in law to
`⨅ P, Z P`, where `E* n = seqNumeraire Q S n`. -/
theorem tendstoInDistribution_toReal_log_seqNumeraire_sub_div_sqrt
    (hS : ∀ P ∈ S, P univ ≤ 1) (hd : klInf Q S ≠ ⊤)
    (h2 : ∀ P ∈ leastFavorable Q S, MemLp (llr Q P) 2 Q)
    (hZ : HasLaw Z (gaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((ENNReal.log (seqNumeraire Q S n ω)).toReal - n * (klInf Q S).toReal) / √n)
      atTop (fun ω' ↦ ⨅ P, Z ω' P) (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Q) P' := by
  have hglr := tendstoInDistribution_toReal_log_glrProcess_sub_div_sqrt
    (fun P hP ↦ ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩) hd h2 hZ
  have hC (n : ℕ) := eLpNorm_toReal_log_seqNumeraire_sub_toReal_log_glrProcess_le (Q := Q)
    S.toFinite hS one_ne_zero n
  have hCtop : ((1 : ℝ≥0) : ℝ≥0∞) * (S.encard + 1) ^ (1 / ((1 : ℝ≥0) : ℝ)) ≠ ∞ := by
    have : (S.encard : ℝ≥0∞) ≠ ∞ := by simpa using S.toFinite
    finiteness
  have hlim : Tendsto (fun n : ℕ ↦ (√n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h := tendstoInMeasure_smul_of_eLpNorm_le (ENNReal.coe_ne_zero.2 one_ne_zero) hCtop
    (.of_forall hC) hlim
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hglr
    (h.congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl) fun n ↦ by fun_prop
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The limit law of the numeraires of a finite null, for the deficit** [EVR26, Note 60,
Theorem 6]. Let `S` be a finite null of measures of mass at most one and `Q` a probability measure
with `d = klInf Q S < ∞`, such that the log-likelihood ratios of `Q` against the least favorable
laws of `S` are in `L²(Q)`. Let `Z` be a centered Gaussian vector with the covariances under `Q` of
these log-likelihood ratios. Under the i.i.d. law of `Q`, `(n d - log (E* n)) / √n` converges in law
to `⨆ P, Z P`, where `E* n = seqNumeraire Q S n`. -/
theorem tendstoInDistribution_sub_toReal_log_seqNumeraire_div_sqrt
    (hS : ∀ P ∈ S, P univ ≤ 1) (hd : klInf Q S ≠ ⊤)
    (h2 : ∀ P ∈ leastFavorable Q S, MemLp (llr Q P) 2 Q)
    (hZ : HasLaw Z (gaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n * (klInf Q S).toReal - (ENNReal.log (seqNumeraire Q S n ω)).toReal) / √n)
      atTop (fun ω' ↦ ⨆ P, Z ω' P) (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Q) P' := by
  have := (nonempty_leastFavorable_of_klInf_ne_top S.toFinite hd).to_subtype
  have hZneg : HasLaw (fun ω' ↦ -Z ω') (gaussianOfCov Q fun P : leastFavorable Q S ↦ llr Q P) P' :=
    (Measure.measurePreserving_neg _).hasLaw.comp hZ
  refine ((tendstoInDistribution_toReal_log_seqNumeraire_sub_div_sqrt hS hd h2
    hZneg).continuous_comp continuous_neg).congr (fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω' ↦ ?_)
  · simp only [Function.comp_apply]
    ring
  · simp [Finite.map_iInf_of_antitone _ fun a b : ℝ ↦ neg_le_neg]

end LimitLaw

end ProbabilityTheory
