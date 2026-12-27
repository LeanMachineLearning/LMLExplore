/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EVariable
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.IdentDistrib
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.Utility.Log
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Integral.Lebesgue.Markov
import LMLExplore.Probability.Moments.SubGaussian.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The Chernoff–Stein exponent of an e-variable

An e-variable `E` for a null hypothesis rejects when it is large, and errs under an alternative `Q`
when it stays small. By Markov's inequality for `E ^ (-s)`, with `s ≥ 0`,
`Q {E ≤ 1 / α} ≤ α ^ (-s) * ∫⁻ E ^ (-s) ∂Q`. The best rate in these bounds is the
**Chernoff–Stein exponent** of `E` under `Q` [For26],

  `Λ(E) = ⨆ s ≥ 0, -log (∫⁻ E ^ (-s) ∂Q)`,

with values in `[0, ∞]`. This file defines it and proves that, for two probability measures `P` and
`Q` on any measurable space, its largest value over the e-variables for `P` is the relative entropy
`KL(P ‖ Q)`, infinite values included. The order of the arguments is that of Stein's lemma: the
relative entropy of the null with respect to the alternative, and not the largest expected logarithm
`KL(Q ‖ P)` of an e-variable under the alternative.

## Main definitions

* `ProbabilityTheory.chernoffSteinExponent E Q`: the exponent `Λ(E)` of `E : Ω → ℝ≥0∞` under `Q`.

## Main statements

* `ProbabilityTheory.coe_chernoffSteinExponent`: under a probability measure, the exponent is the
  supremum in `EReal` of the `-log (∫⁻ E ^ (-s) ∂Q)`, `s ≥ 0`.
* `ProbabilityTheory.chernoffSteinExponent_eq_top_iff`: under a finite measure, the exponent is
  infinite if and only if `E > 1` almost everywhere.
* `ProbabilityTheory.chernoffSteinExponent_of_ae_one_le`: if `E ≥ 1` almost everywhere, the exponent
  is `-log Q {E = 1}`.
* `ProbabilityTheory.chernoffSteinExponent_eq_zero`: if the mean of `log E` is nonpositive, the
  exponent is `0`.
* `ProbabilityTheory.IsEVar.chernoffSteinExponent_le_klDiv`: the exponent under a probability
  measure `Q` of an e-variable for a set of measures is at most `KL(P ‖ Q)`, for every probability
  measure `P` of the set.
* `ProbabilityTheory.klDiv_le_of_forall_chernoffSteinExponent_le`: for probability measures, a bound
  on the exponents of the e-variables for `P` that are bounded away from `0` and `∞` is a bound on
  `KL(P ‖ Q)`.
* `ProbabilityTheory.iSup_chernoffSteinExponent_eq_klDiv`: for probability measures, the supremum of
  the exponent over the e-variables for `P` is `KL(P ‖ Q)`.

## Implementation notes

The powers are those of `ℝ≥0∞`: `0 ^ (-s) = ∞` and `∞ ^ (-s) = 0` for `s > 0`, and `x ^ 0 = 1`. The
exponent is therefore defined for every function to `[0, ∞]`, with no condition on the mean of
`log E` or on `Q {E = 0}`.

The upper bound is the variational inequality of the relative entropy at `E ^ (-s)`, and Jensen's
inequality for `log E` under `P`. For the lower bound, the Donsker–Varadhan formula writes
`KL(P ‖ Q)` as the supremum over the bounded measurable `f` of `∫ f ∂P - log ∫ exp f ∂Q`. If
`|f| ≤ C`, then `V = exp (-t (f - ∫ f ∂P) - C ^ 2 t ^ 2 / 2)` is an e-variable for `P` by
Hoeffding's lemma, and its term `s = 1 / t` is this functional of `f` minus `C ^ 2 t / 2`, for every
`t > 0`.

The proofs are adapted from `EValuesResearch/Results/ErrorExponent.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, with another family of e-variables.

## References

* [For26] P. Forré, *The type-II error of test supermartingales: e-power versus the Chernoff–Stein
  exponent*, arXiv:2609.27765.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {E F : Ω → ℝ≥0∞}

/-! ### Definition -/

/-- The **Chernoff–Stein exponent** `Λ(E) = ⨆ s ≥ 0, -log (∫⁻ E ^ (-s) ∂Q)` of a function
`E : Ω → [0, ∞]` under `Q` [For26]. For a probability measure `Q` the term `s = 0` is `0`, so that
the negative terms, which are replaced by `0` here, do not change the supremum
(`coe_chernoffSteinExponent`). -/
noncomputable def chernoffSteinExponent (E : Ω → ℝ≥0∞) (Q : Measure Ω) : ℝ≥0∞ :=
  ⨆ s : ℝ≥0, (-ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q)).toENNReal

/-- The Chernoff–Stein exponent, unfolded. -/
lemma chernoffSteinExponent_def (E : Ω → ℝ≥0∞) (Q : Measure Ω) :
    chernoffSteinExponent E Q =
      ⨆ s : ℝ≥0, (-ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q)).toENNReal := by
  rw [chernoffSteinExponent]

/-- Every `-log (∫⁻ E ^ (-s) ∂Q)`, `s ≥ 0`, is at most the Chernoff–Stein exponent of `E`. -/
lemma neg_log_lintegral_rpow_neg_le_chernoffSteinExponent (E : Ω → ℝ≥0∞) (Q : Measure Ω)
    (s : ℝ≥0) :
    -ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q) ≤ chernoffSteinExponent E Q := by
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.2
    (le_iSup (fun s : ℝ≥0 ↦ (-ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q)).toENNReal) s)
  rw [EReal.coe_toENNReal_eq_max] at h
  exact (le_max_right _ _).trans h

/-- The Chernoff–Stein exponent is at most `c` exactly when every `-log (∫⁻ E ^ (-s) ∂Q)`, `s ≥ 0`,
is at most `c`. -/
lemma chernoffSteinExponent_le_iff {c : ℝ≥0∞} :
    chernoffSteinExponent E Q ≤ c ↔
      ∀ s : ℝ≥0, -ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q) ≤ c := by
  refine ⟨fun h s ↦ (neg_log_lintegral_rpow_neg_le_chernoffSteinExponent E Q s).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 h), fun h ↦ ?_⟩
  rw [chernoffSteinExponent_def]
  exact iSup_le fun s ↦ (EReal.toENNReal_le_toENNReal (h s)).trans_eq EReal.toENNReal_coe

/-- Under a probability measure, the Chernoff–Stein exponent is the supremum in `EReal` of the
`-log (∫⁻ E ^ (-s) ∂Q)`, `s ≥ 0`. -/
lemma coe_chernoffSteinExponent [IsProbabilityMeasure Q] :
    (chernoffSteinExponent E Q : EReal) =
      ⨆ s : ℝ≥0, -ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q) := by
  have h0 : 0 ≤ ⨆ s : ℝ≥0, -ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q) :=
    le_iSup_of_le 0 (by simp)
  refine le_antisymm ?_ (iSup_le fun s ↦ neg_log_lintegral_rpow_neg_le_chernoffSteinExponent E Q s)
  rw [← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff, chernoffSteinExponent_le_iff]
  exact fun s ↦ (le_iSup (fun s : ℝ≥0 ↦ -ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q)) s).trans
    ((le_max_right _ _).trans_eq EReal.coe_toENNReal_eq_max.symm)

/-- The Chernoff–Stein exponent is monotone in the function, up to null sets of `Q`. -/
lemma chernoffSteinExponent_mono_ae (h : E ≤ᵐ[Q] F) :
    chernoffSteinExponent E Q ≤ chernoffSteinExponent F Q := by
  refine chernoffSteinExponent_le_iff.2 fun s ↦
    le_trans (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone (lintegral_mono_ae ?_)))
      (neg_log_lintegral_rpow_neg_le_chernoffSteinExponent F Q s)
  filter_upwards [h] with ω hω
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  gcongr

/-- Two functions that are equal `Q`-almost everywhere have the same Chernoff–Stein exponent. -/
lemma chernoffSteinExponent_congr_ae (h : E =ᵐ[Q] F) :
    chernoffSteinExponent E Q = chernoffSteinExponent F Q :=
  le_antisymm (chernoffSteinExponent_mono_ae h.le) (chernoffSteinExponent_mono_ae h.symm.le)

/-- The Chernoff–Stein exponent of an `m`-measurable function depends only on the restriction of the
measure to `m`. -/
lemma chernoffSteinExponent_trim {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hE : Measurable[m] E) :
    chernoffSteinExponent E (Q.trim hm) = chernoffSteinExponent E Q := by
  rw [chernoffSteinExponent_def, chernoffSteinExponent_def]
  exact iSup_congr fun s ↦ by rw [lintegral_trim hm (hE.pow_const _)]

/-- The Chernoff–Stein exponent of a function depends only on its law. -/
lemma IdentDistrib.chernoffSteinExponent_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {R : Measure Ω'}
    {F : Ω' → ℝ≥0∞} (h : IdentDistrib E F Q R) :
    chernoffSteinExponent E Q = chernoffSteinExponent F R := by
  have hpow (s : ℝ≥0) : ∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q = ∫⁻ ω, F ω ^ (-(s : ℝ)) ∂R :=
    (h.comp (u := fun x ↦ x ^ (-(s : ℝ))) (by fun_prop)).lintegral_eq
  simp_rw [chernoffSteinExponent_def, hpow]

/-- The Chernoff–Stein exponent is the positive part of `-log (⨅ s ≥ 0, ∫⁻ E ^ (-s) ∂Q)`. -/
lemma chernoffSteinExponent_eq_toENNReal_neg_log_iInf (E : Ω → ℝ≥0∞) (Q : Measure Ω) :
    chernoffSteinExponent E Q =
      (-ENNReal.log (⨅ s : ℝ≥0, ∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q)).toENNReal := by
  refine le_antisymm (chernoffSteinExponent_le_iff.2 fun s ↦ ?_) ?_
  · rw [EReal.coe_toENNReal_eq_max]
    exact le_max_of_le_right (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone (iInf_le _ s)))
  · rw [← EReal.toENNReal_coe (x := chernoffSteinExponent E Q)]
    refine EReal.toENNReal_le_toENNReal (EReal.neg_le.1 ?_)
    rw [← ENNReal.logOrderIso_apply, OrderIso.map_iInf]
    exact le_iInf fun s ↦
      EReal.neg_le.1 (neg_log_lintegral_rpow_neg_le_chernoffSteinExponent E Q s)

/-- Under a probability measure, the opposite of the Chernoff–Stein exponent is the logarithm of
the infimum of the means of `E ^ (-s)`, `s ≥ 0`. -/
lemma neg_coe_chernoffSteinExponent [IsProbabilityMeasure Q] :
    -(chernoffSteinExponent E Q : EReal) =
      ENNReal.log (⨅ s : ℝ≥0, ∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q) := by
  have h : ⨅ s : ℝ≥0, ∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q ≤ 1 := iInf_le_of_le 0 (by simp)
  rw [chernoffSteinExponent_eq_toENNReal_neg_log_iInf, EReal.coe_toENNReal, neg_neg]
  exact EReal.neg_nonneg.2 (ENNReal.log_le_zero_iff.2 h)

/-! ### Special values -/

/-- If `E ≥ 1` almost everywhere under a finite measure `Q`, the infimum over `s ≥ 0` of the
integrals of `E ^ (-s)` is `Q {E = 1}`: it is their limit as `s` tends to `∞`. -/
private lemma iInf_lintegral_rpow_neg_of_ae_one_le [IsFiniteMeasure Q] (hE : AEMeasurable E Q)
    (h : ∀ᵐ ω ∂Q, 1 ≤ E ω) :
    ⨅ s : ℝ≥0, ∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q = Q {ω | E ω = 1} := by
  refine le_antisymm ?_ (le_iInf fun s ↦ (measure_mono fun ω hω ↦ ?_).trans
    ((measure_le_le_rpow_mul_lintegral_rpow_neg hE one_ne_zero ENNReal.one_ne_top
      s.coe_nonneg).trans_eq (by rw [ENNReal.one_rpow, one_mul])))
  swap
  · exact (Set.mem_ofPred_eq.mp hω).le
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, E ω ^ (-((n : ℝ≥0) : ℝ)) ∂Q) atTop
      (𝓝 (∫⁻ ω, (E ⁻¹' {1}).indicator 1 ω ∂Q)) := by
    refine tendsto_lintegral_of_dominated_convergence' 1 (fun n ↦ hE.pow_const _) (fun n ↦ ?_)
      (by simp) ?_
    · filter_upwards [h] with ω hω
      rw [ENNReal.rpow_neg, Pi.one_apply, ENNReal.inv_le_one]
      exact ENNReal.one_rpow (n : ℝ≥0) ▸ ENNReal.rpow_le_rpow hω (by positivity)
    · filter_upwards [h] with ω hω
      have hrw (n : ℕ) : E ω ^ (-((n : ℝ≥0) : ℝ)) = (E ω)⁻¹ ^ n := by
        rw [ENNReal.rpow_neg, NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.inv_pow]
      simp_rw [hrw]
      rcases hω.eq_or_lt with h1 | h1
      · simp [← h1]
      · rw [Set.indicator_of_notMem (by simpa using h1.ne')]
        exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 h1)
  rw [lintegral_indicator_one₀ (hE.nullMeasurable (measurableSet_singleton 1))] at hlim
  exact ge_of_tendsto' hlim fun n ↦ iInf_le _ (n : ℝ≥0)

/-- Under a finite measure `Q`, the Chernoff–Stein exponent of `E` is infinite if and only if
`E > 1` almost everywhere [EVR26, Note 65, Section 4]. -/
theorem chernoffSteinExponent_eq_top_iff [IsFiniteMeasure Q] (hE : AEMeasurable E Q) :
    chernoffSteinExponent E Q = ∞ ↔ ∀ᵐ ω ∂Q, 1 < E ω := by
  rw [chernoffSteinExponent_eq_toENNReal_neg_log_iInf, EReal.toENNReal_eq_top_iff,
    EReal.neg_eq_top_iff, ENNReal.log_eq_bot_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : Q {ω | E ω ≤ 1} = 0 := by
      refine le_antisymm (h ▸ le_iInf fun s ↦ ?_) zero_le
      simpa using measure_le_le_rpow_mul_lintegral_rpow_neg hE one_ne_zero ENNReal.one_ne_top
        s.coe_nonneg
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω using not_le.1 hω
  · rw [iInf_lintegral_rpow_neg_of_ae_one_le hE (h.mono fun _ ↦ le_of_lt),
      measure_eq_zero_iff_ae_notMem]
    exact h.mono fun ω hω ↦ hω.ne'

/-- If `E ≥ 1` almost everywhere under a finite measure `Q`, the Chernoff–Stein exponent of `E` is
`-log Q {E = 1}` [EVR26, Note 65, Section 4]. -/
theorem chernoffSteinExponent_of_ae_one_le [IsFiniteMeasure Q] (hE : AEMeasurable E Q)
    (h : ∀ᵐ ω ∂Q, 1 ≤ E ω) :
    chernoffSteinExponent E Q = (-ENNReal.log (Q {ω | E ω = 1})).toENNReal := by
  rw [chernoffSteinExponent_eq_toENNReal_neg_log_iInf, iInf_lintegral_rpow_neg_of_ae_one_le hE h]

/-- If the mean of `log E` under a probability measure is nonpositive, the Chernoff–Stein exponent
of `E` is `0` [EVR26, Note 65, Section 4]. This includes the case where neither the positive nor the
negative part of `log E` has a finite mean, for which `∫ᵉ` is `⊥`. -/
theorem chernoffSteinExponent_eq_zero [IsProbabilityMeasure Q] (hE : AEMeasurable E Q)
    (h : ∫ᵉ ω, ENNReal.log (E ω) ∂Q ≤ 0) : chernoffSteinExponent E Q = 0 := by
  refine le_antisymm (chernoffSteinExponent_le_iff.2 fun s ↦ ?_) zero_le
  suffices 0 ≤ ENNReal.log (∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q) by
    simpa using EReal.neg_le_neg_iff.2 this
  by_cases hint : EIntegrable (fun ω ↦ ENNReal.log (E ω)) Q
  · -- Jensen's inequality
    have h1 := eintegral_log_le_log_lintegral_add_klDiv (μ := Q) (ν := Q) .rfl
      (hE.pow_const (-(s : ℝ)))
    simp_rw [klDiv_self, EReal.coe_ennreal_zero, add_zero, ENNReal.log_rpow] at h1
    refine le_trans ?_ h1
    rw [eintegral_real_const_mul _ hint, EReal.coe_neg, neg_mul, EReal.neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  · -- the negative part of `log E` has an infinite mean
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    have hN : ∫⁻ ω, (-ENNReal.log (E ω)).toENNReal ∂Q = ∞ := by
      by_contra hcon
      exact hint (.inr hcon)
    have htop : ∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q = ∞ := by
      refine top_le_iff.1 ?_
      calc ∞ = s * ∫⁻ ω, (-ENNReal.log (E ω)).toENNReal ∂Q := by
            rw [hN, ENNReal.mul_top (by simpa using hs)]
        _ = ∫⁻ ω, s * (-ENNReal.log (E ω)).toENNReal ∂Q :=
            (lintegral_const_mul' _ _ ENNReal.coe_ne_top).symm
        _ ≤ ∫⁻ ω, E ω ^ (-(s : ℝ)) ∂Q := by
            refine lintegral_mono fun ω ↦ ?_
            have hlog := ENNReal.toENNReal_log_le_div_add (a := E ω ^ (-(s : ℝ))) one_pos
              ENNReal.one_ne_top
            rw [ENNReal.log_rpow, EReal.coe_neg, neg_mul, ← mul_neg,
              EReal.toENNReal_mul (by positivity)] at hlog
            simpa using hlog
    simp [htop]

/-! ### The largest exponent is the relative entropy -/

/-- **The Chernoff–Stein exponent of an e-variable is at most a relative entropy.** If `E` is an
e-variable for the set of measures `S`, the exponent of `E` under a probability measure `Q` is at
most `KL(P ‖ Q)`, for every probability measure `P ∈ S`. -/
theorem IsEVar.chernoffSteinExponent_le_klDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set (Measure Ω)} (hE : IsEVar E S) (hP : P ∈ S) :
    chernoffSteinExponent E Q ≤ klDiv P Q := by
  refine chernoffSteinExponent_le_iff.2 fun s ↦ ?_
  by_cases hPQ : P ≪ Q
  swap
  · simp [klDiv_of_not_ac hPQ]
  have hint : EIntegrable (fun ω ↦ ENNReal.log (E ω)) P :=
    eintegrable_log_of_lintegral_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hE.lintegral_le_one hP))
  -- the mean of `log E` under `P` is nonpositive, so that the mean of `log (E ^ (-s))` is not
  have h0 : 0 ≤ ∫ᵉ ω, ENNReal.log (E ω ^ (-(s : ℝ))) ∂P := by
    simp_rw [ENNReal.log_rpow]
    rw [eintegral_real_const_mul _ hint, EReal.coe_neg, neg_mul, EReal.neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (eintegral_log_nonpos_of_lintegral_le_one hE.measurable.aemeasurable
        (hE.lintegral_le_one hP))
  have h1 := h0.trans
    (eintegral_log_le_log_lintegral_add_klDiv hPQ (hE.measurable.pow_const _).aemeasurable)
  rw [add_comm] at h1
  simpa using EReal.sub_le_of_le_add h1

/-- For `t > 0`, the term `s = 1 / t` of the Chernoff–Stein exponent under `Q` of
`exp (-t (f - m) - c t ^ 2 / 2)` is `m - log ∫ exp f ∂Q - c t / 2`, which is therefore at most this
exponent. -/
private lemma ofReal_sub_log_integral_exp_le_chernoffSteinExponent [NeZero Q] {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) Q) (m c : ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (m - Real.log (∫ ω, Real.exp (f ω) ∂Q) - c * t / 2) ≤
      chernoffSteinExponent
        (fun ω ↦ ENNReal.ofReal (Real.exp (-t * (f ω - m) - c * t ^ 2 / 2))) Q := by
  have h := neg_log_lintegral_rpow_neg_le_chernoffSteinExponent
    (fun ω ↦ ENNReal.ofReal (Real.exp (-t * (f ω - m) - c * t ^ 2 / 2))) Q (t⁻¹).toNNReal
  rw [Real.coe_toNNReal _ (by positivity)] at h
  have hrw (ω : Ω) : ENNReal.ofReal (Real.exp (-t * (f ω - m) - c * t ^ 2 / 2)) ^ (-t⁻¹) =
      ENNReal.ofReal (Real.exp (f ω) * Real.exp (-m + c * t / 2)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hpos : 0 < ∫ ω, Real.exp (f ω) ∂Q := integral_exp_pos hf
  rw [lintegral_congr hrw, ← ofReal_integral_eq_lintegral_ofReal (hf.mul_const _)
    (.of_forall fun ω ↦ by positivity), integral_mul_const,
    ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul hpos.ne' (Real.exp_pos _).ne',
    Real.log_exp, ← EReal.coe_neg] at h
  refine le_trans (le_of_eq ?_) ((EReal.toENNReal_le_toENNReal h).trans_eq EReal.toENNReal_coe)
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  congr 1
  ring

/-- For a measurable `f` with `|f| ≤ C` and `t > 0`, there is an e-variable `V` for `P` that is
bounded away from `0` and `∞`, and whose Chernoff–Stein exponent under `Q` is at least
`∫ f ∂P - log ∫ exp f ∂Q - C ^ 2 t / 2`. -/
private lemma exists_isEVar_ofReal_le_chernoffSteinExponent [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) {t : ℝ}
    (ht : 0 < t) :
    ∃ V, IsEVar V {P} ∧ (∃ a ≠ 0, ∀ ω, a ≤ V ω) ∧ (∃ b ≠ ∞, ∀ ω, V ω ≤ b) ∧
      ENNReal.ofReal (∫ ω, f ω ∂P - Real.log (∫ ω, Real.exp (f ω) ∂Q) - C ^ 2 * t / 2) ≤
        chernoffSteinExponent V Q := by
  -- `V = exp h`, with `h = -t (f - ∫ f ∂P) - C ^ 2 t ^ 2 / 2`
  set m := ∫ ω, f ω ∂P
  have hmC : |m| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (f := f) (.of_forall hC)
  let h : Ω → ℝ := fun ω ↦ -t * (f ω - m) - C ^ 2 * t ^ 2 / 2
  have hhB (ω : Ω) : |h ω| ≤ t * (2 * C) + C ^ 2 * t ^ 2 / 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos ht, abs_of_nonneg (by positivity : 0 ≤ C ^ 2 * t ^ 2 / 2)]
    gcongr
    exact (abs_sub _ _).trans (by linarith [hC ω])
  -- Hoeffding's lemma: the mean of `V` under `P` is at most `1`
  have hV := (hasSubgaussianMGF_of_mem_Icc (μ := P) (a := -C) (b := C) hf.aemeasurable
    (.of_forall fun ω ↦ abs_le.1 (hC ω))).lintegral_exp_mul_sub_le_one (-t)
  have hK : (((‖C - -C‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = C ^ 2 := by
    simp [← two_mul, abs_of_nonneg ((abs_nonneg m).trans hmC)]
  rw [hK, neg_sq] at hV
  have hfe : Integrable (fun ω ↦ Real.exp (f ω)) Q :=
    .of_bound hf.exp.aestronglyMeasurable (Real.exp C) (.of_forall fun ω ↦ by
      simpa using le_of_abs_le (hC ω))
  exact ⟨fun ω ↦ ENNReal.ofReal (Real.exp (h ω)),
    ⟨by fun_prop, fun μ hμ ↦ by rwa [Set.mem_singleton_iff.1 hμ]⟩,
    ⟨_, by simp [Real.exp_pos], fun ω ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (neg_le_of_abs_le (hhB ω)))⟩,
    ⟨_, ENNReal.ofReal_ne_top, fun ω ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (le_of_abs_le (hhB ω)))⟩,
    ofReal_sub_log_integral_exp_le_chernoffSteinExponent hfe m (C ^ 2) ht⟩

/-- For probability measures `P` and `Q`, if the Chernoff–Stein exponent under `Q` of every
e-variable for `P` that is bounded away from `0` and `∞` is at most `c`, then `KL(P ‖ Q) ≤ c`. -/
theorem klDiv_le_of_forall_chernoffSteinExponent_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {c : ℝ≥0∞}
    (h : ∀ V, IsEVar V {P} → (∃ a ≠ 0, ∀ ω, a ≤ V ω) → (∃ b ≠ ∞, ∀ ω, V ω ≤ b) →
      chernoffSteinExponent V Q ≤ c) :
    klDiv P Q ≤ c := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal
      (∫ ω, f ω ∂P - Real.log (∫ ω, Real.exp (f ω) ∂Q) - C ^ 2 * t / 2)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ ω, f ω ∂P - Real.log (∫ ω, Real.exp (f ω) ∂Q)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ENNReal.tendsto_ofReal ?_)
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨V, hV, hVa, hVb, hle⟩ :=
    exists_isEVar_ofReal_le_chernoffSteinExponent (P := P) (Q := Q) hf hC ht
  exact hle.trans (h V hV hVa hVb)

/-- **The largest Chernoff–Stein exponent is the relative entropy.** For probability measures `P`
and `Q`, the supremum over the e-variables `E` for `P` of the exponent of `E` under `Q` is
`KL(P ‖ Q)`, in `[0, ∞]`. This is the case of one observation of
[EVR26, Note 65, Theorem 4.4]. -/
theorem iSup_chernoffSteinExponent_eq_klDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ⨆ (E : Ω → ℝ≥0∞) (_ : IsEVar E {P}), chernoffSteinExponent E Q = klDiv P Q :=
  le_antisymm (iSup₂_le fun _ hE ↦ hE.chernoffSteinExponent_le_klDiv rfl)
    (klDiv_le_of_forall_chernoffSteinExponent_le fun V hV _ _ ↦
      le_iSup₂_of_le (f := fun E (_ : IsEVar E {P}) ↦ chernoffSteinExponent E Q) V hV le_rfl)

end ProbabilityTheory
