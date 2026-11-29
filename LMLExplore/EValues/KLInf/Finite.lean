/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# What a finite relative entropy implies

Let `Q` be a measure and `S : Set (Measure Ω)` a null. If the smallest relative entropy
`klInf Q S = ⨅ P ∈ S, klIntegral Q P` is finite, then some member `P` of `S` has
`klIntegral Q P < ⊤`, hence `Q ≪ P`, and `Q` is absolutely continuous with respect to the null,
`Q.AbsolutelyContinuousSet S`: every measurable set that is null under every member of `S` is
`Q`-null.

A finite `klIntegral Q P` also transfers logarithmic integrability from `P` to `Q`
[EVR26, Note 20, Corollary]: for finite measures `Q` and `P`, if `P` integrates `f`, then
`log⁺ |f|` is `Q`-integrable. For a probability measure `Q` and a measure `P` of mass at most one,
the function `(1 + |f|) / (1 + ∫ |f| ∂P)` is an e-variable for `{P}`, so its expected logarithm
under `Q`, which is at least `∫ log⁺ |f| ∂Q - log (1 + ∫ |f| ∂P)`, is at most the largest e-power
of `{P}`, which is `klIntegral Q P` (`ProbabilityTheory.maxEPower_singleton`). Finite measures are
first normalized into probability measures.

## Main statements

* `ProbabilityTheory.absolutelyContinuousSet_of_klInf_ne_top`: a finite `klInf Q S` gives
  `Q.AbsolutelyContinuousSet S`.
* `ProbabilityTheory.integrable_posLog_of_klIntegral_ne_top`: for finite measures `Q` and `P`, if
  `P` integrates `f` and `klIntegral Q P` is finite, then `log⁺ |f|` is `Q`-integrable.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/ConstraintUnbounded.lean`
(written after commit `fa943a5`) in the paper project `RemyDegenne/evalues_research`, which
formalizes the corollary of [EVR26, Note 20], rewritten on the API of LMLExplore. The function `f`
need not be measurable: it is almost everywhere equal under `P`, hence under `Q`, to a measurable
function, to which the e-variable above is applied. The measures are normalized with Mathlib's
`llr_smul_left` and `llr_smul_right`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {f : Ω → ℝ} {P Q : Measure Ω}
  {S : Set (Measure Ω)}

/-- If the smallest relative entropy from `Q` to a null `S` is finite, then `Q` is absolutely
continuous with respect to `S`: a member `P` of `S` has `klIntegral Q P < ⊤`, hence `Q ≪ P`, so
every measurable set that is null under every member of `S` is `Q`-null. -/
theorem absolutelyContinuousSet_of_klInf_ne_top (hQ : klInf Q S ≠ ⊤) :
    Q.AbsolutelyContinuousSet S := by
  obtain ⟨P, hP, hQP⟩ : ∃ P ∈ S, klIntegral Q P < ⊤ := by
    simpa [klInf_def, iInf_lt_iff] using lt_top_iff_ne_top.2 hQ
  refine Measure.AbsolutelyContinuous.absolutelyContinuousSet ?_ hP
  by_contra h
  exact hQP.ne (klIntegral_of_not_ac h)

/-- For a measure `P` of mass at most one that integrates a measurable `f`, the function
`(1 + |f|) / (1 + ∫ |f| ∂P)` is an e-variable for `{P}`. -/
private lemma isEVar_singleton_ofReal_one_add_abs_div (hf : Measurable f) (hP : P univ ≤ 1)
    (hfP : Integrable f P) :
    IsEVar (fun x ↦ ENNReal.ofReal ((1 + |f x|) / (1 + ∫ y, |f y| ∂P))) {P} := by
  have : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  refine ⟨by fun_prop, fun μ hμ ↦ ?_⟩
  obtain rfl : μ = P := hμ
  have hc : 0 < 1 + ∫ y, |f y| ∂μ := by
    have := integral_nonneg (μ := μ) fun y ↦ abs_nonneg (f y)
    linarith
  have hint : Integrable (fun x ↦ (1 + |f x|) / (1 + ∫ y, |f y| ∂μ)) μ :=
    ((integrable_const 1).add hfP.abs).div_const _
  have hμ1 : μ.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ div_nonneg (by positivity) hc.le), integral_div,
    integral_add (integrable_const 1) hfP.abs, ENNReal.ofReal_le_one, div_le_one hc]
  simpa using hμ1

/-- The case of `integrable_posLog_of_klIntegral_ne_top` where `Q` is a probability measure and
`P` has mass at most one, for which the largest e-power of `{P}` under `Q` is `klIntegral Q P`. -/
private lemma integrable_posLog_of_klIntegral_ne_top_of_le_one [IsProbabilityMeasure Q]
    (hP : P univ ≤ 1) (hf : Integrable f P) (hQP : klIntegral Q P ≠ ⊤) :
    Integrable (fun x ↦ Real.posLog (f x)) Q := by
  have hac : Q ≪ P := by
    by_contra h
    exact hQP (klIntegral_of_not_ac h)
  -- replace `f` by a measurable function equal to it `P`-almost everywhere, hence `Q`-a.e.
  set g := hf.1.mk f
  have hg : Measurable g := hf.1.stronglyMeasurable_mk.measurable
  have hgP : Integrable g P := hf.congr hf.1.ae_eq_mk
  suffices Integrable (fun x ↦ Real.posLog (g x)) Q from
    this.congr (by filter_upwards [hac.ae_le hf.1.ae_eq_mk] with x hx; rw [hx])
  set c := 1 + ∫ y, |g y| ∂P
  have hc : 0 < c := by
    have := integral_nonneg (μ := P) fun y ↦ abs_nonneg (g y)
    linarith
  -- the expected logarithm of the e-variable is finite
  have hlog : ∫ᵉ x, ENNReal.log (ENNReal.ofReal ((1 + |g x|) / c)) ∂Q ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      ((isEVar_singleton_ofReal_one_add_abs_div hg hP hgP).eintegral_log_le_maxEPower Q)
    rwa [maxEPower_singleton hP]
  -- and it is at least `∫ log⁺ |g| ∂Q - log c`
  have hle (x : Ω) : ((ENNReal.ofReal (Real.posLog (g x)) : ℝ≥0∞) : EReal) +
      ((-Real.log c : ℝ) : EReal) ≤ ENNReal.log (ENNReal.ofReal ((1 + |g x|) / c)) := by
    rw [ENNReal.log_ofReal_of_pos (div_pos (by positivity) hc), EReal.coe_ennreal_ofReal,
      max_eq_left Real.posLog_nonneg, ← EReal.coe_add, EReal.coe_le_coe_iff,
      Real.log_div (by positivity) hc.ne', ← sub_eq_add_neg, sub_le_sub_iff_right,
      ← Real.posLog_abs]
    exact Real.posLog_le_log_one_add (abs_nonneg _)
  refine ⟨(by fun_prop : Measurable fun x ↦ Real.posLog (g x)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.posLog_nonneg)]
  refine lt_top_iff_ne_top.2 fun h ↦ hlog (top_le_iff.1 ?_)
  refine le_trans ?_ (eintegral_mono hle)
  rw [eintegral_add' (by fun_prop) (by fun_prop) (by simp) (by simp), eintegral_coe_ennreal, h]
  simp

/-- **A finite relative entropy transfers logarithmic integrability**: for finite measures `Q` and
`P`, if `P` integrates `f` and `klIntegral Q P` is finite, then `log⁺ |f|` is `Q`-integrable.
After normalizing `Q` and `P` into probability measures, the function `(1 + |f|) / (1 + ∫ |f| ∂P)`
is an e-variable for `{P}`, so its expected logarithm under `Q`, at least
`∫ log⁺ |f| ∂Q - log (1 + ∫ |f| ∂P)`, is at most `klIntegral Q P` [EVR26, Note 20, Corollary]. -/
theorem integrable_posLog_of_klIntegral_ne_top [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (hf : Integrable f P) (hQP : klIntegral Q P ≠ ⊤) :
    Integrable (fun x ↦ Real.posLog (f x)) Q := by
  rcases eq_zero_or_neZero Q with rfl | _
  · exact integrable_zero_measure
  have hac : Q ≪ P := by
    by_contra h
    exact hQP (klIntegral_of_not_ac h)
  have hint : Integrable (llr Q P) Q := by
    by_contra h
    exact hQP (klIntegral_of_not_integrable h)
  have : NeZero P :=
    ⟨by rintro rfl; exact NeZero.ne Q (Measure.absolutelyContinuous_zero_iff.1 hac)⟩
  -- the normalizations `(Q univ)⁻¹ • Q` and `(P univ)⁻¹ • P` are probability measures
  have ha0 : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top Q univ)
  have hatop : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (NeZero.ne (Q univ))
  have hb0 : (P univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P univ)
  have hbtop : (P univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (NeZero.ne (P univ))
  have hint' : Integrable (llr ((Q univ)⁻¹ • Q) ((P univ)⁻¹ • P)) ((Q univ)⁻¹ • Q) := by
    refine (integrable_smul_measure ha0 hatop).2 (((hint.sub (integrable_const
      (Real.log (P univ)⁻¹.toReal))).add (integrable_const (Real.log (Q univ)⁻¹.toReal))).congr ?_)
    filter_upwards [llr_smul_left (hac.smul_right hb0) _ ha0 hatop,
      llr_smul_right hac _ hb0 hbtop] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  have hQP' : klIntegral ((Q univ)⁻¹ • Q) ((P univ)⁻¹ • P) ≠ ⊤ := by
    rw [klIntegral_of_ac_of_integrable ((hac.smul_right hb0).smul_left _) hint']
    exact EReal.coe_ne_top _
  exact (integrable_smul_measure ha0 hatop).1
    (integrable_posLog_of_klIntegral_ne_top_of_le_one prob_le_one (hf.smul_measure hbtop) hQP')

end ProbabilityTheory
