/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.InformationTheory.MaxLikelihood
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.Operations
import LMLExplore.InformationTheory.KullbackLeibler.Finite
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral
import LMLExplore.Topology.Instances.EReal.Lemmas

/-!
# The smallest relative entropy to a set of laws on a finite alphabet

On a finite type `ι`, the relative entropy `klIntegral U P = ∫ log (dU/dP) dU` between finite
measures is minus the entropy of `U` minus the logarithm of the likelihood
`∏ a, P {a} ^ U {a}`. So the smallest relative entropy from `U` to a set `T` of finite measures is
`klInf U T = - H(U) - log (⨆ P ∈ T, ∏ a, P {a} ^ U {a})`, with `H(U) = ∑ a, negMulLog (U {a})` and
with the largest likelihood `LMLExplore.maxRpowLikelihood` of the masses of `U`.

If the members of `T` have mass at most one, the largest likelihood is antitone and continuous in
the exponents, and `U ↦ klInf U T` is lower semicontinuous, with no compactness of `T`. It is not
continuous in general: with `T = {δ₀}` and `U n = (1 - 1/n) δ₀ + (1/n) δ₁`, the value is `∞` for
every `n ≥ 1` and `0` at the limit.

## Main statements

* `ProbabilityTheory.klIntegral_eq_sub_log_prod`: the relative entropy of finite measures on a
  finite type, through the likelihood.
* `ProbabilityTheory.klInf_eq_sub_log_maxRpowLikelihood`: the smallest relative entropy to a set of
  finite measures on a finite type, through the largest likelihood.
* `ProbabilityTheory.eventually_lt_klInf_of_tendsto_measure_singleton`: on a finite type, the
  smallest relative entropy to a set of measures of mass at most one is lower semicontinuous.

## Implementation notes

This file is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/MaxLikelihood.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory InformationTheory Filter Set LMLExplore
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : Set (Measure ι)}

/-- **The relative entropy on a finite alphabet through the likelihood**: for finite measures,
`klIntegral U P = - H(U) - log (∏ a, P {a} ^ U {a})`, with `H(U) = ∑ a, negMulLog (U {a})`. Both
sides are `∞` if `P` gives mass zero to a letter that `U` charges. -/
lemma klIntegral_eq_sub_log_prod [Fintype ι] (U P : Measure ι) [IsFiniteMeasure U]
    [IsFiniteMeasure P] :
    klIntegral U P = ((-∑ a, Real.negMulLog (U.real {a}) : ℝ) : EReal) -
      ENNReal.log (∏ a, P {a} ^ U.real {a}) := by
  by_cases hac : U ≪ P
  · have hP {a : ι} (ha : U.real {a} ≠ 0) : 0 < P.real {a} :=
      measureReal_nonneg.lt_of_ne' fun h ↦
        ha ((measureReal_eq_zero_iff).2 (hac ((measureReal_eq_zero_iff).1 h)))
    have hpos (a : ι) : 0 < P.real {a} ^ U.real {a} := by
      by_cases ha : U.real {a} = 0
      · simp [ha]
      · exact Real.rpow_pos_of_pos (hP ha) _
    have hprod : ∏ a, P {a} ^ U.real {a} = ENNReal.ofReal (∏ a, P.real {a} ^ U.real {a}) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun a _ ↦ (hpos a).le]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg measureReal_nonneg, ofReal_measureReal]
    have hkl : klIntegral U P =
        ((∑ a, U.real {a} * Real.log (U.real {a} / P.real {a}) : ℝ) : EReal) := by
      rw [klIntegral_eq_klDiv_add_sub, ← EReal.coe_ennreal_toReal (klDiv_ne_top hac .of_finite),
        toReal_klDiv_eq_sum_mul_log_div hac]
      norm_cast
      ring
    rw [hkl, hprod, ENNReal.log_ofReal_of_pos (Finset.prod_pos fun a _ ↦ hpos a),
      Real.log_prod fun a _ ↦ (hpos a).ne', ← EReal.coe_sub, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : U.real {a} = 0
    · simp [ha]
    · rw [Real.log_div ha (hP ha).ne', Real.log_rpow (hP ha), Real.negMulLog]
      ring
  · obtain ⟨a, hPa, hUa⟩ : ∃ a, P {a} = 0 ∧ U {a} ≠ 0 := by
      by_contra! h
      refine hac fun s hs ↦ (measure_null_iff_singleton s.to_countable).2 fun a ha ↦ ?_
      exact h a (measure_mono_null (singleton_subset_iff.2 ha) hs)
    have h0 : ∏ a, P {a} ^ U.real {a} = 0 := Finset.prod_eq_zero (Finset.mem_univ a) <| by
      rw [hPa, ENNReal.zero_rpow_of_pos (measureReal_nonneg.lt_of_ne' fun h ↦
        hUa ((measureReal_eq_zero_iff).1 h))]
    rw [klIntegral_of_not_ac hac, h0, ENNReal.log_zero, EReal.coe_sub_bot]

/-- **The smallest relative entropy to a set of finite measures on a finite alphabet**, through the
largest likelihood: `klInf U T = - H(U) - log (⨆ P ∈ T, ∏ a, P {a} ^ U {a})`, with
`H(U) = ∑ a, negMulLog (U {a})`. -/
theorem klInf_eq_sub_log_maxRpowLikelihood [Fintype ι] (U : Measure ι) [IsFiniteMeasure U]
    (hT : ∀ P ∈ T, IsFiniteMeasure P) :
    klInf U T = ((-∑ a, Real.negMulLog (U.real {a}) : ℝ) : EReal) -
      ENNReal.log (maxRpowLikelihood T fun a ↦ U.real {a}) := by
  rw [klInf_def, maxRpowLikelihood_def, ← ENNReal.logOrderIso_apply, OrderIso.map_iSup₂]
  simp_rw [EReal.coe_sub_iSup, ENNReal.logOrderIso_apply]
  refine iInf_congr fun P ↦ iInf_congr fun hP ↦ ?_
  have := hT P hP
  exact klIntegral_eq_sub_log_prod U P

/-- **Lower semicontinuity of the smallest relative entropy** on a finite alphabet, to any set `T`
of measures of mass at most one: if the masses of the letters under `V i` tend to those under a
finite measure `U`, and if `c < klInf U T`, then eventually `c < klInf (V i) T`. The set `T` need
not be compact or convex. -/
theorem eventually_lt_klInf_of_tendsto_measure_singleton [Finite ι] (hT : ∀ P ∈ T, P univ ≤ 1)
    {κ : Type*} {l : Filter κ} {U : Measure ι} [IsFiniteMeasure U] {V : κ → Measure ι}
    (h : ∀ a, Tendsto (fun i ↦ V i {a}) l (𝓝 (U {a}))) {c : EReal} (hc : c < klInf U T) :
    ∀ᶠ i in l, c < klInf (V i) T := by
  have := Fintype.ofFinite ι
  have hT' : ∀ P ∈ T, IsFiniteMeasure P := fun P hP ↦ ⟨(hT P hP).trans_lt ENNReal.one_lt_top⟩
  have hV : ∀ᶠ i in l, IsFiniteMeasure (V i) := by
    have hsum := tendsto_finsetSum Finset.univ fun a _ ↦ h a
    simp only [sum_measure_singleton, Finset.coe_univ] at hsum
    exact (hsum.eventually_lt_const (measure_lt_top U univ)).mono fun i hi ↦ ⟨hi⟩
  have hreal (a : ι) : Tendsto (fun i ↦ (V i).real {a}) l (𝓝 (U.real {a})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h a)
  -- the exponents, with the letters of mass zero under `U` removed
  set w : κ → ι → ℝ := fun i a ↦ if U.real {a} = 0 then 0 else (V i).real {a} with hw
  have hw' (a : ι) : Tendsto (fun i ↦ w i a) l (𝓝 (U.real {a})) := by
    by_cases ha : U.real {a} = 0
    · simp only [hw, ha, ite_true, tendsto_const_nhds]
    · simpa only [hw, ha, ite_false] using hreal a
  have hL := (ENNReal.continuous_log.tendsto _).comp
    (tendsto_maxRpowLikelihood hT (v := fun a ↦ U.real {a}) (fun a ↦ measureReal_nonneg)
      (fun a ha ↦ .of_forall fun i ↦ by simp [hw, ha]) hw')
  have hH : Tendsto (fun i ↦ -∑ a, Real.negMulLog ((V i).real {a})) l
      (𝓝 (-∑ a, Real.negMulLog (U.real {a}))) :=
    (tendsto_finsetSum _ fun a _ ↦ (Real.continuous_negMulLog.tendsto _).comp (hreal a)).neg
  have hlim := EReal.Tendsto.add ((continuous_coe_real_ereal.tendsto _).comp hH)
    ((continuous_neg.tendsto _).comp hL) (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  rw [← sub_eq_add_neg, ← klInf_eq_sub_log_maxRpowLikelihood U hT'] at hlim
  filter_upwards [hlim.eventually_const_lt hc, hV] with i hi _
  refine hi.trans_le ?_
  rw [klInf_eq_sub_log_maxRpowLikelihood _ hT', Function.comp_apply, Function.comp_apply,
    Function.comp_apply, ← sub_eq_add_neg]
  refine EReal.sub_le_sub le_rfl (ENNReal.log_le_log (maxRpowLikelihood_anti hT fun a ↦ ?_))
  by_cases ha : U.real {a} = 0
  · simp [hw, ha]
  · simp [hw, ha]

end ProbabilityTheory
