/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.InformationTheory.MaxLikelihood
public import LMLExplore.InformationTheory.MethodOfTypes
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import LMLExplore.Analysis.SpecialFunctions.Log.NegMulLog
import LMLExplore.Data.EReal.Operations
import LMLExplore.InformationTheory.KullbackLeibler.Finite
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Countable
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import TauCeti.Topology.Instances.EReal

/-!
# The smallest relative entropy to a set of laws on a finite alphabet

On a finite type `ι`, the relative entropy `klIntegral U P = ∫ log (dU/dP) dU` between finite
measures is minus the entropy of `U` minus the logarithm of the likelihood `∏ a, P {a} ^ U {a}`
(`ProbabilityTheory.klIntegral_eq_sub_log_prod`). So the smallest relative entropy from `U` to a set
`T` of finite measures is `klInf U T = - H(U) - log (⨆ P ∈ T, ∏ a, P {a} ^ U {a})`, with
`H(U) = ∑ a, negMulLog (U {a})` and with the largest likelihood `LMLExplore.maxRpowLikelihood` of
the masses of `U`.

If the members of `T` have mass at most one, the largest likelihood is antitone in the exponents,
and continuous along exponents that vanish eventually where their nonnegative limit vanishes.
Removing the letters that `U` does not charge only increases the likelihood, so `U ↦ klInf U T` is
lower semicontinuous, with no compactness of `T`. It is not continuous in general: with `T = {δ₀}`
and `U n = (1 - 1/n) δ₀ + (1/n) δ₁`, the value is `∞` for every `n ≥ 1` and `0` at the limit. It is
continuous along measures that eventually do not charge the letters that the limit does not charge,
such as the empirical measures of an i.i.d. sample almost surely.

If the members of `T` have mass at most `c < ∞`, the closure of `T` for the convergence of the
masses of the letters is at the same smallest relative entropy as `T`.

## Main statements

* `ProbabilityTheory.klInf_eq_sub_log_maxRpowLikelihood`: the smallest relative entropy to a set of
  finite measures on a finite type, through the largest likelihood.
* `ProbabilityTheory.natCast_mul_klInf_empiricalFiniteMeasure`: for the empirical distribution of a
  word of length `n ≥ 1`, `n` times the smallest relative entropy is the logarithm of the ratio of
  the maximum likelihood of the word to its largest likelihood under the set.
* `ProbabilityTheory.tendsto_klInf_of_tendsto_measure_singleton`: on a finite type, if the masses of
  the letters under `V i` tend to those under a finite measure `U` and eventually vanish where those
  under `U` vanish, then `klInf (V i) T` tends to `klInf U T`, for every set `T` of measures of mass
  at most one.
* `ProbabilityTheory.eventually_lt_klInf_of_tendsto_measure_singleton`: on a finite type, the
  smallest relative entropy to a set of measures of mass at most one is lower semicontinuous.
* `ProbabilityTheory.klInf_ne_top_of_finite`: on a finite type, the smallest relative entropy from a
  finite measure `U` to a set that contains a measure dominating `U` is not `⊤`.
* `ProbabilityTheory.klInf_pointwiseClosure_of_finite`: on a finite type, for a finite measure `U`
  and a set `T` of measures of mass at most `c < ∞`, `klInf U (pointwiseClosure T) = klInf U T`.

## Implementation notes

This file is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/MaxLikelihood.lean`,
`EValuesResearch/Results/ExplicitEProcesses/Basic.lean` and
`EValuesResearch/Results/SecondOrderRate/AlphabetLetters.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`. `ProbabilityTheory.klInf_ne_top_of_finite` is adapted from
`EValuesResearch/Results/Atlas/FinitePairs.lean` in the same repository at commit `d64e10e`.
-/

public section

open MeasureTheory InformationTheory Filter Set LMLExplore TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : Set (Measure ι)}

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

/-- **The likelihood ratio statistic of a set of laws on a finite alphabet**: for a word `x` of
length `n ≥ 1`, with `c a` occurrences of each letter `a` and empirical distribution `û`, and a set
`T` of finite measures, `n * klInf û T` is the logarithm of the maximum likelihood
`∏ a, (c a / n) ^ c a` of the word minus that of its largest likelihood `⨆ P ∈ T, ∏ a, P {a} ^ c a`
under `T`. -/
theorem natCast_mul_klInf_empiricalFiniteMeasure [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : n ≠ 0)
    (x : Fin n → ι) (hT : ∀ P ∈ T, IsFiniteMeasure P) :
    (n : EReal) * klInf (empiricalFiniteMeasure x : Measure ι) T =
      (Real.log (∏ a, ((typeCount x a : ℝ) / n) ^ typeCount x a) : EReal) -
        ENNReal.log (maxRpowLikelihood T fun a ↦ (typeCount x a : ℝ)) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hL : (fun a ↦ (typeCount x a : ℝ)) = fun a ↦ (n : ℝ) * (typeCount x a / n) := by
    ext a
    field_simp
  have hH := Real.log_prod_natCast_div_sum_pow_div Finset.univ (typeCount x) hn
  rw [sum_typeCount, Fintype.card_fin, div_self hn'.ne', Real.negMulLog_one, zero_sub,
    div_eq_iff hn'.ne'] at hH
  rw [klInf_eq_sub_log_maxRpowLikelihood _ hT, hH, hL, maxRpowLikelihood_const_mul _ _ hn',
    ENNReal.log_rpow,
    EReal.mul_sub_of_nonneg_of_ne_top (Nat.cast_nonneg' n) (EReal.natCast_ne_top n)]
  simp_rw [measureReal_empiricalFiniteMeasure_singleton]
  rw [mul_comm (-∑ a, _ : ℝ), EReal.coe_mul, EReal.coe_natCast]

/-- Let the masses of the letters under measures `V i`, and exponents `w i`, tend to the masses
under a finite measure `U`, the exponents of the letters that `U` does not charge being eventually
zero. Then `- H(V i) - log (⨆ P ∈ T, ∏ a, P {a} ^ w i a)` tends to `klInf U T`, for every set `T`
of measures of mass at most one. -/
private lemma tendsto_sub_log_maxRpowLikelihood [Fintype ι] (hT : ∀ P ∈ T, P univ ≤ 1)
    {κ : Type*} {l : Filter κ} {U : Measure ι} [IsFiniteMeasure U] {V : κ → Measure ι}
    (h : ∀ a, Tendsto (fun i ↦ V i {a}) l (𝓝 (U {a}))) {w : κ → ι → ℝ}
    (hw : ∀ a, Tendsto (fun i ↦ w i a) l (𝓝 (U.real {a})))
    (hw0 : ∀ a, U.real {a} = 0 → ∀ᶠ i in l, w i a = 0) :
    Tendsto (fun i ↦ ((-∑ a, Real.negMulLog ((V i).real {a}) : ℝ) : EReal) -
      ENNReal.log (maxRpowLikelihood T (w i))) l (𝓝 (klInf U T)) := by
  have hT' : ∀ P ∈ T, IsFiniteMeasure P := fun P hP ↦ ⟨(hT P hP).trans_lt ENNReal.one_lt_top⟩
  have hL := (ENNReal.continuous_log.tendsto _).comp
    (tendsto_maxRpowLikelihood hT (v := fun a ↦ U.real {a}) (fun a ↦ measureReal_nonneg) hw0 hw)
  have hH : Tendsto (fun i ↦ -∑ a, Real.negMulLog ((V i).real {a})) l
      (𝓝 (-∑ a, Real.negMulLog (U.real {a}))) :=
    (tendsto_finsetSum _ fun a _ ↦ (Real.continuous_negMulLog.tendsto _).comp
      (tendsto_measureReal_of_tendsto_measure (measure_ne_top _ _) (h a))).neg
  rw [klInf_eq_sub_log_maxRpowLikelihood U hT']
  exact EReal.Tendsto.add ((continuous_coe_real_ereal.tendsto _).comp hH)
    ((continuous_neg.tendsto _).comp hL) (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- **Continuity of the smallest relative entropy** on a finite alphabet, to any set `T` of measures
of mass at most one, along measures that eventually do not charge the letters that the limit does
not charge: if the masses of the letters under `V i` tend to those under a finite measure `U`, and
if `V i {a} = 0` eventually for every letter `a` with `U {a} = 0`, then `klInf (V i) T` tends to
`klInf U T`, which may be infinite. -/
theorem tendsto_klInf_of_tendsto_measure_singleton [Finite ι] (hT : ∀ P ∈ T, P univ ≤ 1)
    {κ : Type*} {l : Filter κ} {U : Measure ι} [IsFiniteMeasure U] {V : κ → Measure ι}
    (h : ∀ a, Tendsto (fun i ↦ V i {a}) l (𝓝 (U {a})))
    (h0 : ∀ a, U {a} = 0 → ∀ᶠ i in l, V i {a} = 0) :
    Tendsto (fun i ↦ klInf (V i) T) l (𝓝 (klInf U T)) := by
  have := Fintype.ofFinite ι
  have hT' : ∀ P ∈ T, IsFiniteMeasure P := fun P hP ↦ ⟨(hT P hP).trans_lt ENNReal.one_lt_top⟩
  have hV : ∀ᶠ i in l, IsFiniteMeasure (V i) :=
    eventually_isFiniteMeasure_of_tendsto_measure_univ
      (tendsto_measure_of_tendsto_measure_singleton h univ)
  refine (tendsto_sub_log_maxRpowLikelihood hT h (w := fun i a ↦ (V i).real {a})
    (fun a ↦ tendsto_measureReal_of_tendsto_measure (measure_ne_top _ _) (h a))
    fun a ha ↦ ?_).congr' ?_
  · filter_upwards [h0 a ((measureReal_eq_zero_iff).1 ha)] with i hi
    simp [measureReal_def, hi]
  · filter_upwards [hV] with i _
    rw [klInf_eq_sub_log_maxRpowLikelihood _ hT']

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
  have hV : ∀ᶠ i in l, IsFiniteMeasure (V i) :=
    eventually_isFiniteMeasure_of_tendsto_measure_univ
      (tendsto_measure_of_tendsto_measure_singleton h univ)
  -- the exponents, with the letters of mass zero under `U` removed
  set w : κ → ι → ℝ := fun i a ↦ if U.real {a} = 0 then 0 else (V i).real {a} with hw
  have hw' (a : ι) : Tendsto (fun i ↦ w i a) l (𝓝 (U.real {a})) := by
    by_cases ha : U.real {a} = 0
    · simp only [hw, ha, ite_true, tendsto_const_nhds]
    · simpa only [hw, ha, ite_false] using
        tendsto_measureReal_of_tendsto_measure (measure_ne_top _ _) (h a)
  have hlim := tendsto_sub_log_maxRpowLikelihood hT h hw'
    fun a ha ↦ .of_forall fun i ↦ by simp [hw, ha]
  filter_upwards [hlim.eventually_const_lt hc, hV] with i hi _
  refine hi.trans_le ?_
  rw [klInf_eq_sub_log_maxRpowLikelihood _ hT']
  refine EReal.sub_le_sub le_rfl (ENNReal.log_le_log (maxRpowLikelihood_anti hT fun a ↦ ?_))
  by_cases ha : U.real {a} = 0
  · simp [hw, ha]
  · simp [hw, ha]

/-- On a finite type with measurable singletons, the smallest relative entropy from a finite measure
`U` to a set of measures that contains some `P` with `U ≪ P` is not `⊤`. -/
theorem klInf_ne_top_of_finite [Finite ι] {U P : Measure ι} [IsFiniteMeasure U] (hP : P ∈ T)
    (hUP : U ≪ P) : klInf U T ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (klInf_le_klIntegral hP)
  rw [klIntegral_of_ac_of_integrable hUP .of_finite]
  exact EReal.coe_ne_top _

/-- **On a finite alphabet, the closure of a set of laws is at the same relative entropy.** On a
finite type with measurable singletons, let `U` be a finite measure and `T` a set of measures of
mass at most `c < ∞`. Then `klInf U (pointwiseClosure T) = klInf U T`. On an infinite type,
`klInf U (pointwiseClosure T)` may be smaller. -/
theorem klInf_pointwiseClosure_of_finite [Finite ι] {U : Measure ι} [IsFiniteMeasure U] {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hT : ∀ P ∈ T, P univ ≤ c) : klInf U (pointwiseClosure T) = klInf U T := by
  refine le_antisymm (klInf_anti subset_pointwiseClosure) (le_klInf_iff.2 fun R hR ↦ ?_)
  have := isFiniteMeasure_of_mem_pointwiseClosure hT hc hR
  obtain ⟨P, hP, hlim⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  exact ge_of_tendsto' (tendsto_klIntegral_of_tendsto_measure_singleton
    (fun _ ↦ tendsto_const_nhds) hlim fun _ hx _ ↦ .of_forall fun _ ↦ hx)
    fun k ↦ klInf_le_klIntegral (hP k)

end ProbabilityTheory
