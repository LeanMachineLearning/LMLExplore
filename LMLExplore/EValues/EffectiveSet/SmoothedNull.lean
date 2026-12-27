/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.ContinuousFamily
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.EffectiveSet.IncreasingNull
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Polish.Capacitability
import LMLExplore.MeasureTheory.Integral.EReal

/-!
# The null smoothed with a multiple of the alternative

Let `S` be a null and `Q` a probability measure. For `t ∈ (0, 1)`, the *smoothed null* consists of
the measures `(1 - t) • P + t • Q` for `P ∈ S`, and of `t • Q`. Its e-variables have mean at most
`1 / t` under `Q`. Its largest e-power is at most `log (1 / t)`, and at most that of `S` plus
`log (1 / (1 - t))`.

For the laws `p y` of a family that is continuous for the topology of weak convergence, with
parameters `y` in a compact metrizable space, the laws `(1 - t) • p y + t • Q` are all at least
`t • Q`. So the largest e-power of the smoothed null defines a Choquet capacity on the parameters,
and for an analytic set of parameters it is the infimum of the relative entropies from `Q` to the
measures `(1 - t) • R + t • Q`, for the mixtures `R` of the laws with a mixing law carried by a
compact subset. There is no assumption of domination on the laws `p y`.

## Main definitions

* `ProbabilityTheory.smoothedNull t Q S`: the smoothed null.

## Main statements

* `ProbabilityTheory.maxEPower_smoothedNull_le`, `ProbabilityTheory.maxEPower_smoothedNull_le_add`:
  the two upper bounds on the largest e-power.
* `ProbabilityTheory.isChoquetCapacity_toENNReal_sub_maxEPower_smoothedNull`: the capacity.
* `ProbabilityTheory.maxEPower_smoothedNull_image_eq_iInf_klIntegral`: analytic sets of parameters.

## Implementation notes

The code is adapted from `EValuesResearch/ForLMLExplore/EValues/EffectiveSet/SmoothedNull.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The capacity is here a case of the one of
`LMLExplore.EValues.EffectiveSet.ContinuousFamily`.

The measure `t • Q` only matters for an empty null `S`: otherwise it is smaller than another measure
of the smoothed null (`ProbabilityTheory.maxEPower_smoothedNull_of_nonempty`).

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory InformationTheory Set Filter Function TopologicalSpace
open MeasureTheory.ProbabilityMeasure (mixture toMeasure_mixture)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Basic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {t : ℝ≥0∞} {Q : Measure Ω} {S : Set (Measure Ω)}

/-- The **null smoothed** with a multiple of the alternative: the measures `(1 - t) • P + t • Q` for
`P ∈ S`, and the measure `t • Q`. -/
noncomputable def smoothedNull (t : ℝ≥0∞) (Q : Measure Ω) (S : Set (Measure Ω)) : Set (Measure Ω) :=
  insert (t • Q) ((fun P ↦ (1 - t) • P + t • Q) '' S)

/-- The definition of `smoothedNull`. -/
lemma smoothedNull_def (t : ℝ≥0∞) (Q : Measure Ω) (S : Set (Measure Ω)) :
    smoothedNull t Q S = insert (t • Q) ((fun P ↦ (1 - t) • P + t • Q) '' S) := (rfl)

/-- The smoothed null of the empty null is `{t • Q}`. -/
@[simp]
lemma smoothedNull_empty : smoothedNull t Q ∅ = {t • Q} := by simp [smoothedNull]

/-- The multiple `t • Q` of the alternative is in the smoothed null. -/
lemma smul_mem_smoothedNull : t • Q ∈ smoothedNull t Q S := mem_insert _ _

/-- The measures `(1 - t) • P + t • Q`, for `P ∈ S`, are in the smoothed null. -/
lemma smul_add_smul_mem_smoothedNull {P : Measure Ω} (hP : P ∈ S) :
    (1 - t) • P + t • Q ∈ smoothedNull t Q S := mem_insert_of_mem _ (mem_image_of_mem _ hP)

/-- The smoothed null increases with the null. -/
lemma smoothedNull_mono {T : Set (Measure Ω)} (h : S ⊆ T) :
    smoothedNull t Q S ⊆ smoothedNull t Q T := insert_subset_insert (image_mono h)

/-- The smoothed null of a union is the union of the smoothed nulls. -/
lemma smoothedNull_iUnion {ι : Type*} [Nonempty ι] (T : ι → Set (Measure Ω)) :
    smoothedNull t Q (⋃ i, T i) = ⋃ i, smoothedNull t Q (T i) := by
  simp only [smoothedNull, image_iUnion, insert_iUnion]

/-- All the measures of the smoothed null are at least `t • Q`. -/
lemma smul_le_of_mem_smoothedNull {R : Measure Ω} (hR : R ∈ smoothedNull t Q S) : t • Q ≤ R := by
  rcases hR with rfl | ⟨P, -, rfl⟩
  · exact le_rfl
  · exact Measure.le_add_left le_rfl

/-- The smoothed null of measures of mass at most one has this property too. -/
lemma measure_univ_le_one_of_mem_smoothedNull [IsProbabilityMeasure Q] (ht : t ≤ 1)
    (hS : ∀ P ∈ S, P univ ≤ 1) {R : Measure Ω} (hR : R ∈ smoothedNull t Q S) : R univ ≤ 1 := by
  rcases hR with rfl | ⟨P, hP, rfl⟩
  · simpa using ht
  · calc ((1 - t) • P + t • Q) univ = (1 - t) * P univ + t := by simp
      _ ≤ (1 - t) * 1 + t := by gcongr; exact hS P hP
      _ = 1 := by rw [mul_one, tsub_add_cancel_of_le ht]

/-- For a nonempty null, the measure `t • Q` can be removed from the smoothed null: the largest
e-power does not change. -/
lemma maxEPower_smoothedNull_of_nonempty (hS : S.Nonempty) :
    maxEPower Q (smoothedNull t Q S) = maxEPower Q ((fun P ↦ (1 - t) • P + t • Q) '' S) := by
  refine le_antisymm (maxEPower_anti (subset_insert _ _)) ?_
  rw [← maxEPower_effectiveSet Q ((fun P ↦ (1 - t) • P + t • Q) '' S)]
  refine maxEPower_anti (insert_subset ?_ subset_effectiveSet)
  obtain ⟨P, hP⟩ := hS
  exact mem_effectiveSet_of_le (subset_effectiveSet (mem_image_of_mem _ hP))
    (Measure.le_add_left le_rfl)

/-- For a nonempty family of measures `P i`, the largest e-power of the smoothed null is that of the
measures `(1 - t) • P i + t • Q`. -/
lemma maxEPower_smoothedNull_image {ι : Type*} {P R : ι → Measure Ω}
    (hR : ∀ i, R i = (1 - t) • P i + t • Q) {K : Set ι} (hK : K.Nonempty) :
    maxEPower Q (smoothedNull t Q (P '' K)) = maxEPower Q (R '' K) := by
  rw [maxEPower_smoothedNull_of_nonempty (hK.image _), image_image]
  simp only [hR]

/-- **The largest e-power of a smoothed null is at most `log (1 / t)`.** -/
theorem maxEPower_smoothedNull_le [IsProbabilityMeasure Q] (ht : t ≤ 1) :
    maxEPower Q (smoothedNull t Q S) ≤ ENNReal.log t⁻¹ := by
  refine (maxEPower_anti (singleton_subset_iff.2 smul_mem_smoothedNull)).trans ?_
  rw [maxEPower_singleton (by simpa using ht),
    klIntegral_smul_right_self_eq_log_inv (ne_top_of_le_ne_top ENNReal.one_ne_top ht)]

/-- **Smoothing the null increases the largest e-power by at most `log (1 / (1 - t))`.** -/
theorem maxEPower_smoothedNull_le_add (Q : Measure Ω) [IsProbabilityMeasure Q] (ht : t < 1) :
    maxEPower Q (smoothedNull t Q S) ≤ maxEPower Q S + ENNReal.log (1 - t)⁻¹ := by
  have h1 : 1 - t ≠ 0 := (tsub_pos_of_lt ht).ne'
  have h2 : 1 - t ≠ ∞ := by finiteness
  refine maxEPower_le_iff.2 fun E hE ↦ ?_
  have hE' : IsEVar (fun ω ↦ (1 - t) * E ω) S := by
    refine ⟨hE.measurable.const_mul _, fun P hP ↦ ?_⟩
    have h := hE.lintegral_le_one (smul_add_smul_mem_smoothedNull (t := t) (Q := Q) hP)
    rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul] at h
    rw [lintegral_const_mul _ hE.measurable]
    exact le_self_add.trans h
  calc ∫ᵉ ω, ENNReal.log (E ω) ∂Q
      = ∫ᵉ ω, ENNReal.log ((1 - t)⁻¹ * ((1 - t) * E ω)) ∂Q := by
        simp_rw [← mul_assoc, ENNReal.inv_mul_cancel h1 h2, one_mul]
    _ = ∫ᵉ ω, ENNReal.log ((1 - t) * E ω) ∂Q + ENNReal.log (1 - t)⁻¹ :=
        eintegral_log_const_mul (ENNReal.inv_ne_zero.2 h2) (ENNReal.inv_ne_top.2 h1)
          hE'.measurable.aemeasurable
    _ ≤ _ := by gcongr; exact hE'.eintegral_log_le_maxEPower Q

end Basic

/-! ### The capacity of a continuous family of laws -/

/-- The laws `(1 - t) • p y + t • Q` form a weakly continuous family of probability measures. -/
private lemma exists_continuous_smul_add_smul {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] {p : Y → ProbabilityMeasure X} (hp : Continuous p)
    {t : ℝ≥0∞} (ht : t ≤ 1) (Q : Measure X) [IsProbabilityMeasure Q] :
    ∃ q : Y → ProbabilityMeasure X, Continuous q ∧
      ∀ y, (q y : Measure X) = (1 - t) • (p y : Measure X) + t • Q := by
  refine ⟨fun y ↦ ⟨(1 - t) • (p y : Measure X) + t • Q, ⟨by simp [tsub_add_cancel_of_le ht]⟩⟩,
    ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.2 fun f ↦ ?_, fun y ↦ rfl⟩
  have h := ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.1 hp f
  simp only [ProbabilityMeasure.coe_mk, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  exact ((ENNReal.continuous_const_mul (by finiteness)).comp h).add continuous_const

section Capacity

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [PseudoMetrizableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [MetrizableSpace Y] {p : Y → ProbabilityMeasure X} {t : ℝ≥0∞} {Q : Measure X}
  [IsProbabilityMeasure Q]

/-- **The largest e-power of a smoothed null as a Choquet capacity** [EVR26, Note 72, proof of
Theorem 3, Step 3]: for a weakly continuous family of laws `p y` with parameters in a compact
metrizable space, the opposite of the largest e-power of the smoothed null of the laws `p y`,
`y ∈ K`, shifted by a real `L`, is a Choquet capacity as a function of `K`. For `L ≥ log (1 / t)`,
the positive part changes nothing, by `maxEPower_smoothedNull_le`. -/
theorem isChoquetCapacity_toENNReal_sub_maxEPower_smoothedNull (hp : Continuous p) (ht : t ≤ 1)
    (ht0 : t ≠ 0) (L : ℝ) : TauCeti.IsChoquetCapacity fun K : Set Y ↦ ((L : EReal) -
      maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' K))).toENNReal := by
  have hanti : Antitone fun K : Set Y ↦
      maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' K)) :=
    fun _ _ h ↦ maxEPower_anti (smoothedNull_mono (image_mono h))
  refine TauCeti.isChoquetCapacity_toENNReal_sub hanti (fun A hA ↦ ?_) (fun K hK hKanti ↦ ?_) L
  · rw [image_iUnion, smoothedNull_iUnion]
    exact maxEPower_iUnion_eq_iInf_of_forall_smul_le
      (fun _ _ h ↦ smoothedNull_mono (image_mono (hA h))) ht0
      fun _ _ hP ↦ smul_le_of_mem_smoothedNull hP
  refine le_antisymm ?_ (iSup_le fun n ↦ hanti (iInter_subset K n))
  by_cases hne : ∃ n, K n = ∅
  · obtain ⟨n, hn⟩ := hne
    have h : ⋂ n, K n = K n :=
      (subset_empty_iff.1 ((iInter_subset K n).trans hn.subset)).trans hn.symm
    rw [h]
    exact le_iSup (fun n ↦ maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' K n))) n
  push Not at hne
  obtain ⟨q, hqc, hq⟩ := exists_continuous_smul_add_smul hp ht Q
  have hI : (⋂ n, K n).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun n ↦ hKanti n.le_succ) hne (hK 0) fun n ↦ (hK n).isClosed
  simp_rw [maxEPower_smoothedNull_image hq hI, maxEPower_smoothedNull_image hq (hne _)]
  exact (maxEPower_image_iInter_eq_iSup hqc hK hKanti).le

/-- **The largest e-power of the smoothed null of an analytic set of laws** [EVR26, Note 72, proof
of Theorem 3, Steps 1 to 3] is the infimum of the relative entropies from `Q` to the probability
measures `(1 - t) • R + t • Q`, where `R` is a mixture of the laws `p y` with a mixing law carried
by a compact subset of the nonempty analytic set `N` of parameters. -/
theorem maxEPower_smoothedNull_image_eq_iInf_klIntegral (hp : Continuous p) (ht : t ≤ 1)
    (ht0 : t ≠ 0) {N : Set Y} (hN : AnalyticSet N) (hNne : N.Nonempty) :
    maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' N)) =
      ⨅ π ∈ {π : ProbabilityMeasure Y | ∃ K ⊆ N, IsCompact K ∧ (π : Measure Y) Kᶜ = 0},
        klIntegral Q ((1 - t) • (mixture p hp π : Measure X) + t • Q) := by
  obtain ⟨q, hqc, hq⟩ := exists_continuous_smul_add_smul hp ht Q
  rw [maxEPower_smoothedNull_image hq hNne, maxEPower_image_eq_iInf_klIntegral_mixture hqc ht0
    (fun y ↦ hq y ▸ Measure.le_add_left le_rfl) hN]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ ?_
  congr 1
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hpm := hp.measurable_probabilityMeasure_toMeasure
  have hfm : Measurable fun y ↦ ∫⁻ x, f x ∂(p y : Measure X) :=
    (Measure.measurable_lintegral hf).comp hpm
  rw [toMeasure_mixture, toMeasure_mixture, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, Measure.lintegral_bind hpm.aemeasurable hf.aemeasurable,
    Measure.lintegral_bind hqc.measurable_probabilityMeasure_toMeasure.aemeasurable hf.aemeasurable]
  simp_rw [hq, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hfm]
  simp

end Capacity

end ProbabilityTheory
