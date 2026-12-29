/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.ContinuousFamily
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.EffectiveSet.IncreasingNull
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Polish.Capacitability
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Convex
import LMLExplore.Order.CompleteLattice.Basic

/-!
# The null smoothed with a multiple of the alternative

Let `S` be a null and `Q` a probability measure. For `t ∈ (0, 1)`, the *smoothed null* consists of
the measures `(1 - t) • P + t • Q` for `P ∈ S`, and of `t • Q`. Its e-variables have mean at most
`1 / t` under `Q`. Its largest e-power is at most `log (1 / t)`, and at most that of `S` plus
`log (1 / (1 - t))`.

For the laws `p y` of a family that is continuous for the topology of weak convergence, with
parameters `y` in a compact metrizable space, or more generally in a compact Hausdorff space with
`HasOuterApproxClosed`, the laws `(1 - t) • p y + t • Q` are all at least `t • Q`. So the largest
e-power of the smoothed null defines a Choquet capacity on the parameters, and for a nonempty
analytic set of parameters it is the infimum of the relative entropies from `Q` to the measures
`(1 - t) • R + t • Q`, for the mixtures `R` of the laws with a mixing law carried by a compact
subset. There is no assumption of domination on the laws `p y`.

## Main definitions

* `ProbabilityTheory.smoothedNull t Q S`: the smoothed null.

## Main statements

* `ProbabilityTheory.maxEPower_smoothedNull_le`, `ProbabilityTheory.maxEPower_smoothedNull_le_add`:
  the two upper bounds on the largest e-power.
* `ProbabilityTheory.maxEPower_smoothedNull_image_iInter_eq_iSup`: decreasing sequences of compact
  sets of parameters.
* `ProbabilityTheory.isChoquetCapacity_toENNReal_sub_maxEPower_smoothedNull`: the capacity
  `K ↦ (L - maxEPower Q (smoothedNull t Q (p '' K)))⁺`.
* `ProbabilityTheory.maxEPower_smoothedNull_image_eq_iInf_klIntegral`: nonempty analytic sets of
  parameters.

## Implementation notes

The code is adapted from `EValuesResearch/ForLMLExplore/EValues/EffectiveSet/SmoothedNull.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The capacity is proved from the continuity
results of `LMLExplore.EValues.EffectiveSet.ContinuousFamily` and
`LMLExplore.EValues.EffectiveSet.IncreasingNull`. It is not a case of the capacity of
`ContinuousFamily`: they differ at the empty set of parameters, where the smoothed null still
contains `t • Q`.

The measure `t • Q` only matters for an empty null `S`: otherwise it is smaller than another measure
of the smoothed null (`ProbabilityTheory.maxEPower_smoothedNull_of_nonempty`).

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory InformationTheory Set Filter Function TopologicalSpace
open MeasureTheory.ProbabilityMeasure (mixture mixture_const mixture_convexComb convexComb
  toMeasure_convexComb)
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

/-- The measures of the smoothed null are `t • Q` and the `(1 - t) • P + t • Q` for `P ∈ S`. -/
lemma mem_smoothedNull_iff {R : Measure Ω} :
    R ∈ smoothedNull t Q S ↔ R = t • Q ∨ ∃ P ∈ S, (1 - t) • P + t • Q = R := by
  simp only [smoothedNull_def, mem_insert_iff, mem_image]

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

/-- The smoothed null of the union of a nonempty family of nulls is the union of their smoothed
nulls. -/
lemma smoothedNull_iUnion {ι : Sort*} [Nonempty ι] (T : ι → Set (Measure Ω)) :
    smoothedNull t Q (⋃ i, T i) = ⋃ i, smoothedNull t Q (T i) := by
  simp only [smoothedNull, image_iUnion, insert_iUnion]

/-- All the measures of the smoothed null are at least `t • Q`. -/
lemma smul_le_of_mem_smoothedNull {R : Measure Ω} (hR : R ∈ smoothedNull t Q S) : t • Q ≤ R := by
  rcases mem_smoothedNull_iff.1 hR with rfl | ⟨P, -, rfl⟩
  · exact le_rfl
  · exact Measure.le_add_left le_rfl

/-- The smoothed null of measures of mass at most one has this property too. -/
lemma measure_univ_le_one_of_mem_smoothedNull [IsProbabilityMeasure Q] (ht : t ≤ 1)
    (hS : ∀ P ∈ S, P univ ≤ 1) {R : Measure Ω} (hR : R ∈ smoothedNull t Q S) : R univ ≤ 1 := by
  rcases mem_smoothedNull_iff.1 hR with rfl | ⟨P, hP, rfl⟩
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

section Capacity

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [PseudoMetrizableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {p : Y → ProbabilityMeasure X} {t : ℝ≥0∞} {Q : Measure X} [IsProbabilityMeasure Q]

/-- **The largest e-power of the smoothed null is continuous along decreasing sequences of compact
sets of laws** [EVR26, Note 72, proof of Theorem 3, Step 1], for `t ≤ 1` and a weakly continuous
family of laws `p y`. If one of the sets is empty, both sides are the largest e-power of
`{t • Q}`. -/
theorem maxEPower_smoothedNull_image_iInter_eq_iSup [T2Space Y] [HasOuterApproxClosed Y]
    (hp : Continuous p) (ht : t ≤ 1) {K : ℕ → Set Y} (hK : ∀ n, IsCompact (K n))
    (hKanti : Antitone K) :
    maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' ⋂ n, K n)) =
      ⨆ n, maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' K n)) := by
  by_cases hne : ∃ n, K n = ∅
  · obtain ⟨n, hn⟩ := hne
    rw [← iInf_eq_iInter]
    exact Antitone.map_iInf_eq_iSup_of_eq_bot (f := fun K ↦
      maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' K)))
      (fun _ _ h ↦ maxEPower_anti (smoothedNull_mono (image_mono h)))
      (hn.trans bot_eq_empty.symm)
  push Not at hne
  have hI : (⋂ n, K n).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun n ↦ hKanti n.le_succ) hne (hK 0) fun n ↦ (hK n).isClosed
  simp_rw [maxEPower_smoothedNull_of_nonempty (hI.image _),
    maxEPower_smoothedNull_of_nonempty ((hne _).image _), image_image]
  have h1 : 1 - t + t = 1 := tsub_add_cancel_of_le ht
  have hq := hp.probabilityMeasure_convexComb h1 (continuous_const (y := Q.toProbabilityMeasure))
  simpa only [toMeasure_convexComb, Measure.coe_toProbabilityMeasure] using
    maxEPower_image_iInter_eq_iSup (Q := Q) hq hK hKanti

variable [CompactSpace Y] [T2Space Y] [HasOuterApproxClosed Y]

/-- **The largest e-power of a smoothed null as a Choquet capacity** [EVR26, Note 72, proof of
Theorem 3, Step 3]: for `0 < t ≤ 1`, every real `L` and a weakly continuous family of laws `p y`
with parameters in a compact Hausdorff space with `HasOuterApproxClosed`, for example a compact
metrizable space, `K ↦ (L - maxEPower Q (smoothedNull t Q (p '' K)))⁺` is a Choquet capacity on the
parameters. For `L ≥ log (1 / t)`, the positive part changes nothing, by
`maxEPower_smoothedNull_le`. -/
theorem isChoquetCapacity_toENNReal_sub_maxEPower_smoothedNull (hp : Continuous p) (ht : t ≤ 1)
    (ht0 : t ≠ 0) (L : ℝ) : TauCeti.IsChoquetCapacity fun K : Set Y ↦ ((L : EReal) -
      maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' K))).toENNReal := by
  refine TauCeti.isChoquetCapacity_toENNReal_sub
    (fun _ _ h ↦ maxEPower_anti (smoothedNull_mono (image_mono h))) (fun A hA ↦ ?_)
    (fun K hK hKanti ↦ maxEPower_smoothedNull_image_iInter_eq_iSup hp ht hK hKanti) L
  rw [image_iUnion, smoothedNull_iUnion]
  exact maxEPower_iUnion_eq_iInf_of_forall_smul_le
    (fun _ _ h ↦ smoothedNull_mono (image_mono (hA h))) ht0
    fun _ _ hP ↦ smul_le_of_mem_smoothedNull hP

/-- **The largest e-power of the smoothed null of an analytic set of laws** [EVR26, Note 72, proof
of Theorem 3, Steps 1 to 3] is the infimum of the relative entropies from `Q` to the probability
measures `(1 - t) • R + t • Q`, where `R` is a mixture of the laws `p y` with a mixing law carried
by a compact subset of the nonempty analytic set `N` of parameters, for `0 < t ≤ 1`. -/
theorem maxEPower_smoothedNull_image_eq_iInf_klIntegral (hp : Continuous p) (ht : t ≤ 1)
    (ht0 : t ≠ 0) {N : Set Y} (hN : AnalyticSet N) (hNne : N.Nonempty) :
    maxEPower Q (smoothedNull t Q ((fun y ↦ (p y : Measure X)) '' N)) =
      ⨅ π ∈ {π : ProbabilityMeasure Y | ∃ K ⊆ N, IsCompact K ∧ (π : Measure Y) Kᶜ = 0},
        klIntegral Q ((1 - t) •
          (mixture p hp.measurable_probabilityMeasure_toMeasure π : Measure X) + t • Q) := by
  rw [maxEPower_smoothedNull_of_nonempty (hNne.image _), image_image]
  have h1 : 1 - t + t = 1 := tsub_add_cancel_of_le ht
  have hq := hp.probabilityMeasure_convexComb h1 (continuous_const (y := Q.toProbabilityMeasure))
  simpa only [mixture_convexComb _ hp.measurable_probabilityMeasure_toMeasure measurable_const,
    mixture_const, toMeasure_convexComb, Measure.coe_toProbabilityMeasure] using
    maxEPower_image_eq_iInf_klIntegral_mixture (Q := Q) hq ht0
      (fun y ↦ by simpa using Measure.le_add_left le_rfl) hN

end Capacity

end ProbabilityTheory
