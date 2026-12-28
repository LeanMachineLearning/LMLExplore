/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Mixture
public import TauCeti.MeasureTheory.Constructions.Polish.Capacitability
import LMLExplore.Data.Set.Lattice.Order
import LMLExplore.EValues.EffectiveSet.IncreasingNull
import LMLExplore.EValues.KLInf.ConvexHull
import LMLExplore.MeasureTheory.Constructions.Polish.Capacitability
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Basic
import LMLExplore.MeasureTheory.Measure.Prokhorov
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The largest e-power of a continuous family of laws

Let `p : Y → ProbabilityMeasure X` be a family of laws on a pseudo-metrizable space `X`, continuous
for the topology of weak convergence, with parameters in a metrizable space `Y`, and let `Q` be a
probability measure on `X`. This file studies the largest e-power `maxEPower Q (p '' K)` as a
function of the set `K ⊆ Y` of the parameters.

* For a nonempty compact `K`, it is the smallest relative entropy from `Q` to the mixtures of the
  `p y` with a mixing law carried by `K`, and it is attained.
* So it is continuous along decreasing sequences of compact sets.
* If all the laws `p y` are at least `c • Q` for some `c > 0`, it is continuous along increasing
  sequences of sets, compact or not (`ProbabilityTheory.maxEPower_image_iUnion_eq_iInf`).

In the last case, if `Y` is compact, the opposite of the largest e-power is a Choquet capacity, and
by Choquet's theorem the largest e-power of an analytic set `N` of parameters is the infimum of
those of the compact subsets of `N`. So it is the infimum of the relative entropies from `Q` to the
mixtures with a mixing law carried by a compact subset of `N`. The laws `p y` need not be dominated
by a common measure.

## Main statements

* `ProbabilityTheory.exists_klIntegral_mixture_eq_maxEPower`: the mixture that attains the largest
  e-power for a compact set of parameters.
* `ProbabilityTheory.maxEPower_image_iInter_eq_iSup`: decreasing sequences of compact sets.
* `ProbabilityTheory.isChoquetCapacity_toENNReal_sub_maxEPower_image`: the capacity
  `K ↦ (L - maxEPower Q (p '' K))⁺`.
* `ProbabilityTheory.exists_isCompact_subset_maxEPower_image_lt`,
  `ProbabilityTheory.maxEPower_image_eq_iInf_klIntegral_mixture`: analytic sets of parameters.

## Implementation notes

The proofs are adapted from `EValuesResearch/ForLMLExplore/EValues/EffectiveSet/SmoothedNull.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`, where they are written for the null smoothed
with a multiple of `Q` (`LMLExplore.EValues.EffectiveSet.SmoothedNull`). They only need the lower
bound `c • Q ≤ p y`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory InformationTheory Set Filter Function TopologicalSpace
open MeasureTheory.ProbabilityMeasure (mixture toMeasure_mixture lintegral_mixture
  mixture_diracProba continuous_mixture convexComb toMeasure_convexComb)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] {p : Y → ProbabilityMeasure X} {Q : Measure X} [IsProbabilityMeasure Q]

section Mixtures

variable [HasOuterApproxClosed X] [BorelSpace X] [OpensMeasurableSpace Y]

/-- The largest e-power of the laws `p y` for `y ∈ K` is at most the relative entropy from `Q` to a
mixture of them. -/
lemma maxEPower_image_le_klIntegral_mixture (hp : Continuous p) {K : Set Y}
    {π : ProbabilityMeasure Y} (hπ : (π : Measure Y) Kᶜ = 0) :
    maxEPower Q ((fun y ↦ (p y : Measure X)) '' K) ≤ klIntegral Q (mixture p hp π : Measure X) := by
  let κ : Kernel Y X := ⟨fun y ↦ p y, hp.measurable_probabilityMeasure_toMeasure⟩
  rw [maxEPower_eq_klInf_effectiveSet (forall_mem_image.2 fun y _ ↦ prob_le_one),
    toMeasure_mixture]
  exact klInf_le_klIntegral (comp_mem_effectiveSet_image (κ := κ) prob_le_one hπ)

end Mixtures

variable [PseudoMetrizableSpace X] [BorelSpace X] [BorelSpace Y]

/-- The relative entropy from `Q` to the mixture of a weakly continuous family of laws is a lower
semicontinuous function of the mixing law. -/
lemma lowerSemicontinuous_klIntegral_mixture (hp : Continuous p) :
    LowerSemicontinuous fun π ↦ klIntegral Q (mixture p hp π : Measure X) := by
  have h (π : ProbabilityMeasure Y) : klIntegral Q (mixture p hp π : Measure X) =
      klDiv Q (mixture p hp π : Measure X) := klIntegral_eq_klDiv (by simp [-toMeasure_mixture])
  simp_rw [h]
  let Q' : ProbabilityMeasure X := ⟨Q, inferInstance⟩
  exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
    (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      ((continuous_const (y := Q')).prodMk (continuous_mixture hp)))
    fun _ _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2

/-- **The largest e-power of a compact set of laws** [EVR26, Note 72, proof of Theorem 3, Step 1].
For a nonempty compact set `K` of parameters, the largest e-power of the laws `p y`, `y ∈ K`, is the
relative entropy from `Q` to a mixture of them, which is then the smallest one by
`maxEPower_image_le_klIntegral_mixture`. -/
theorem exists_klIntegral_mixture_eq_maxEPower [T2Space Y] (hp : Continuous p) {K : Set Y}
    (hK : IsCompact K) (hKne : K.Nonempty) : ∃ π : ProbabilityMeasure Y, (π : Measure Y) Kᶜ = 0 ∧
      klIntegral Q (mixture p hp π : Measure X) =
        maxEPower Q ((fun y ↦ (p y : Measure X)) '' K) := by
  have hAcomp : IsCompact {π : ProbabilityMeasure Y | (π : Measure Y) Kᶜ = 0} := by
    simpa only [ae_iff, ← compl_def] using ProbabilityMeasure.isCompact_setOfPred_ae_mem hK
  have hdirac {y : Y} (hy : y ∈ K) : (diracProba y : Measure Y) Kᶜ = 0 := by
    simp [diracProba_toMeasure_apply' y hK.isClosed.measurableSet.compl, hy]
  -- the mixtures form a convex and compact set `T`
  set T : Set (Measure X) :=
    (fun π ↦ (mixture p hp π : Measure X)) '' {π | (π : Measure Y) Kᶜ = 0} with hT
  have hTprob : ∀ R ∈ T, IsProbabilityMeasure R := forall_mem_image.2 fun _ _ ↦ inferInstance
  have hTconv : Convex ℝ≥0∞ T := by
    rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b - - hab
    refine ⟨convexComb hab π₁ π₂, by simp_all, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
    simp only [lintegral_mixture hp _ hf, toMeasure_convexComb, lintegral_add_measure,
      lintegral_smul_measure]
  have hTcomp : IsCompact {P : ProbabilityMeasure X | (P : Measure X) ∈ T} := by
    convert hAcomp.image (continuous_mixture hp) using 1
    ext P
    simp only [hT, mem_image, mem_ofPred_eq, ProbabilityMeasure.toMeasure_injective.eq_iff]
  -- a mixture of minimal relative entropy
  obtain ⟨y₀, hy₀⟩ := hKne
  obtain ⟨π, hπ, hmin⟩ := ((lowerSemicontinuous_klIntegral_mixture (Q := Q)
    hp).lowerSemicontinuousOn _).exists_isMinOn ⟨diracProba y₀, hdirac hy₀⟩ hAcomp
  refine ⟨π, hπ, le_antisymm ?_ (maxEPower_image_le_klIntegral_mixture hp hπ)⟩
  calc klIntegral Q (mixture p hp π : Measure X) ≤ klInf Q T :=
        le_klInf_iff.2 (forall_mem_image.2 fun _ hW ↦ hmin hW)
    _ = maxEPower Q T := (maxEPower_eq_klInf_of_isCompact hTprob hTconv hTcomp).symm
    _ ≤ maxEPower Q ((fun y ↦ (p y : Measure X)) '' K) := maxEPower_anti <|
        image_subset_iff.2 fun y hy ↦ ⟨diracProba y, hdirac hy,
          congrArg ProbabilityMeasure.toMeasure (mixture_diracProba hp y)⟩

/-- **The largest e-power is continuous along decreasing sequences of compact sets of laws**
[EVR26, Note 72, proof of Theorem 3, Step 1]. If one of them is empty, both sides are infinite. -/
theorem maxEPower_image_iInter_eq_iSup [T2Space Y] [HasOuterApproxClosed Y] (hp : Continuous p)
    {K : ℕ → Set Y} (hK : ∀ n, IsCompact (K n)) (hKanti : Antitone K) :
    maxEPower Q ((fun y ↦ (p y : Measure X)) '' ⋂ n, K n) =
      ⨆ n, maxEPower Q ((fun y ↦ (p y : Measure X)) '' K n) := by
  have hanti : Antitone fun K : Set Y ↦ maxEPower Q ((fun y ↦ (p y : Measure X)) '' K) :=
    fun _ _ h ↦ maxEPower_anti (image_mono h)
  by_cases hne : ∃ n, K n = ∅
  · obtain ⟨n, hn⟩ := hne
    exact hanti.map_iInter_eq_iSup_of_eq_empty hn
  push Not at hne
  refine le_antisymm ?_ (iSup_le fun n ↦ hanti (iInter_subset K n))
  set s := ⨆ n, maxEPower Q ((fun y ↦ (p y : Measure X)) '' K n) with hs
  -- the mixing laws on `K n` with relative entropy at most `s`: a decreasing sequence of compacts
  let C : ℕ → Set (ProbabilityMeasure Y) := fun n ↦
    {π | (π : Measure Y) (K n)ᶜ = 0} ∩ {π | klIntegral Q (mixture p hp π : Measure X) ≤ s}
  have hCcomp (n : ℕ) : IsCompact (C n) := by
    refine .inter_right ?_ ((lowerSemicontinuous_klIntegral_mixture hp).isClosed_preimage _)
    simpa only [ae_iff, ← compl_def] using ProbabilityMeasure.isCompact_setOfPred_ae_mem (hK n)
  have hCne (n : ℕ) : (C n).Nonempty := by
    obtain ⟨π, hπ, hπs⟩ := exists_klIntegral_mixture_eq_maxEPower (Q := Q) hp (hK n) (hne n)
    exact ⟨π, hπ, hπs.trans_le
      (le_iSup (fun n ↦ maxEPower Q ((fun y ↦ (p y : Measure X)) '' K n)) n)⟩
  obtain ⟨π, hπ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n π hπ ↦ ⟨measure_mono_null (compl_subset_compl.2 (hKanti n.le_succ)) hπ.1, hπ.2⟩) hCne
    (hCcomp 0) fun n ↦ (hCcomp n).isClosed
  rw [mem_iInter] at hπ
  refine (maxEPower_image_le_klIntegral_mixture (π := π) hp ?_).trans (hπ 0).2
  rw [compl_iInter]
  exact measure_iUnion_null fun n ↦ (hπ n).1

section Capacity

variable [CompactSpace Y] [MetrizableSpace Y] {c : ℝ≥0∞}

/-- **The largest e-power of a continuous family of laws as a Choquet capacity**
[EVR26, Note 72, proof of Theorem 3, Step 3]. If all the laws `p y` are at least `c • Q` for some
`c > 0`, then `K ↦ (L - maxEPower Q (p '' K))⁺` is a Choquet capacity on the parameters, for every
real `L`. -/
theorem isChoquetCapacity_toENNReal_sub_maxEPower_image (hp : Continuous p) (hc : c ≠ 0)
    (hcQ : ∀ y, c • Q ≤ p y) (L : ℝ) : TauCeti.IsChoquetCapacity fun K : Set Y ↦
      ((L : EReal) - maxEPower Q ((fun y ↦ (p y : Measure X)) '' K)).toENNReal :=
  TauCeti.isChoquetCapacity_toENNReal_sub (fun _ _ h ↦ maxEPower_anti (image_mono h))
    (fun _ hA ↦ maxEPower_image_iUnion_eq_iInf hc hcQ hA)
    (fun _ hK hKanti ↦ maxEPower_image_iInter_eq_iSup hp hK hKanti) L

/-- **Analytic sets of laws are approximated by compact sets** [EVR26, Note 72, proof of Theorem 3,
Steps 1 to 3]. Suppose that all the laws `p y` are at least `c • Q` for some `c > 0`. If the largest
e-power of the laws `p y`, for `y` in an analytic set `N`, is less than `r`, so is that of the laws
`p y` for `y` in some compact subset of `N`. -/
theorem exists_isCompact_subset_maxEPower_image_lt (hp : Continuous p) (hc : c ≠ 0)
    (hcQ : ∀ y, c • Q ≤ p y) {N : Set Y} (hN : AnalyticSet N) {r : EReal}
    (hr : maxEPower Q ((fun y ↦ (p y : Measure X)) '' N) < r) :
    ∃ K ⊆ N, IsCompact K ∧ maxEPower Q ((fun y ↦ (p y : Measure X)) '' K) < r :=
  TauCeti.exists_isCompact_subset_lt_of_antitone
    (v := fun K ↦ maxEPower Q ((fun y ↦ (p y : Measure X)) '' K))
    (fun _ _ h ↦ maxEPower_anti (image_mono h))
    (fun _ hA ↦ maxEPower_image_iUnion_eq_iInf hc hcQ hA)
    (fun _ hK hKanti ↦ maxEPower_image_iInter_eq_iSup hp hK hKanti) hN hr

/-- **The largest e-power of an analytic set of laws is the infimum of the relative entropies to
their mixtures**, for laws that are all at least `c • Q` for some `c > 0`. The mixtures are those
with a mixing law carried by a compact subset of the analytic set. -/
theorem maxEPower_image_eq_iInf_klIntegral_mixture (hp : Continuous p) (hc : c ≠ 0)
    (hcQ : ∀ y, c • Q ≤ p y) {N : Set Y} (hN : AnalyticSet N) :
    maxEPower Q ((fun y ↦ (p y : Measure X)) '' N) =
      ⨅ π ∈ {π : ProbabilityMeasure Y | ∃ K ⊆ N, IsCompact K ∧ (π : Measure Y) Kᶜ = 0},
        klIntegral Q (mixture p hp π : Measure X) := by
  refine le_antisymm (le_iInf₂ ?_) (le_of_forall_gt fun r hr ↦ ?_)
  · rintro π ⟨K, hKN, -, hπ⟩
    exact maxEPower_image_le_klIntegral_mixture hp
      (measure_mono_null (compl_subset_compl.2 hKN) hπ)
  · obtain ⟨K, hKN, hK, hKr⟩ := exists_isCompact_subset_maxEPower_image_lt hp hc hcQ hN hr
    have hKne : K.Nonempty := by
      by_contra! h
      simp [h] at hKr
    obtain ⟨π, hπ, hπK⟩ := exists_klIntegral_mixture_eq_maxEPower (Q := Q) hp hK hKne
    exact (iInf₂_le π ⟨K, hKN, hK, hπ⟩).trans_lt (hπK.trans_lt hKr)

end Capacity

end ProbabilityTheory
