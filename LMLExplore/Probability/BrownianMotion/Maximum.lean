/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import LMLExplore.Probability.BrownianMotion.WienerMeasure
import LMLExplore.Probability.Process.PathLaw.Continuous

/-!
# The maximum of a Brownian motion has no atom

Let `B` be a real Brownian motion and `K` a compact set of times. If `K` is nonempty and does not
contain `0`, the law of the maximum of `B` over `K` is absolutely continuous with respect to the
Lebesgue measure. If `K` contains a time other than `0`, the law of the maximum of `|B|` over `K` is
absolutely continuous too: in particular, the maximum of `|B|` over `[0, t]`, `t > 0`, has no atom.

## Main statements

* `ProbabilityTheory.IsBrownianReal.map_iSup_absolutelyContinuous`: the maximum of `B`.
* `ProbabilityTheory.IsBrownianReal.map_iSup_abs_absolutelyContinuous`: the maximum of `|B|`.
* `ProbabilityTheory.IsBrownianReal.measure_iSup_abs_eq_eq_zero`: the maximum of `|B|` has no atom.

## Implementation notes

Let `s > 0` be the first time of `K`. By the Markov property at the time `s`, the maximum of `B`
over `K` is the sum of `B s` and of an independent variable, and the law of `B s` is absolutely
continuous. The maximum of `|B|` over `K` is attained at a positive time, so for some `n` it is the
maximum of `B` or of `-B` over the times of `K` that are at least `1 / (n + 1)`.

The absence of atoms is adapted from
`EValuesResearch/ForLMLExplore/Probability/BrownianMotion/ExitProbability.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has it for the times `[0, 1]`.
-/

public section

open MeasureTheory Set TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : Set ℝ≥0}

/-- For a Brownian motion `B`, the maximum of `|B|` over a compact set of times is almost everywhere
measurable. -/
lemma IsBrownianReal.aemeasurable_iSup_abs (hB : IsBrownianReal B P) (hK : IsCompact K) :
    AEMeasurable (fun ω ↦ ⨆ u : K, |B u ω|) P :=
  aemeasurable_iSup_of_isCompact (X := fun u ω ↦ |B u ω|)
    (fun u ↦ continuous_abs.measurable.comp_aemeasurable (hB.aemeasurable u))
    (hB.cont.mono fun _ hω ↦ hω.abs) hK

/-- The law of the maximum of a Brownian motion over a nonempty compact set of times that does not
contain `0` is absolutely continuous with respect to the Lebesgue measure. -/
theorem IsBrownianReal.map_iSup_absolutelyContinuous (hB : IsBrownianReal B P) (hK : IsCompact K)
    (hne : K.Nonempty) (h0 : 0 ∉ K) : P.map (fun ω ↦ ⨆ u : K, B u ω) ≪ volume := by
  obtain ⟨F, hF, hFB⟩ := hB.exists_hasLaw_wienerMeasure
  obtain ⟨s, hs, hsK⟩ := hK.exists_isLeast hne
  have hs0 : s ≠ 0 := ne_of_mem_of_not_mem hs h0
  -- the maximum is `R w' + w s`, for the maximum `R w'` of the path `w'` after the time `s`
  let K' : Set ℝ≥0 := (· - s) '' K
  have hK' : IsCompact K' := hK.image (by fun_prop)
  let R : C(ℝ≥0, ℝ) → ℝ := fun w ↦ sSup (w '' K')
  have hR : Measurable R :=
    (hK'.continuous_sSup (f := fun (w : C(ℝ≥0, ℝ)) u ↦ w u) (by fun_prop)).measurable
  let R' : C(ℝ≥0, ℝ) → ℝ := fun w ↦ R ⟨fun t ↦ w (s + t) - w s, by fun_prop⟩
  have hsum (w : C(ℝ≥0, ℝ)) : ⨆ u : K, w u = R' w + w s := by
    have h1 : (fun t ↦ w (s + t) - w s) '' K' = (· - w s) '' (w '' K) := by
      simp only [K', image_image]
      exact image_congr fun u hu ↦ by rw [add_tsub_cancel_of_le (hsK hu)]
    have h2 : R' w = sSup (w '' K) - w s := by
      simp only [R', R, ContinuousMap.coe_mk, h1]
      exact ((OrderIso.subRight (w s)).map_csSup' (hne.image w)
        (hK.bddAbove_image w.continuous.continuousOn)).symm
    rw [h2, sub_add_cancel, sSup_image']
  have hR' : AEMeasurable R' wienerMeasure :=
    hR.comp_aemeasurable (hasLaw_prodMk_shift_wienerMeasure s).aemeasurable.snd
  -- the two terms are independent
  have hind : IndepFun R' (fun w ↦ w s) wienerMeasure :=
    (indepFun_shift_wienerMeasure s).comp hR
      (measurable_pi_apply (⟨s, mem_Iic.2 le_rfl⟩ : Iic s))
  have hlaw : P.map (fun ω ↦ ⨆ u : K, B u ω) = wienerMeasure.map (R' + fun w ↦ w s) := by
    have hm : AEMeasurable (R' + fun w ↦ w s) (P.map F) := by
      rw [hF.map_eq]
      exact hR'.add (ContinuousMap.measurable_eval s).aemeasurable
    rw [← hF.map_eq, AEMeasurable.map_map_of_aemeasurable hm hF.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hFB] with ω hω
    rw [Function.comp_apply, Pi.add_apply, ← hsum]
    simp only [hω]
  rw [hlaw, hind.map_add_eq_map_conv_map₀ hR' (ContinuousMap.measurable_eval s).aemeasurable,
    (hasLaw_eval_wienerMeasure s).map_eq]
  exact Measure.conv_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 hs0)

/-- If the maximum of `|f|` over `K` is attained at a point of a subset `L`, it is the maximum of
`f` or of `-f` over `L`. -/
private lemma iSup_abs_eq_or {f : ℝ≥0 → ℝ} {L : Set ℝ≥0} (hL : L ⊆ K) {u : ℝ≥0} (hu : u ∈ L)
    (hmax : ∀ v ∈ K, |f v| ≤ |f u|) :
    ⨆ v : K, |f v| = ⨆ v : L, f v ∨ ⨆ v : K, |f v| = ⨆ v : L, -f v := by
  -- a function that is at most `|f u|` on a set, with equality at `u`, has the maximum `|f u|`
  have h {g : ℝ≥0 → ℝ} {S : Set ℝ≥0} (hg : ∀ v ∈ S, g v ≤ |f u|) (huS : u ∈ S)
      (hgu : |f u| = g u) : ⨆ v : S, g v = |f u| := by
    rw [← sSup_image' (f := g)]
    exact IsGreatest.csSup_eq ⟨⟨u, huS, hgu.symm⟩, forall_mem_image.2 hg⟩
  rw [h (g := fun v ↦ |f v|) hmax (hL hu) rfl]
  refine (abs_choice (f u)).imp (fun hfu ↦ (h (fun v hv ↦ ?_) hu hfu).symm)
    fun hfu ↦ (h (g := fun v ↦ -f v) (fun v hv ↦ ?_) hu hfu).symm
  · exact (le_abs_self _).trans (hmax v (hL hv))
  · exact (neg_le_abs _).trans (hmax v (hL hv))

/-- For a Brownian motion `B`, the law of the maximum of `|B|` over a compact set of times that
contains a time other than `0` is absolutely continuous with respect to the Lebesgue measure. -/
theorem IsBrownianReal.map_iSup_abs_absolutelyContinuous (hB : IsBrownianReal B P)
    (hK : IsCompact K) {t : ℝ≥0} (ht : t ∈ K) (ht0 : t ≠ 0) :
    P.map (fun ω ↦ ⨆ u : K, |B u ω|) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hB.aemeasurable_iSup_abs hK) hN]
  -- the maxima of `B` and of `-B` over the times of `K` that are at least `1 / (n + 1)`
  let L (n : ℕ) : Set ℝ≥0 := K ∩ Ici (1 / ((n : ℝ≥0) + 1))
  have hmax {A : ℝ≥0 → Ω → ℝ} (hA : IsBrownianReal A P) :
      ∀ᵐ ω ∂P, ∀ n, (L n).Nonempty → ⨆ u : L n, A u ω ∉ N := by
    refine ae_all_iff.2 fun n ↦ ?_
    rcases (L n).eq_empty_or_nonempty with h | h
    · simp [h]
    have hL : IsCompact (L n) := hK.inter_right isClosed_Ici
    have h0 : 0 ∉ L n := fun h0 ↦ (mem_Ici.1 h0.2).not_gt (by positivity)
    have h1 := hA.map_iSup_absolutelyContinuous hL h h0 hN0
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_iSup_of_isCompact hA.aemeasurable hA.cont hL) hN] at h1
    exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun ω hω _ ↦ hω
  have hBt : ∀ᵐ ω ∂P, B t ω ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) ht0
    exact ((hB.hasLaw_eval t).ae_iff
      (measurableSet_setOfPred.1 (measurableSet_singleton 0).compl)).2 (Measure.ae_ne _ 0)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, hBt, hmax hB, hmax hB.neg]
    with ω hω h0 hωt h1 h2 hmem
  -- the maximum of `|B|` is attained at a positive time
  obtain ⟨u, hu, -, hle⟩ := hK.exists_sSup_image_eq_and_ge ⟨t, ht⟩ hω.abs.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact ((abs_pos.2 hωt).trans_le (hle t ht)).ne' (by rw [h0, abs_zero])
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (pos_of_ne_zero hu0)
  have huL : u ∈ L n := ⟨hu, hn.le⟩
  rcases iSup_abs_eq_or inter_subset_left huL hle with h | h
  · rw [mem_preimage, h] at hmem
    exact h1 n ⟨u, huL⟩ hmem
  · rw [mem_preimage, h] at hmem
    exact h2 n ⟨u, huL⟩ (by simpa only [Pi.neg_apply] using hmem)

/-- **The maximum of `|B|` has no atom**, for a Brownian motion `B` and a compact set of times that
contains a time other than `0`, for example the interval `[0, 1]`. -/
theorem IsBrownianReal.measure_iSup_abs_eq_eq_zero (hB : IsBrownianReal B P)
    (hK : IsCompact K) {t : ℝ≥0} (ht : t ∈ K) (ht0 : t ≠ 0) (b : ℝ) :
    P {ω | ⨆ u : K, |B u ω| = b} = 0 := by
  have h := hB.map_iSup_abs_absolutelyContinuous hK ht ht0 (measure_singleton b)
  rwa [Measure.map_apply_of_aemeasurable (hB.aemeasurable_iSup_abs hK)
    (measurableSet_singleton b)] at h

end ProbabilityTheory
