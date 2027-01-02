/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.MeasureTheory.Measure.SigmaConvex
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.EffectiveSet.CountableMixture
import LMLExplore.EValues.EffectiveSet.SmoothedNull
import LMLExplore.EValues.KLInf.Map
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.StandardBorel
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Topology.Instances.EReal

/-!
# The largest e-power of a measurable family of laws

Let `κ : Kernel Θ 𝓧` be a Markov kernel, with `Θ` a standard Borel space and the σ-algebra of `𝓧`
countably generated. For every probability measure `Q`, the largest e-power of the null `range κ`
under `Q` is the infimum of the relative entropy from `Q` to the mixtures `κ ∘ₘ W`, over the
probability measures `W` on `Θ`. There is no assumption of domination on the laws `κ θ`, in contrast
with `ProbabilityTheory.maxEPower_image_eq_iInf_klIntegral_comp`. The same holds for the null of the
laws of a measurable set of parameters, and for an analytic set of probability measures on a Polish
space, with the integral mixtures of its members.

## Main statements

* `ProbabilityTheory.maxEPower_image_eq_iInf_klIntegral_comp_of_standardBorelSpace`,
  `ProbabilityTheory.maxEPower_range_eq_iInf_klIntegral_comp`: **Bayes mixtures suffice, with no
  domination**, for the laws of a measurable set of parameters and for all the laws.
* `ProbabilityTheory.maxEPower_image_toMeasure_eq_iInf_klIntegral_bind`: an analytic set of
  probability measures on a second-countable pseudo-metrizable Borel space.
* `ProbabilityTheory.iInf_klIntegral_smul_comp_add_smul_le`: for `0 < t < 1`, the infimum of the
  relative entropy from `Q` to `(1 - t) • (κ ∘ₘ W) + t • Q` exceeds the largest e-power of the null
  `κ '' Θ₀` by at most `log (1 / (1 - t))`, over the priors `W` on the measurable set `Θ₀` under
  which countably many given measurable functions of the parameter, finite on `Θ₀`, are almost
  surely bounded.
* `ProbabilityTheory.maxEPower_eq_klInf_sigmaConvexHull_of_frequently_le`: for a null `S` of
  measures of mass at most one, and a set `𝒟` of measures of its effective null for which a bound of
  this form holds for values of `t` arbitrarily close to `0`, the largest e-power of `S` is the
  smallest relative entropy to the countable mixtures of members of `𝒟`.

## Implementation notes

The null is first smoothed with a multiple `t • Q` of the alternative
(`ProbabilityTheory.smoothedNull`), and the smoothing is then removed. For the first step, a
measurable map to the Cantor space generates the σ-algebra of `𝓧`, and the parameters form a Borel
subset of a compact metrizable space whose first coordinate is the image of the law `κ θ`. The
result on the analytic sets of parameters of a continuous family of laws
(`ProbabilityTheory.maxEPower_smoothedNull_image_eq_iInf_klIntegral`) gives priors carried by a
compact set of parameters, on which every other coordinate is bounded. Taking functions of the
parameter as coordinates keeps the mixtures in a null defined by integrability conditions
(`LMLExplore.EValues.ConstraintNull.Countable`).

"Analytic" cannot be dropped: see
`ProbabilityTheory.exists_maxEPower_eq_log_two_forall_mutuallySingular_bind`.

The code is adapted from `EValuesResearch/Results/InfiniteConstraints/Countable.lean` and
`EValuesResearch/ForLMLExplore/EValues/EffectiveSet/SmoothedNull.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open MeasureTheory.ProbabilityMeasure (toMeasure_mixture)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Removing the smoothing -/

section Limit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {S 𝒟 : Set (Measure Ω)}

/-- **The limit `t → 0` along a sequence** [EVR26, Note 72, proof of Theorem 3, Step 4]: let `R n`
be measures of mass at most one and `t n ≤ 1` tend to `0`. If the relative entropy from `Q` to
`(1 - t n) • R n + t n • Q` is at most `c` for every `n`, then the largest e-power of the null
`{R n | n}` is at most `c`. -/
private lemma maxEPower_range_le_of_forall_klIntegral_le {R : ℕ → Measure Ω}
    (hR : ∀ n, R n univ ≤ 1) {t : ℕ → ℝ≥0∞} (ht : Tendsto t atTop (𝓝 0)) (ht1 : ∀ n, t n ≤ 1)
    {c : EReal} (h : ∀ n, klIntegral Q ((1 - t n) • R n + t n • Q) ≤ c) :
    maxEPower Q (range R) ≤ c := by
  refine maxEPower_le_iff.2 fun E hE ↦ eintegral_le_of_forall_min_le fun k ↦ ?_
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp k) with ha
  have hlim : Tendsto (fun n ↦ ((t n * a : ℝ≥0∞) : EReal) + c) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n ↦ t n * a) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ht (.inr ENNReal.ofReal_ne_top)
    simpa using EReal.Tendsto.add (EReal.tendsto_coe_ennreal.2 h1) (tendsto_const_nhds (x := c))
      (.inl EReal.zero_ne_top) (.inl EReal.zero_ne_bot)
  refine ge_of_tendsto' hlim fun n ↦ ?_
  -- `E`, cut above at `exp k`, has mean at most `1 + t n * exp k` under the smoothed measure
  set P := (1 - t n) • R n + t n • Q with hP
  have hP1 : P univ ≤ 1 := measure_univ_le_one_of_mem_smoothedNull (S := {R n}) (ht1 n)
    (by simpa using hR n) (smul_add_smul_mem_smoothedNull (mem_singleton _))
  have hmean : ∀ P' ∈ ({P} : Set (Measure Ω)), ∫⁻ ω, min (E ω) a ∂P' ≤ 1 + t n * a := by
    rintro _ rfl
    rw [hP, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    refine add_le_add (mul_le_one tsub_le_self ?_) ?_
    · exact (lintegral_mono fun ω ↦ min_le_left _ _).trans (hE.lintegral_le_one (mem_range_self n))
    · rw [smul_eq_mul]
      gcongr
      exact (lintegral_mono fun ω ↦ min_le_right _ _).trans (by simp)
  have hlog (ω : Ω) : min (ENNReal.log (E ω)) k = ENNReal.log (min (E ω) a) := by
    rw [ENNReal.log_monotone.map_min, ha, ENNReal.log_ofReal_exp]
    simp
  have htop : 1 + t n * a ≠ ∞ := by
    have := ne_top_of_le_ne_top ENNReal.one_ne_top (ht1 n)
    finiteness
  have hle := eintegral_log_le_log_add_maxEPower (Q := Q) (hE.measurable.min measurable_const)
    (by simp) htop hmean
  rw [maxEPower_singleton hP1] at hle
  simp only [hlog]
  exact hle.trans (add_le_add (ENNReal.log_one_add_le _) (h n))

/-- **Removing the smoothing** [EVR26, Note 72, proof of Theorem 3, Steps 4 and 5]. Let `S` be a
null of measures of mass at most one and `𝒟` a set of measures of its effective null. If, for values
of `t > 0` arbitrarily close to `0`, the infimum over `R ∈ 𝒟` of the relative entropy from `Q` to
`(1 - t) • R + t • Q` is at most `maxEPower Q S + log (1 / (1 - t))`, then the largest e-power of
`S` under `Q` is the smallest relative entropy from `Q` to the countable mixtures of members of
`𝒟`. -/
theorem maxEPower_eq_klInf_sigmaConvexHull_of_frequently_le (hS : ∀ P ∈ S, P univ ≤ 1)
    (h𝒟 : 𝒟 ⊆ effectiveSet S)
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ≥0∞), ⨅ R ∈ 𝒟, klIntegral Q ((1 - t) • R + t • Q) ≤
      maxEPower Q S + ENNReal.log (1 - t)⁻¹) :
    maxEPower Q S = klInf Q (sigmaConvexHull 𝒟) := by
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
  · rw [maxEPower_eq_klInf_effectiveSet hS]
    exact klInf_anti (isSigmaConvex_effectiveSet.sigmaConvexHull_subset h𝒟)
  obtain ⟨c', hc', hc'c⟩ := exists_between hc
  -- a sequence `t n → 0` and measures `R n` of `𝒟` that are almost optimal for the smoothed null
  have hlim : Tendsto (fun t : ℝ≥0∞ ↦ maxEPower Q S + ENNReal.log (1 - t)⁻¹) (𝓝[>] 0)
      (𝓝 (maxEPower Q S)) := by
    simpa using EReal.Tendsto.add (tendsto_const_nhds (x := maxEPower Q S))
      (ENNReal.tendsto_log_inv_one_sub_nhds_zero.mono_left nhdsWithin_le_nhds)
      (.inr EReal.zero_ne_bot) (.inr EReal.zero_ne_top)
  have hlt : ∀ᶠ t : ℝ≥0∞ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, htn⟩ := exists_seq_forall_of_frequently
    (h.and_eventually (hlt.and (hlim.eventually (gt_mem_nhds hc'))))
  have hR (n : ℕ) : ∃ R ∈ 𝒟, klIntegral Q ((1 - t n) • R + t n • Q) < c' := by
    simpa only [iInf_lt_iff, exists_prop] using (htn n).1.trans_lt (htn n).2.2
  choose R hR𝒟 hRc using hR
  have hR1 (n : ℕ) : R n univ ≤ 1 := by
    simpa using h𝒟 (hR𝒟 n) _ (isEVar_one hS)
  have hle : maxEPower Q (range R) ≤ c' := maxEPower_range_le_of_forall_klIntegral_le hR1
    (ht.mono_right nhdsWithin_le_nhds) (fun n ↦ (htn n).2.1.2.le) fun n ↦ (hRc n).le
  -- the null `{R n | n}` is dominated
  have (n : ℕ) : IsFiniteMeasure (R n) := ⟨(hR1 n).trans_lt ENNReal.one_lt_top⟩
  rw [maxEPower_eq_iInf_klIntegral_sigmaConvexHull (μ := (Measure.sum R).toFinite)
    (forall_mem_range.2 fun n ↦ (Measure.absolutelyContinuous_of_le (Measure.le_sum R n)).trans
      (absolutelyContinuous_toFinite _)) (forall_mem_range.2 hR1), ← klInf_def] at hle
  exact (klInf_anti (isSigmaConvex_sigmaConvexHull.sigmaConvexHull_subset
    ((range_subset_iff.2 hR𝒟).trans subset_sigmaConvexHull))).trans (hle.trans hc'c.le)

end Limit

/-! ### A measurable family of laws, smoothed with the alternative -/

section Kernel

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] {m𝓧 : MeasurableSpace 𝓧}
  [MeasurableSpace.CountablyGenerated 𝓧]

omit [StandardBorelSpace Θ] in
/-- A probability measure `π` carried by a subset `K` of `j '' Θ₀`, for a measurable embedding `j`,
is the image by `j` of a probability measure on `Θ` carried by the points of `Θ₀` sent to `K`. -/
private lemma exists_map_eq_of_measure_compl_eq_zero {Y : Type*} [MeasurableSpace Y] {j : Θ → Y}
    (hj : MeasurableEmbedding j) {K : Set Y} {Θ₀ : Set Θ} (hK : K ⊆ j '' Θ₀) {π : Measure Y}
    [IsProbabilityMeasure π] (hπ : π Kᶜ = 0) :
    ∃ W : Measure Θ, IsProbabilityMeasure W ∧ W.map j = π ∧ ∀ᵐ θ ∂W, θ ∈ Θ₀ ∧ j θ ∈ K := by
  have hπj : ∀ᵐ y ∂π, y ∈ range j := by
    filter_upwards [mem_ae_iff.2 hπ] with y hy using image_subset_range j Θ₀ (hK hy)
  have hmap : (π.comap j).map j = π := by
    rw [hj.map_comap, Measure.restrict_eq_self_of_ae_mem hπj]
  refine ⟨π.comap j, hj.isProbabilityMeasure_comap hπj, hmap, ?_⟩
  have h : ∀ᵐ y ∂(π.comap j).map j, y ∈ K := by
    rw [hmap]
    exact mem_ae_iff.2 hπ
  filter_upwards [ae_of_ae_map hj.measurable.aemeasurable h] with θ hθ
  exact ⟨hj.injective.mem_set_image.1 (hK hθ), hθ⟩

/-- **Almost optimal priors for the null smoothed with the alternative** [EVR26, Note 72, proof of
Theorem 3, Steps 1 to 3, and of Theorem 4]. Let `κ : Kernel Θ 𝓧` be a Markov kernel, with `Θ` a
standard Borel space and the σ-algebra of `𝓧` countably generated, let `Θ₀` be a measurable set of
parameters, `Q` a probability measure and `0 < t < 1`. Let `v i` be countably many measurable
functions of the parameter with values in `[0, ∞]`, finite on `Θ₀`. The infimum of the relative
entropy from `Q` to `(1 - t) • (κ ∘ₘ W) + t • Q`, over the priors `W` on `Θ₀` under which every
`v i` is almost surely bounded, is at most `maxEPower Q (κ '' Θ₀) + log (1 / (1 - t))`. -/
theorem iInf_klIntegral_smul_comp_add_smul_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {κ : Kernel Θ 𝓧} [IsMarkovKernel κ] {Θ₀ : Set Θ} (hΘ₀ : MeasurableSet Θ₀) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (ht : t < 1) {ι : Type*} [Countable ι] {v : ι → Θ → ℝ≥0∞}
    (hv : ∀ i, Measurable (v i)) (hv_top : ∀ i, ∀ θ ∈ Θ₀, v i θ ≠ ∞) :
    ⨅ W ∈ {W : Measure Θ | IsProbabilityMeasure W ∧ W Θ₀ᶜ = 0 ∧
        ∀ i, ∃ C : ℝ≥0, ∀ᵐ θ ∂W, v i θ ≤ C},
      klIntegral Q ((1 - t) • (κ ∘ₘ W) + t • Q) ≤
        maxEPower Q (κ '' Θ₀) + ENNReal.log (1 - t)⁻¹ := by
  rcases Θ₀.eq_empty_or_nonempty with rfl | hne
  · simp [ENNReal.inv_eq_zero]
  -- Step 1: the parameters form a Borel set of a compact metrizable space, on which the laws depend
  -- continuously on the parameter
  obtain ⟨C, hC, hCgen⟩ := ‹MeasurableSpace.CountablyGenerated 𝓧›.isCountablyGenerated
  obtain ⟨φ, hφm, hφ⟩ := hC.exists_measurable_comap_eq_generateFrom fun s hs ↦
    hCgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  rw [← hCgen] at hφ
  obtain ⟨ψ, hψm, hψ⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Θ
  let Y := ProbabilityMeasure (ℕ → Bool) × (ℕ → Bool) × (ι → ℝ≥0∞)
  let p : Y → ProbabilityMeasure (ℕ → Bool) := Prod.fst
  let j : Θ → Y := fun θ ↦ (⟨(κ θ).map φ, inferInstance⟩, ψ θ, fun i ↦ v i θ)
  have hjm : Measurable j := ((Measure.measurable_map φ hφm).comp κ.measurable).subtype_mk.prodMk
    (hψm.prodMk (measurable_pi_iff.2 hv))
  have : StandardBorelSpace Y := inferInstance
  have hj : MeasurableEmbedding j :=
    hjm.measurableEmbedding fun θ θ' h ↦ hψ (congrArg (fun y : Y ↦ y.2.1) h)
  have hp : Continuous p := continuous_fst
  have hpj (θ : Θ) : (p (j θ) : Measure (ℕ → Bool)) = (κ θ).map φ := rfl
  have himage : (fun y ↦ (p y : Measure (ℕ → Bool))) '' (j '' Θ₀) = mapNull φ (κ '' Θ₀) := by
    ext P
    simp [mapNull_def, hpj]
  -- Step 2: the largest e-power of the smoothed null, as an infimum over the priors carried by a
  -- compact set of parameters
  have hkey := (maxEPower_smoothedNull_image_eq_iInf_klIntegral (Q := Q.map φ) hp ht.le ht0
    (hΘ₀.analyticSet_image hjm) (hne.image j)).symm.le.trans
      (maxEPower_smoothedNull_le_add _ ht)
  rw [himage, maxEPower_map_of_le_comap Q _ hφm hφ.ge] at hkey
  refine le_trans (le_iInf₂ fun π ⟨K, hKj, hK, hπK⟩ ↦ ?_) hkey
  -- Step 3: the prior on the parameters
  obtain ⟨W, hW, hWj, hWK⟩ := exists_map_eq_of_measure_compl_eq_zero hj hKj hπK
  have hWv (i : ι) : ∃ C : ℝ≥0, ∀ᵐ θ ∂W, v i θ ≤ C := by
    -- the coordinate `i` of the points of the compact set `K` is bounded
    obtain ⟨θ₁, hθ₁⟩ := hWK.exists
    obtain ⟨_, hy₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hθ₁.2⟩ (f := fun y : Y ↦ y.2.2 i) (by fun_prop)
    obtain ⟨θ₀, hθ₀, rfl⟩ := hKj hy₀
    refine ⟨(v i θ₀).toNNReal, hWK.mono fun θ hθ ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (hv_top i θ₀ hθ₀)]
    exact hmax hθ.2
  refine (iInf₂_le W ⟨hW, mem_ae_iff.1 (hWK.mono fun θ hθ ↦ hθ.1), hWv⟩).trans_eq ?_
  have hmix : (κ ∘ₘ W).map φ = (π : Measure Y).bind fun y ↦ (p y : Measure (ℕ → Bool)) := by
    rw [← hWj, Measure.bind_map hjm.aemeasurable
      hp.measurable_probabilityMeasure_toMeasure.aemeasurable,
      Measure.map_bind κ.aemeasurable hφm.aemeasurable]
    simp only [hpj]
  have := (κ ∘ₘ W).smul_finite (c := 1 - t) (by simp)
  have := Q.smul_finite ht.ne_top
  rw [toMeasure_mixture, ← hmix, ← klIntegral_map_of_le_comap hφm hφ.ge,
    Measure.map_add _ _ hφm, Measure.map_smul, Measure.map_smul]
  all_goals exact hφm.aemeasurable

/-- **Bayes mixtures suffice for the largest e-power, with no domination** [EVR26, Note 72,
Theorem 3 and remark on families]. Let `κ : Kernel Θ 𝓧` be a Markov kernel, with `Θ` a standard
Borel space and the σ-algebra of `𝓧` countably generated, let `Θ₀` be a measurable set of parameters
and `Q` a probability measure. The largest e-power of the null `κ '' Θ₀` under `Q` is the infimum of
the relative entropy `klIntegral Q (κ ∘ₘ W)` over the priors `W` on `Θ₀`: the probability measures
with `W Θ₀ᶜ = 0`. -/
theorem maxEPower_image_eq_iInf_klIntegral_comp_of_standardBorelSpace (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {κ : Kernel Θ 𝓧} [IsMarkovKernel κ] {Θ₀ : Set Θ}
    (hΘ₀ : MeasurableSet Θ₀) :
    maxEPower Q (κ '' Θ₀) =
      ⨅ W ∈ {W : Measure Θ | IsProbabilityMeasure W ∧ W Θ₀ᶜ = 0}, klIntegral Q (κ ∘ₘ W) := by
  have hσ := (isSigmaConvex_setOf_isProbabilityMeasure_measure_eq_zero Θ₀ᶜ).image_comp κ
  rw [maxEPower_eq_klInf_sigmaConvexHull_of_frequently_le (Q := Q)
    (𝒟 := (fun W ↦ κ ∘ₘ W) '' {W : Measure Θ | IsProbabilityMeasure W ∧ W Θ₀ᶜ = 0})
    (forall_mem_image.2 fun θ _ ↦ prob_le_one) ?_ (Eventually.frequently ?_),
    hσ.sigmaConvexHull_eq, klInf_def, iInf_image]
  · rintro _ ⟨W, ⟨hW, hWΘ₀⟩, rfl⟩
    exact comp_mem_effectiveSet_image prob_le_one hWΘ₀
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine le_trans ?_ (iInf_klIntegral_smul_comp_add_smul_le Q hΘ₀ ht.1.ne' ht.2
      (v := (isEmptyElim : Empty → Θ → ℝ≥0∞)) isEmptyElim isEmptyElim)
    rw [iInf_image]
    exact biInf_mono fun W hW ↦ ⟨hW.1, hW.2.1⟩

/-- **The largest e-power of a measurable family of laws** [EVR26, Note 72, Theorem 3 and remark on
families]. Let `κ : Kernel Θ 𝓧` be a Markov kernel, with `Θ` a standard Borel space and the
σ-algebra of `𝓧` countably generated. For every probability measure `Q`, the largest e-power of the
null `range κ` under `Q` is the infimum of the relative entropy `klIntegral Q (κ ∘ₘ W)` over the
probability measures `W` on `Θ`. -/
theorem maxEPower_range_eq_iInf_klIntegral_comp (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] :
    maxEPower Q (range κ) =
      ⨅ W ∈ {W : Measure Θ | IsProbabilityMeasure W}, klIntegral Q (κ ∘ₘ W) := by
  rw [← image_univ, maxEPower_image_eq_iInf_klIntegral_comp_of_standardBorelSpace Q .univ]
  simp

end Kernel

/-! ### Analytic sets of laws -/

/-- **The largest e-power of an analytic set of laws** [EVR26, Note 72, Theorem 3]. Let `S` be an
analytic set of probability measures, for the topology of weak convergence, on a
second-countable pseudo-metrizable Borel space `X`, for example a Polish space. For every
probability measure `Q`, the largest e-power of the null `S` under `Q` is the infimum of the
relative entropy from `Q` to the integral mixtures `∫ P dπ(P)` of the members of `S`, over the
probability measures `π` on `ProbabilityMeasure X` with `π Sᶜ = 0`. -/
theorem maxEPower_image_toMeasure_eq_iInf_klIntegral_bind {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {S : Set (ProbabilityMeasure X)} (hS : AnalyticSet S) (Q : Measure X)
    [IsProbabilityMeasure Q] :
    maxEPower Q ((fun P : ProbabilityMeasure X ↦ (P : Measure X)) '' S) =
      ⨅ π ∈ {π : Measure (ProbabilityMeasure X) | IsProbabilityMeasure π ∧ π Sᶜ = 0},
        klIntegral Q (π.bind fun P ↦ (P : Measure X)) := by
  have hm : Measurable fun P : ProbabilityMeasure X ↦ (P : Measure X) := measurable_subtypeVal
  refine le_antisymm (le_iInf₂ fun π ⟨hπ, hπS⟩ ↦ ?_) ?_
  · rw [maxEPower_eq_klInf_effectiveSet (forall_mem_image.2 fun P _ ↦ prob_le_one)]
    exact klInf_le_klIntegral (comp_mem_effectiveSet_image (κ := ⟨_, hm⟩) prob_le_one hπS)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the set is the range of a continuous map on the Baire space
  obtain ⟨g, hg, rfl⟩ := hS.exists_continuous_range_eq hne
  have hgm : Measurable fun z ↦ (g z : Measure X) := hg.measurable_probabilityMeasure_toMeasure
  have : IsMarkovKernel (⟨_, hgm⟩ : Kernel (ℕ → ℕ) X) := ⟨fun z ↦ (g z).prop⟩
  have hrange : (fun P : ProbabilityMeasure X ↦ (P : Measure X)) '' range g =
      range (⟨_, hgm⟩ : Kernel (ℕ → ℕ) X) := (range_comp _ g).symm
  rw [hrange, maxEPower_range_eq_iInf_klIntegral_comp]
  refine le_iInf₂ fun W (hW : IsProbabilityMeasure W) ↦ ?_
  have hgW : AEMeasurable g W := hg.measurable.aemeasurable
  have hg0 : W.map g (range g)ᶜ = 0 := by
    rw [Measure.map_apply₀ hgW (hS.nullMeasurableSet _).compl]
    simp
  refine (iInf₂_le (W.map g) ⟨inferInstance, hg0⟩).trans_eq ?_
  rw [Measure.bind_map hgW hm.aemeasurable, Kernel.coe_mk]

end ProbabilityTheory
