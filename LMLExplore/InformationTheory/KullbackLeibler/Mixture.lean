/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import LMLExplore.EValues.Utility.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLFun
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The relative entropy to and from a mixture

The relative entropy from a probability measure `μ` to a mixture `ν' = c ν + (1 - c) ρ` of
probability measures, with `c > 0`, is at most `KL(μ ‖ ν) + log (1 / c)`, whatever `ρ` is. More
generally this holds, with `log (1 / c)` multiplied by the mass of `μ`, for finite measures such
that `c • ν ≤ ν'` and the mass of `ν'` is at most that of `ν`. The bound is the monotonicity of the
relative entropy in the reference measure, on which a multiplicative constant acts by its
logarithm.

So the relative entropy from `μ` to measures of the same mass that are eventually at least `c • μ`,
for every `c < 1`, tends to `0`. This is adapted from the last steps of the proof of
`cellRate_le_neg_log_of_forall_exists` of
`EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` (commit `6db2ef6`) in the paper
project `RemyDegenne/evalues_research`, which is for the laws of the cells of a finite partition.

For probability measures `μ` and `ν` with `ν` singular to `μ`, and `ε ≤ 1`, the relative entropy
from `μ` to the mixture `(1 - ε) ν + ε μ` is equal to `log (1 / ε)`: the density of `μ` with respect
to the mixture is `1 / ε` on a set that carries `μ` and that `ν` does not charge. The lower bound
uses Statlib's variational form of the relative entropy, the maximal expected logarithm of an
e-variable for the singleton null (`maxUtility_singleton_eq_klDiv`): `1 / ε` times the indicator of
that set is an e-variable for the mixture.

In the other direction, the relative entropy from the mixture `(1 - ε) ν + ε μ` to its component
`ν` is `o(ε)` as `ε → 0⁺` when `KL(μ ‖ ν)` is finite. With `r` the density of `μ` with respect to
`ν`, it is the integral of `klFun (1 - ε + ε r)`, which the convexity of `klFun` bounds by
`ε klFun r` and whose quotient by `ε` tends to `0` pointwise, so that dominated convergence
applies. This is the step of the
perturbation arguments that move a prior or a measure a little towards another: the divergence of
the perturbation does not contribute at first order.

## Main statements

* `InformationTheory.klDiv_le_klDiv_add_log_inv_mul_of_smul_le`: for `c • ν ≤ ν'` with `c ≠ 0` and
  `ν' univ ≤ ν univ`, `klDiv μ ν' ≤ klDiv μ ν + log (1 / c) * μ univ`.
* `InformationTheory.coe_klDiv_le_log_inv_of_smul_le`: for probability measures `c • μ ≤ ν`,
  `klDiv μ ν ≤ log (1 / c)`.
* `InformationTheory.tendsto_klDiv_nhds_zero_of_eventually_smul_le`: for a finite measure `μ`, if
  `νs i univ ≤ μ univ` eventually and `c • μ ≤ νs i` eventually for every `c < 1`, then
  `klDiv μ (νs i)` tends to `0`.
* `InformationTheory.klDiv_mixture_of_mutuallySingular`:
  `klDiv μ ((1 - ε) • ν + ε • μ) = log (1 / ε)` for `ν ⟂ₘ μ`.
* `InformationTheory.klDiv_mixture_eq_lintegral_klFun`: for `μ ≪ ν` and `ε ≤ 1`, the relative
  entropy from `(1 - ε) • ν + ε • μ` to `ν` is the integral of `klFun (1 - ε + ε dμ/dν)`.
* `InformationTheory.tendsto_klDiv_mixture_div`: for `klDiv μ ν ≠ ∞`,
  `klDiv ((1 - ε) • ν + ε • μ) ν / ε → 0` as `ε → 0⁺`.

## Implementation notes

`klDiv_mixture_of_mutuallySingular` and its proof are adapted from the helper
`klDiv_mixture_eq_log_inv` of `EValuesResearch/Results/RateVersusKL.lean` (commit `dd4072f`) in the
paper project `RemyDegenne/evalues_research` (same author), with its separating set replaced by the
hypothesis `ν ⟂ₘ μ`. `klDiv_le_klDiv_add_log_inv_mul_of_smul_le` is adapted from the helper
`klDiv_le_klDiv_add_log_of_smul_le` of `EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`)
in the same project, which is for probability measures on `ℝ`; the proof here uses the monotonicity
of `klIntegral` in its second argument instead of e-variables.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace InformationTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- **The relative entropy to a measure that dominates a multiple of another.** If the measure `ν'`
is at least `c • ν`, for `c ≠ 0`, and its mass is at most that of the finite measure `ν`, then
`klDiv μ ν' ≤ klDiv μ ν + log (1 / c) * μ univ` for every finite measure `μ`, with `0` instead of
`log (1 / c)` if it is negative. A mixture `ν' = c ν + (1 - c) ρ` of probability measures is an
example. -/
theorem klDiv_le_klDiv_add_log_inv_mul_of_smul_le {μ ν ν' : Measure 𝓧} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ≥0} (hc : c ≠ 0) (h : c • ν ≤ ν') (huniv : ν' Set.univ ≤ ν Set.univ) :
    klDiv μ ν' ≤ klDiv μ ν + ENNReal.ofReal (Real.log c⁻¹) * μ Set.univ := by
  have : IsFiniteMeasure ν' := ⟨huniv.trans_lt (measure_lt_top ν Set.univ)⟩
  have hmass : ν'.real Set.univ ≤ ν.real Set.univ :=
    ENNReal.toReal_mono (measure_ne_top ν Set.univ) huniv
  rw [ENNReal.smul_def] at h
  have hkl := (klIntegral_anti_right h).trans_eq <|
    klIntegral_smul_right (μ := μ) (ν := ν) (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul' measureReal_nonneg,
    ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add]
  calc (klDiv μ ν' : EReal)
  _ = klIntegral μ ν' + ν'.real Set.univ - μ.real Set.univ := coe_klDiv_eq_klIntegral_add_sub
  _ ≤ klIntegral μ ν - (Real.log c * μ.real Set.univ : ℝ) + ν.real Set.univ - μ.real Set.univ :=
    EReal.sub_le_sub (add_le_add hkl (EReal.coe_le_coe_iff.2 hmass)) le_rfl
  _ = klDiv μ ν + (Real.log c⁻¹ * μ.real Set.univ : ℝ) := by
    rw [coe_klDiv_eq_klIntegral_add_sub, Real.log_inv, neg_mul]
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    ac_rfl
  _ ≤ klDiv μ ν + (ENNReal.ofReal (Real.log c⁻¹ * μ.real Set.univ) : ℝ≥0∞) := by
    rw [EReal.coe_ennreal_ofReal]
    gcongr
    exact le_max_left _ _

/-- The relative entropy from a probability measure `μ` to a probability measure that is at least
`c • μ` is at most `log (1 / c)`. The hypothesis forces `c ≤ 1`, and the bound is infinite for
`c = 0`. -/
theorem coe_klDiv_le_log_inv_of_smul_le {μ ν : Measure 𝓧} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ≥0∞} (h : c • μ ≤ ν) :
    (klDiv μ ν : EReal) ≤ ENNReal.log c⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hc1 : c ≤ 1 := by simpa using h Set.univ
  lift c to ℝ≥0 using (hc1.trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.coe_ne_zero] at hc0
  rw [← ENNReal.smul_def] at h
  have hkl := klDiv_le_klDiv_add_log_inv_mul_of_smul_le (μ := μ) hc0 h (by simp)
  rw [klDiv_self, zero_add, measure_univ, mul_one] at hkl
  have hlog : 0 ≤ Real.log (c : ℝ)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ (by positivity)).2 (by exact_mod_cast hc1))
  calc (klDiv μ ν : EReal)
  _ ≤ (ENNReal.ofReal (Real.log (c : ℝ)⁻¹) : ℝ≥0∞) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hkl
  _ = (Real.log (c : ℝ)⁻¹ : ℝ) := by rw [EReal.coe_ennreal_ofReal, max_eq_left hlog]
  _ = ENNReal.log (c : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.log_ofReal_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_coe_nnreal]

/-- **Measures that are asymptotically at least `μ`.** Let `μ` be a finite measure and `νs i`
measures of mass eventually at most that of `μ`. If `c • μ ≤ νs i` eventually, for every `c < 1`,
then `klDiv μ (νs i)` tends to `0`. -/
theorem tendsto_klDiv_nhds_zero_of_eventually_smul_le {ι : Type*} {l : Filter ι} {μ : Measure 𝓧}
    [IsFiniteMeasure μ] {νs : ι → Measure 𝓧} (hν : ∀ᶠ i in l, νs i Set.univ ≤ μ Set.univ)
    (h : ∀ c : ℝ≥0, c < 1 → ∀ᶠ i in l, c • μ ≤ νs i) :
    Tendsto (fun i ↦ klDiv μ (νs i)) l (𝓝 0) := by
  -- the bound `log (1 / c) * μ univ` for `c • μ ≤ νs i` tends to `0` as `c` tends to `1`
  have hlim : Tendsto (fun c : ℝ≥0 ↦ ENNReal.ofReal (Real.log c⁻¹) * μ Set.univ) (𝓝[<] 1)
      (𝓝 0) := by
    have hlog : ContinuousAt (fun c : ℝ≥0 ↦ Real.log c⁻¹) 1 :=
      ContinuousAt.log (by fun_prop (disch := simp)) (by simp)
    have h0 := ENNReal.Tendsto.mul_const (b := μ Set.univ) (ENNReal.tendsto_ofReal hlog.tendsto)
      (.inr (measure_ne_top μ Set.univ))
    simpa using h0.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨c, hcε, hc0, hc1⟩ := ((hlim.eventually_le_const hε).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  filter_upwards [hν, h c hc1] with i hi hci
  refine (klDiv_le_klDiv_add_log_inv_mul_of_smul_le hc0.ne' hci hi).trans ?_
  simpa using hcε

/-- The relative entropy from a probability measure `μ` to its mixture `(1 - ε) ν + ε μ` with a
probability measure `ν` singular to `μ` is `log (1 / ε)`, for `ε ≤ 1`. It is infinite for
`ε = 0`. -/
theorem klDiv_mixture_of_mutuallySingular {μ ν : Measure 𝓧} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hνμ : ν ⟂ₘ μ) {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    ((klDiv μ ((1 - ε) • ν + ε • μ) : ℝ≥0∞) : EReal) = ENNReal.log ε⁻¹ := by
  set P := (1 - ε) • ν + ε • μ with hP_def
  have hP : IsProbabilityMeasure P := ⟨by simp [P, tsub_add_cancel_of_le hε]⟩
  set t := hνμ.nullSet
  have ht : MeasurableSet t := hνμ.measurableSet_nullSet
  refine le_antisymm (coe_klDiv_le_log_inv_of_smul_le (Measure.le_add_left le_rfl)) ?_
  -- `1 / ε` times the indicator of the set `t` charged by `μ` alone is an e-variable
  have hX : IsEVar (t.indicator fun _ ↦ ε⁻¹) {P} := by
    refine ⟨measurable_const.indicator ht, fun P' hP' ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hP', lintegral_indicator_const ht]
    calc ε⁻¹ * P t
    _ = ε⁻¹ * (ε * μ t) := by simp [P, t, hνμ.measure_nullSet]
    _ ≤ ε⁻¹ * ε := by gcongr; exact mul_le_of_le_one_right' prob_le_one
    _ ≤ 1 := ENNReal.inv_mul_le_one ε
  rw [← maxUtility_singleton_eq_klDiv]
  exact (logUtility.eintegral_comp_indicator_const hνμ.measure_compl_nullSet ε⁻¹).symm.trans_le
    (hX.eintegral_le_maxUtility μ logUtility)

/-- The relative entropy from the mixture `(1 - ε) • ν + ε • μ` to `ν`, for `μ ≪ ν` and `ε ≤ 1`, is
the integral of `klFun` of its density `1 - ε + ε dμ/dν` with respect to `ν`. -/
theorem klDiv_mixture_eq_lintegral_klFun {μ ν : Measure 𝓧} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    klDiv ((1 - ε) • ν + ε • μ) ν =
      ∫⁻ x, ENNReal.ofReal (klFun (1 - ε.toReal + ε.toReal * (μ.rnDeriv ν x).toReal)) ∂ν := by
  have hε_top : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have h1ε : 1 - ε ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have := ν.smul_finite h1ε
  have := μ.smul_finite hε_top
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.smul_absolutelyContinuous.add_left
    (hμν.smul_left _))]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_smul_add_smul_self (μ := μ) (ν := ν) h1ε hε_top,
    μ.rnDeriv_lt_top ν] with x h h_lt
  rw [h, ENNReal.toReal_add h1ε (ENNReal.mul_ne_top hε_top h_lt.ne)]
  simp [ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top]

/-- **The divergence from a mixture to one of its components is `o(ε)`.** For finite measures
with `klDiv μ ν ≠ ∞`, the relative entropy from the mixture `(1 - ε) • ν + ε • μ` to `ν`, divided
by `ε`, tends to `0` as `ε → 0⁺`. -/
theorem tendsto_klDiv_mixture_div {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : klDiv μ ν ≠ ∞) :
    Tendsto (fun ε ↦ klDiv ((1 - ε) • ν + ε • μ) ν / ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hμν, hint⟩ := klDiv_ne_top_iff.1 h
  set r := fun x ↦ (μ.rnDeriv ν x).toReal
  have hIoo : Set.Ioo (0 : ℝ≥0∞) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  -- Step 1: the quotient by `ε` is the integral of `klFun (1 - t + t r) / t`, with `t = ε.toReal`
  have hdiv {ε : ℝ≥0∞} (hε : ε ∈ Set.Ioo 0 1) : klDiv ((1 - ε) • ν + ε • μ) ν / ε =
      ∫⁻ x, ENNReal.ofReal (klFun (1 - ε.toReal + ε.toReal * r x) / ε.toReal) ∂ν := by
    rw [klDiv_mixture_eq_lintegral_klFun hμν hε.2.le, ENNReal.div_eq_inv_mul,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hε.1.ne')]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hε.1.ne' hε.2.ne_top),
      ENNReal.ofReal_toReal hε.2.ne_top, ENNReal.div_eq_inv_mul]
  -- Step 2: dominated convergence, with the bound `klFun r` of `klFun_sub_add_mul_le`
  have htoReal : Tendsto ENNReal.toReal (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with ε hε
      exact ENNReal.toReal_pos hε.1.ne' hε.2.ne_top
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := ν) (f := fun _ ↦ 0)
    (F := fun (ε : ℝ≥0∞) x ↦ ENNReal.ofReal (klFun (1 - ε.toReal + ε.toReal * r x) / ε.toReal))
    (fun x ↦ ENNReal.ofReal (klFun (r x)))
    (Eventually.of_forall fun ε ↦ ENNReal.measurable_ofReal.comp
      ((measurable_klFun.comp (measurable_const.add (measurable_const.mul
        (μ.measurable_rnDeriv ν).ennreal_toReal))).div_const _))
    (by
      filter_upwards [hIoo] with ε hε
      have hε₀ := ENNReal.toReal_pos hε.1.ne' hε.2.ne_top
      refine ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hε₀]
      exact (klFun_sub_add_mul_le ENNReal.toReal_nonneg hε₀.le
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hε.2.le))).trans_eq
        (mul_comm _ _))
    ((integrable_klFun_rnDeriv_iff hμν).2 hint).lintegral_lt_top.ne
    (ae_of_all _ fun x ↦ by
      simpa using ENNReal.tendsto_ofReal ((tendsto_klFun_sub_add_mul_div (r x)).comp htoReal))
  rw [lintegral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hIoo] with ε hε
  exact (hdiv hε).symm

end InformationTheory
