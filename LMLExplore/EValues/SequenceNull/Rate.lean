/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.SequenceNull.LogGrowth
public import Mathlib.Analysis.Asymptotics.ExpGrowth
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.LinearGrowth
import LMLExplore.Probability.ProductMeasure

/-!
# Bounds on the growth rate of the expected evidence against a null of laws of sequences

Let `N` be a null of measures on `Ω`, for instance of laws of sequences of dependent observations,
`Q` an alternative and `ℱ` a filtration indexed by `ℕ`. The rate of the largest expected logarithm
`a n = seqLogGrowth ℱ Q N n` of an `ℱ n`-measurable e-variable for `N` is bounded from almost sure
rates, which may be random:

* below, by the expected value of `liminf (1/n) log (M n)`, for any sequence of `ℱ n`-measurable
  e-variables `M n`, for instance the values of an e-process;
* above, for a probability measure `Q`, by the expected value of the positive part of
  `-liminf (1/n) log (r n)`, for any weights `r n` such that `∫⁻ E * r n ∂Q` is at most `C n` for
  every `ℱ n`-measurable e-variable `E`, with bounds `C n` that do not grow exponentially. For
  instance `r n` is a likelihood ratio of a member of the null to `Q`, and `C n = 1`.

Both bounds assume that `-log (M n)`, respectively `-log (r n)`, is eventually at most `n * g`, for
a function `g` with a finite integral under `Q`.

For an i.i.d. null of probability measures and an i.i.d. alternative, `a n` is
`maxLogGrowth Q₁ S₁ n`, so that `a n / n` converges to the bipolar rate
(`ProbabilityTheory.tendsto_maxLogGrowth_div_bipolarRate`).

## Main statements

* `ProbabilityTheory.eintegral_expGrowthInf_le_linearGrowthInf_seqLogGrowth`: the lower bound on
  `liminf (1/n) a n`.
* `ProbabilityTheory.seqLogGrowth_le_log_add_lintegral`: at one time `i`, if `∫⁻ E * r ∂Q ≤ C` for
  every `ℱ i`-measurable e-variable `E`, with `C ≠ 0`, then `a i` is at most `log C` plus the
  integral of the positive part of `log (1 / r)`.
* `ProbabilityTheory.linearGrowthSup_seqLogGrowth_le`: the upper bound on `limsup (1/n) a n`.
* `ProbabilityTheory.seqLogGrowth_piLT_infinitePi_iidNull`: the i.i.d. case.

## Implementation notes

Adapted from `lintegral_le_liminf_seqLogGrowth_div` and
`limsup_seqLogGrowth_div_le_of_lintegral_mul_le` of
`EValuesResearch/Results/DependentNulls/Lemmas.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, which are steps of [EVR26, Note 62]. They are stated there for the letters of a sequence,
with constant `C n` and with `M n` and `r n` at least `exp (-K (n + 1))` for a constant `K`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62.
-/

public section

open ExpGrowth Filter LinearGrowth MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {N : Set (Measure Ω)}

/-! ### The lower bound -/

/-- **A sequence of e-variables bounds the growth from below.** Let `M n` be, for every `n`, an
`ℱ n`-measurable e-variable for `N`, with `log (M n)⁻¹` eventually at most `n * g` almost
everywhere, for a function `g` with a finite integral under `Q`. Then the expected value under `Q`
of `liminf (1/n) log (M n)` is at most `liminf (1/n) seqLogGrowth ℱ Q N n`. -/
theorem eintegral_expGrowthInf_le_linearGrowthInf_seqLogGrowth {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ≥0∞} (hM : Adapted ℱ M) (hMN : ∀ n, IsEVar (M n) N) {g : Ω → ℝ≥0∞}
    (hg : ∫⁻ ω, g ω ∂Q ≠ ∞)
    (hMg : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂Q, ENNReal.log (M n ω)⁻¹ ≤ n * g ω) :
    ∫ᵉ ω, expGrowthInf (fun n ↦ M n ω) ∂Q ≤ linearGrowthInf (seqLogGrowth ℱ Q N) := by
  simp_rw [ENNReal.log_inv] at hMg
  exact (eintegral_linearGrowthInf_le (fun n ↦ (hMN n).measurable.ennreal_log.aemeasurable) hg
    hMg).trans (linearGrowthInf_monotone fun n ↦ (hMN n).eintegral_log_le_seqLogGrowth (hM n) Q)

/-! ### The upper bound -/

/-- **Weights that bound the e-variables of one time.** Let `Q` be a probability measure and `r` an
almost everywhere measurable weight such that `∫⁻ ω, E ω * r ω ∂Q ≤ C` for every `ℱ i`-measurable
e-variable `E` for `N`, with a constant `C ≠ 0`. Then the largest expected logarithm of these
e-variables is at most `log C` plus the integral under `Q` of the positive part of `log (1 / r)`.
-/
theorem seqLogGrowth_le_log_add_lintegral {ι : Type*} [Preorder ι] {ℱ : Filtration ι mΩ} {i : ι}
    [IsProbabilityMeasure Q] {r : Ω → ℝ≥0∞} (hr : AEMeasurable r Q) {C : ℝ≥0∞} (hC : C ≠ 0)
    (h : ∀ E, IsEVar E N → Measurable[ℱ i] E → ∫⁻ ω, E ω * r ω ∂Q ≤ C) :
    seqLogGrowth ℱ Q N i ≤
      ENNReal.log C + ∫⁻ ω, (ENNReal.log (r ω)⁻¹).toENNReal ∂Q := by
  rcases eq_or_ne C ∞ with rfl | hC_top
  · simp
  rcases eq_or_ne (∫⁻ ω, (ENNReal.log (r ω)⁻¹).toENNReal ∂Q) ∞ with h_top | h_top
  · rw [h_top, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (by simpa using hC)]
    exact le_top
  refine seqLogGrowth_le_iff.2 fun E hE hEi ↦ ?_
  -- the weight truncated at `1`, whose inverse has the positive part of `log (1 / r)` as logarithm
  set c : Ω → ℝ≥0∞ := fun ω ↦ min 1 (hr.mk r ω)
  have hc_log : ∀ᵐ ω ∂Q, ENNReal.log (c ω)⁻¹ = (ENNReal.log (r ω)⁻¹).toENNReal := by
    filter_upwards [hr.ae_eq_mk] with ω hω
    simp only [c]
    rw [EReal.coe_toENNReal_eq_max, ENNReal.inv_strictAnti.antitone.map_min, ← hω,
      ENNReal.log_monotone.map_max, inv_one, ENNReal.log_one]
  have hc_int : ∫ᵉ ω, ENNReal.log (c ω)⁻¹ ∂Q = ∫⁻ ω, (ENNReal.log (r ω)⁻¹).toENNReal ∂Q := by
    rw [eintegral_congr_ae hc_log, eintegral_coe_ennreal]
  have hc_ne : ∀ᵐ ω ∂Q, c ω ≠ 0 := by
    filter_upwards [hc_log, ae_lt_top' (by fun_prop) h_top] with ω hω hω' h0
    simp only [h0, ENNReal.inv_zero, ENNReal.log_top] at hω
    exact hω'.ne (EReal.coe_ennreal_eq_top_iff.1 hω.symm)
  have hc : Measurable c := measurable_const.min hr.measurable_mk
  -- `E / C` is an e-variable for the measure of density `c` with respect to `Q`
  have hEC : IsEVar (fun ω ↦ C⁻¹ * E ω) {Q.withDensity c} := by
    refine ⟨hE.measurable.const_mul _, fun P hP ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hP, lintegral_const_mul _ hE.measurable,
      lintegral_withDensity_eq_lintegral_mul _ hc hE.measurable]
    refine (mul_le_mul_right ?_ _).trans_eq (ENNReal.inv_mul_cancel hC hC_top)
    refine (lintegral_mono_ae ?_).trans (h E hE hEi)
    filter_upwards [hr.ae_eq_mk] with ω hω
    rw [Pi.mul_apply, mul_comm, hω]
    gcongr
    exact min_le_right _ _
  have key := (hEC.eintegral_log_le_maxEPower Q).trans <|
    maxEPower_singleton_le_add_eintegral_log_inv hc (fun ω ↦ min_le_left _ _) hc_ne le_rfl
      (by simpa [hc_int] using h_top)
  rw [eintegral_log_const_mul (by simpa using hC_top) (by simpa using hC)
    hE.measurable.aemeasurable, hc_int, ENNReal.log_inv, ← sub_eq_add_neg,
    maxEPower_singleton_eq_klDiv, InformationTheory.klDiv_self] at key
  rw [add_comm]
  simpa using (EReal.sub_le_iff_le_add (by simp [hC]) (by simp [hC_top])).1 key

/-- **Weights bound the growth from above.** Let `Q` be a probability measure and `r n` almost
everywhere measurable weights such that, for all large `n`, `∫⁻ ω, E ω * r n ω ∂Q ≤ C n` for every
`ℱ n`-measurable e-variable `E` for `N`, where the upper exponential growth of `C` is at most `0`,
for instance `C` is a finite constant (`ExpGrowth.expGrowthSup_nonpos_of_eventually_le`). Suppose
that `log (r n)⁻¹` is eventually at most `n * g` almost everywhere, for a function `g` with a finite
integral under `Q`. Then `limsup (1/n) seqLogGrowth ℱ Q N n` is at most the expected value under `Q`
of the positive part of `-liminf (1/n) log (r n)`. -/
theorem linearGrowthSup_seqLogGrowth_le [IsProbabilityMeasure Q] {ℱ : Filtration ℕ mΩ}
    {r : ℕ → Ω → ℝ≥0∞} (hr : ∀ n, AEMeasurable (r n) Q) {C : ℕ → ℝ≥0∞} (hC : expGrowthSup C ≤ 0)
    (h : ∀ᶠ n in atTop, ∀ E, IsEVar E N → Measurable[ℱ n] E → ∫⁻ ω, E ω * r n ω ∂Q ≤ C n)
    {g : Ω → ℝ≥0∞} (hg : ∫⁻ ω, g ω ∂Q ≠ ∞)
    (hrg : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂Q, ENNReal.log (r n ω)⁻¹ ≤ n * g ω) :
    linearGrowthSup (seqLogGrowth ℱ Q N) ≤
      ∫⁻ ω, (-expGrowthInf fun n ↦ r n ω).toENNReal ∂Q := by
  set L : ℕ → Ω → EReal := fun n ω ↦ (ENNReal.log (r n ω)⁻¹).toENNReal
  have hC1 : linearGrowthSup (fun n ↦ ENNReal.log (max (C n) 1)) = 0 := by
    have h_one : expGrowthSup (1 : ℕ → ℝ≥0∞) = 0 :=
      expGrowthSup_const one_ne_zero ENNReal.one_ne_top
    have h1 : expGrowthSup (C ⊔ 1) = 0 := by rw [expGrowthSup_sup, h_one, max_eq_right hC]
    rwa [expGrowthSup_def] at h1
  -- the bound at one time, with the constant `max (C n) 1`
  have h_le : seqLogGrowth ℱ Q N ≤ᶠ[atTop]
      (fun n ↦ ENNReal.log (max (C n) 1)) + fun n ↦ ∫ᵉ ω, L n ω ∂Q := by
    filter_upwards [h] with n hn
    rw [Pi.add_apply, eintegral_coe_ennreal]
    exact seqLogGrowth_le_log_add_lintegral (hr n) (by positivity)
      fun E hE hEn ↦ (hn E hE hEn).trans (le_max_left _ _)
  -- the upper growth of the positive parts is the positive part of the upper growth
  have hL (ω : Ω) : linearGrowthSup (fun n ↦ L n ω) = (-expGrowthInf fun n ↦ r n ω).toENNReal := by
    have h1 : (fun n ↦ L n ω) = 0 ⊔ fun n ↦ ENNReal.log (r n ω)⁻¹ :=
      funext fun n ↦ EReal.coe_toENNReal_eq_max
    have h2 : linearGrowthSup (fun n ↦ ENNReal.log (r n ω)⁻¹) = -expGrowthInf fun n ↦ r n ω :=
      (expGrowthSup_def (u := (fun n ↦ r n ω)⁻¹)).symm.trans expGrowthSup_inv
    rw [h1, linearGrowthSup_sup, linearGrowthSup_zero, h2, EReal.coe_toENNReal_eq_max]
  calc linearGrowthSup (seqLogGrowth ℱ Q N)
      ≤ linearGrowthSup (fun n ↦ ENNReal.log (max (C n) 1)) +
          linearGrowthSup fun n ↦ ∫ᵉ ω, L n ω ∂Q :=
        (linearGrowthSup_eventually_monotone h_le).trans
          (linearGrowthSup_add_le (.inl (by simp [hC1])) (.inl (by simp [hC1])))
    _ ≤ ∫ᵉ ω, linearGrowthSup (fun n ↦ L n ω) ∂Q := by
        rw [hC1, zero_add]
        refine linearGrowthSup_eintegral_le (fun n ↦ by fun_prop) hg (hrg.mono fun n hn ↦ ?_)
        filter_upwards [hn] with ω hω
        simp only [L, EReal.coe_toENNReal_eq_max]
        exact max_le (by positivity) hω
    _ = ∫⁻ ω, (-expGrowthInf fun n ↦ r n ω).toENNReal ∂Q := by
        simp_rw [hL, eintegral_coe_ennreal]

/-! ### I.i.d. nulls -/

/-- **The i.i.d. case.** For a null `S₁` of probability measures and a probability measure `Q₁` on
`𝓧`, the largest expected logarithm of an e-variable of the first `n` observations for the i.i.d.
null `iidNull S₁`, under the i.i.d. law of `Q₁`, is `maxLogGrowth Q₁ S₁ n`. Hence it grows at the
bipolar rate (`tendsto_maxLogGrowth_div_bipolarRate`). -/
theorem seqLogGrowth_piLT_infinitePi_iidNull {𝓧 : Type*} [MeasurableSpace 𝓧] (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] {S₁ : Set (Measure 𝓧)} (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (n : ℕ) :
    seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (Measure.infinitePi fun _ ↦ Q₁)
      (iidNull S₁) n = maxLogGrowth Q₁ S₁ n := by
  rw [seqLogGrowth_piLT, (measurePreserving_initSeg (fun _ ↦ Q₁) n).map_eq,
    mapNull_initSeg_iidNull hS₁, maxLogGrowth_def]

end ProbabilityTheory
