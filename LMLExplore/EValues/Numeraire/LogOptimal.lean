/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.EValues.Numeraire
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Log-optimal e-variables are numeraires

Let `S` be a null and `Q` a finite measure. An e-variable `X` for `S` is log-optimal under `Q`
when `∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y`: the expected logarithm of
the ratio of any e-variable to `X` is nonpositive on the event where `X` is finite. Statlib's
`IsNumeraire.eintegral_log_div_nonpos` states this over the whole space, which says little when
`X` is infinite with positive probability, since `Y / X` vanishes there. This file proves that,
for a null of measures of mass at most one, the log-optimal e-variables are exactly the
numeraires [LRR25, Proposition 2.4]. Nothing is assumed on the
expected logarithm of `X`, which may be infinite, and `X` may be infinite with positive
`Q`-probability.

The restriction to `{X ≠ ∞}` replaces the convention `∞ / ∞ = 1` of [LRR25, (1.1)]: with the
division of `ℝ≥0∞`, the ratio `Y / X` vanishes where `X` is infinite, even where `Y` is infinite
too, and its logarithm is `⊥` there.

When the largest e-power `maxEPower Q S = maxUtility Q S logUtility` is finite, an e-variable
whose expected logarithm attains it is log-optimal, hence `Q`-almost surely Statlib's
`numeraire Q S`: this is the form of [LRR25, Proposition 2.4] for expected logarithms. As a
consequence, when the largest e-power is finite, a measure `R ≪ Q` is the reverse information
projection if it is in the effective null with `klIntegral Q R ≤ maxEPower Q S`, or if
`maxEPower Q S ≤ klIntegral Q R` and its likelihood ratio is an e-variable
[GdHK24, Theorem 1 and Corollary 2].

## Main statements

* `ProbabilityTheory.IsNumeraire.setEIntegral_log_div_nonpos`: a numeraire is log-optimal.
* `ProbabilityTheory.ae_eq_of_setEIntegral_log_div_nonpos`: for any null, two `Q`-almost surely
  positive log-optimal e-variables are `Q`-almost surely equal.
* `ProbabilityTheory.ae_ne_zero_of_setEIntegral_log_div_nonpos`: for a null of measures of mass
  at most one, a log-optimal e-variable is `Q`-almost surely positive.
* `ProbabilityTheory.isNumeraire_of_setEIntegral_log_div_nonpos`,
  `ProbabilityTheory.isNumeraire_iff_setEIntegral_log_div_nonpos`: **for a null of measures of
  mass at most one, an e-variable is a numeraire exactly when it is log-optimal**
  [LRR25, Proposition 2.4].
* `ProbabilityTheory.IsNumeraire.ae_eq_of_eintegral_log_le`: for any null, an e-variable whose
  expected logarithm is at least the finite expected logarithm of a numeraire is almost surely
  equal to it.
* `ProbabilityTheory.IsEVar.ae_eq_numeraire_of_maxEPower_le`,
  `ProbabilityTheory.IsEVar.isNumeraire_of_maxEPower_le`: an e-variable that attains a finite
  largest e-power is almost surely Statlib's `numeraire`, and is a numeraire.
* `ProbabilityTheory.ripr_eq_of_klIntegral_le_maxEPower`: **uniqueness of the reverse information
  projection**: when the largest e-power is finite, a member `R ≪ Q` of the effective null with
  `klIntegral Q R ≤ maxEPower Q S` is the reverse information projection; the last statement of
  [GdHK24, Theorem 1] is the case of a Bayes mixture `R`.
* `ProbabilityTheory.ripr_eq_of_isEVar_div_rnDeriv`: when the largest e-power is finite, a finite
  measure `R ≪ Q` with `maxEPower Q S ≤ klIntegral Q R` whose likelihood ratio `q / r`, of densities
  with respect to a σ-finite measure, is an e-variable is the reverse information projection; the
  first statement of [GdHK24, Corollary 2] is the case of a Bayes mixture `R`.

## Implementation notes

The uniqueness compares two log-optimal e-variables `X` and `X'` with their midpoint
`Z = 2⁻¹ X + 2⁻¹ X'`, an e-variable. The ratios `u = Z / X` and `v = Z / X'`, replaced by `1`
where the denominator is infinite, have nonpositive expected logarithms; `v ≥ 1 / 2`, so the
expected logarithm of `u v` is their sum, while `u v ≥ 1` by the inequality of arithmetic and
geometric means, with equality only where `X = X'`. A log-optimal e-variable is then almost surely
the numeraire, which exists and is log-optimal under the restriction of `Q` to the event where it
is finite.

The statements on log-optimality and their proofs are adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/LogOptimal.lean` in the paper project
`RemyDegenne/Larsson2025Numeraire` at commit `77e709e01f193a2587166f5dfb93ba20dc67b12d`. The
statements for a finite largest e-power are adapted from
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Numeraire.lean` in the paper project
`RemyDegenne/evalues_research`; they are derived here from the uniqueness of log-optimal
e-variables.

`ProbabilityTheory.ripr_eq_of_klIntegral_le_maxEPower` and
`ProbabilityTheory.ripr_eq_of_isEVar_div_rnDeriv` are adapted from
`Grunwald2024Safe/ForLMLExplore/EValues/Numeraire/Minimizer.lean` in the paper project
`RemyDegenne/Grunwald2024Safe` at commit `f7623a6`. The first compares the numeraire of `S` with
the likelihood ratio `dQ/dR`, the numeraire of the simple null `{R}`, for which it is an
e-variable; the second identifies `q / r` as the numeraire through its expected logarithm
(`ProbabilityTheory.IsEVar.isNumeraire_of_maxEPower_le`).

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5, Theorem 1 and Corollary 2.
* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, Proposition 2.4.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {S : Set (Measure Ω)}
  {X X' N Y : Ω → ℝ≥0∞} {R μ : Measure Ω}

/-! ### Log-optimality on the event where an e-variable is finite -/

/-- **Numeraires are log-optimal**, one direction of [LRR25, Proposition 2.4]. For a finite
measure `Q` and any null, the expected logarithm of the ratio of an e-variable `Y` to a
numeraire `X`, on the event where `X` is finite, is nonpositive. -/
theorem IsNumeraire.setEIntegral_log_div_nonpos [IsFiniteMeasure Q] (hX : IsNumeraire X S Q)
    (hY : IsEVar Y S) :
    ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0 :=
  hX.restrict_ne_top.eintegral_log_div_nonpos hY

/-- **Uniqueness of log-optimal e-variables**, the uniqueness part of
[LRR25, Proposition 2.4]. For a finite measure `Q` and any null, two `Q`-almost surely positive
e-variables `X` and `X'` such that `∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable
`Y`, and likewise for `X'`, are `Q`-almost surely equal. -/
theorem ae_eq_of_setEIntegral_log_div_nonpos [IsFiniteMeasure Q] (hX : IsEVar X S)
    (hX' : IsEVar X' S) (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0) (hX'0 : ∀ᵐ ω ∂Q, X' ω ≠ 0)
    (h : ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0)
    (h' : ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X' ω ≠ ∞}, ENNReal.log (Y ω / X' ω) ∂Q ≤ 0) :
    X =ᵐ[Q] X' := by
  classical
  -- Step 1: the midpoint `Z` is an e-variable, and the ratios `u = Z / X` and `v = Z / X'`,
  -- replaced by `1` where the denominator is infinite, have nonpositive expected logarithms.
  set Z : Ω → ℝ≥0∞ := fun ω ↦ 2⁻¹ * X ω + 2⁻¹ * X' ω with hZ_def
  have hZ : IsEVar Z S :=
    convex_isEVar S hX hX' (by norm_num) (by norm_num) ENNReal.inv_two_add_inv_two
  have hs : MeasurableSet {ω | X ω ≠ ∞} := (measurableSet_singleton ∞).compl.preimage hX.measurable
  have hs' : MeasurableSet {ω | X' ω ≠ ∞} :=
    (measurableSet_singleton ∞).compl.preimage hX'.measurable
  set u : Ω → ℝ≥0∞ := {ω | X ω ≠ ∞}.piecewise (fun ω ↦ Z ω / X ω) 1 with hu_def
  set v : Ω → ℝ≥0∞ := {ω | X' ω ≠ ∞}.piecewise (fun ω ↦ Z ω / X' ω) 1 with hv_def
  have hu_meas : Measurable u :=
    (hZ.measurable.div hX.measurable).piecewise hs measurable_const
  have hv_meas : Measurable v :=
    (hZ.measurable.div hX'.measurable).piecewise hs' measurable_const
  have hu : ∫ᵉ ω, ENNReal.log (u ω) ∂Q ≤ 0 :=
    (setEIntegral_log_eq_eintegral_log_piecewise hs _).symm.trans_le (h Z hZ)
  have hv : ∫ᵉ ω, ENNReal.log (v ω) ∂Q ≤ 0 :=
    (setEIntegral_log_eq_eintegral_log_piecewise hs' _).symm.trans_le (h' Z hZ)
  -- Step 2: `v ≥ 1 / 2`, so that the expected logarithm of `v` is not `⊥`.
  have hv_ge : ∀ᵐ ω ∂Q, ENNReal.log 2⁻¹ ≤ ENNReal.log (v ω) := by
    filter_upwards [hX'0] with ω hω
    rw [ENNReal.log_le_log_iff]
    by_cases h_top : X' ω ≠ ∞
    · rw [hv_def, Set.piecewise_eq_of_mem {ω | X' ω ≠ ∞} _ _ (Set.mem_ofPred.2 h_top)]
      calc (2 : ℝ≥0∞)⁻¹ = 2⁻¹ * X' ω / X' ω := by
            rw [mul_div_assoc, ENNReal.div_self hω h_top, mul_one]
        _ ≤ Z ω / X' ω := by gcongr; exact le_add_self
    · rw [hv_def, Set.piecewise_eq_of_notMem {ω | X' ω ≠ ∞} _ _ (mt Set.mem_ofPred.1 h_top),
        Pi.one_apply]
      exact ENNReal.inv_le_one.2 one_le_two
  have hv_bot : ∫ᵉ ω, ENNReal.log (v ω) ∂Q ≠ ⊥ :=
    (bot_lt_eintegral_of_le hv_ge (by simp)).ne'
  -- Step 3: almost surely `u v ≥ 1`, with equality only where `X = X'`, by the inequality of
  -- arithmetic and geometric means.
  have h_pt : ∀ᵐ ω ∂Q, 1 ≤ u ω * v ω ∧ (u ω * v ω = 1 → X ω = X' ω) := by
    filter_upwards [hX0, hX'0] with ω h0 h0'
    by_cases hx : X ω = ∞ <;> by_cases hy : X' ω = ∞
    · simp [hu_def, hv_def, hx, hy]
    · simp [hu_def, hv_def, hZ_def, hx, hy, ENNReal.mul_top, ENNReal.top_div_of_ne_top hy]
    · simp [hu_def, hv_def, hZ_def, hx, hy, ENNReal.top_div_of_ne_top hx]
    · rw [hu_def, hv_def, Set.piecewise_eq_of_mem {ω | X ω ≠ ∞} _ _ (Set.mem_ofPred.2 hx),
        Set.piecewise_eq_of_mem {ω | X' ω ≠ ∞} _ _ (Set.mem_ofPred.2 hy)]
      exact ⟨ENNReal.one_le_midpoint_div_mul_midpoint_div h0 hx h0' hy,
        (ENNReal.midpoint_div_mul_midpoint_div_eq_one_iff h0 hx h0' hy).1⟩
  -- Step 4: the expected logarithm of `u v` is nonpositive, while `log (u v) ≥ 0`, so that
  -- `u v = 1` almost surely.
  have h_nonneg : ∀ᵐ ω ∂Q, 0 ≤ ENNReal.log (u ω * v ω) := by
    filter_upwards [h_pt] with ω hω
    rw [← ENNReal.log_one, ENNReal.log_le_log_iff]
    exact hω.1
  have h_int : ∫ᵉ ω, ENNReal.log (u ω * v ω) ∂Q ≤ 0 := by
    simp only [ENNReal.log_mul_add]
    rw [eintegral_add hu_meas.ennreal_log.aemeasurable hv_meas.ennreal_log.aemeasurable
      (eintegrable_of_eintegral_ne_bot hv_bot) (.inr (ne_top_of_le_ne_top (by simp) hv))
      (.inl (ne_top_of_le_ne_top (by simp) hu))]
    exact add_nonpos hu hv
  filter_upwards [ae_eq_zero_of_eintegral_nonpos (hu_meas.mul hv_meas).ennreal_log.aemeasurable
    h_nonneg h_int, h_pt] with ω h0 hω
  exact hω.2 (ENNReal.log_eq_one_iff.1 h0)

/-- **Log-optimal e-variables are almost surely positive.** For a finite measure `Q` and a null
`S` of measures of mass at most one, an e-variable `X` with
`∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y` is `Q`-almost surely positive. -/
theorem ae_ne_zero_of_setEIntegral_log_div_nonpos [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsEVar X S)
    (h : ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0) :
    ∀ᵐ ω ∂Q, X ω ≠ 0 := by
  -- the e-variable `Y = 2⁻¹ + 2⁻¹ X` has `Y / X ≥ 2⁻¹` on `{X ≠ ∞}`, and `Y / X = ∞` where `X = 0`
  set Y : Ω → ℝ≥0∞ := fun ω ↦ 2⁻¹ * 1 + 2⁻¹ * X ω with hY_def
  have hY : IsEVar Y S :=
    convex_isEVar S (isEVar_one hS) hX (by norm_num) (by norm_num) ENNReal.inv_two_add_inv_two
  have hs : MeasurableSet {ω | X ω ≠ ∞} := (measurableSet_singleton ∞).compl.preimage hX.measurable
  have hY_ge : ∀ᵐ ω ∂Q.restrict {ω | X ω ≠ ∞}, ENNReal.log 2⁻¹ ≤ ENNReal.log (Y ω / X ω) := by
    filter_upwards [ae_restrict_mem hs] with ω hω
    rw [ENNReal.log_le_log_iff]
    by_cases h0 : X ω = 0
    · simp [hY_def, h0, ENNReal.div_zero]
    · calc (2 : ℝ≥0∞)⁻¹ = 2⁻¹ * X ω / X ω := by
            rw [mul_div_assoc, ENNReal.div_self h0 hω, mul_one]
        _ ≤ Y ω / X ω := by gcongr; exact le_add_self
  have h_ae := ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top
    (hY.measurable.div hX.measurable).aemeasurable (bot_lt_eintegral_of_le hY_ge (by simp)).ne'
    (ne_top_of_le_ne_top EReal.zero_ne_top (h Y hY))
  filter_upwards [(ae_restrict_iff' hs).1 h_ae] with ω hω h0
  exact (hω (by simp [h0])).2 (by simp [hY_def, h0, ENNReal.div_zero])

/-- **Log-optimal e-variables are numeraires**, the converse direction of
[LRR25, Proposition 2.4]. For a finite measure `Q` and a null `S` of measures of mass at most one,
an e-variable `X` with `∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y` is a
numeraire. -/
theorem isNumeraire_of_setEIntegral_log_div_nonpos [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsEVar X S)
    (h : ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0) :
    IsNumeraire X S Q := by
  have hN := isNumeraire_numeraire Q hS
  exact hN.congr hX <| ae_eq_of_setEIntegral_log_div_nonpos hX hN.isEVar
    (ae_ne_zero_of_setEIntegral_log_div_nonpos hS hX h) (hN.ae_ne_zero hS) h
    fun _ hY ↦ hN.setEIntegral_log_div_nonpos hY

/-- **Numeraires are the log-optimal e-variables** [LRR25, Proposition 2.4]. For a finite measure
`Q` and a null `S` of measures of mass at most one, an e-variable `X` is a numeraire exactly when
`∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y`. -/
theorem isNumeraire_iff_setEIntegral_log_div_nonpos [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsEVar X S) :
    IsNumeraire X S Q ↔
      ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0 :=
  ⟨fun hN _ hY ↦ hN.setEIntegral_log_div_nonpos hY,
    isNumeraire_of_setEIntegral_log_div_nonpos hS hX⟩

/-! ### A finite largest e-power -/

/-- **An e-variable with the expected logarithm of a numeraire is almost surely that
numeraire.** For a finite measure `Q` and any null `S`, an e-variable `X` whose expected logarithm
under `Q` is at least that of a numeraire `N`, when the latter is finite, is `Q`-almost surely
equal to `N`. Statlib's `IsNumeraire.eintegral_log_le` is the converse inequality. For a null of
measures of mass at most one, the expected logarithm of a numeraire is never `⊥`
(`IsNumeraire.eintegral_log_ne_bot`). -/
theorem IsNumeraire.ae_eq_of_eintegral_log_le [IsFiniteMeasure Q] (hN : IsNumeraire N S Q)
    (hX : IsEVar X S) (h : ∫ᵉ ω, ENNReal.log (N ω) ∂Q ≤ ∫ᵉ ω, ENNReal.log (X ω) ∂Q)
    (hN_bot : ∫ᵉ ω, ENNReal.log (N ω) ∂Q ≠ ⊥) (h_top : ∫ᵉ ω, ENNReal.log (N ω) ∂Q ≠ ⊤) :
    X =ᵐ[Q] N := by
  have h_eq : ∫ᵉ ω, ENNReal.log (X ω) ∂Q = ∫ᵉ ω, ENNReal.log (N ω) ∂Q :=
    le_antisymm (hN.eintegral_log_le hX) h
  have hX_bot : ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≠ ⊥ := by rwa [h_eq]
  have hX_top : ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≠ ⊤ := by rwa [h_eq]
  -- both are almost surely positive and finite, since their expected logarithms are finite
  have hX_ae := ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top
    hX.measurable.aemeasurable hX_bot hX_top
  have hN_ae := ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top
    hN.measurable.aemeasurable hN_bot h_top
  refine ae_eq_of_setEIntegral_log_div_nonpos hX hN.isEVar (hX_ae.mono fun _ h ↦ h.1)
    (hN_ae.mono fun _ h ↦ h.1) (fun Y hY ↦ ?_) fun _ hY ↦ hN.setEIntegral_log_div_nonpos hY
  -- `X` is log-optimal: `∫ log (Y / X) = ∫ log Y - ∫ log X`, and `∫ log Y ≤ ∫ log N = ∫ log X`
  rw [Measure.restrict_eq_self_of_ae_mem (hX_ae.mono fun _ h ↦ Set.mem_ofPred.2 h.2)]
  simp_rw [ENNReal.log_div]
  rw [eintegral_sub' hY.measurable.ennreal_log.aemeasurable hX.measurable.ennreal_log.aemeasurable
    hX_top hX_bot, EReal.sub_nonpos, h_eq]
  exact hN.eintegral_log_le hY

/-- **Log-optimal e-variables are numeraires**, the case of a finite largest e-power of
[LRR25, Proposition 2.4]. For a finite measure `Q` and a null `S` of measures of mass at most one,
an e-variable whose expected logarithm under `Q` is at least the largest e-power
`maxEPower Q S = maxUtility Q S logUtility`, when this is finite, is `Q`-almost surely equal to
Statlib's numeraire `numeraire Q S`. -/
theorem IsEVar.ae_eq_numeraire_of_maxEPower_le [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsEVar X S) (h : maxEPower Q S ≤ ∫ᵉ ω, ENNReal.log (X ω) ∂Q)
    (h_top : maxEPower Q S ≠ ⊤) :
    X =ᵐ[Q] numeraire Q S := by
  rw [maxEPower_eq_eintegral_numeraire hS] at h h_top
  have hN := isNumeraire_numeraire Q hS
  exact hN.ae_eq_of_eintegral_log_le hX h (hN.eintegral_log_ne_bot hS) h_top

/-- **Log-optimal e-variables are numeraires**, the case of a finite largest e-power of
[LRR25, Proposition 2.4]. For a finite measure `Q` and a null `S` of measures of mass at most one,
an e-variable whose expected logarithm under `Q` is at least the largest e-power
`maxEPower Q S`, when this is finite, is a numeraire. -/
theorem IsEVar.isNumeraire_of_maxEPower_le [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsEVar X S) (h : maxEPower Q S ≤ ∫ᵉ ω, ENNReal.log (X ω) ∂Q)
    (h_top : maxEPower Q S ≠ ⊤) :
    IsNumeraire X S Q :=
  (isNumeraire_numeraire Q hS).congr hX (hX.ae_eq_numeraire_of_maxEPower_le hS h h_top)

/-! ### The reverse information projection as the minimizer of the relative entropy -/

/-- **Uniqueness of the reverse information projection.** Let `S` be a null of measures of mass at
most `1` and `Q` a probability measure under which the largest e-power of `S` is finite. A member
`R` of the effective null of `S`, absolutely continuous with respect to `Q`, with
`klIntegral Q R ≤ maxEPower Q S`, is the reverse information projection of `Q` onto `S`. By the
duality `ProbabilityTheory.maxEPower_eq_klInf_effectiveSet`, these are the members of the effective
null, absolutely continuous with respect to `Q`, at which `klIntegral Q ·` attains its infimum
over the effective null. The last statement of [GdHK24, Theorem 1] is the case of a Bayes mixture
`R` of the members of `S`, for `Q` of full support. -/
theorem ripr_eq_of_klIntegral_le_maxEPower [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (h : klIntegral Q R ≤ maxEPower Q S)
    (h_top : maxEPower Q S ≠ ⊤) :
    ripr Q S = R := by
  have : IsFiniteMeasure R := isFiniteMeasure_of_mem_effectiveSet hS hR
  have hkl : klIntegral Q R ≠ ⊤ := ne_top_of_le_ne_top h_top h
  have hQR : Q ≪ R := absolutelyContinuous_of_klIntegral_ne_top hkl
  have hN := isNumeraire_numeraire Q hS
  -- the likelihood ratio `dQ/dR` is the numeraire of the simple null `{R}`, and the numeraire of
  -- `S` is an e-variable for `{R}` whose expected logarithm is at least `klIntegral Q R`
  have hXR : IsNumeraire (Q.rnDeriv R) {R} Q :=
    isNumeraire_of_ae_eq_rnDeriv (by simpa using measure_univ_le_one_of_mem_effectiveSet hS hR)
      (isEVar_rnDeriv prob_le_one) (subset_effectiveSet rfl) hQR .rfl
  have hNR : IsEVar (numeraire Q S) {R} :=
    ⟨measurable_numeraire Q S, fun P hP ↦ by
      rw [mem_singleton_iff.mp hP]
      exact hR _ hN.isEVar⟩
  have h_log := klIntegral_eq_eintegral_log_rnDeriv hQR
  refine hN.ripr_eq_of_ae_eq_rnDeriv hS (hXR.ae_eq_of_eintegral_log_le hNR ?_ ?_ ?_) hQR hRQ
  · rwa [← h_log, ← maxEPower_eq_eintegral_numeraire hS]
  · rw [← h_log]
    exact klIntegral_ne_bot Q R
  · rwa [← h_log]

/-- **A likelihood ratio that is an e-variable identifies the reverse information projection.**
Let `S` be a null of measures of mass at most `1` and `Q` a probability measure under which the
largest e-power of `S` is finite. Let `Q` and a finite measure `R ≪ Q` be absolutely continuous
with respect to a σ-finite measure `μ`, with densities `q` and `r`, and let
`maxEPower Q S ≤ klIntegral Q R`, which holds when `R` is in the effective null of `S`
(Statlib's `maxUtility_le_klIntegral_of_mem_effectiveSet`). If the likelihood ratio `q / r` is an
e-variable for `S`, then `R` is the reverse information projection of `Q` onto `S`.
The first statement of [GdHK24, Corollary 2] is the case of a Bayes mixture `R`, with `μ`
absolutely continuous with respect to `Q`. -/
theorem ripr_eq_of_isEVar_div_rnDeriv [IsProbabilityMeasure Q] [SigmaFinite μ] [IsFiniteMeasure R]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hQμ : Q ≪ μ) (hRμ : R ≪ μ) (hRQ : R ≪ Q)
    (hX : IsEVar (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) S) (hR : maxEPower Q S ≤ klIntegral Q R)
    (h_top : maxEPower Q S ≠ ⊤) :
    ripr Q S = R := by
  -- `q / r` is `Q`-almost surely finite, so `r` is `Q`-almost surely positive
  have hQR : Q ≪ R := by
    refine Measure.absolutelyContinuous_of_ae_rnDeriv_ne_zero hQμ ?_
    filter_upwards [(absolutelyContinuousSet_of_maxEPower_ne_top hS h_top).ae_ne_top hX,
      Measure.rnDeriv_pos hQμ] with ω h_fin h_pos h_zero
    rw [h_zero, ENNReal.div_zero h_pos.ne'] at h_fin
    exact h_fin rfl
  have h_eq : (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) =ᵐ[Q] Q.rnDeriv R :=
    hQR.ae_le (Measure.rnDeriv_eq_div' hRμ).symm
  have h_log : maxEPower Q S ≤ ∫ᵉ ω, ENNReal.log (Q.rnDeriv μ ω / R.rnDeriv μ ω) ∂Q := by
    rwa [eintegral_congr_ae (h_eq.mono fun ω hω ↦ congrArg ENNReal.log hω),
      ← klIntegral_eq_eintegral_log_rnDeriv hQR]
  exact (hX.isNumeraire_of_maxEPower_le hS h_log h_top).ripr_eq_of_ae_eq_rnDeriv hS h_eq hQR hRQ

end ProbabilityTheory
