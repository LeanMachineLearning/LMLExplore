/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner

/-!
# Log-optimal e-variables are numeraires

Let `S` be a null of measures of mass at most one and `Q` a finite measure. Statlib's numeraire
`numeraire Q S` is log-optimal: its expected logarithm under `Q` is the largest e-power
`maxEPower Q S = maxUtility Q S logUtility` (`IsNumeraire.eintegral_log_le`,
`maxEPower_eq_eintegral_numeraire`). This file proves the converse [LRR25, Proposition 2.4]: when
the largest e-power is finite, an e-variable whose expected logarithm under `Q` attains it is
`Q`-almost surely the numeraire, and is therefore itself a numeraire.

The proof compares an e-variable `X` with a numeraire `N` of the same finite expected logarithm,
for any null. The numeraire gives `∫⁻ X / N ∂Q ≤ Q univ`, so the gap `X / N - 1 - log (X / N)`,
which is nonnegative by the inequality `log t ≤ t - 1`, has a nonpositive mean, and vanishes
`Q`-almost surely. Since `log t < t - 1` for `t ≠ 1`, this forces `X = N` almost surely.

## Main statements

* `ProbabilityTheory.IsNumeraire.ae_eq_of_eintegral_log_le`: for any null, an e-variable whose
  expected logarithm is at least the finite expected logarithm of a numeraire is almost surely
  equal to it.
* `ProbabilityTheory.IsEVar.ae_eq_numeraire_of_maxEPower_le`: **an e-variable that attains a
  finite largest e-power is almost surely Statlib's `numeraire`** [LRR25, Proposition 2.4].
* `ProbabilityTheory.IsEVar.isNumeraire_of_maxEPower_le`: such an e-variable is a numeraire.

## Implementation notes

The statements and proofs are adapted from the file
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Numeraire.lean` in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The expected logarithms are
`EReal`-valued integrals `∫ᵉ`; once they are finite, the proof works with the Bochner integrals of
their real parts, to which the inequality `log t ≤ t - 1` is applied pointwise.

## References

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
  {X N : Ω → ℝ≥0∞}

/-- **An e-variable with the expected logarithm of a numeraire is that numeraire.** For a finite
measure `Q` and any null `S`, an e-variable `X` whose expected logarithm under `Q` is at least
that of a numeraire `N`, when the latter is finite, is `Q`-almost surely equal to `N`. The
numeraire gives `∫⁻ X / N ∂Q ≤ Q univ`, and `log t ≤ t - 1`, strict for `t ≠ 1`, applied to
`t = X / N`, forces `X / N = 1` almost surely. Statlib's `IsNumeraire.eintegral_log_le` is the
converse inequality. For a null of measures of mass at most one, the expected logarithm of a
numeraire is never `⊥` (`IsNumeraire.eintegral_log_ne_bot`). -/
theorem IsNumeraire.ae_eq_of_eintegral_log_le [IsFiniteMeasure Q] (hN : IsNumeraire N S Q)
    (hX : IsEVar X S) (h : ∫ᵉ ω, ENNReal.log (N ω) ∂Q ≤ ∫ᵉ ω, ENNReal.log (X ω) ∂Q)
    (hN_bot : ∫ᵉ ω, ENNReal.log (N ω) ∂Q ≠ ⊥) (h_top : ∫ᵉ ω, ENNReal.log (N ω) ∂Q ≠ ⊤) :
    X =ᵐ[Q] N := by
  have hX_meas : Measurable fun ω ↦ ENNReal.log (X ω) := hX.measurable.ennreal_log
  have hN_meas : Measurable fun ω ↦ ENNReal.log (N ω) := hN.measurable.ennreal_log
  have h_eq : ∫ᵉ ω, ENNReal.log (X ω) ∂Q = ∫ᵉ ω, ENNReal.log (N ω) ∂Q :=
    le_antisymm (hN.eintegral_log_le hX) h
  have hX_bot : ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≠ ⊥ := h_eq ▸ hN_bot
  have hX_top : ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≠ ⊤ := h_eq ▸ h_top
  -- the expected logarithms, as Bochner integrals
  set f : Ω → ℝ := fun ω ↦ (ENNReal.log (X ω)).toReal
  set g : Ω → ℝ := fun ω ↦ (ENNReal.log (N ω)).toReal
  have hf : Integrable f Q :=
    integrable_toReal_of_eintegral_ne_bot_of_ne_top hX_meas.aemeasurable hX_bot hX_top
  have hg : Integrable g Q :=
    integrable_toReal_of_eintegral_ne_bot_of_ne_top hN_meas.aemeasurable hN_bot h_top
  have hfg : ∫ ω, f ω ∂Q = ∫ ω, g ω ∂Q := by
    rw [eintegral_eq_integral_toReal hX_meas.aemeasurable hX_bot hX_top,
      eintegral_eq_integral_toReal hN_meas.aemeasurable hN_bot h_top] at h_eq
    exact_mod_cast h_eq
  -- the ratio `X / N` has mean at most `Q univ`
  have hr_meas : Measurable fun ω ↦ X ω / N ω := hX.measurable.div hN.measurable
  have hr_le : ∫⁻ ω, X ω / N ω ∂Q ≤ Q univ := hN.lintegral_div_le_measure_univ hX
  have hr_ne_top : ∫⁻ ω, X ω / N ω ∂Q ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top Q univ) hr_le
  set r : Ω → ℝ := fun ω ↦ (X ω / N ω).toReal
  have hr : Integrable r Q := integrable_toReal_of_lintegral_ne_top hr_meas.aemeasurable hr_ne_top
  have hr_int : ∫ ω, r ω ∂Q ≤ Q.real univ := by
    rw [integral_toReal hr_meas.aemeasurable (ae_lt_top hr_meas hr_ne_top)]
    exact ENNReal.toReal_mono (measure_ne_top Q univ) hr_le
  -- almost surely, `X` and `N` are positive and finite
  have h_ae : ∀ᵐ ω ∂Q, X ω ≠ 0 ∧ X ω ≠ ∞ ∧ N ω ≠ 0 ∧ N ω ≠ ∞ := by
    filter_upwards [ae_ne_bot_of_eintegral_ne_bot hX_meas.aemeasurable hX_bot,
      ae_ne_top_of_eintegral_ne_top hX_meas.aemeasurable (eintegrable_of_eintegral_ne_bot hX_bot)
        hX_top, ae_ne_bot_of_eintegral_ne_bot hN_meas.aemeasurable hN_bot,
      ae_ne_top_of_eintegral_ne_top hN_meas.aemeasurable (eintegrable_of_eintegral_ne_bot hN_bot)
        h_top] with ω h1 h2 h3 h4
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
  -- `log (X / N) ≤ X / N - 1`, with equality only where `X = N`
  have h_pt : ∀ᵐ ω ∂Q, 0 ≤ r ω - 1 - (f ω - g ω) ∧ (r ω - 1 - (f ω - g ω) = 0 → X ω = N ω) := by
    filter_upwards [h_ae] with ω ⟨hX0, hXt, hN0, hNt⟩
    have ha : 0 < (X ω).toReal := ENNReal.toReal_pos hX0 hXt
    have hb : 0 < (N ω).toReal := ENNReal.toReal_pos hN0 hNt
    have hr_eq : r ω = (X ω).toReal / (N ω).toReal := ENNReal.toReal_div _ _
    have hlog : f ω - g ω = Real.log (r ω) := by
      simp only [f, g, ENNReal.log_pos_real hX0 hXt, ENNReal.log_pos_real hN0 hNt,
        EReal.toReal_coe, hr_eq, Real.log_div ha.ne' hb.ne']
    have hr_pos : 0 < r ω := hr_eq ▸ div_pos ha hb
    rw [hlog]
    refine ⟨by linarith [Real.log_le_sub_one_of_pos hr_pos], fun h0 ↦ ?_⟩
    by_contra hne
    have hr1 : r ω ≠ 1 := fun h1 ↦ hne <| (ENNReal.toReal_eq_toReal_iff' hXt hNt).1 <|
      (div_eq_one_iff_eq hb.ne').1 (hr_eq ▸ h1)
    linarith [Real.log_lt_sub_one_of_pos hr_pos hr1]
  -- the nonnegative gap has a nonpositive mean, hence vanishes almost surely
  have h_nonneg : 0 ≤ᵐ[Q] fun ω ↦ r ω - 1 - (f ω - g ω) := h_pt.mono fun ω h ↦ h.1
  have h_int : Integrable (fun ω ↦ r ω - 1 - (f ω - g ω)) Q :=
    (hr.sub (integrable_const 1)).sub (hf.sub hg)
  have h_zero : ∫ ω, r ω - 1 - (f ω - g ω) ∂Q = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae h_nonneg)
    rw [integral_sub (f := fun ω ↦ r ω - 1) (g := fun ω ↦ f ω - g ω)
        (hr.sub (integrable_const 1)) (hf.sub hg),
      integral_sub (f := r) hr (integrable_const 1), integral_sub hf hg, hfg, integral_const,
      smul_eq_mul, mul_one, sub_self, sub_zero]
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).1 h_zero, h_pt]
    with ω h0 h
  exact h.2 h0

/-- **Log-optimal e-variables are numeraires** [LRR25, Proposition 2.4]. For a finite measure `Q`
and a null `S` of measures of mass at most one, an e-variable whose expected logarithm under `Q`
is at least the largest e-power `maxEPower Q S = maxUtility Q S logUtility`, when this is finite,
is `Q`-almost surely equal to Statlib's numeraire `numeraire Q S`. -/
theorem IsEVar.ae_eq_numeraire_of_maxEPower_le [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsEVar X S) (h : maxEPower Q S ≤ ∫ᵉ ω, ENNReal.log (X ω) ∂Q)
    (h_top : maxEPower Q S ≠ ⊤) :
    X =ᵐ[Q] numeraire Q S := by
  rw [maxEPower_eq_eintegral_numeraire hS] at h h_top
  have hN := isNumeraire_numeraire Q hS
  exact hN.ae_eq_of_eintegral_log_le hX h (hN.eintegral_log_ne_bot hS) h_top

/-- **Log-optimal e-variables are numeraires** [LRR25, Proposition 2.4]. For a finite measure `Q`
and a null `S` of measures of mass at most one, an e-variable whose expected logarithm under `Q`
is at least the largest e-power `maxEPower Q S`, when this is finite, is a numeraire. -/
theorem IsEVar.isNumeraire_of_maxEPower_le [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsEVar X S) (h : maxEPower Q S ≤ ∫ᵉ ω, ENNReal.log (X ω) ∂Q)
    (h_top : maxEPower Q S ≠ ⊤) :
    IsNumeraire X S Q :=
  (isNumeraire_numeraire Q hS).congr hX (hX.ae_eq_numeraire_of_maxEPower_le hS h h_top)

end ProbabilityTheory
