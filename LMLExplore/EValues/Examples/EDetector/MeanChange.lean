/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.EValues.MeanNull.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LMLExplore.EValues.EDetector.Detectability
import LMLExplore.EValues.EDetector.Score
import LMLExplore.MeasureTheory.Constructions.UnitInterval
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Detection of a one-sided change of the mean

The observations are in `[0, 1]` and i.i.d., before a change with a law of mean at most `m`, and
after it with a law of mean greater than `m`. This is the null `meanNull (↑) (Iic m)` of
`LMLExplore/EValues/MeanNull/Basic.lean`, and the score `x - m` of one observation separates it from
the post-change laws. One e-detector, which does not know the post-change mean `m + δ`, detects
every such change after a number of observations of order `δ⁻² log γ` at the scale `γ`. No bound of
order `o(γ)` holds uniformly over the post-change laws, since they contain laws arbitrarily close
in total variation to a law of mean `m`; such a bound, of order `Δ⁻² log γ`, holds uniformly over
the laws of mean at least `m + Δ`, for each `Δ > 0`.

## Main statements

* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_log_meanNull_Iic_of_lt_integral`: for
  `0 ≤ m ≤ 1`, one e-detector with robust Lorden delay at most
  `16 / 3 / δ ^ 2 * log (8 * (1 + η⁻¹) / δ * γ)` at every scale `γ ≥ 1` under every law of mean
  `m + δ`, `δ > 0`, for a calibration slack `η > 0`.
* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_log_meanNull_Iic_of_add_le_integral`: for
  `0 ≤ m ≤ 1` and `Δ > 0`, one e-detector with delay at most
  `16 / 3 / Δ ^ 2 * log (4 * (1 + η⁻¹) * γ)` under every law of mean at least `m + Δ`.
* `ProbabilityTheory.not_exists_tendsto_iSup_lordenDelay_div_meanNull_Iic`: for `0 ≤ m < 1`, no
  family of fixed-horizon ARL-valid alarms has a worst-case delay of order `o(γ)` over the laws of
  mean greater than `m`.

## Implementation notes

The first two statements are the instances for the score `x - m` of the general statements of
`LMLExplore/EValues/EDetector/Score.lean`. The example is adapted from
`Ramdas2026Complete/Ram2026/Example4_14.lean` in `RemyDegenne/Ramdas2026Complete` at commit
`8021b21f454e6fbeca5799b3fe91e6641be177b9`, where the constants are not explicit.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {m η : ℝ}

/-- The score `x - m` of one observation in `[0, 1]` has absolute value at most `1`, for
`m ∈ [0, 1]`. -/
private lemma abs_apply_zero_sub_le_one (hm : m ∈ Icc (0 : ℝ) 1) (x : Fin 1 → unitInterval) :
    |(x 0 : ℝ) - m| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (x 0).property.1 (x 0).property.2 hm.1 hm.2

/-- The mean of the score `x - m` of one observation of law `Q` is the mean of `Q` minus `m`. -/
private lemma integral_pi_apply_zero_sub (Q : Measure unitInterval) [IsProbabilityMeasure Q] :
    ∫ x, ((x 0 : ℝ) - m) ∂Measure.pi (fun _ : Fin 1 ↦ Q) = ∫ x, (x : ℝ) ∂Q - m := by
  have h := unitInterval.integrable_subtypeVal Q
  rw [integral_comp_eval (μ := fun _ : Fin 1 ↦ Q) (i := 0) (f := fun x ↦ (x : ℝ) - m)
    (h.sub (integrable_const m)).aestronglyMeasurable, integral_sub_const h]

/-- The score `x - m` has nonpositive means under the laws of mean at most `m`. -/
private lemma integral_pi_apply_zero_sub_nonpos :
    ∀ P ∈ meanNull ((↑) : unitInterval → ℝ) (Iic m),
      ∫ x, ((x 0 : ℝ) - m) ∂Measure.pi (fun _ : Fin 1 ↦ P) ≤ 0 := fun P hP ↦ by
  have := isProbabilityMeasure_of_mem_meanNull hP
  rw [integral_pi_apply_zero_sub]
  exact sub_nonpos.2 (integral_mem_of_mem_meanNull hP)

/-- **One e-detector for all upward changes of the mean** [Ram26, Example 4.14]. For
`m ∈ [0, 1]` and `η > 0`, there is an e-detector `D` for i.i.d. observations in `[0, 1]` of mean at
most `m`, vanishing at time `0`, whose threshold family is calibrated with slack `η`, and whose
threshold rule at every `γ ≥ 1` has robust Lorden delay at most
`16 / 3 / δ ^ 2 * log (8 * (1 + η⁻¹) / δ * γ)` under every probability measure `Q` on `[0, 1]` of
mean `m + δ` with `δ > 0`. -/
theorem exists_isEDetector_lordenDelay_le_log_meanNull_Iic_of_lt_integral (hm : m ∈ Icc (0 : ℝ) 1)
    (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → unitInterval) → ℝ≥0∞,
      IsEDetector D Filtration.piLT (iidNull (meanNull (↑) (Iic m))) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull (meanNull (↑) (Iic m))) η ∧
      ∀ (Q : Measure unitInterval) [IsProbabilityMeasure Q], m < ∫ x, (x : ℝ) ∂Q →
        ∀ γ : ℝ, 1 ≤ γ →
          lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1)
            (meanNull (↑) (Iic m)) Q ≤
            ENNReal.ofReal (16 / 3 / (∫ x, (x : ℝ) ∂Q - m) ^ 2 *
              Real.log (8 * (1 + η⁻¹) / (∫ x, (x : ℝ) ∂Q - m) * γ)) := by
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_log_of_integral_pos
    (fun _ ↦ isProbabilityMeasure_of_mem_meanNull) one_ne_zero
    (by fun_prop : Measurable fun x : Fin 1 → unitInterval ↦ (x 0 : ℝ) - m)
    (abs_apply_zero_sub_le_one hm) integral_pi_apply_zero_sub_nonpos hη
  refine ⟨D, hD, hD0, hcal, fun Q _ hQ γ hγ ↦ ?_⟩
  have h := hdelay Q (by rw [integral_pi_apply_zero_sub]; exact sub_pos.2 hQ) γ hγ
  rw [integral_pi_apply_zero_sub] at h
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Nat.cast_one, one_div_pow, mul_one, mul_one_div, mul_one_div]

/-- **One e-detector for the changes of the mean by at least `Δ`** [Ram26, Example 4.14]. For
`m ∈ [0, 1]`, `Δ > 0` and `η > 0`, there is an e-detector `D` for i.i.d. observations in `[0, 1]` of
mean at most `m`, vanishing at time `0`, whose threshold family is calibrated with slack `η`, and
whose threshold rule at every `γ ≥ 1` has robust Lorden delay at most
`16 / 3 / Δ ^ 2 * log (4 * (1 + η⁻¹) * γ)` under every probability measure on `[0, 1]` of mean at
least `m + Δ`. -/
theorem exists_isEDetector_lordenDelay_le_log_meanNull_Iic_of_add_le_integral
    (hm : m ∈ Icc (0 : ℝ) 1) {Δ : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → unitInterval) → ℝ≥0∞,
      IsEDetector D Filtration.piLT (iidNull (meanNull (↑) (Iic m))) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull (meanNull (↑) (Iic m))) η ∧
      ∀ (Q : Measure unitInterval) [IsProbabilityMeasure Q], m + Δ ≤ ∫ x, (x : ℝ) ∂Q →
        ∀ γ : ℝ, 1 ≤ γ →
          lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1)
            (meanNull (↑) (Iic m)) Q ≤
            ENNReal.ofReal (16 / 3 / Δ ^ 2 * Real.log (4 * (1 + η⁻¹) * γ)) := by
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_log_of_le_integral
    (fun _ ↦ isProbabilityMeasure_of_mem_meanNull) one_ne_zero
    (by fun_prop : Measurable fun x : Fin 1 → unitInterval ↦ (x 0 : ℝ) - m)
    (abs_apply_zero_sub_le_one hm) integral_pi_apply_zero_sub_nonpos hΔ hη
  refine ⟨D, hD, hD0, hcal, fun Q _ hQ γ hγ ↦ ?_⟩
  refine (hdelay Q (by rw [integral_pi_apply_zero_sub]; linarith) γ hγ).trans_eq
    (congrArg ENNReal.ofReal ?_)
  rw [Nat.cast_one, one_div_pow, mul_one, mul_one_div]

/-- **No uniform detection of the upward changes of the mean** [Ram26, Example 4.14]. For
`0 ≤ m < 1`, no family of alarms that are fixed-horizon ARL-valid at the scales `γ ≥ 1` for i.i.d.
observations in `[0, 1]` of mean at most `m` has a supremum of robust Lorden delays, over the
probability measures on `[0, 1]` of mean greater than `m`, of order `o(γ)`. -/
theorem not_exists_tendsto_iSup_lordenDelay_div_meanNull_Iic (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ¬ ∃ T : ℝ → (ℕ → unitInterval) → WithTop ℕ,
      (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid (T γ) Filtration.piLT
        (iidNull (meanNull (↑) (Iic m))) (ENNReal.ofReal γ)) ∧
      Tendsto (fun γ : ℝ ↦
        (⨆ Q ∈ {Q : Measure unitInterval | IsProbabilityMeasure Q ∧ m < ∫ x, (x : ℝ) ∂Q},
          lordenDelay (T γ) (meanNull (↑) (Iic m)) Q) / ENNReal.ofReal γ) atTop (𝓝 0) := by
  set x₀ : unitInterval := ⟨m, hm0, hm1.le⟩
  refine not_exists_tendsto_iSup_lordenDelay_div_of_tvDist_lt (P₀ := Measure.dirac x₀)
    (fun _ ↦ isProbabilityMeasure_of_mem_meanNull) (fun _ hQ ↦ hQ.1)
    (mem_meanNull_iff.2 ⟨inferInstance, unitInterval.integrable_subtypeVal _, by simp [x₀]⟩)
    fun ε hε ↦ ?_
  -- the mixture of the point masses at `m` and `1`, with a small weight on `1`
  obtain ⟨α, hα0, hα⟩ : ∃ α : ℝ≥0, 0 < α ∧ α < min 1 (ε / 2).toNNReal :=
    exists_between (lt_min one_pos (Real.toNNReal_pos.2 (half_pos hε)))
  have hα1 : α ≤ 1 := (hα.trans_le (min_le_left _ _)).le
  have hαε : (α : ℝ) < ε / 2 := by
    simpa [(half_pos hε).le] using NNReal.coe_lt_coe.2 (hα.trans_le (min_le_right _ _))
  have hprob : IsProbabilityMeasure
      ((1 - α) • Measure.dirac x₀ + α • Measure.dirac (1 : unitInterval)) :=
    ⟨by simpa using tsub_add_cancel_of_le (ENNReal.coe_le_one_iff.2 hα1)⟩
  refine ⟨(1 - α) • Measure.dirac x₀ + α • Measure.dirac 1, ⟨hprob, ?_⟩,
    (tvDist_one_sub_smul_add_smul_le hα1).trans_lt (by linarith)⟩
  have hα0' : (0 : ℝ) < α := hα0
  rw [integral_add_measure ((unitInterval.integrable_subtypeVal _).smul_measure_nnreal)
    ((unitInterval.integrable_subtypeVal _).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  simp only [integral_dirac, x₀, NNReal.smul_def, NNReal.coe_sub hα1, smul_eq_mul]
  simp only [NNReal.coe_one, Icc.coe_one]
  nlinarith

end ProbabilityTheory
