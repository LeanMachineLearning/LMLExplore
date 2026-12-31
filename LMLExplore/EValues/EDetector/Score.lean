/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Algebra.Order.Field.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.EValues.EDetector.Detectability
import LMLExplore.EValues.PowerOne.FiniteBlock
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable

/-!
# Detection delays from one bounded score

Observations are i.i.d. on a measurable space `𝓧`, before a change with a law in a null `S₁` of
probability measures. A **score** is a function `h` of `n` observations with `|h| ≤ C` and
nonpositive means under the null. It separates from the null the post-change laws `Q` under which
its mean `δ = ∫ h ∂Q ^ n` is positive, and the bets `1 + h / c`, `c ≥ 2 C`, detect the change to
such a `Q`: for `c` between `2 C ^ 2 / δ` and `4 C ^ 2 / δ`, the logarithm of the bet has mean at
least `3 / 16 * (δ / C) ^ 2` under `Q ^ n`
(`MeasureTheory.three_div_sixteen_mul_sq_le_integral_log_one_add_div`).

The e-detector that mixes the bets of the dyadic scales `c = 2 C, 4 C, 8 C, …` does not know `δ`,
and detects every such change after a number of observations of order `n (C / δ) ^ 2 log γ` at the
scale `γ`. A lower bound `Δ` on the means allows a single bet, and removes a term `log (C / δ)`
from the delay. These are the explicit forms, for one score, of
`ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_scores` and
`ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_add_le_integral`, and the detectors of a
change of the mean of bounded observations [Ram26, Example 4.14] are instances.

## Main statements

* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_log_of_integral_pos`: one e-detector with
  robust Lorden delay at most `16 / 3 * n * (C / δ) ^ 2 * log (8 * (1 + η⁻¹) * (C / δ) * γ)` at
  every scale `γ ≥ 1` under every law `Q` with `δ = ∫ h ∂Q ^ n > 0`, for a calibration slack
  `η > 0`.
* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_log_of_le_integral`: for `Δ > 0`, one
  e-detector with delay at most `16 / 3 * n * (C / Δ) ^ 2 * log (4 * (1 + η⁻¹) * γ)` under every
  law `Q` with `Δ ≤ ∫ h ∂Q ^ n`.

## Implementation notes

The dyadic mixture of bets and the choice of the scale are adapted from
`Ramdas2026Complete/Ram2026/Example4_14.lean` in `RemyDegenne/Ramdas2026Complete` at commit
`8021b21f454e6fbeca5799b3fe91e6641be177b9`, where they are stated for the score `x - m` on `[0, 1]`
and with constants that are not explicit.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2, §4.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {n : ℕ}
  {h : (Fin n → 𝓧) → ℝ} {C η : ℝ}

/-- The mean of a score with `|h| ≤ C` under a product of probability measures is at most `C`. -/
private lemma integral_pi_le (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hhC : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q) ≤ C :=
  (abs_le.1 (LMLExplore.abs_integral_le_of_abs_le hhC)).2

/-- **One e-detector from the bets of a score at several scales.** For a score `h` of `n ≠ 0`
observations with `|h| ≤ C` and nonpositive means under a null of probability measures, and scales
`c i > 0` with `c i ≥ 2 C`, the bets `1 + h / c i` give an e-detector whose delay under `Q` is at
most `16 / 3 * n * (C / Δ) ^ 2 * log (2 ^ (i + 2) * (1 + η⁻¹) * γ)` for every `Δ > 0` with
`Δ ≤ ∫ h ∂Q ^ n` and every `i` with `2 C ^ 2 ≤ c i * Δ ≤ 4 C ^ 2`. -/
private lemma exists_isEDetector_lordenDelay_le_log_of_scales
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hn : n ≠ 0) (hh : Measurable h)
    (hhC : ∀ x, |h x| ≤ C) (hnull : ∀ P ∈ S₁, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0)
    (hη : 0 < η) {c : ℕ → ℝ} (hc0 : ∀ i, 0 < c i) (hc : ∀ i, 2 * C ≤ c i) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (Δ : ℝ) (i : ℕ), 0 < Δ →
        Δ ≤ ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q) → 2 * C ^ 2 ≤ c i * Δ → c i * Δ ≤ 4 * C ^ 2 →
          ∀ γ : ℝ, 1 ≤ γ → lordenDelay
            (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
            ENNReal.ofReal
              (16 / 3 * n * (C / Δ) ^ 2 * Real.log (2 ^ (i + 2) * (1 + η⁻¹) * γ)) := by
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_of_bets
    (m := fun _ ↦ n) (fun _ ↦ hn) (g := fun i x ↦ Real.log (1 + h x / c i))
    (fun i ↦ by fun_prop) (C := fun _ ↦ Real.log 2)
    (fun i x ↦ (le_abs_self _).trans (Real.abs_log_one_add_le_log_two
      (LMLExplore.abs_div_le_half_of_two_mul_abs_le (by linarith [hhC x, hc i]))))
    (fun i ↦ isEVar_exp_log_one_add_div hS₁ hh (hc0 i) (hc i) hhC hnull) hη
  refine ⟨D, hD, hD0, hcal, fun Q _ Δ i hΔ hQ h1 h2 γ hγ ↦ ?_⟩
  have hC : 0 < C := hΔ.trans_le (hQ.trans (integral_pi_le Q hhC))
  refine (hdelay i (3 / 16 * (Δ / C) ^ 2) (by positivity) Q
    (three_div_sixteen_mul_sq_le_integral_log_one_add_div hh.aemeasurable (ae_of_all _ hhC) hΔ hQ
      h1 h2) γ hγ S₁).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  field_simp
  ring

/-- **One e-detector for all positive means of a score** [Ram26, Example 4.14], generalized from the
score `x - m` on `[0, 1]`. Let `h` be a measurable score of `n ≠ 0` observations with `|h| ≤ C`
and `∫ h ∂P ^ n ≤ 0` for every `P` of a null `S₁` of probability measures. For every
`η > 0`, there is an e-detector `D` for the i.i.d. null, vanishing at time `0`, whose threshold
family is calibrated with slack `η`, and whose threshold rule at every `γ ≥ 1` has robust Lorden
delay at most `16 / 3 * n * (C / δ) ^ 2 * log (8 * (1 + η⁻¹) * (C / δ) * γ)` under every probability
measure `Q` with `δ = ∫ h ∂Q ^ n > 0`. -/
theorem exists_isEDetector_lordenDelay_le_log_of_integral_pos
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hn : n ≠ 0) (hh : Measurable h)
    (hhC : ∀ x, |h x| ≤ C) (hnull : ∀ P ∈ S₁, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0)
    (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        0 < ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q) → ∀ γ : ℝ, 1 ≤ γ →
          lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
            ENNReal.ofReal (16 / 3 * n * (C / ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)) ^ 2 *
              Real.log (8 * (1 + η⁻¹) * (C / ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)) * γ)) := by
  -- the dyadic scales `C 2 ^ (i + 1)`; for `C ≤ 0`, no law has a positive mean
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_log_of_scales hS₁ hn hh
    hhC hnull hη (c := fun i ↦ if 0 < C then C * 2 ^ (i + 1) else 1)
    (fun i ↦ by split_ifs <;> positivity) fun i ↦ by
      split_ifs with hC
      · rw [pow_succ]
        nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := i)]
      · linarith
  refine ⟨D, hD, hD0, hcal, fun Q _ hQ γ hγ ↦ ?_⟩
  set δ := ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)
  have hδC : δ ≤ C := integral_pi_le Q hhC
  have hC : 0 < C := hQ.trans_le hδC
  -- the scale `i` with `2 ^ i ≤ 2 C / δ < 2 ^ (i + 1)`
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near (x := 2 * C / δ) (y := 2)
    ((one_le_div hQ).2 (by linarith)) one_lt_two
  rw [le_div_iff₀ hQ] at hi
  rw [div_lt_iff₀ hQ] at hi'
  refine (hdelay Q δ i hQ le_rfl (by rw [ite_eq_left hC]; nlinarith)
    (by rw [ite_eq_left hC, pow_succ]; nlinarith) γ hγ).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr 16 / 3 * n * (C / δ) ^ 2 * Real.log (?_ * γ)
  -- `2 ^ (i + 2) ≤ 8 C / δ`
  calc (2 : ℝ) ^ (i + 2) * (1 + η⁻¹)
  _ = 4 * (2 ^ i * δ) / δ * (1 + η⁻¹) := by field_simp; ring
  _ ≤ 4 * (2 * C) / δ * (1 + η⁻¹) := by gcongr
  _ = 8 * (1 + η⁻¹) * (C / δ) := by ring

/-- **One e-detector for the means of a score at least `Δ`** [Ram26, Example 4.14], generalized from
the score `x - m` on `[0, 1]`. Let `h` be a measurable score of `n ≠ 0` observations with `|h| ≤ C`
and `∫ h ∂P ^ n ≤ 0` for every `P` of a null `S₁` of probability measures, and let `Δ > 0`.
For every `η > 0`, there is an e-detector `D` for the i.i.d. null, vanishing at time `0`, whose
threshold family is calibrated with slack `η`, and whose threshold rule at every `γ ≥ 1` has robust
Lorden delay at most `16 / 3 * n * (C / Δ) ^ 2 * log (4 * (1 + η⁻¹) * γ)` under every probability
measure `Q` with `Δ ≤ ∫ h ∂Q ^ n`. -/
theorem exists_isEDetector_lordenDelay_le_log_of_le_integral
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hn : n ≠ 0) (hh : Measurable h)
    (hhC : ∀ x, |h x| ≤ C) (hnull : ∀ P ∈ S₁, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        Δ ≤ ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q) → ∀ γ : ℝ, 1 ≤ γ →
          lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
            ENNReal.ofReal
              (16 / 3 * n * (C / Δ) ^ 2 * Real.log (4 * (1 + η⁻¹) * γ)) := by
  -- the single scale `4 C ^ 2 / Δ`; for `C < Δ`, no law has a mean at least `Δ`
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_log_of_scales hS₁ hn hh
    hhC hnull hη (c := fun _ ↦ if Δ ≤ C then 4 * C ^ 2 / Δ else max 1 (2 * C))
    (fun _ ↦ by
      split_ifs with hΔC
      · have := hΔ.trans_le hΔC
        positivity
      · positivity) fun _ ↦ by
      split_ifs with hΔC
      · exact (le_div_iff₀ hΔ).2 (by nlinarith)
      · exact le_max_right _ _
  refine ⟨D, hD, hD0, hcal, fun Q _ hQ γ hγ ↦ ?_⟩
  have hc : (if Δ ≤ C then 4 * C ^ 2 / Δ else max 1 (2 * C)) * Δ = 4 * C ^ 2 := by
    rw [ite_eq_left (hQ.trans (integral_pi_le Q hhC)), div_mul_cancel₀ _ hΔ.ne']
  refine (hdelay Q Δ 0 hΔ hQ (by rw [hc]; nlinarith) hc.le γ hγ).trans_eq ?_
  norm_num

end ProbabilityTheory
