/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Martingale.Basic

/-!
# Criteria for martingales and supermartingales in discrete time

The partial sums of integrable increments `ζ t`, measurable for `ℱ (t + 1)` with
`E[ζ t | ℱ t] = 0`, are a martingale.

Mathlib's `MeasureTheory.supermartingale_of_setIntegral_succ_le` asks for the integrability of
every `f n`. For an almost surely nonnegative process, the comparison of the set integrals can be
made in `ℝ≥0∞`, where it needs no integrability, and integrability then propagates from `f 0`.

## Main statements

* `LMLExplore.martingale_sum_range_of_condExp_eq_zero`: the partial sums of integrable martingale
  increments with values in a Banach space are a martingale.
* `LMLExplore.supermartingale_of_setLIntegral_succ_le`: an adapted, a.s. nonnegative process with
  `f 0` integrable whose lower Lebesgue set integrals over `s ∈ ℱ n` do not increase from `n` to
  `n + 1` is a supermartingale.

## References

* The proof of the supermartingale criterion is adapted from the formalization in the LMLPapers
  project (`LMLPapers/LeanMachineLearning/ForMathlib/Probability/Martingale/IndepIncrements.lean`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace LMLExplore

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The partial sums of martingale increments are a martingale.** Let `ζ t`, with values in a
Banach space, be strongly measurable for `ℱ (t + 1)` and integrable, with `E[ζ t | ℱ t] = 0`, under
a finite measure. Then the sums `∑ t < m, ζ t` are a martingale. -/
theorem martingale_sum_range_of_condExp_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ζ : ℕ → Ω → E}
    (hζ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ζ t)) (hζ_int : ∀ t, Integrable (ζ t) μ)
    (hζ_mean : ∀ t, μ[ζ t | ℱ t] =ᵐ[μ] 0) :
    Martingale (fun m ω ↦ ∑ t ∈ range m, ζ t ω) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun m ↦ ?_) (fun m ↦ ?_) fun m ↦ ?_
  · exact stronglyMeasurable_fun_sum _ fun t ht ↦
      (hζ t).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 ht)))
  · exact integrable_finsetSum _ fun t _ ↦ hζ_int t
  · refine (condExp_congr_ae (.of_forall fun ω ↦ ?_)).trans (hζ_mean m)
    simp [sum_range_succ]

/-- An adapted, almost surely nonnegative process `f` with `f 0` integrable, such that
`∫⁻ ω in s, f (n + 1) ω ∂μ ≤ ∫⁻ ω in s, f n ω ∂μ` for every `s ∈ ℱ n`, is a supermartingale. -/
theorem supermartingale_of_setLIntegral_succ_le [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : ℕ → Ω → ℝ} (hf : Adapted ℱ f) (hf_nonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hf0 : Integrable (f 0) μ)
    (hle : ∀ n, ∀ s, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, ENNReal.ofReal (f (n + 1) ω) ∂μ ≤ ∫⁻ ω in s, ENNReal.ofReal (f n ω) ∂μ) :
    Supermartingale f ℱ μ := by
  have hfm : ∀ n, Measurable (f n) := fun n ↦ (hf n).mono (ℱ.le n) le_rfl
  have hfin : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ < ∞ := by
    intro n
    induction n with
    | zero => exact (hasFiniteIntegral_iff_ofReal (hf_nonneg 0)).1 hf0.2
    | succ n ih =>
      refine lt_of_le_of_lt ?_ ih
      simpa using hle n Set.univ MeasurableSet.univ
  have hint : ∀ n, Integrable (f n) μ := fun n ↦
    ⟨(hfm n).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hf_nonneg n)).2 (hfin n)⟩
  refine supermartingale_of_setIntegral_succ_le (fun n ↦ (hf n).stronglyMeasurable) hint ?_
  intro n s hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hf_nonneg (n + 1)))
      (hfm (n + 1)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hf_nonneg n))
      (hfm n).aestronglyMeasurable]
  exact ENNReal.toReal_mono ((setLIntegral_le_lintegral _ _).trans_lt (hfin n)).ne (hle n s hs)

end LMLExplore
