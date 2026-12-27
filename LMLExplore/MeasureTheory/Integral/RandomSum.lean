/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import LMLExplore.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of sums up to a random time

Let `τ` be an almost everywhere finite, almost everywhere measurable function with values in
`WithTop ℕ`, such as a random time. The integral of the sum `∑ t < τ, g t` of the terms of a
sequence of functions is the series over `t` of the integrals of `g t` on the events `{t < τ}`. For
a stopping time, the event `{t < τ}` is known at time `t`, and each term can be computed by
conditioning on the information at that time: this is how Wald's identities are proved.

## Main statements

* `MeasureTheory.lintegral_sum_range_toNat_eq_tsum`:
  `∫⁻ ∑ t < τ, g t ∂μ = ∑' t, ∫⁻_{t < τ} g t ∂μ` for functions `g t` with values in `ℝ≥0∞` that are
  a.e.-measurable on `{t < τ}`.
* `MeasureTheory.lintegral_sum_range_toNat_le_mul`: if almost everywhere `g t ≤ C` for every `t`,
  then `∫⁻ ∑ t < τ, g t ∂μ ≤ C ∫⁻ τ ∂μ`, for any `τ`.
* `MeasureTheory.integrable_sum_range_toNat`, `MeasureTheory.integral_sum_range_toNat_eq_tsum`: for
  functions `g t` with values in a normed space, a.e.-strongly measurable on `{t < τ}`, if the
  series of the integrals of `‖g t‖` on the events `{t < τ}` is finite, then the sum
  `∑ t < τ, g t` is integrable and its integral is the series of the integrals of the `g t`.

## Implementation notes

The time takes its values in `WithTop ℕ`, as Mathlib's stopping times do. It is almost everywhere
finite because `ENat.toNat ⊤ = 0`: the sum over `range (ENat.toNat (τ ω))` is not the sum over the
`t < τ ω` where `τ ω = ⊤`.
-/

public section

open Finset
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {τ : Ω → WithTop ℕ}

/-- **Integral of a sum up to a random time.** For an a.e.-measurable, almost everywhere finite `τ`
with values in `WithTop ℕ` and functions `g t` with values in `ℝ≥0∞` that are a.e.-measurable on
`{t < τ}`, the integral of `∑ t < τ, g t` is the series of the integrals of `g t` on `{t < τ}`. -/
theorem lintegral_sum_range_toNat_eq_tsum (hτ : AEMeasurable τ μ) (hτ_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ t, AEMeasurable (g t) (μ.restrict {ω | (t : WithTop ℕ) < τ ω})) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂μ =
      ∑' t : ℕ, ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω}, g t ω ∂μ := by
  have hs (t : ℕ) := nullMeasurableSet_lt (aemeasurable_const (b := (t : WithTop ℕ))) hτ
  simp_rw [← lintegral_indicator₀ (hs _)]
  rw [← lintegral_tsum fun t ↦ (aemeasurable_indicator_iff₀ (hs t)).2 (hg t)]
  refine lintegral_congr_ae ?_
  filter_upwards [hτ_top] with ω hω using
    (LMLExplore.tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ g t ω).symm

/-- **Bounded functions up to a random time.** If almost everywhere `g t ≤ C` for every `t`, the
integral of the sum of the `g t` over `t < τ` is at most `C` times the integral of `τ`, for any `τ`
with values in `WithTop ℕ`, measurable or not. -/
lemma lintegral_sum_range_toNat_le_mul {g : ℕ → Ω → ℝ≥0∞} {C : ℝ≥0}
    (hg : ∀ᵐ ω ∂μ, ∀ t, g t ω ≤ C) (τ : Ω → WithTop ℕ) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂μ ≤ C * ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae (hg.mono fun ω hω ↦ ?_)
  calc ∑ t ∈ range (ENat.toNat (τ ω)), g t ω
  _ ≤ (ENat.toNat (τ ω) : ℝ≥0∞) * C := by
    simpa using sum_le_card_nsmul (range (ENat.toNat (τ ω))) _ _ fun t _ ↦ hω t
  _ ≤ C * ENat.toENNReal (τ ω) := by
    rw [mul_comm]
    gcongr
    exact_mod_cast ENat.toENNReal_mono (ENat.natCast_toNat_le_self (τ ω))

variable {E : Type*} [NormedAddCommGroup E] {g : ℕ → Ω → E}

/-- A sum up to an a.e.-measurable, almost everywhere finite random time `τ` of functions `g t` that
are a.e.-strongly measurable on `{t < τ}` is integrable when the series of the integrals of `‖g t‖`
on `{t < τ}` is finite. -/
theorem integrable_sum_range_toNat (hτ : AEMeasurable τ μ) (hτ_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hg : ∀ t, AEStronglyMeasurable (g t) (μ.restrict {ω | (t : WithTop ℕ) < τ ω}))
    (hg' : ∑' t : ℕ, ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω}, ‖g t ω‖ₑ ∂μ ≠ ∞) :
    Integrable (fun ω ↦ ∑ t ∈ range (ENat.toNat (τ ω)), g t ω) μ := by
  have hs (t : ℕ) := nullMeasurableSet_lt (aemeasurable_const (b := (t : WithTop ℕ))) hτ
  refine ⟨?_, (lintegral_mono fun ω ↦ eNorm_sum_le _ _).trans_lt ?_⟩
  · -- the sum is the limit of the partial sums of the series of the `g t` on `{t < τ}`
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n ω ↦ ∑ t ∈ range n, {ω | (t : WithTop ℕ) < τ ω}.indicator (g t) ω)
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦
        (aestronglyMeasurable_indicator_iff₀ (hs t)).2 (hg t)) ?_
    filter_upwards [hτ_top] with ω hω
    -- at a fixed `ω`, the indicators in `ω` and in `t` are both `if t < τ ω then g t ω else 0`
    exact (LMLExplore.hasSum_indicator_natCast_lt hω fun t ↦ g t ω).tendsto_sum_nat
  · rw [lintegral_sum_range_toNat_eq_tsum hτ hτ_top fun t ↦ (hg t).eNorm]
    exact hg'.lt_top

/-- **Bochner integral of a sum up to a random time.** For an a.e.-measurable, almost everywhere
finite `τ` with values in `WithTop ℕ` and functions `g t` with values in a normed space that are
a.e.-strongly measurable on `{t < τ}`, if the series of the integrals of `‖g t‖` on `{t < τ}` is
finite, then the integral of `∑ t < τ, g t` is the series of the integrals of `g t` on
`{t < τ}`. -/
theorem integral_sum_range_toNat_eq_tsum [NormedSpace ℝ E] (hτ : AEMeasurable τ μ)
    (hτ_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hg : ∀ t, AEStronglyMeasurable (g t) (μ.restrict {ω | (t : WithTop ℕ) < τ ω}))
    (hg' : ∑' t : ℕ, ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω}, ‖g t ω‖ₑ ∂μ ≠ ∞) :
    ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂μ =
      ∑' t : ℕ, ∫ ω in {ω | (t : WithTop ℕ) < τ ω}, g t ω ∂μ := by
  have hs (t : ℕ) := nullMeasurableSet_lt (aemeasurable_const (b := (t : WithTop ℕ))) hτ
  simp_rw [← integral_indicator₀ (hs _)]
  rw [← integral_tsum fun t ↦ (aestronglyMeasurable_indicator_iff₀ (hs t)).2 (hg t)]
  · refine integral_congr_ae ?_
    filter_upwards [hτ_top] with ω hω using
      (LMLExplore.tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ g t ω).symm
  · simp_rw [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator₀ (hs _)]
    exact hg'

end MeasureTheory
