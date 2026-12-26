/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import LMLExplore.Data.ENat.Basic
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
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {τ : Ω → WithTop ℕ}

private lemma nullMeasurableSet_natCast_lt (hτ : AEMeasurable τ μ) (t : ℕ) :
    NullMeasurableSet {ω | (t : WithTop ℕ) < τ ω} μ :=
  hτ.nullMeasurableSet_preimage (.of_discrete (s := Set.Ioi (t : WithTop ℕ)))

/-- **Integral of a sum up to a random time.** For an a.e.-measurable, almost everywhere finite `τ`
with values in `WithTop ℕ` and functions `g t` with values in `ℝ≥0∞` that are a.e.-measurable on
`{t < τ}`, the integral of `∑ t < τ, g t` is the series of the integrals of `g t` on `{t < τ}`. -/
theorem lintegral_sum_range_toNat_eq_tsum (hτ : AEMeasurable τ μ) (hτ_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ t, AEMeasurable (g t) (μ.restrict {ω | (t : WithTop ℕ) < τ ω})) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂μ =
      ∑' t : ℕ, ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω}, g t ω ∂μ := by
  have hs := nullMeasurableSet_natCast_lt hτ
  simp_rw [← lintegral_indicator₀ (hs _)]
  rw [← lintegral_tsum fun t ↦ (aemeasurable_indicator_iff₀ (hs t)).2 (hg t)]
  refine lintegral_congr_ae ?_
  filter_upwards [hτ_top] with ω hω using
    (LMLExplore.tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ g t ω).symm

variable {E : Type*} [NormedAddCommGroup E] {g : ℕ → Ω → E}

/-- A sum up to an a.e.-measurable, almost everywhere finite random time `τ` of functions `g t` that
are a.e.-strongly measurable on `{t < τ}` is integrable when the series of the integrals of `‖g t‖`
on `{t < τ}` is finite. -/
theorem integrable_sum_range_toNat (hτ : AEMeasurable τ μ) (hτ_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hg : ∀ t, AEStronglyMeasurable (g t) (μ.restrict {ω | (t : WithTop ℕ) < τ ω}))
    (hg' : ∑' t : ℕ, ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω}, ‖g t ω‖ₑ ∂μ ≠ ∞) :
    Integrable (fun ω ↦ ∑ t ∈ range (ENat.toNat (τ ω)), g t ω) μ := by
  have hs := nullMeasurableSet_natCast_lt hτ
  refine ⟨?_, (lintegral_mono fun ω ↦ eNorm_sum_le _ _).trans_lt ?_⟩
  · -- the sum is the limit of the partial sums of the series of the `g t` on `{t < τ}`
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n ω ↦ ∑ t ∈ range n, {ω | (t : WithTop ℕ) < τ ω}.indicator (g t) ω)
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦
        (aestronglyMeasurable_indicator_iff₀ (hs t)).2 (hg t)) ?_
    filter_upwards [hτ_top] with ω hω
    obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast_of_ne_top hω
    refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn ↦ ?_
    refine (tsum_eq_sum (s := range n) fun t ht ↦ ?_).symm.trans
      (LMLExplore.tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ g t ω)
    refine Set.indicator_of_notMem (fun ht' : (t : WithTop ℕ) < τ ω ↦ ht ?_) _
    rw [hm, Nat.cast_lt] at ht'
    exact mem_range.2 (ht'.trans_le hn)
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
  have hs := nullMeasurableSet_natCast_lt hτ
  simp_rw [← integral_indicator₀ (hs _)]
  rw [← integral_tsum fun t ↦ (aestronglyMeasurable_indicator_iff₀ (hs t)).2 (hg t)]
  · refine integral_congr_ae ?_
    filter_upwards [hτ_top] with ω hω using
      (LMLExplore.tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ g t ω).symm
  · simp_rw [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator₀ (hs _)]
    exact hg'

end MeasureTheory
