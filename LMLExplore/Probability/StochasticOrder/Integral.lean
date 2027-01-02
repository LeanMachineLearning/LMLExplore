/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.MeasureTheory.Integral.Layercake
import LMLExplore.MeasureTheory.Measure.Interval

/-!
# The case of equality in the stochastic order for measures on `[0, ∞]`

A measure `μ` on `ℝ≥0∞` is smaller than a measure `ν` in the usual stochastic order when
`μ (Ioi x) ≤ ν (Ioi x)` for every `x`. By the layer cake formula, `∫⁻ x, x ∂μ ≤ ∫⁻ x, x ∂ν`. If the
two integrals are equal and finite, then the two measures are equal on `(0, ∞]`. The measures do not
have to be finite, and nothing is said on their masses at `0`.

Tau Ceti has the case of equality for two probability measures on `ℝ`, with the integrals of a
strictly increasing function that is integrable for both measures:
`MeasureTheory.Measure.eq_of_cdf_le_of_integral_eq`.

## Main statements

* `MeasureTheory.Measure.restrict_Ioi_zero_eq_of_measure_Ioi_le_of_lintegral_le`: the case of
  equality, with the comparison of the tails at the points `x ≠ 0`.

## Implementation notes

Adapted from a step of a proof in `EValuesResearch/Results/PostHocAdmissibility/Sufficiency.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {μ ν : Measure ℝ≥0∞}

/-- **The case of equality in the stochastic order.** Let `μ` and `ν` be measures on `[0, ∞]` such
that `μ (Ioi x) ≤ ν (Ioi x)` for every `x ≠ 0`, and such that `∫⁻ x, x ∂ν ≤ ∫⁻ x, x ∂μ`, with
`∫⁻ x, x ∂μ` finite. Then `μ` and `ν` are equal on `(0, ∞]`. -/
theorem restrict_Ioi_zero_eq_of_measure_Ioi_le_of_lintegral_le (h : ∀ x ≠ 0, μ (Ioi x) ≤ ν (Ioi x))
    (hνμ : ∫⁻ x, x ∂ν ≤ ∫⁻ x, x ∂μ) (hμ : ∫⁻ x, x ∂μ ≠ ∞) :
    μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
  have hanti (ρ : Measure ℝ≥0∞) : Antitone fun t : ℝ ↦ ρ (Ioi (.ofReal t)) := fun s t hst ↦
    measure_mono (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal hst))
  -- by the layer cake formula, the tails are equal at almost every level
  have hae : ∀ᵐ t : ℝ, t ∈ Ioi 0 → μ (Ioi (.ofReal t)) = ν (Ioi (.ofReal t)) := by
    have hlayer (ρ : Measure ℝ≥0∞) :
        ∫⁻ x, x ∂ρ = ∫⁻ t in Ioi (0 : ℝ), ρ (Ioi (.ofReal t)) :=
      lintegral_eq_lintegral_measure_ofReal_lt ρ aemeasurable_id
    rw [hlayer, hlayer] at hνμ
    rw [hlayer] at hμ
    exact (ae_restrict_iff' measurableSet_Ioi).1 <| ae_eq_of_ae_le_of_lintegral_le
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ h _ (ENNReal.ofReal_pos.2 ht).ne')
      hμ (hanti ν).measurable.aemeasurable hνμ
  -- hence at every level, since they are right-continuous
  have heq (x : ℝ≥0∞) (hx : x ≠ 0) : μ (Ioi x) = ν (Ioi x) := by
    rcases eq_or_ne x ∞ with rfl | hx'
    · simp
    refine (h x hx).antisymm (le_of_tendsto_of_frequently (tendsto_measure_Ioi_nhdsGT ν x)
      ((nhdsGT_basis_of_exists_gt ⟨∞, hx'.lt_top⟩).frequently_iff.2 fun y hxy ↦ ?_))
    obtain ⟨c, hxc, hcy⟩ := exists_between hxy
    obtain ⟨t, ht, hxt, htc⟩ := (dense_of_ae hae).exists_between
      ((ENNReal.toReal_lt_toReal hx' hcy.ne_top).2 hxc)
    have ht0 : 0 < t := ENNReal.toReal_nonneg.trans_lt hxt
    have hxt' : x < .ofReal t := (ENNReal.lt_ofReal_iff_toReal_lt hx').2 hxt
    have htc' : .ofReal t < c := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hcy.ne_top).2 htc
    exact ⟨.ofReal t, ⟨hxt', htc'.trans hcy⟩,
      (ht ht0).symm.trans_le (measure_mono (Ioi_subset_Ioi hxt'.le))⟩
  refine restrict_Ioi_eq_of_forall_measure_Ioi_eq (fun x hx ↦ ?_) fun x hx ↦ heq x hx.ne'
  -- the tails are finite by Markov's inequality
  refine ne_top_of_le_ne_top (ENNReal.lt_top_of_mul_ne_top_right ?_ hx.ne').ne
    (measure_mono Ioi_subset_Ici_self)
  exact ne_top_of_le_ne_top hμ (mul_meas_ge_le_lintegral measurable_id x)

end MeasureTheory.Measure
