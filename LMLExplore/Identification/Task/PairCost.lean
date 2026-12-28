/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.ExpFamily
import LMLExplore.Topology.Order.Compact

/-!
# The cost of moving two arms to a common mean

Consider two arms with means `x₁` and `x₂` in an interval `S`, whose laws have the divergences `d₁`
and `d₂`: moving the mean of the arm `i` from `x` to `z` costs `dᵢ(x, z)` for each of its samples.
With the weights `w₁` and `w₂`, the cost of moving both arms to a common mean is
`pairCost d₁ d₂ x₁ x₂ w₁ w₂ = min_z (w₁ d₁(x₁, z) + w₂ d₂(x₂, z))`, the minimum over the `z` between
`x₁` and `x₂`. In best arm identification, it is the cost of the alternatives in which the arm of
mean `x₂ ≤ x₁` beats the arm of mean `x₁` [GK16, Section 2], since the cheapest of them move
both means to the same point (`IsDivergenceOn.pairCost_le_of_le`).

The two arms may have different divergences, for example those of two exponential families with the
same interval of means, or of Gaussian laws with two known variances. When both divergences are that
of one exponential family, the minimum is attained at the weighted mean
`(w₁ x₁ + w₂ x₂) / (w₁ + w₂)` [GK16, Lemma 3], and the cost of the pair has the closed form
`MeasureTheory.Measure.expFamilyPairCost` (`pairCost_expFamilyDiv`). For Gaussian arms with
variances `v₁` and `v₂`, the minimum is attained at the mean weighted by `w₁ / v₁` and `w₂ / v₂`,
and the cost is `(x₁ - x₂)² / (2 (v₁ / w₁ + v₂ / w₂))` (`pairCost_expFamilyDiv_gaussianReal`). For
two families there is no such formula in general. The properties of the cost used in the analysis of
best arm identification hold nevertheless: it is continuous in the means and in the weights, and,
for divergences differentiable in their second argument
(`IsDifferentiableDivergenceOn`) and distinct means, it is strictly increasing in the weight of the
second arm when the weight of the first arm is positive, and two pairs of nonnegative weights at
which the cost equals its value at their midpoint are proportional. The last two properties come
from the first-order condition `w₁ ∂d₁(x₁, z) + w₂ ∂d₂(x₂, z) = 0` at a minimizer `z`. Finally,
the cost is a minimum of functions linear in the weights, so that it increases in every direction of
the weights in which the functions that attain the minimum increase.

## Main definitions

* `LMLExplore.Identification.pairCost d₁ d₂ x₁ x₂ w₁ w₂`: the cost of moving two arms of means `x₁`
  and `x₂` to a common mean, with the weights `w₁` and `w₂`.

## Main statements

All statements are about divergences `d₁` and `d₂` on an interval `S` and means in `S`. The weights
are nonnegative, except in `exists_pairCost_eq`, `eventually_pairCost_lt_pairCost_add_mul` and
`continuousOn_pairCost`, where they are arbitrary.

* `LMLExplore.Identification.IsDivergenceOn.exists_pairCost_eq`: the minimum is attained.
* `LMLExplore.Identification.IsDivergenceOn.pairCost_le`: the cost of the pair is at most
  `w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` for every `z ∈ S`;
  `LMLExplore.Identification.IsDivergenceOn.pairCost_le_of_le`: for `x₂ ≤ x₁`, it is at most
  `w₁ d₁(x₁, y₁) + w₂ d₂(x₂, y₂)` for all `y₁ ≤ y₂` in `S`.
* `LMLExplore.Identification.IsDivergenceOn.ofReal_pairCost_eq_iInf`: the cost of the pair is the
  infimum of `w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` over `z ∈ S`.
* `LMLExplore.Identification.IsDivergenceOn.pairCost_pos`: the cost is positive for distinct means
  and positive weights.
* `LMLExplore.Identification.IsDivergenceOn.eventually_pairCost_lt_pairCost_add_mul`: if
  `u₁ d₁(x₁, z) + u₂ d₂(x₂, z) > 0` at every `z` where the cost is attained, then the cost at the
  weights `(w₁ + t u₁, w₂ + t u₂)` is larger than at `(w₁, w₂)` for all small `t > 0`.
* `LMLExplore.Identification.IsDivergenceOn.continuousOn_pairCost`: the cost is jointly continuous
  in the means and the weights;
  `LMLExplore.Identification.IsDivergenceOn.continuousAt_pairCost` is the continuity at a point.
* `LMLExplore.Identification.IsDifferentiableDivergenceOn.strictMonoOn_pairCost`: for distinct means
  and `w₁ > 0`, the cost is strictly increasing in `w₂`.
* `LMLExplore.Identification.IsDifferentiableDivergenceOn.mul_eq_mul_of_pairCost_midpoint_eq`: for
  distinct means, two pairs of weights at which the cost has the same value as at their midpoint are
  proportional.
* `LMLExplore.Identification.pairCost_expFamilyDiv`: for one exponential family, the cost of the
  pair is `expFamilyPairCost`, attained only at the weighted mean
  (`LMLExplore.Identification.pairCost_expFamilyDiv_eq_iff`). Consequently
  `LMLExplore.Identification.strictMonoOn_expFamilyPairCost`: for distinct means and `w₁ > 0`,
  `expFamilyPairCost` is strictly increasing in `w₂ ≥ 0`, and
  `LMLExplore.Identification.continuousOn_expFamilyPairCost`: for a statistic that is not almost
  everywhere constant, it is jointly continuous in the means and the nonnegative weights.
* `LMLExplore.Identification.pairCost_expFamilyDiv_gaussianReal`,
  `LMLExplore.Identification.pairCost_expFamilyDiv_gaussianReal_eq_iff`: the cost of a pair of
  Gaussian arms with their own variances, and the only point where it is attained.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Section 2 and Lemma 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Measure Set

open scoped NNReal

namespace LMLExplore.Identification

variable {d₁ d₂ : ℝ → ℝ → ℝ} {S : Set ℝ} {x₁ x₂ w₁ w₂ z : ℝ}

/-- The cost `min_z (w₁ d₁(x₁, z) + w₂ d₂(x₂, z))` of moving two arms of means `x₁` and `x₂`, with
divergences `d₁` and `d₂` and weights `w₁` and `w₂`, to a common mean `z` between `x₁` and `x₂`. -/
noncomputable def pairCost (d₁ d₂ : ℝ → ℝ → ℝ) (x₁ x₂ w₁ w₂ : ℝ) : ℝ :=
  sInf ((fun z ↦ w₁ * d₁ x₁ z + w₂ * d₂ x₂ z) '' uIcc x₁ x₂)

lemma pairCost_def (d₁ d₂ : ℝ → ℝ → ℝ) (x₁ x₂ w₁ w₂ : ℝ) :
    pairCost d₁ d₂ x₁ x₂ w₁ w₂ = sInf ((fun z ↦ w₁ * d₁ x₁ z + w₂ * d₂ x₂ z) '' uIcc x₁ x₂) :=
  (rfl)

/-- The cost of a pair of arms does not depend on their order. -/
lemma pairCost_comm (d₁ d₂ : ℝ → ℝ → ℝ) (x₁ x₂ w₁ w₂ : ℝ) :
    pairCost d₁ d₂ x₁ x₂ w₁ w₂ = pairCost d₂ d₁ x₂ x₁ w₂ w₁ := by
  simp only [pairCost_def, uIcc_comm x₁, add_comm (w₁ * _)]

namespace IsDivergenceOn

variable (h₁ : IsDivergenceOn d₁ S) (h₂ : IsDivergenceOn d₂ S) (hS : S.OrdConnected)
  (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)

include h₁ h₂ hS hx₁ hx₂

/-- The weighted divergence `z ↦ w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` is continuous between `x₁` and
`x₂`. -/
private lemma continuousOn_mul_add_mul (w₁ w₂ : ℝ) :
    ContinuousOn (fun z ↦ w₁ * d₁ x₁ z + w₂ * d₂ x₂ z) (uIcc x₁ x₂) := fun z hz ↦ by
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  exact ((continuousAt_const.mul (h₁.continuousAt_right hx₁ hzS)).add
    (continuousAt_const.mul (h₂.continuousAt_right hx₂ hzS))).continuousWithinAt

/-- The cost of a pair of arms is attained: some `z` between `x₁` and `x₂` has
`w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` equal to the cost of the pair. -/
lemma exists_pairCost_eq (w₁ w₂ : ℝ) :
    ∃ z ∈ uIcc x₁ x₂, pairCost d₁ d₂ x₁ x₂ w₁ w₂ = w₁ * d₁ x₁ z + w₂ * d₂ x₂ z :=
  isCompact_uIcc.exists_sInf_image_eq nonempty_uIcc
    (h₁.continuousOn_mul_add_mul h₂ hS hx₁ hx₂ w₁ w₂)

/-- The cost of a pair of arms is at most the weighted divergence to any `z` between `x₁` and
`x₂`. -/
private lemma pairCost_le_of_mem_uIcc (hz : z ∈ uIcc x₁ x₂) :
    pairCost d₁ d₂ x₁ x₂ w₁ w₂ ≤ w₁ * d₁ x₁ z + w₂ * d₂ x₂ z :=
  csInf_le (isCompact_uIcc.bddBelow_image (h₁.continuousOn_mul_add_mul h₂ hS hx₁ hx₂ w₁ w₂))
    (mem_image_of_mem _ hz)

/-- **First-order increase of the cost of a pair of arms.** If the direction `(u₁, u₂)` satisfies
`u₁ d₁(x₁, z) + u₂ d₂(x₂, z) > 0` at every `z` where the cost of the pair is attained at the weights
`(w₁, w₂)`, then the cost at the weights `(w₁ + t u₁, w₂ + t u₂)` is larger than at `(w₁, w₂)` for
all small `t > 0`. The cost may be attained at several points. -/
theorem eventually_pairCost_lt_pairCost_add_mul {u₁ u₂ : ℝ}
    (hu : ∀ z ∈ uIcc x₁ x₂, pairCost d₁ d₂ x₁ x₂ w₁ w₂ = w₁ * d₁ x₁ z + w₂ * d₂ x₂ z →
      0 < u₁ * d₁ x₁ z + u₂ * d₂ x₂ z) :
    ∀ᶠ t in 𝓝[>] 0,
      pairCost d₁ d₂ x₁ x₂ w₁ w₂ < pairCost d₁ d₂ x₁ x₂ (w₁ + t * u₁) (w₂ + t * u₂) := by
  -- For `t` close to `0`, every `z` between `x₁` and `x₂` either costs more than the pair at the
  -- weights `(w₁ + t u₁, w₂ + t u₂)`, or is a point where the direction `(u₁, u₂)` is favorable.
  have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ uIcc x₁ x₂,
      pairCost d₁ d₂ x₁ x₂ w₁ w₂ < (w₁ + t * u₁) * d₁ x₁ z + (w₂ + t * u₂) * d₂ x₂ z ∨
        0 < u₁ * d₁ x₁ z + u₂ * d₂ x₂ z := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hzS := hS.uIcc_subset hx₁ hx₂ hz
    have hc₁ : ContinuousAt (fun p : ℝ × ℝ ↦ d₁ x₁ p.2) (0, z) :=
      (h₁.continuousAt_right hx₁ hzS).comp_of_eq continuousAt_snd rfl
    have hc₂ : ContinuousAt (fun p : ℝ × ℝ ↦ d₂ x₂ p.2) (0, z) :=
      (h₂.continuousAt_right hx₂ hzS).comp_of_eq continuousAt_snd rfl
    rcases (h₁.pairCost_le_of_mem_uIcc h₂ hS hx₁ hx₂ (w₁ := w₁) (w₂ := w₂) hz).eq_or_lt with h | h
    · have hc : ContinuousAt (fun p : ℝ × ℝ ↦ u₁ * d₁ x₁ p.2 + u₂ * d₂ x₂ p.2) (0, z) :=
        (continuousAt_const.mul hc₁).add (continuousAt_const.mul hc₂)
      exact (hc.eventually (lt_mem_nhds (hu z hz h))).mono fun _ ↦ .inr
    · have hc : ContinuousAt (fun p : ℝ × ℝ ↦
          (w₁ + p.1 * u₁) * d₁ x₁ p.2 + (w₂ + p.1 * u₂) * d₂ x₂ p.2) (0, z) :=
        (ContinuousAt.mul (by fun_prop) hc₁).add (ContinuousAt.mul (by fun_prop) hc₂)
      exact (hc.eventually (lt_mem_nhds (by simpa using h))).mono fun _ ↦ .inl
  filter_upwards [h_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂ hS hx₁ hx₂ (w₁ + t * u₁) (w₂ + t * u₂)
  rw [h]
  refine (ht z hz).elim id fun hz0 ↦ ?_
  -- At a favorable `z`, the cost increases by `t (u₁ d₁(x₁, z) + u₂ d₂(x₂, z)) > 0`.
  linarith [h₁.pairCost_le_of_mem_uIcc h₂ hS hx₁ hx₂ (w₁ := w₁) (w₂ := w₂) hz,
    mul_pos (mem_Ioi.1 ht0) hz0]

section Nonneg

variable (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)

include hw₁ hw₂

lemma pairCost_nonneg : 0 ≤ pairCost d₁ d₂ x₁ x₂ w₁ w₂ := by
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂ hS hx₁ hx₂ w₁ w₂
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  rw [h]
  exact add_nonneg (mul_nonneg hw₁ (h₁.nonneg hx₁ hzS)) (mul_nonneg hw₂ (h₂.nonneg hx₂ hzS))

/-- **Exchanging the order of two arms.** For means `x₂ ≤ x₁`, moving the first arm to `y₁` and the
second arm to `y₂ ≥ y₁` costs at least as much as moving both arms to a common mean. -/
theorem pairCost_le_of_le (hx : x₂ ≤ x₁) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S)
    (hy : y₁ ≤ y₂) :
    pairCost d₁ d₂ x₁ x₂ w₁ w₂ ≤ w₁ * d₁ x₁ y₁ + w₂ * d₂ x₂ y₂ := by
  -- Move both arms to the point `z` of `[x₂, x₁]` closest to `y₁`.
  obtain ⟨z, hz, hz₁, hz₂⟩ : ∃ z ∈ uIcc x₁ x₂, z ∈ uIcc x₁ y₁ ∧ z ∈ uIcc x₂ y₂ := by
    simp only [mem_uIcc]
    rcases le_total y₁ x₂ with h | h
    · exact ⟨x₂, by grind⟩
    rcases le_total y₁ x₁ with h' | h'
    · exact ⟨y₁, by grind⟩
    · exact ⟨x₁, by grind⟩
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  refine (h₁.pairCost_le_of_mem_uIcc h₂ hS hx₁ hx₂ hz).trans ?_
  gcongr
  exacts [h₁.le_of_mem_uIcc hx₁ hzS hy₁ hz₁, h₂.le_of_mem_uIcc hx₂ hzS hy₂ hz₂]

/-- The cost of a pair of arms is at most the weighted divergence to any `z ∈ S`: it is a minimum
of functions linear in the weights. -/
theorem pairCost_le (hz : z ∈ S) :
    pairCost d₁ d₂ x₁ x₂ w₁ w₂ ≤ w₁ * d₁ x₁ z + w₂ * d₂ x₂ z := by
  rcases le_total x₂ x₁ with hx | hx
  · exact h₁.pairCost_le_of_le h₂ hS hx₁ hx₂ hw₁ hw₂ hx hz hz le_rfl
  · rw [pairCost_comm, add_comm]
    exact h₂.pairCost_le_of_le h₁ hS hx₂ hx₁ hw₂ hw₁ hx hz hz le_rfl

/-- The cost of a pair of arms is the infimum of `w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` over all the common
means `z ∈ S`, in `[0, ∞]`. -/
theorem ofReal_pairCost_eq_iInf :
    ENNReal.ofReal (pairCost d₁ d₂ x₁ x₂ w₁ w₂) =
      ⨅ z ∈ S, ENNReal.ofReal (w₁ * d₁ x₁ z + w₂ * d₂ x₂ z) := by
  refine le_antisymm (le_iInf₂ fun z hz ↦
    ENNReal.ofReal_le_ofReal (h₁.pairCost_le h₂ hS hx₁ hx₂ hw₁ hw₂ hz)) ?_
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂ hS hx₁ hx₂ w₁ w₂
  rw [h]
  exact iInf₂_le z (hS.uIcc_subset hx₁ hx₂ hz)

/-- The cost of a pair of arms vanishes when one of the weights does. -/
lemma pairCost_eq_zero (h : w₁ = 0 ∨ w₂ = 0) : pairCost d₁ d₂ x₁ x₂ w₁ w₂ = 0 := by
  refine le_antisymm ?_ (h₁.pairCost_nonneg h₂ hS hx₁ hx₂ hw₁ hw₂)
  rcases h with rfl | rfl
  · simpa [h₂.apply_self hx₂] using h₁.pairCost_le h₂ hS hx₁ hx₂ hw₁ hw₂ hx₂
  · simpa [h₁.apply_self hx₁] using h₁.pairCost_le h₂ hS hx₁ hx₂ hw₁ hw₂ hx₁

/-- The cost of a pair of arms is monotone in the nonnegative weights. -/
@[gcongr]
lemma pairCost_mono {v₁ v₂ : ℝ} (hv₁ : w₁ ≤ v₁) (hv₂ : w₂ ≤ v₂) :
    pairCost d₁ d₂ x₁ x₂ w₁ w₂ ≤ pairCost d₁ d₂ x₁ x₂ v₁ v₂ := by
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂ hS hx₁ hx₂ v₁ v₂
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  rw [h]
  refine (h₁.pairCost_le h₂ hS hx₁ hx₂ hw₁ hw₂ hzS).trans ?_
  gcongr
  exacts [h₁.nonneg hx₁ hzS, h₂.nonneg hx₂ hzS]

end Nonneg

/-- The cost of a pair of arms with distinct means is positive for positive weights. -/
lemma pairCost_pos (hx : x₁ ≠ x₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    0 < pairCost d₁ d₂ x₁ x₂ w₁ w₂ := by
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂ hS hx₁ hx₂ w₁ w₂
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  have h0₁ := mul_nonneg hw₁.le (h₁.nonneg hx₁ hzS)
  have h0₂ := mul_nonneg hw₂.le (h₂.nonneg hx₂ hzS)
  rw [h]
  rcases eq_or_ne x₁ z with rfl | hz₁
  · exact add_pos_of_nonneg_of_pos h0₁ (mul_pos hw₂ (h₂.pos hx₂ hzS hx.symm))
  · exact add_pos_of_pos_of_nonneg (mul_pos hw₁ (h₁.pos hx₁ hzS hz₁)) h0₂

omit hx₁ hx₂ in
/-- **Continuity of the cost of a pair of arms.** For divergences `d₁` and `d₂` on an interval `S`,
the cost of a pair of arms is jointly continuous in their means in `S` and in their weights. -/
theorem continuousOn_pairCost :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ pairCost d₁ d₂ p.1.1 p.1.2 p.2.1 p.2.2)
      ((S ×ˢ S) ×ˢ univ) := by
  -- With `z = x₁ + t (x₂ - x₁)`, the cost is a minimum over `t` in the fixed compact set `[0, 1]`.
  set z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ := fun q ↦ AffineMap.lineMap q.1.1.1 q.1.1.2 q.2 with hz_def
  have hz : Continuous z := by
    simp only [hz_def, AffineMap.lineMap_apply_ring']
    fun_prop
  have hzS : ∀ q ∈ ((S ×ˢ S) ×ˢ univ) ×ˢ Icc (0 : ℝ) 1, z q ∈ S := fun q hq ↦ by
    refine hS.uIcc_subset hq.1.1.1 hq.1.1.2 ?_
    rw [← segment_eq_uIcc]
    exact lineMap_mem_segment ℝ _ _ hq.2
  have hd₁ : ContinuousOn (fun q ↦ d₁ q.1.1.1 (z q)) (((S ×ˢ S) ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
    h₁.continuousOn.comp (f := fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ (q.1.1.1, z q))
      (by fun_prop) fun q hq ↦ ⟨hq.1.1.1, hzS q hq⟩
  have hd₂ : ContinuousOn (fun q ↦ d₂ q.1.1.2 (z q)) (((S ×ˢ S) ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
    h₂.continuousOn.comp (f := fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ (q.1.1.2, z q))
      (by fun_prop) fun q hq ↦ ⟨hq.1.1.2, hzS q hq⟩
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).continuousOn_sInf
    (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) t ↦
      p.2.1 * d₁ p.1.1 (z (p, t)) + p.2.2 * d₂ p.1.2 (z (p, t))) ?_).congr fun p _ ↦ ?_
  · exact (ContinuousOn.mul (by fun_prop) hd₁).add (ContinuousOn.mul (by fun_prop) hd₂)
  · rw [pairCost_def, ← segment_eq_uIcc, segment_eq_image_lineMap, image_image]

/-- For divergences `d₁` and `d₂` on an interval `S`, the cost of a pair of arms is jointly
continuous in the means and the weights at every pair of means in `S` and every pair of weights. -/
lemma continuousAt_pairCost (w₁ w₂ : ℝ) :
    ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ pairCost d₁ d₂ p.1.1 p.1.2 p.2.1 p.2.2)
      ((x₁, x₂), (w₁, w₂)) :=
  (h₁.continuousOn_pairCost h₂ hS).continuousAt <|
    prod_mem_nhds (prod_mem_nhds (h₁.isOpen.mem_nhds hx₁) (h₂.isOpen.mem_nhds hx₂)) univ_mem

end IsDivergenceOn

namespace IsDifferentiableDivergenceOn

variable (h₁ : IsDifferentiableDivergenceOn d₁ S) (h₂ : IsDifferentiableDivergenceOn d₂ S)
  (hS : S.OrdConnected) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)

include h₁ h₂ hS hx₁ hx₂

/-- **The first-order condition for the cost of a pair of arms.** At a point `z ∈ S` where the cost
of the pair is attained, `w₁ ∂d₁(x₁, z) + w₂ ∂d₂(x₂, z) = 0`, for the derivatives of the divergences
in their second argument. -/
lemma mul_deriv_add_mul_deriv_eq_zero (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hz : z ∈ S)
    (h : pairCost d₁ d₂ x₁ x₂ w₁ w₂ = w₁ * d₁ x₁ z + w₂ * d₂ x₂ z) :
    w₁ * deriv (d₁ x₁) z + w₂ * deriv (d₂ x₂) z = 0 := by
  have h_min : IsLocalMin (fun y ↦ w₁ * d₁ x₁ y + w₂ * d₂ x₂ y) z := by
    filter_upwards [h₁.isOpen.mem_nhds hz] with y hy
    exact h ▸ h₁.pairCost_le h₂.toIsDivergenceOn hS hx₁ hx₂ hw₁ hw₂ hy
  exact h_min.hasDerivAt_eq_zero (((h₁.differentiableAt_right hx₁ hz).hasDerivAt.const_mul w₁).add
    ((h₂.differentiableAt_right hx₂ hz).hasDerivAt.const_mul w₂))

/-- For distinct means and a positive weight `w₁` of the first arm, a point `z ∈ S` where the cost
of the pair is attained differs from the mean `x₂` of the second arm: moving the second arm a
little has a cost of smaller order than what the first arm gains. -/
lemma ne_of_pairCost_eq (hx : x₁ ≠ x₂) (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) (hz : z ∈ S)
    (h : pairCost d₁ d₂ x₁ x₂ w₁ w₂ = w₁ * d₁ x₁ z + w₂ * d₂ x₂ z) : x₂ ≠ z := by
  rintro rfl
  have h0 := h₁.mul_deriv_add_mul_deriv_eq_zero h₂ hS hx₁ hx₂ hw₁.le hw₂ hz h
  rw [h₂.deriv_right_self hx₂, mul_zero, add_zero] at h0
  exact hx (h₁.eq_of_deriv_right_eq_zero hx₁ hx₂ ((mul_eq_zero.1 h0).resolve_left hw₁.ne'))

/-- For distinct means `x₁ ≠ x₂` and a positive weight `w₁`, the cost of a pair of arms is strictly
increasing in the weight `w₂ ≥ 0` of the second arm. -/
theorem strictMonoOn_pairCost (hx : x₁ ≠ x₂) (hw₁ : 0 < w₁) :
    StrictMonoOn (pairCost d₁ d₂ x₁ x₂ w₁) (Ici 0) := by
  intro v hv v' hv' hvv'
  rw [mem_Ici] at hv hv'
  -- Compare the two costs at the common mean `z` that attains the cost for `v'`.
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂.toIsDivergenceOn hS hx₁ hx₂ w₁ v'
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  have hz₂ := h₁.ne_of_pairCost_eq h₂ hS hx₁ hx₂ hx hw₁ hv' hzS h
  rw [h]
  refine (h₁.pairCost_le h₂.toIsDivergenceOn hS hx₁ hx₂ hw₁.le hv hzS).trans_lt ?_
  gcongr
  exact h₂.pos hx₂ hzS hz₂

/-- **Equal costs at two pairs of weights and at their midpoint force proportional weights.** For
distinct means, if the cost of the pair at the midpoint of two pairs of nonnegative weights equals
its cost at both pairs, then the two pairs of weights are proportional. -/
theorem mul_eq_mul_of_pairCost_midpoint_eq (hx : x₁ ≠ x₂) {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂)
    (he₁ : pairCost d₁ d₂ x₁ x₂ ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) = pairCost d₁ d₂ x₁ x₂ u₁ v₁)
    (he₂ : pairCost d₁ d₂ x₁ x₂ ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) = pairCost d₁ d₂ x₁ x₂ u₂ v₂) :
    u₁ * v₂ = u₂ * v₁ := by
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂.toIsDivergenceOn hS hx₁ hx₂ ((u₁ + u₂) / 2)
    ((v₁ + v₂) / 2)
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  -- The point `z` that attains the cost at the midpoint attains it at both pairs of weights.
  have hle₁ := h₁.pairCost_le h₂.toIsDivergenceOn hS hx₁ hx₂ hu₁ hv₁ hzS
  have hle₂ := h₁.pairCost_le h₂.toIsDivergenceOn hS hx₁ hx₂ hu₂ hv₂ hzS
  -- So both pairs of weights satisfy the first-order condition at `z`, whose coefficients do not
  -- both vanish since `x₁ ≠ x₂`.
  have h0₁ := h₁.mul_deriv_add_mul_deriv_eq_zero h₂ hS hx₁ hx₂ hu₁ hv₁ hzS (by linarith)
  have h0₂ := h₁.mul_deriv_add_mul_deriv_eq_zero h₂ hS hx₁ hx₂ hu₂ hv₂ hzS (by linarith)
  rcases eq_or_ne (deriv (d₁ x₁) z) 0 with hA | hA
  · have hB : deriv (d₂ x₂) z ≠ 0 := fun hB ↦ hx <|
      (h₁.eq_of_deriv_right_eq_zero hx₁ hzS hA).trans
        (h₂.eq_of_deriv_right_eq_zero hx₂ hzS hB).symm
    exact mul_right_cancel₀ hB (by linear_combination u₁ * h0₂ - u₂ * h0₁)
  · exact mul_right_cancel₀ hA (by linear_combination v₂ * h0₁ - v₁ * h0₂)

end IsDifferentiableDivergenceOn

section ExpFamily

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ}

/-- **The closed form of the cost of a pair of arms in one exponential family** [GK16, Lemma 3]:
for means of the family and nonnegative weights, the minimum of
`w₁ d(μ₁, z) + w₂ d(μ₂, z)` is attained at the weighted mean
`z = (w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)`, where its value is `expFamilyPairCost`. -/
theorem pairCost_expFamilyDiv (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hx₁ : x₁ ∈ ρ.expFamilyMeans T) (hx₂ : x₂ ∈ ρ.expFamilyMeans T) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    pairCost (ρ.expFamilyDiv T) (ρ.expFamilyDiv T) x₁ x₂ w₁ w₂ =
      ρ.expFamilyPairCost T x₁ x₂ w₁ w₂ := by
  have hd := isDivergenceOn_expFamilyDiv hT
  have hS := (convex_expFamilyMeans (ρ := ρ) (T := T)).ordConnected
  refine le_antisymm ?_ ?_
  · rcases (add_nonneg hw₁ hw₂).eq_or_lt with hW | hW
    · have h0 : w₁ = 0 := by linarith
      rw [hd.pairCost_eq_zero hd hS hx₁ hx₂ hw₁ hw₂ (.inl h0), expFamilyPairCost_eq_zero (.inl h0)]
    · rw [expFamilyPairCost_def]
      exact hd.pairCost_le hd hS hx₁ hx₂ hw₁ hw₂ (div_mem_expFamilyMeans hx₁ hx₂ hw₁ hw₂ hW)
  · obtain ⟨z, hz, h⟩ := hd.exists_pairCost_eq hd hS hx₁ hx₂ w₁ w₂
    rw [h]
    exact expFamilyPairCost_le_of_mem_expFamilyMeans hx₁ hx₂ hw₁ hw₂ (hS.uIcc_subset hx₁ hx₂ hz)

/-- **The point where the cost of a pair of arms in one exponential family is attained.** For means
of the family and nonnegative weights that do not both vanish, the only mean `z` of the family with
`w₁ d(x₁, z) + w₂ d(x₂, z)` equal to the cost of the pair is the weighted mean
`(w₁ x₁ + w₂ x₂) / (w₁ + w₂)`. -/
theorem pairCost_expFamilyDiv_eq_iff (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hx₁ : x₁ ∈ ρ.expFamilyMeans T) (hx₂ : x₂ ∈ ρ.expFamilyMeans T) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hW : 0 < w₁ + w₂) (hz : z ∈ ρ.expFamilyMeans T) :
    pairCost (ρ.expFamilyDiv T) (ρ.expFamilyDiv T) x₁ x₂ w₁ w₂ =
        w₁ * ρ.expFamilyDiv T x₁ z + w₂ * ρ.expFamilyDiv T x₂ z ↔
      z = (w₁ * x₁ + w₂ * x₂) / (w₁ + w₂) := by
  have hm := div_mem_expFamilyMeans hx₁ hx₂ hw₁ hw₂ hW
  rw [pairCost_expFamilyDiv hT hx₁ hx₂ hw₁ hw₂, mul_expFamilyDiv_add_mul_expFamilyDiv_eq hW.ne' z]
  simp [hW.ne', expFamilyDiv_eq_zero_iff hm hz, eq_comm]

/-- For two distinct means `x₁ ≠ x₂` of an exponential family and a positive weight `w₁`, the cost
of moving `x₁` and `x₂` to their weighted mean is strictly increasing in the weight `w₂ ≥ 0` of
`x₂`. -/
theorem strictMonoOn_expFamilyPairCost (hx₁ : x₁ ∈ ρ.expFamilyMeans T)
    (hx₂ : x₂ ∈ ρ.expFamilyMeans T) (hx : x₁ ≠ x₂) (hw₁ : 0 < w₁) :
    StrictMonoOn (ρ.expFamilyPairCost T x₁ x₂ w₁) (Ici 0) := by
  have hT := not_ae_eq_const_of_mem_expFamilyMeans hx₁ hx₂ hx
  have hd := isDifferentiableDivergenceOn_expFamilyDiv hT
  exact (hd.strictMonoOn_pairCost hd convex_expFamilyMeans.ordConnected hx₁ hx₂ hx hw₁).congr
    fun w hw ↦ pairCost_expFamilyDiv hT hx₁ hx₂ hw₁.le hw

/-- For an exponential family whose statistic is not almost everywhere constant, the cost of moving
two means to their weighted mean is jointly continuous in the means of the family and in the
nonnegative weights, including where both weights vanish. -/
theorem continuousOn_expFamilyPairCost (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ.expFamilyPairCost T p.1.1 p.1.2 p.2.1 p.2.2)
      ((ρ.expFamilyMeans T ×ˢ ρ.expFamilyMeans T) ×ˢ (Ici 0 ×ˢ Ici 0)) := by
  have hd := isDivergenceOn_expFamilyDiv hT
  exact ((hd.continuousOn_pairCost hd convex_expFamilyMeans.ordConnected).mono
    (prod_mono_right (subset_univ _))).congr
      fun p hp ↦ (pairCost_expFamilyDiv hT hp.1.1 hp.1.2 hp.2.1 hp.2.2).symm

end ExpFamily

section Gaussian

variable {v₁ v₂ : ℝ≥0}

/-- The weighted divergence of two Gaussian means `x₁` and `x₂`, with variances `v₁` and `v₂`, to a
common mean `z`: a constant plus a multiple of the squared distance of `z` to the mean of `x₁` and
`x₂` weighted by `w₁ / v₁` and `w₂ / v₂`. -/
private lemma mul_expFamilyDiv_gaussianReal_add_eq (m₁ m₂ : ℝ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hW : w₁ / v₁ + w₂ / v₂ ≠ 0) (x₁ x₂ z : ℝ) :
    w₁ * (gaussianReal m₁ v₁).expFamilyDiv id x₁ z +
        w₂ * (gaussianReal m₂ v₂).expFamilyDiv id x₂ z =
      w₁ * w₂ * (x₁ - x₂) ^ 2 / (2 * (v₁ * w₂ + v₂ * w₁)) +
        (w₁ / v₁ + w₂ / v₂) / 2 *
          (z - (w₁ / v₁ * x₁ + w₂ / v₂ * x₂) / (w₁ / v₁ + w₂ / v₂)) ^ 2 := by
  have hv₁' : (v₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv₁
  have hv₂' : (v₂ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv₂
  rw [expFamilyDiv_gaussianReal m₁ hv₁, expFamilyDiv_gaussianReal m₂ hv₂]
  -- In terms of `p = w₁ / v₁` and `q = w₂ / v₂`, this is the bias-variance identity.
  obtain ⟨p, rfl⟩ : ∃ p, w₁ = p * v₁ := ⟨w₁ / v₁, (div_mul_cancel₀ _ hv₁').symm⟩
  obtain ⟨q, rfl⟩ : ∃ q, w₂ = q * v₂ := ⟨w₂ / v₂, (div_mul_cancel₀ _ hv₂').symm⟩
  rw [mul_div_cancel_right₀ _ hv₁', mul_div_cancel_right₀ _ hv₂'] at hW ⊢
  have h_den : 2 * (v₁ * (q * v₂) + v₂ * (p * v₁)) = 2 * (v₁ * v₂ * (p + q)) := by ring
  rw [h_den]
  field_simp
  ring

/-- For variances `v₁, v₂ ≠ 0` and nonnegative weights that do not both vanish,
`w₁ / v₁ + w₂ / v₂ > 0`. -/
private lemma div_add_div_pos (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hW : 0 < w₁ + w₂) : 0 < w₁ / v₁ + w₂ / v₂ := by
  rcases hw₁.eq_or_lt with rfl | hw₁
  · have : 0 < w₂ := by simpa using hW
    positivity
  · positivity

/-- **The cost of a pair of Gaussian arms with their own variances.** For variances `v₁, v₂ ≠ 0` and
nonnegative weights, the cost of moving the means `x₁` and `x₂` to a common mean is
`(x₁ - x₂)² / (2 (v₁ / w₁ + v₂ / w₂))`, written `w₁ w₂ (x₁ - x₂)² / (2 (v₁ w₂ + v₂ w₁))` so that the
value is `0` when a weight vanishes. -/
theorem pairCost_expFamilyDiv_gaussianReal (m₁ m₂ : ℝ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (x₁ x₂ : ℝ) :
    pairCost ((gaussianReal m₁ v₁).expFamilyDiv id) ((gaussianReal m₂ v₂).expFamilyDiv id)
        x₁ x₂ w₁ w₂ =
      w₁ * w₂ * (x₁ - x₂) ^ 2 / (2 * (v₁ * w₂ + v₂ * w₁)) := by
  have h₁ := isDifferentiableDivergenceOn_expFamilyDiv_gaussianReal m₁ hv₁
  have h₂ := isDifferentiableDivergenceOn_expFamilyDiv_gaussianReal m₂ hv₂
  rcases (add_nonneg hw₁ hw₂).eq_or_lt with hW | hW
  · have h0 : w₁ = 0 := by linarith
    rw [h₁.pairCost_eq_zero h₂.toIsDivergenceOn ordConnected_univ (mem_univ _) (mem_univ _) hw₁ hw₂
      (.inl h0)]
    simp [h0]
  have h_eq := mul_expFamilyDiv_gaussianReal_add_eq m₁ m₂ hv₁ hv₂
    (div_add_div_pos hv₁ hv₂ hw₁ hw₂ hW).ne' x₁ x₂
  refine le_antisymm ?_ ?_
  · refine (h₁.pairCost_le h₂.toIsDivergenceOn ordConnected_univ (mem_univ _) (mem_univ _) hw₁ hw₂
      (mem_univ ((w₁ / v₁ * x₁ + w₂ / v₂ * x₂) / (w₁ / v₁ + w₂ / v₂)))).trans_eq ?_
    simp [h_eq]
  · obtain ⟨z, -, h⟩ := h₁.exists_pairCost_eq h₂.toIsDivergenceOn ordConnected_univ (mem_univ x₁)
      (mem_univ x₂) w₁ w₂
    rw [h, h_eq]
    exact le_add_of_nonneg_right (by positivity)

/-- **The point where the cost of a pair of Gaussian arms with their own variances is attained.**
For variances `v₁, v₂ ≠ 0` and nonnegative weights that do not both vanish, the only `z` with
`w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` equal to the cost of the pair is the mean of `x₁` and `x₂` weighted by
`w₁ / v₁` and `w₂ / v₂`. -/
theorem pairCost_expFamilyDiv_gaussianReal_eq_iff (m₁ m₂ : ℝ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hW : 0 < w₁ + w₂) :
    pairCost ((gaussianReal m₁ v₁).expFamilyDiv id) ((gaussianReal m₂ v₂).expFamilyDiv id)
        x₁ x₂ w₁ w₂ =
        w₁ * (gaussianReal m₁ v₁).expFamilyDiv id x₁ z +
          w₂ * (gaussianReal m₂ v₂).expFamilyDiv id x₂ z ↔
      z = (w₁ / v₁ * x₁ + w₂ / v₂ * x₂) / (w₁ / v₁ + w₂ / v₂) := by
  have hW' := (div_add_div_pos hv₁ hv₂ hw₁ hw₂ hW).ne'
  rw [pairCost_expFamilyDiv_gaussianReal m₁ m₂ hv₁ hv₂ hw₁ hw₂,
    mul_expFamilyDiv_gaussianReal_add_eq m₁ m₂ hv₁ hv₂ hW']
  simp [hW', sub_eq_zero]

end Gaussian

end LMLExplore.Identification
