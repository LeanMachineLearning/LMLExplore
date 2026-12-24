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
`MeasureTheory.Measure.expFamilyPairCost` (`pairCost_expFamilyDiv`). For two families there is no
such formula, and the minimizer moves with the weights. The properties of the cost used in the
analysis of best arm identification hold nevertheless: it is continuous in the means and in the
weights, and, for divergences differentiable in their second argument
(`IsDifferentiableDivergenceOn`) and distinct means, it is strictly increasing in the weight of the
second arm when the weight of the first arm is positive, and two pairs of nonnegative weights at
which the cost equals its value at their midpoint are proportional. The last two properties come
from the first-order condition `w₁ ∂d₁(x₁, z) + w₂ ∂d₂(x₂, z) = 0` at a minimizer `z`.

## Main definitions

* `LMLExplore.Identification.pairCost d₁ d₂ x₁ x₂ w₁ w₂`: the cost of moving two arms of means `x₁`
  and `x₂` to a common mean, with the weights `w₁` and `w₂`.

## Main statements

All statements are about divergences `d₁` and `d₂` on an interval `S`, means in `S` and, except for
the continuity, nonnegative weights.

* `LMLExplore.Identification.IsDivergenceOn.exists_pairCost_eq`: the minimum is attained.
* `LMLExplore.Identification.IsDivergenceOn.pairCost_le`: the cost of the pair is at most
  `w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` for every `z ∈ S`;
  `LMLExplore.Identification.IsDivergenceOn.pairCost_le_of_le`: for `x₂ ≤ x₁`, it is at most
  `w₁ d₁(x₁, y₁) + w₂ d₂(x₂, y₂)` for all `y₁ ≤ y₂` in `S`.
* `LMLExplore.Identification.IsDivergenceOn.pairCost_pos`: the cost is positive for distinct means
  and positive weights.
* `LMLExplore.Identification.IsDivergenceOn.continuousOn_pairCost`: the cost is jointly continuous
  in the means and the weights;
  `LMLExplore.Identification.IsDivergenceOn.continuousAt_pairCost` is the continuity at a point.
* `LMLExplore.Identification.IsDifferentiableDivergenceOn.strictMonoOn_pairCost`: for distinct means
  and `w₁ > 0`, the cost is strictly increasing in `w₂`.
* `LMLExplore.Identification.IsDifferentiableDivergenceOn.mul_eq_mul_of_pairCost_midpoint_eq`: for
  distinct means, two pairs of weights at which the cost has the same value as at their midpoint are
  proportional.
* `LMLExplore.Identification.pairCost_expFamilyDiv`: for one exponential family, the cost of the
  pair is `expFamilyPairCost`. Consequently
  `LMLExplore.Identification.strictMonoOn_expFamilyPairCost`: for distinct means and `w₁ > 0`,
  `expFamilyPairCost` is strictly increasing in `w₂ ≥ 0`, and
  `LMLExplore.Identification.continuousOn_expFamilyPairCost`: for a statistic that is not almost
  everywhere constant, it is jointly continuous in the means and the nonnegative weights.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Section 2 and Lemma 3.
-/

public section

open MeasureTheory Filter Topology Measure Set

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

/-- The cost of a pair of arms is attained: some `z` between `x₁` and `x₂` has
`w₁ d₁(x₁, z) + w₂ d₂(x₂, z)` equal to the cost of the pair. -/
lemma exists_pairCost_eq (w₁ w₂ : ℝ) :
    ∃ z ∈ uIcc x₁ x₂, pairCost d₁ d₂ x₁ x₂ w₁ w₂ = w₁ * d₁ x₁ z + w₂ * d₂ x₂ z := by
  refine isCompact_uIcc.exists_sInf_image_eq nonempty_uIcc fun z hz ↦ ?_
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  exact ((continuousAt_const.mul (h₁.continuousAt_right hx₁ hzS)).add
    (continuousAt_const.mul (h₂.continuousAt_right hx₂ hzS))).continuousWithinAt

section Nonneg

variable (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)

include hw₁ hw₂

lemma pairCost_nonneg : 0 ≤ pairCost d₁ d₂ x₁ x₂ w₁ w₂ := by
  obtain ⟨z, hz, h⟩ := h₁.exists_pairCost_eq h₂ hS hx₁ hx₂ w₁ w₂
  have hzS := hS.uIcc_subset hx₁ hx₂ hz
  rw [h]
  exact add_nonneg (mul_nonneg hw₁ (h₁.nonneg hx₁ hzS)) (mul_nonneg hw₂ (h₂.nonneg hx₂ hzS))

/-- The cost of a pair of arms is at most the weighted divergence to any `z` between `x₁` and
`x₂`. -/
private lemma pairCost_le_of_mem_uIcc (hz : z ∈ uIcc x₁ x₂) :
    pairCost d₁ d₂ x₁ x₂ w₁ w₂ ≤ w₁ * d₁ x₁ z + w₂ * d₂ x₂ z := by
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hz)
  rintro _ ⟨y, hy, rfl⟩
  have hyS := hS.uIcc_subset hx₁ hx₂ hy
  exact add_nonneg (mul_nonneg hw₁ (h₁.nonneg hx₁ hyS)) (mul_nonneg hw₂ (h₂.nonneg hx₂ hyS))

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
  refine (h₁.pairCost_le_of_mem_uIcc h₂ hS hx₁ hx₂ hw₁ hw₂ hz).trans ?_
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

end LMLExplore.Identification
