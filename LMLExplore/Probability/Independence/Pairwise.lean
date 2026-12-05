/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pairwise independent events are asymptotically independent of every event

Let `E i` be pairwise independent events of a probability space `(Ω, μ)`. Their centred
indicators `𝟙_{E i} - μ(E i)` are pairwise orthogonal in `L²(μ)`, of norm at most one, so
Bessel's inequality makes the inner products `⟪𝟙_A, 𝟙_{E i} - μ(E i)⟫ = μ(A ∩ E i) - μ(A) μ(E i)`
square-summable for every measurable event `A`: they tend to `0` along the cofinite filter, and
`A` is asymptotically independent of the events `E i`.

## Main statements

* `ProbabilityTheory.tendsto_measureReal_inter_sub_mul_of_pairwise`: for pairwise independent
  measurable events `E i` and a measurable event `A`, `μ(A ∩ E i) - μ(A) μ(E i) → 0` along the
  cofinite filter.

## Implementation notes

The statement is adapted from `tendsto_measureReal_inter_of_pairwise` in
`Ramdas2026Complete/ForLMLExplore/Probability/Independence/PairwiseLimit.lean` at commit
`9770e47` of `RemyDegenne/Ramdas2026Complete` (Apache 2.0), which assumes that the events have a
common probability `p ∈ (0, 1)` and are indexed by `ℕ`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {E : ι → Set Ω} {A : Set Ω}

/-- **Pairwise independent events are asymptotically independent of every event**: if the
measurable events `E i` are pairwise independent under a probability measure `μ`, then
`μ(A ∩ E i) - μ(A) μ(E i)` tends to `0` along the cofinite filter, for every measurable event `A`.
This gives the setwise convergence in the proof of [Ram26, Example 4.21]. -/
theorem tendsto_measureReal_inter_sub_mul_of_pairwise [IsProbabilityMeasure μ]
    (hE : ∀ i, MeasurableSet (E i)) (hindep : Pairwise fun i j ↦ IndepSet (E i) (E j) μ)
    (hA : MeasurableSet A) :
    Tendsto (fun i ↦ μ.real (A ∩ E i) - μ.real A * μ.real (E i)) cofinite (𝓝 0) := by
  -- the indicators of measurable sets in `L²(μ)`
  let ind : (s : Set Ω) → MeasurableSet s → Lp ℝ 2 μ := fun s hs ↦
    indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
  have hinner (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ⟪ind s hs, ind t ht⟫_ℝ = μ.real (s ∩ t) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hs ht
  -- the centred indicators of the `E i`
  let v : ι → Lp ℝ 2 μ := fun i ↦ ind (E i) (hE i) - μ.real (E i) • ind univ .univ
  have hvv (i j : ι) : ⟪v i, v j⟫_ℝ = μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) := by
    simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hinner, inter_univ, univ_inter, inter_self, probReal_univ]
    ring
  have hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp only [hvv, measureReal_def, (hindep hij).measure_inter_eq_mul, ENNReal.toReal_mul,
      sub_self]
  have hv1 (i : ι) : ‖v i‖ ≤ 1 := by
    have h : ‖v i‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, hvv, inter_self]
      nlinarith [measureReal_nonneg (μ := μ) (s := E i), measureReal_le_one (μ := μ) (s := E i)]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h
  -- Bessel's inequality: the inner products with the indicator of `A` tend to `0`
  have hvA (i : ι) : ⟪v i, ind A hA⟫_ℝ = μ.real (A ∩ E i) - μ.real A * μ.real (E i) := by
    simp only [v, inner_sub_left, real_inner_smul_left, hinner, univ_inter]
    rw [inter_comm, mul_comm]
  have h := (LMLExplore.summable_norm_inner_sq_of_pairwise_inner_eq_zero hv hv1 (ind A hA))
    |>.tendsto_cofinite_zero.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), hvA] at h
  exact tendsto_zero_iff_norm_tendsto_zero.2 h

end ProbabilityTheory
