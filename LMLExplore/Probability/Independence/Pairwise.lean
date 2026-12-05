/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Analysis.InnerProductSpace.Orthonormal.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pairwise independent events are asymptotically independent of every event

Let `E i` be pairwise independent events of a probability space `(Ω, μ)`. Their centred
indicators `𝟙_{E i} - μ(E i)` are pairwise orthogonal in `L²(μ)`, of norm at most one, so
Bessel's inequality makes the inner products `⟪𝟙_A, 𝟙_{E i} - μ(E i)⟫ = μ(A ∩ E i) - μ(A) μ(E i)`
square-summable for every measurable event `A`: they tend to `0` along the cofinite filter, and
`A` is asymptotically independent of the events `E i`. When the probabilities of the `E i` are
bounded away from `0`, the conditional laws `μ[|E i]` then converge setwise to `μ`.

## Main statements

* `ProbabilityTheory.tendsto_measureReal_inter_sub_mul_of_pairwise`: for pairwise independent
  measurable events `E i` and a measurable event `A`, `μ(A ∩ E i) - μ(A) μ(E i) → 0` along the
  cofinite filter.
* `ProbabilityTheory.tendsto_cond_apply_of_pairwise`: if moreover `μ (E i) ≥ c` for some `c ≠ 0`
  and all but finitely many `i`, then `μ[A|E i] → μ A` along the cofinite filter.

## Implementation notes

The statement is adapted from `tendsto_measureReal_inter_of_pairwise` in
`Ramdas2026Complete/ForLMLExplore/Probability/Independence/PairwiseLimit.lean` at commit
`9770e47` of `RemyDegenne/Ramdas2026Complete` (Apache 2.0), which assumes that the events have a
common probability `p ∈ (0, 1)` and are indexed by `ℕ`. The setwise convergence of the
conditional laws is adapted from the proof of `bipolarRate_lawQ_eq_zero` in
`Ramdas2026Complete/Ram2026/Example4_21.lean` at the same commit.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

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

/-- **Conditioning on pairwise independent events is asymptotically harmless**: if the
measurable events `E i` are pairwise independent under a probability measure `μ`, with
`μ (E i) ≥ c` for some `c ≠ 0` and all but finitely many `i`, then `μ[A|E i]` tends to `μ A` along
the cofinite filter, for every measurable event `A`. -/
theorem tendsto_cond_apply_of_pairwise [IsProbabilityMeasure μ]
    (hE : ∀ i, MeasurableSet (E i)) (hindep : Pairwise fun i j ↦ IndepSet (E i) (E j) μ)
    (hA : MeasurableSet A) {c : ℝ≥0∞} (hc : c ≠ 0) (hcE : ∀ᶠ i in cofinite, c ≤ μ (E i)) :
    Tendsto (fun i ↦ μ[A|E i]) cofinite (𝓝 (μ A)) := by
  -- a positive real lower bound on `μ (E i)`
  set b := (min c 1).toReal
  have hb : 0 < b := ENNReal.toReal_pos (by simp [hc]) (by simp)
  have hbE : ∀ᶠ i in cofinite, b ≤ μ.real (E i) := hcE.mono fun i hi ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (min_le_of_left_le hi)
  -- `μ[A|E i] = μ A + (μ (A ∩ E i) - μ A μ (E i)) / μ (E i)`, and the last term tends to `0`
  have h0 : Tendsto (fun i ↦ (μ.real (A ∩ E i) - μ.real A * μ.real (E i)) / μ.real (E i))
      cofinite (𝓝 0) := by
    have hd := (tendsto_measureReal_inter_sub_mul_of_pairwise hE hindep hA).norm.div_const b
    rw [norm_zero, zero_div] at hd
    refine squeeze_zero_norm' (hbE.mono fun i hi ↦ ?_) hd
    rw [norm_div, Real.norm_of_nonneg measureReal_nonneg]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hb hi
  have h1 := ENNReal.tendsto_ofReal (h0.const_add (μ.real A))
  rw [add_zero, ofReal_measureReal] at h1
  refine h1.congr' (hbE.mono fun i hi ↦ ?_)
  have hx : μ.real A + (μ.real (A ∩ E i) - μ.real A * μ.real (E i)) / μ.real (E i) =
      μ.real (A ∩ E i) / μ.real (E i) := by
    field_simp [(hb.trans_le hi).ne']
    ring
  rw [hx, ENNReal.ofReal_div_of_pos (hb.trans_le hi)]
  simp [cond_apply' hA, div_eq_mul_inv, mul_comm, inter_comm]

end ProbabilityTheory
