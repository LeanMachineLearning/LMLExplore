/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Probability.Moments.Covariance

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

The first statement is
`ProbabilityTheory.tendsto_covariance_cofinite_zero_of_pairwise`, for pairwise uncorrelated
variables of bounded variance, applied to the indicators of the events. It is adapted from
`tendsto_measureReal_inter_of_pairwise` in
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
open scoped ENNReal Topology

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
  have hL2 {s : Set Ω} (hs : MeasurableSet s) : MemLp (s.indicator (1 : Ω → ℝ)) 2 μ :=
    memLp_indicator_const 2 hs.nullMeasurableSet 1 (.inr (measure_ne_top μ s))
  have h := tendsto_covariance_cofinite_zero_of_pairwise (X := fun i ↦ (E i).indicator 1) (C := 1)
    (fun i ↦ hL2 (hE i)) (fun i j hij ↦ ?_) (.of_forall fun i ↦ ?_) (hL2 hA)
  · exact h.congr fun i ↦ covariance_indicator_one_indicator_one hA (hE i)
  · refine (covariance_indicator_one_indicator_one (hE i) (hE j)).trans ?_
    rw [measureReal_def, (hindep hij).measure_inter_eq_mul, ENNReal.toReal_mul]
    exact sub_self _
  · rw [← covariance_self (hL2 (hE i)).aemeasurable,
      covariance_indicator_one_indicator_one (hE i) (hE i), inter_self]
    nlinarith [measureReal_le_one (μ := μ) (s := E i), measureReal_nonneg (μ := μ) (s := E i)]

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
