/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ThompsonSampling.Basic
public import LMLExplore.Probability.Distributions.ExponentialFamily.Gamma
import LMLExplore.Probability.Distributions.Gamma
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Thompson sampling with the Jeffreys prior for gamma arms

For a known shape `κ > 0`, the gamma laws `gammaMeasure κ l` of positive rates `l` form the natural
exponential family of any of them. This file computes the laws from which Thompson sampling with the
Jeffreys prior [KKM13] samples for gamma arms, and the law of the sum of the first rewards of a
gamma arm in the reward-stack model. Exponential arms are the case `κ = 1`: `expMeasure l` is by
definition `gammaMeasure 1 l`.

The Jeffreys prior on the rate `l` is a multiple of `dl / l`, and the posterior of the rate of an
arm pulled `s ≥ 1` times with sum of rewards `S` is the gamma law of shape `κ s` and rate `S`. The
consequences for the regret of the algorithm are in the other files of
`Bandits/ThompsonSampling/Gamma/`.

## Main statements

* `expFamilyTSStackLaw_gammaMeasure_jeffreysPrior`: the mean that Thompson sampling with the
  Jeffreys prior samples for an arm pulled `s ≥ 1` times with sum of rewards `S > 0` is `κ / l`, for
  a rate `l` with the gamma law of shape `κ s` and rate `S`.
* `expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi`: this mean exceeds `c > 0` with the
  probability that the gamma law of shape `κ s` and rate `κ / c` gives `(-∞, S]`.
* `hasLaw_sum_streamMeasure_gammaMeasure`: in the reward-stack model, the sum of the first `s ≥ 1`
  rewards of an arm with the gamma law of shape `κ` and rate `l` has the gamma law of shape `κ s`
  and rate `l`; `ae_pos_sum_streamMeasure_gammaMeasure`: it is almost surely positive.

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013 (arXiv 1307.3400).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits
open scoped ENNReal Topology

namespace LMLExplore.Bandits

section StackLaw

variable {κ r c S : ℝ} {s : ℕ}

/-- **Thompson sampling with the Jeffreys prior for gamma arms samples from gamma laws**: for the
exponential family of `gammaMeasure κ r`, the gamma laws of shape `κ`, and its Jeffreys prior, the
perturbation of an arm pulled `s ≠ 0` times with sum of rewards `S > 0` is the mean `κ / l` of the
gamma law of shape `κ` and rate `l`, for a rate `l` drawn from the gamma law of shape `κ s` and rate
`S`. -/
theorem expFamilyTSStackLaw_gammaMeasure_jeffreysPrior (hκ : 0 < κ) (hr : 0 < r) (hs : s ≠ 0)
    (hS : 0 < S) :
    expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s S =
      (gammaMeasure (κ * s) S).map fun l ↦ ((κ / l : ℝ) : EReal) := by
  have hprob := isProbabilityMeasure_expFamilyPosterior_gammaMeasure_jeffreysPrior hκ hr hs hS
  rw [expFamilyTSStackLaw_of_ne_zero hs hprob.ne_zero,
    ← map_sub_expFamilyPosterior_gammaMeasure_jeffreysPrior hκ hr hs hS,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  -- the posterior is concentrated on the natural parameters `η < r`
  have hη : ∀ᵐ η ∂(gammaMeasure κ r).expFamilyPosterior id ((gammaMeasure κ r).jeffreysPrior id)
      s S, η < r := by
    rw [Measure.expFamilyPosterior_def, interior_integrableExpSet_id_gammaMeasure hκ hr]
    exact ae_cond_mem measurableSet_Iio
  filter_upwards [hη] with η hη
  simp [deriv_cgf_gammaMeasure hκ hr hη]

/-- **Upper tail of the mean sampled for a gamma arm**: in Thompson sampling with the Jeffreys prior
for the gamma laws of shape `κ`, the perturbation of an arm pulled `s ≠ 0` times with sum of rewards
`S > 0` exceeds the level `c > 0` with the probability that the gamma law of shape `κ s` and rate
`κ / c` gives `(-∞, S]`. -/
theorem expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi (hκ : 0 < κ) (hr : 0 < r) (hs : s ≠ 0)
    (hS : 0 < S) (hc : 0 < c) :
    expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s S
        (Set.Ioi (c : EReal)) =
      gammaMeasure (κ * s) (κ / c) (Set.Iic S) := by
  have hk : 0 < κ * s := mul_pos hκ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hs))
  have := isProbabilityMeasure_gammaMeasure hk hS
  rw [expFamilyTSStackLaw_gammaMeasure_jeffreysPrior hκ hr hs hS,
    Measure.map_apply (by fun_prop) measurableSet_Ioi,
    ← gammaMeasure_Iic_comm hk hS (div_pos hκ hc)]
  -- the sampled mean `κ / l` exceeds `c` when the sampled rate `l` is below `κ / c`
  refine measure_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (κ * s) S,
    Measure.ae_ne (gammaMeasure (κ * s) S) (κ / c)] with l hl hlc
  rw [Set.mem_preimage, Set.mem_Ioi, EReal.coe_lt_coe_iff, Set.mem_Iic, lt_div_comm₀ hc hl]
  exact ⟨le_of_lt, fun h ↦ h.lt_of_ne hlc⟩

end StackLaw

section Stream

variable {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} {κ l : ℝ}
  {s : ℕ}

/-- In the reward-stack model, the sum of the first `s ≠ 0` rewards of an arm `j` whose rewards have
the gamma law of shape `κ` and rate `l` has the gamma law of shape `κ s` and rate `l`. -/
lemma hasLaw_sum_streamMeasure_gammaMeasure (hκ : 0 < κ) (hl : 0 < l)
    (hν : ν j = gammaMeasure κ l) (hs : s ≠ 0) :
    HasLaw (fun x : ℕ → α → ℝ ↦ ∑ k ∈ range s, x k j) (gammaMeasure (κ * s) l)
      (streamMeasure ν) := by
  have h := iIndepFun.hasLaw_sum_gammaMeasure (iIndepFun_eval_streamMeasure'' ν j) hl
    (nonempty_range_iff.2 hs) (fun _ _ ↦ hκ)
    fun k _ ↦ hν ▸ hasLaw_eval_eval_streamMeasure ν k j
  simpa [mul_comm] using h

/-- In the reward-stack model, the sum of the first `s ≠ 0` rewards of an arm `j` whose rewards have
the gamma law of shape `κ` and rate `l` is almost surely positive. -/
lemma ae_pos_sum_streamMeasure_gammaMeasure (hκ : 0 < κ) (hl : 0 < l)
    (hν : ν j = gammaMeasure κ l) (hs : s ≠ 0) :
    ∀ᵐ x ∂streamMeasure ν, 0 < ∑ k ∈ range s, x k j :=
  (hasLaw_sum_streamMeasure_gammaMeasure hκ hl hν hs).ae_iff (p := fun y ↦ 0 < y)
    (measurableSet_setOfPred.1 measurableSet_Ioi) |>.2 (TauCeti.Probability.ae_pos_gammaMeasure _ _)

end Stream

end LMLExplore.Bandits
