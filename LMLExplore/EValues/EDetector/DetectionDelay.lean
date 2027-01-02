/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.EValues.EDetector.Block.Restart
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.ProductMeasure

/-!
# The detection delay of the calibrated block-bet e-detector

Observations are i.i.d. on a measurable space `𝓧`. The restarted block-bet e-detector
`blockRestartDetector m G w` bets, after every possible change time, on blocks of `m i`
observations with the bets `G i`, mixed with the weights `w i`. Mixed with the deterministic clock,
as `(1 - ρ) D + ρ n`, it raises an alarm when it reaches a threshold `c`. After a change, and
whatever the observations before it, the alarm is raised at the latest at the end of the first
block `q ≥ 1` of post-change observations at which the product of one bet `G i` over the first `q`
blocks satisfies `c ≤ (1 - ρ) * (w i * ∏ G i)`. The robust Lorden delay is therefore at most `m i`
times the expected number of blocks this takes under the post-change law [Ram26, (4.17)]. For a bet
`exp g` with `g ≤ C` whose logarithm has a positive mean under the post-change law, Wald's bound on
first passage times makes the delay logarithmic in the threshold [Ram26, (4.18)].

## Main statements

* `ProbabilityTheory.lordenDelay_hittingAfter_calibrateDetector_le_mul_lintegral`: the robust Lorden
  delay is at most `m i` times the expectation of a number of post-change blocks after which the
  weighted product of the bet `G i` has reached the threshold.
* `ProbabilityTheory.lordenDelay_hittingAfter_calibrateDetector_le_log`: for `G i = exp g` with `g`
  measurable, at most `C` and of mean at least `a > 0` under the `m i`-sample law of the
  post-change law, the delay at the threshold `γ` is at most `m i * (log (γ / κ) + C) / a`, for
  every `0 < κ < γ` with `κ ≤ (1 - ρ) * w i`.

## Implementation notes

Adapted from `Ramdas2026Complete/Ram2026/Theorem4_6.lean` in `RemyDegenne/Ramdas2026Complete` at
commit `8021b21f454e6fbeca5799b3fe91e6641be177b9`, where the bounds are stated for
`ρ = (1 + η)⁻¹`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2, §4.
-/

public section

open MeasureTheory Set
open TauCeti.Probability (shift)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m : ℕ → ℕ} {G : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ≥0∞}
  {w : ℕ → ℝ≥0∞} {ρ c : ℝ≥0∞} {i : ℕ}

/-- **The detection delay, pathwise** [Ram26, (4.17)]. If the weighted product of the bet `G i`,
on `m i ≠ 0` observations, over the first `q ≠ 0` blocks of the post-change sequence `y` satisfies
`c ≤ (1 - ρ) * (w i * ∏ G i)`, then the calibrated e-detector of the sequence that starts with the
`k` pre-change observations `x` and continues with `y` has reached `c` by the time
`k + q * m i`. -/
lemma hittingAfter_calibrateDetector_appendSeq_le (hm : m i ≠ 0) {k q : ℕ} (hq : q ≠ 0)
    (x : Fin k → 𝓧) {y : ℕ → 𝓧} (h : c ≤ (1 - ρ) * (w i * seqBlockProd (m i) (G i) q y)) :
    Function.hittingAfter (calibrateDetector ρ (blockRestartDetector m G w) · (appendSeq x y))
      (Ici c) 1 ≤
      (k + q * m i : ℕ) := by
  have h1 : 1 ≤ k + q * m i :=
    (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hq hm)).trans (Nat.le_add_left _ k)
  refine Function.hittingAfter_le_of_mem h1 ?_
  have hD := le_blockRestartDetector (w := w) (G := G) hm k hq (appendSeq x y)
  rw [shift_iterate_appendSeq] at hD
  rw [mem_Ici, calibrateDetector_apply]
  exact h.trans ((mul_le_mul_right hD _).trans le_self_add)

/-- **The detection delay from a number of post-change blocks** [Ram26, (4.17)]. Let `m i ≠ 0`, and
let a process `U` be in `s` only at numbers `q ≠ 0` of blocks after which the weighted product of
the bet `G i` satisfies `c ≤ (1 - ρ) * (w i * ∏ G i)`. Then the first time from `1` on at which the
calibrated restarted block-bet e-detector reaches `c` has robust Lorden delay at most `m i` times
the expected hitting time of `s` by `U` under the i.i.d. law of the post-change law `Q`. -/
theorem lordenDelay_hittingAfter_calibrateDetector_le_mul_lintegral {β : Type*} (hm : m i ≠ 0)
    {U : ℕ → (ℕ → 𝓧) → β} {s : Set β}
    (hU : ∀ q y, U q y ∈ s → q ≠ 0 ∧ c ≤ (1 - ρ) * (w i * seqBlockProd (m i) (G i) q y))
    (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) :
    lordenDelay (fun ω ↦ Function.hittingAfter
      (calibrateDetector ρ (blockRestartDetector m G w) · ω) (Ici c) 1) S₁ Q ≤
      m i * ∫⁻ y, ENat.toENNReal (Function.hittingAfter (U · y) s 0)
        ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lordenDelay_le_lintegral fun k x y ↦ ?_
  set T : ℕ∞ := Function.hittingAfter
      (calibrateDetector ρ (blockRestartDetector m G w) · (appendSeq x y)) (Ici c) 1
  calc ENat.toENNReal T - k
  _ = ENat.toENNReal (T - k) := by rw [ENat.toENNReal_sub, ENat.toENNReal_coe]
  _ ≤ m i * ENat.toENNReal (Function.hittingAfter (U · y) s 0) := by
    refine Function.toENNReal_le_mul_toENNReal_hittingAfter hm fun q _ hq ↦ ?_
    obtain ⟨hq0, hcq⟩ := hU q y hq
    have hT : T - (k : ℕ∞) ≤ (q * m i : ℕ) := tsub_le_iff_left.2 (by
      exact_mod_cast hittingAfter_calibrateDetector_appendSeq_le hm hq0 x hcq)
    exact hT

/-- **Wald's bound on the detection delay** [Ram26, (4.17), (4.18)]. Let the bet `G i` on
`m i ≠ 0` observations be `exp g`, with `g` measurable, at most `C`, and of mean at least `a > 0`
under the `m i`-sample law of a probability measure `Q`, and let `0 < κ < γ` with
`κ ≤ (1 - ρ) * w i`. Then the first time from `1` on at which the calibrated restarted block-bet
e-detector reaches `γ` has robust Lorden delay at most `m i * (log (γ / κ) + C) / a` under `Q`. -/
theorem lordenDelay_hittingAfter_calibrateDetector_le_log (hm : m i ≠ 0)
    {g : (Fin (m i) → 𝓧) → ℝ} (hg : Measurable g)
    (hG : ∀ x, G i x = ENNReal.ofReal (Real.exp (g x))) {C : ℝ} (hgC : ∀ x, g x ≤ C) {γ κ : ℝ}
    (hκ : 0 < κ) (hκγ : κ < γ) (hκw : ENNReal.ofReal κ ≤ (1 - ρ) * w i) (S₁ : Set (Measure 𝓧))
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] {a : ℝ} (ha : 0 < a)
    (haQ : a ≤ ∫ x, g x ∂Measure.pi fun _ : Fin (m i) ↦ Q) :
    lordenDelay (fun ω ↦ Function.hittingAfter
      (calibrateDetector ρ (blockRestartDetector m G w) · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
      ENNReal.ofReal (m i * (Real.log (γ / κ) + C) / a) := by
  -- `U q` is the sum of the values of `g` over the first `q` post-change blocks
  refine (lordenDelay_hittingAfter_calibrateDetector_le_mul_lintegral hm
    (U := fun q y ↦ ∑ j ∈ Finset.range q, g (seqBlock (m i) j y)) (s := Ici (Real.log (γ / κ)))
    (fun q y hq ↦ ⟨?_, ?_⟩) S₁ Q).trans ?_
  · -- `log (γ / κ) > 0` is not reached before the first block
    rintro rfl
    rw [Finset.sum_range_zero, mem_Ici] at hq
    exact hq.not_gt (Real.log_pos ((one_lt_div hκ).2 hκγ))
  · -- when the sum reaches `log (γ / κ)`, the product of the bets has reached `γ / κ`
    have hγκ : 0 < γ / κ := div_pos (hκ.trans hκγ) hκ
    have hprod : ENNReal.ofReal (γ / κ) ≤ seqBlockProd (m i) (G i) q y := by
      rw [funext hG, le_seqBlockProd_ofReal_exp_iff (ENNReal.log_ofReal_of_pos hγκ)]
      exact hq
    calc ENNReal.ofReal γ
    _ = ENNReal.ofReal κ * ENNReal.ofReal (γ / κ) := by
      rw [← ENNReal.ofReal_mul hκ.le, mul_div_cancel₀ _ hκ.ne']
    _ ≤ (1 - ρ) * w i * seqBlockProd (m i) (G i) q y := by gcongr
    _ = (1 - ρ) * (w i * seqBlockProd (m i) (G i) q y) := mul_assoc _ _ _
  · calc m i * ∫⁻ y, ENat.toENNReal
          (Function.hittingAfter (fun q ↦ ∑ j ∈ Finset.range q, g (seqBlock (m i) j y))
            (Ici (Real.log (γ / κ))) 0) ∂Measure.infinitePi fun _ : ℕ ↦ Q
    _ ≤ m i * ENNReal.ofReal ((Real.log (γ / κ) + C) / a) := by
      gcongr
      exact lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q) hg hgC ha (fun _ ↦ haQ) _
    _ = ENNReal.ofReal (m i * (Real.log (γ / κ) + C) / a) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]

end ProbabilityTheory
