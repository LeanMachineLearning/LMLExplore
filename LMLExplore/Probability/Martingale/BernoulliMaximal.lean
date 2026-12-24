/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Probability.Martingale.ConditionalLaws
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Bernoulli maximal inequality

Let `X` be a process with values in `[0, 1]`, with `X i` measurable with respect to `ℱ (i + 1)`,
and let `P i = E[X i | ℱ i]`. The Bernoulli maximal inequality states that, with probability at
least `1 - δ`, the sum of the `X i` is at least half the sum of their conditional means minus
`log (1 / δ)`, simultaneously for all times:
`ℙ(∃ n, ∑_{i < n} X i < (1/2) ∑_{i < n} P i - log (1 / δ)) ≤ δ`.

When `X i` is the indicator that a state–action pair is visited in episode `i`, the sum of the
`X i` is its visit count and the sum of the `P i` its pseudo-count, the sum of the conditional
visit probabilities. The inequality says that counts are at least half the pseudo-counts up to a
logarithmic term, which is how the analyses of episodic exploration algorithms convert bounds in
pseudo-counts into bounds in counts.

Freedman's inequality in its fixed-`η` form
(`LMLExplore.measure_exists_mul_sum_condExp_sq_add_log_div_le_sum_le`), applied to `P i - X i`
with `η = 1 / 2`, gives the same bound with `2 log (1 / δ)` in place of `log (1 / δ)`. The sharper
constant comes from the exponential inequality for sums of `[0, 1]`-valued observations
(`ProbabilityTheory.HasCondLaws.measure_inter_exists_le_sum_mul_sub_log_le`) at the parameter `-1`:
the moment generating function at `-1` of the Bernoulli law of mean `p` is
`1 - (1 - e⁻¹) p ≤ exp (-p / 2)`, since `1 - e⁻¹ ≥ 1 / 2`.

## Main statements

* `LMLExplore.measure_exists_sum_lt_half_mul_sum_sub_le`: **the Bernoulli maximal inequality**.

## References

* [DLB17] C. Dann, T. Lattimore and E. Brunskill, *Unifying PAC and regret: uniform PAC bounds
  for episodic reinforcement learning*, Advances in Neural Information Processing Systems 30
  (2017), Lemma F.4.
* [EV26] A. Essakine and C. Vernade, *Tight sample complexity bounds for entropic best policy
  identification*, COLT 2026, arXiv:2605.13717, Lemma 20.

The statement is adapted and generalized from the formalization of [EV26] in
`RemyDegenne/Essakine2026Tight`, file
`Essakine2026Tight/ForLMLExplore/Probability/Martingale/Ville.lean`, by Rémy Degenne
(Apache 2.0). The source assumes `X i ∈ {0, 1}`.
-/

public section

open MeasureTheory Finset Real

namespace LMLExplore

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The Bernoulli maximal inequality** [DLB17, Lemma F.4], [EV26, Lemma 20]. Let `X i` be
`ℱ (i + 1)`-measurable with values in `[0, 1]` almost surely, and let `P i` be a version of its
conditional mean `E[X i | ℱ i]`. Then for every `δ > 0`, the probability that
`∑_{i < n} X i < (1/2) ∑_{i < n} P i - log (1 / δ)` for some `n` is at most `δ`. -/
theorem measure_exists_sum_lt_half_mul_sum_sub_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X P : ℕ → Ω → ℝ} (hX : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1) (hP : ∀ i, μ[X i | ℱ i] =ᵐ[μ] P i)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ n, ∑ i ∈ range n, X i ω < 1 / 2 * ∑ i ∈ range n, P i ω - log (1 / δ)} ≤
      ENNReal.ofReal δ := by
  -- the conditional means `P i` are the means of the conditional laws of the `X i`
  obtain ⟨κ, _, hκ⟩ := ProbabilityTheory.exists_isMarkovKernel_hasCondLaws (P := μ) hX
  have hid (i : ℕ) : Measurable[(ℱ i).prod inferInstance]
      (Function.uncurry fun (_ : Ω) (x : ℝ) ↦ x) := measurable_snd
  have hP' (i : ℕ) : ∀ᵐ ω ∂μ, ∫ x, x ∂(κ i ω) = P i ω :=
    (hκ.condExp_comp_ae_eq_integral (hid i).stronglyMeasurable
      (.of_mem_Icc 0 1 (hκ.measurable' i).aemeasurable (hX01 i))).symm.trans (hP i)
  have h := hκ.measure_inter_exists_le_sum_mul_sub_log_le (m := 0) (s := Set.univ)
    (f := fun _ _ x ↦ x) (p := P) (ℓ := fun _ ↦ log (1 / δ)) (fun i _ ↦ hid i) (fun i _ ↦ hX01 i)
    (fun i _ ↦ hP' i) measurable_const .univ (-1)
  have hδ' : exp (-log (1 / δ)) = δ := by rw [one_div, log_inv, neg_neg, exp_log hδ]
  rw [setLIntegral_univ, lintegral_const, measure_univ, mul_one, hδ'] at h
  refine (measure_mono_ae ?_).trans h
  filter_upwards [ae_all_iff.2 fun i ↦ hκ.ae_integral_mem_Icc (hid i) (hX01 i), ae_all_iff.2 hP']
    with ω hω hPω ⟨n, hn⟩
  simp only [hPω] at hω
  refine ⟨Set.mem_univ ω, n, Nat.zero_le n, ?_⟩
  -- `log (1 - p + p e⁻¹) ≤ -p + p e⁻¹ ≤ -p / 2`
  have hlog (i : ℕ) : log (1 - P i ω + P i ω * exp (-1)) ≤ -(1 / 2 * P i ω) := by
    have hpos := (exp_pos _).trans_le (exp_mul_le_one_sub_add_mul_exp (hω i) (-1))
    have hexp := mul_le_mul_of_nonneg_left exp_neg_one_lt_half.le (hω i).1
    linarith [log_le_sub_one_of_pos hpos]
  calc log (1 / δ)
    _ ≤ ∑ i ∈ range n, (-1 * X i ω + 1 / 2 * P i ω) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith
    _ ≤ ∑ i ∈ Ico 0 n, (-1 * X i ω - log (1 - P i ω + P i ω * exp (-1))) := by
      rw [range_eq_Ico]
      gcongr with i
      linarith [hlog i]

end LMLExplore
