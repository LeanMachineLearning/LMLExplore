/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Probability.Moments.SubGaussian.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The mean of the maximum of finitely many sub-Gaussian variables

The maximum of finitely many `c`-sub-Gaussian variables `X k`, `k ∈ κ`, has mean at most
`√(2 c log (card κ))`, whatever their joint law [BLM13, Section 2.5]. By Hoeffding's lemma, this
applies to the centered sums of independent bounded variables. The smallest of finitely many sums of
independent variables, the `i`-th one with values in `[l i, u i]`, has mean at least
`m - √((∑ i, (u i - l i) ^ 2) log (card κ) / 2)` if every sum has mean at least `m`. For `n`
variables with values in `[l, u]` and means at least `m`, this is
`n m - (u - l) √(n log (card κ) / 2)`: taking the minimum costs `O(√n)`, and not a fraction of `n`.

For independent standard Gaussian variables, a lower bound of the same order on the mean of the
largest absolute value is `TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_abs`.

## Main statements

* `ProbabilityTheory.HasSubgaussianMGF.mul_integral_iSup_le`: for every real `t`, the mean of the
  maximum times `t` is at most `log (card κ) + c t² / 2`.
* `ProbabilityTheory.HasSubgaussianMGF.integral_iSup_le_sqrt`: the mean of the maximum is at most
  `√(2 c log (card κ))`.
* `ProbabilityTheory.iIndepFun.sub_sqrt_le_integral_iInf_sum`: a lower bound on the mean of the
  smallest of finitely many sums of independent bounded variables.
* `ProbabilityTheory.iIndepFun.card_mul_sub_le_integral_iInf_sum`: the same for variables with
  values in one interval and with one lower bound on their means.

## References

* [BLM13] S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities: a nonasymptotic theory
  of independence*, Oxford University Press, 2013.
-/

public section

open MeasureTheory Real
open scoped Finset NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The mean of the maximum of sub-Gaussian variables, before optimization**: for `c`-sub-Gaussian
variables `X k`, `k ∈ κ`, not necessarily independent, under a probability measure, every real `t`
satisfies `t * E[max_k X k] ≤ log (card κ) + c t² / 2`. For `κ` empty, both the supremum and the
logarithm are `0`. -/
theorem HasSubgaussianMGF.mul_integral_iSup_le [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
    {X : κ → Ω → ℝ} {c : ℝ≥0} (h : ∀ k, HasSubgaussianMGF (X k) c μ) (t : ℝ) :
    t * ∫ ω, ⨆ k, X k ω ∂μ ≤ log (Fintype.card κ) + c * t ^ 2 / 2 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [iSup_of_empty', Real.sSup_empty, integral_zero, mul_zero, Fintype.card_eq_zero,
      Nat.cast_zero, log_zero, zero_add]
    positivity
  have hK : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hint : Integrable (fun ω ↦ ⨆ k, X k ω) μ := Integrable.iSup fun k ↦ (h k).integrable
  have hexp (k : κ) := (h k).integrable_exp_mul_sub t
  -- `x + 1 ≤ exp x`, and the exponential of a maximum is at most the sum of the exponentials
  have hle (ω : Ω) : t * (⨆ k, X k ω) + (1 - (log (Fintype.card κ) + c * t ^ 2 / 2)) ≤
      (∑ k, exp (t * X k ω - c * t ^ 2 / 2)) / Fintype.card κ := by
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ X k ω)
    rw [← hk]
    calc t * X k ω + (1 - (log (Fintype.card κ) + c * t ^ 2 / 2))
    _ ≤ exp (t * X k ω - c * t ^ 2 / 2 - log (Fintype.card κ)) :=
      le_of_eq_of_le (by ring) (add_one_le_exp _)
    _ = exp (t * X k ω - c * t ^ 2 / 2) / Fintype.card κ := by rw [exp_sub, exp_log hK]
    _ ≤ _ := by
      gcongr
      exact Finset.single_le_sum (f := fun k ↦ exp (t * X k ω - c * t ^ 2 / 2))
        (fun _ _ ↦ (exp_pos _).le) (Finset.mem_univ k)
  have h_int := integral_mono ((hint.const_mul t).add (integrable_const _))
    ((integrable_finsetSum _ fun k _ ↦ hexp k).div_const _) hle
  have h_sum : (∑ k, ∫ ω, exp (t * X k ω - c * t ^ 2 / 2) ∂μ) / Fintype.card κ ≤ 1 := by
    rw [div_le_one hK]
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      (h k).integral_exp_mul_sub_le_one t
  rw [integral_div, integral_finsetSum _ fun k _ ↦ hexp k,
    integral_add' (hint.const_mul t) (integrable_const _), integral_const_mul] at h_int
  simp only [integral_const, probReal_univ, one_smul] at h_int
  linarith

/-- **The mean of the maximum of sub-Gaussian variables**: for `c`-sub-Gaussian variables `X k`,
`k ∈ κ`, not necessarily independent, under a probability measure,
`E[max_k X k] ≤ √(2 c log (card κ))` [BLM13, Section 2.5]. -/
theorem HasSubgaussianMGF.integral_iSup_le_sqrt [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
    {X : κ → Ω → ℝ} {c : ℝ≥0} (h : ∀ k, HasSubgaussianMGF (X k) c μ) :
    ∫ ω, ⨆ k, X k ω ∂μ ≤ √(2 * c * log (Fintype.card κ)) := by
  rcases le_or_gt (∫ ω, ⨆ k, X k ω ∂μ) 0 with hA | hA
  · exact hA.trans (sqrt_nonneg _)
  refine le_sqrt_of_sq_le ?_
  -- `c t ^ 2 / 2 - A t + log K` is nonnegative for every real `t`, `A` the mean of the maximum
  have hd := discrim_le_zero (a := (c / 2 : ℝ)) (b := -∫ ω, ⨆ k, X k ω ∂μ)
    (c := log (Fintype.card κ)) fun t ↦ by
      linarith [HasSubgaussianMGF.mul_integral_iSup_le h t]
  rw [discrim] at hd
  linarith

/-- **The mean of the smallest of finitely many sums of independent bounded variables**: if, for
every `k` in the nonempty finite type `κ`, the variables `X k i` are independent, those with `i ∈ s`
have values in `[l i, u i]`, and the sum of their means is at least `m`, then
`m - √((∑ i ∈ s, (u i - l i) ^ 2) log (card κ) / 2) ≤ E[min_k ∑ i ∈ s, X k i]`. Nothing is assumed
on the joint law of the families `X k` for different `k`. -/
theorem iIndepFun.sub_sqrt_le_integral_iInf_sum {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {X : κ → ι → Ω → ℝ} {l u : ι → ℝ} {m : ℝ} (hindep : ∀ k, iIndepFun (X k) μ) {s : Finset ι}
    (hX : ∀ k, ∀ i ∈ s, AEMeasurable (X k i) μ)
    (hbd : ∀ k, ∀ i ∈ s, ∀ᵐ ω ∂μ, X k i ω ∈ Set.Icc (l i) (u i))
    (hm : ∀ k, m ≤ ∑ i ∈ s, μ[X k i]) :
    m - √((∑ i ∈ s, (u i - l i) ^ 2) * log (Fintype.card κ) / 2) ≤
      ∫ ω, ⨅ k, ∑ i ∈ s, X k i ω ∂μ := by
  have : IsProbabilityMeasure μ := (hindep (Classical.arbitrary κ)).isProbabilityMeasure
  have h_int (k : κ) (i : ι) (hi : i ∈ s) : Integrable (X k i) μ :=
    .of_mem_Icc (l i) (u i) (hX k i hi) (hbd k i hi)
  -- the sums of the `μ[X k i] - X k i` are sub-Gaussian
  have hsub (k : κ) : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, (μ[X k i] - X k i ω))
      (∑ i ∈ s, (‖u i - l i‖₊ / 2) ^ 2) μ := by
    have h_comp := (hindep k).comp (fun i (x : ℝ) ↦ (∫ ω, X k i ω ∂μ) - x) fun i ↦ by fun_prop
    refine HasSubgaussianMGF.sum_of_iIndepFun h_comp fun i hi ↦ ?_
    exact (hasSubgaussianMGF_of_mem_Icc (hX k i hi) (hbd k i hi)).neg.congr
      (ae_of_all _ fun ω ↦ by simp)
  have h_max := HasSubgaussianMGF.integral_iSup_le_sqrt hsub
  have hc : 2 * (∑ i ∈ s, (‖u i - l i‖₊ / 2) ^ 2 : ℝ≥0) * log (Fintype.card κ) =
      (∑ i ∈ s, (u i - l i) ^ 2) * log (Fintype.card κ) / 2 := by
    push_cast
    simp only [div_pow, norm_eq_abs, sq_abs, ← Finset.sum_div]
    ring
  rw [hc] at h_max
  have h_inf : Integrable (fun ω ↦ ⨅ k, ∑ i ∈ s, X k i ω) μ :=
    Integrable.iInf fun k ↦ integrable_finsetSum s (h_int k)
  have h_le : ∫ ω, (m - ⨅ k, ∑ i ∈ s, X k i ω) ∂μ ≤
      ∫ ω, ⨆ k, ∑ i ∈ s, (μ[X k i] - X k i ω) ∂μ := by
    refine integral_mono ((integrable_const _).sub h_inf)
      (Integrable.iSup fun k ↦ (hsub k).integrable) fun ω ↦ ?_
    obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ ∑ i ∈ s, X k i ω)
    refine le_trans ?_ (Finite.le_ciSup (fun k ↦ ∑ i ∈ s, (μ[X k i] - X k i ω)) k)
    simp only [← hk, Finset.sum_sub_distrib]
    gcongr
    exact hm k
  rw [integral_sub (integrable_const _) h_inf] at h_le
  simp only [integral_const, probReal_univ, one_smul] at h_le
  linarith

/-- **The mean of the smallest of finitely many sums of independent variables with values in one
interval**: if, for every `k` in the nonempty finite type `κ`, the variables `X k i` are
independent, and those with `i ∈ s` have values in `[l, u]` and means at least `m`, then
`#s * m - (u - l) √(#s log (card κ) / 2) ≤ E[min_k ∑ i ∈ s, X k i]`. Nothing is assumed on the
joint law of the families `X k` for different `k`. -/
theorem iIndepFun.card_mul_sub_le_integral_iInf_sum {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {X : κ → ι → Ω → ℝ} {l u m : ℝ} (hindep : ∀ k, iIndepFun (X k) μ) {s : Finset ι}
    (hX : ∀ k, ∀ i ∈ s, AEMeasurable (X k i) μ) (hbd : ∀ k, ∀ i ∈ s, ∀ᵐ ω ∂μ, X k i ω ∈ Set.Icc l u)
    (hm : ∀ k, ∀ i ∈ s, m ≤ μ[X k i]) :
    #s * m - (u - l) * √(#s * log (Fintype.card κ) / 2) ≤
      ∫ ω, ⨅ k, ∑ i ∈ s, X k i ω ∂μ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hlu : 0 ≤ u - l := by
    have : IsProbabilityMeasure μ := (hindep (Classical.arbitrary κ)).isProbabilityMeasure
    obtain ⟨ω, hω⟩ := (hbd (Classical.arbitrary κ) i₀ hi₀).exists
    exact sub_nonneg.2 (hω.1.trans hω.2)
  have h := iIndepFun.sub_sqrt_le_integral_iInf_sum (m := #s * m) hindep hX hbd fun k ↦ by
    simpa using Finset.card_nsmul_le_sum s _ m (hm k)
  have hc : (∑ _i ∈ s, (u - l) ^ 2) * log (Fintype.card κ) / 2 =
      (u - l) ^ 2 * (#s * log (Fintype.card κ) / 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rwa [hc, sqrt_mul (sq_nonneg _), sqrt_sq hlu] at h

end ProbabilityTheory
