/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Characteristic functions near zero, compared with those of Gaussian laws

If a law on `ℝ` has mean zero and a finite second moment `v`, its characteristic function near zero
is close to the one of the centered Gaussian law with the same variance: the difference
`φ s - exp (-s ^ 2 v / 2)` is `o(s ^ 2 v)` as `s → 0`. For finitely many laws, this estimate is
uniform, so that a product of values of their characteristic functions, at points close to zero,
is close to `exp (-V / 2)`, where `V` is the sum of the variances `s ^ 2 v`. The number of factors
does not matter. This form gives central limit theorems for sums with a random number of terms, in
which the laws and the weights of the terms are random too.

## Main statements

* `MeasureTheory.isLittleO_charFun_sub_exp`: the comparison for one law.
* `MeasureTheory.exists_forall_norm_prod_charFun_sub_exp_le`: the comparison for the products of
  values of finitely many characteristic functions.

## Implementation notes

The proof of the comparison for one law is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/CharacteristicFunction/TaylorExpansion.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Asymptotics Filter Finset
open scoped Topology

namespace MeasureTheory

/-- **A characteristic function near zero.** If the probability measure `μ` on `ℝ` has mean zero and
a finite second moment `v = ∫ x, x ^ 2 ∂μ`, then `charFun μ s - exp (-(s ^ 2 v) / 2)` is
`o(s ^ 2 v)` as `s → 0`. For `v = 0`, this says that the difference is zero near zero. -/
lemma isLittleO_charFun_sub_exp {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (h0 : ∫ x, x ∂μ = 0) :
    (fun s : ℝ ↦ charFun μ s - Complex.exp (-(s ^ 2 * ∫ x, x ^ 2 ∂μ) / 2 : ℝ)) =o[𝓝 0]
      fun s : ℝ ↦ s ^ 2 * ∫ x, x ^ 2 ∂μ := by
  set v := ∫ x, x ^ 2 ∂μ with hv
  rcases eq_or_ne v 0 with hv0 | hv0
  · -- the law is the Dirac mass at zero
    have hx : ∀ᵐ x ∂μ, x = 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg x) h2.integrable_sq).1 hv0
      filter_upwards [this] with x hx using by simpa using hx
    have hφ (s : ℝ) : charFun μ s = 1 := by
      rw [charFun_apply_real, integral_congr_ae (g := fun _ ↦ 1) (hx.mono fun x h ↦ by simp [h])]
      simp
    simp [hv0, hφ]
  -- the Taylor expansions at zero of the two functions
  have h1 : (fun s : ℝ ↦ charFun μ s - (1 - (v : ℂ) * s ^ 2 / 2)) =o[𝓝 0] fun s : ℝ ↦ s ^ 2 := by
    have h3 := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun (μ := μ) (n := 2) h2)
    simp only [sub_zero] at h3
    refine h3.congr_left fun s ↦ ?_
    have h4 := taylorWithinEval_charFun_two_zero (P := μ) (X := id) aemeasurable_id
      (by simpa using h2) s
    rw [Measure.map_id] at h4
    rw [h4]
    simp only [id, h0, Pi.pow_apply, ← hv]
    simp
  have h3 : (fun s : ℝ ↦ 1 - (v : ℂ) * s ^ 2 / 2 - Complex.exp (-(s ^ 2 * v) / 2 : ℝ)) =o[𝓝 0]
      fun s : ℝ ↦ s ^ 2 := by
    have hu : Tendsto (fun s : ℝ ↦ -(s ^ 2 * v) / 2) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun s : ℝ ↦ -(s ^ 2 * v) / 2).tendsto' _ _ (by simp)
    have h4 := ((Real.hasDerivAt_exp 0).isLittleO.comp_tendsto hu).neg_left
    refine ((Complex.isLittleO_ofReal_left.2 h4).congr_left fun s ↦ ?_).trans_isBigO
      (.of_bound (|v| / 2) (.of_forall fun s ↦ le_of_eq ?_))
    · simp
      ring
    · simp
      ring
  exact ((h1.add h3).congr_left fun s ↦ by ring).trans_isBigO
    (.of_bound |v|⁻¹ (.of_forall fun s ↦ by
      rw [norm_mul, Real.norm_eq_abs v]
      field_simp
      exact le_rfl))

/-- **Products of characteristic functions near zero.** Let `μ a` be finitely many probability
measures on `ℝ` with mean zero and finite second moments `v a`. For every `η > 0` there is `ρ > 0`
such that, for every number `n` of factors, all indices `a k` and all real numbers `s k` with
`|s k| < ρ`, the product of the `charFun (μ (a k)) (s k)`, `k < n`, is at distance at most `η V` of
`exp (-V / 2)`, where `V = ∑ k < n, s k ^ 2 * v (a k)`. -/
theorem exists_forall_norm_prod_charFun_sub_exp_le {α : Type*} [Finite α] {μ : α → Measure ℝ}
    [∀ a, IsProbabilityMeasure (μ a)] (h2 : ∀ a, MemLp id 2 (μ a)) (h0 : ∀ a, ∫ x, x ∂(μ a) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ (n : ℕ) (a : ℕ → α) (s : ℕ → ℝ), (∀ k < n, |s k| < ρ) →
      ‖∏ k ∈ range n, charFun (μ (a k)) (s k) -
        Complex.exp (-(∑ k ∈ range n, s k ^ 2 * ∫ x, x ^ 2 ∂(μ (a k))) / 2 : ℝ)‖ ≤
          η * ∑ k ∈ range n, s k ^ 2 * ∫ x, x ^ 2 ∂(μ (a k)) := by
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ a, ‖charFun (μ a) s -
      Complex.exp (-(s ^ 2 * ∫ x, x ^ 2 ∂(μ a)) / 2 : ℝ)‖ ≤ η * ‖s ^ 2 * ∫ x, x ^ 2 ∂(μ a)‖ :=
    eventually_all.2 fun a ↦ (isLittleO_charFun_sub_exp (h2 a) (h0 a)).def hη
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
  have hv (s : ℝ) (a : α) : 0 ≤ s ^ 2 * ∫ x, x ^ 2 ∂(μ a) := by positivity
  refine ⟨ρ, hρ, fun n a s hs ↦ ?_⟩
  have hexp : Complex.exp (-(∑ k ∈ range n, s k ^ 2 * ∫ x, x ^ 2 ∂(μ (a k))) / 2 : ℝ) =
      ∏ k ∈ range n, Complex.exp (-(s k ^ 2 * ∫ x, x ^ 2 ∂(μ (a k))) / 2 : ℝ) := by
    rw [← Complex.exp_sum, ← Complex.ofReal_sum, ← sum_div, sum_neg_distrib]
  rw [hexp, mul_sum]
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub _ (fun k _ ↦ norm_charFun_le_one _)
    fun k _ ↦ ?_).trans (sum_le_sum fun k hk ↦ ?_)
  · rw [Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    linarith [hv (s k) (a k)]
  · have := hρ' (y := s k) (by simpa using hs k (mem_range.1 hk)) (a k)
    rwa [Real.norm_of_nonneg (hv _ _)] at this

end MeasureTheory
