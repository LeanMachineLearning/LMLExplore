/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Beta laws and the beta function

The mixed integer moments `∫ u ^ k (1 - u) ^ m d Beta(a, b) = B(a + k, b + m) / B(a, b)` of the
beta laws, the natural-power case of Tau Ceti's
`TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure`. They are the likelihoods of
Bernoulli samples mixed over a beta prior on the mean, such as the Krichevsky–Trofimov mixture.

The real moments of exponents `r, s ≥ 0` with `r + s ≤ 1` are at most the powers of the means, by
the concavity of `(u, v) ↦ u ^ r v ^ s`. In terms of the beta function, this is the analogue
`B(a + r, b + s) ≤ (a / (a + b)) ^ r (b / (a + b)) ^ s B(a, b)` of Wendel's inequality
`Γ(x + s) ≤ x ^ s Γ(x)`.

## Main statements

* `LMLExplore.integral_pow_mul_one_sub_pow_betaMeasure`: the moments
  `∫ u ^ k (1 - u) ^ m d Beta(a, b) = B(a + k, b + m) / B(a, b)` of the beta laws, and
  `LMLExplore.integral_pow_mul_one_sub_pow_betaMeasure_pos`: they are positive.
* `ProbabilityTheory.beta_add_add_le`: the bound on `B(a + r, b + s)` for `r, s ≥ 0` with
  `r + s ≤ 1`.

The integer moments are adapted from `InformationTheory/KrichevskyTrofimov.lean` of the
formalization in RemyDegenne/Garivier2016Optimal (commit 53ac67e4, directory `ForLMLExplore/`).
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace ProbabilityTheory

/-- **Wendel's inequality for the beta function**: for `a, b > 0` and `r, s ≥ 0` with `r + s ≤ 1`,
`B(a + r, b + s) ≤ (a / (a + b)) ^ r * (b / (a + b)) ^ s * B(a, b)`. Equivalently, the moment
`E[U ^ r (1 - U) ^ s]` of a variable `U` of law `Beta(a, b)` is at most `E[U] ^ r E[1 - U] ^ s`. -/
theorem beta_add_add_le {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r + s ≤ 1) :
    beta (a + r) (b + s) ≤ (a / (a + b)) ^ r * (b / (a + b)) ^ s * beta a b := by
  have hab : 0 < a + b := add_pos ha hb
  set m := a / (a + b) with hm_def
  set m' := b / (a + b) with hm'_def
  have hm : 0 < m := div_pos ha hab
  have hm' : 0 < m' := div_pos hb hab
  have hmm' : 1 - m = m' := by rw [hm_def, hm'_def]; field_simp; ring
  have := isProbabilityMeasureBeta ha hb
  have hid : Integrable (fun x : ℝ ↦ x) (betaMeasure a b) := by
    simpa using (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      (q := 1) (s := 0) ha hb).2 ⟨by linarith, by linarith⟩
  -- the tangent plane of the concave function `(u, v) ↦ u ^ r * v ^ s` at the means `(m, m')`
  have htangent : ∀ᵐ x ∂betaMeasure a b, x ^ r * (1 - x) ^ s ≤
      m ^ r * m' ^ s * ((r / m - s / m') * x + (s / m' + (1 - r - s))) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with x hx
    have hx₀ : 0 < x := hx.1
    have hx₁ : 0 < 1 - x := sub_pos.2 hx.2
    have h := geom_mean_le_arith_mean3_weighted hr hs (by linarith : 0 ≤ 1 - r - s)
      (div_pos hx₀ hm).le (div_pos hx₁ hm').le zero_le_one (by ring)
    rw [one_rpow, mul_one, mul_one, div_rpow hx₀.le hm.le, div_rpow hx₁.le hm'.le,
      div_mul_div_comm, div_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by ring)
  have hmean : ∫ x, x ^ r * (1 - x) ^ s ∂betaMeasure a b ≤ m ^ r * m' ^ s := by
    have hint : Integrable (fun x ↦ m ^ r * m' ^ s * ((r / m - s / m') * x + (s / m' +
        (1 - r - s)))) (betaMeasure a b) :=
      ((hid.const_mul _).add (integrable_const _)).const_mul _
    refine (integral_mono_ae ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      ha hb).2 ⟨by linarith, by linarith⟩) hint htangent).trans_eq ?_
    rw [integral_const_mul, integral_add (hid.const_mul _) (integrable_const _),
      integral_const_mul, TauCeti.Probability.integral_id_betaMeasure ha hb, ← hm_def]
    have h : (r / m - s / m') * m + (s / m' + (1 - r - s)) = 1 := by
      field_simp
      linear_combination s * hmm'
    simp [h]
  rwa [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb (by linarith)
    (by linarith), div_le_iff₀ (beta_pos ha hb)] at hmean

end ProbabilityTheory

namespace LMLExplore

/-- The moments of the beta laws: for `a, b > 0` and `k, m : ℕ`,
`∫ u ^ k (1 - u) ^ m d Beta(a, b) = B(a + k, b + m) / B(a, b)`. -/
lemma integral_pow_mul_one_sub_pow_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ) :
    ∫ u, u ^ k * (1 - u) ^ m ∂betaMeasure a b = beta (a + k) (b + m) / beta a b := by
  have h := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure (q := k) (s := m)
    ha hb (by positivity) (by positivity)
  simpa only [Real.rpow_natCast] using h

/-- The moments `∫ u ^ k (1 - u) ^ m d Beta(a, b)` of the beta laws are positive, for `a, b > 0`. -/
lemma integral_pow_mul_one_sub_pow_betaMeasure_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (k m : ℕ) : 0 < ∫ u, u ^ k * (1 - u) ^ m ∂betaMeasure a b := by
  rw [integral_pow_mul_one_sub_pow_betaMeasure ha hb]
  exact div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha hb)

end LMLExplore
