/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Analysis.SpecialFunctions.Gamma.Inequalities
import LMLExplore.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Gamma laws: density of shape two, fractional moments and lower tails

Facts about Mathlib's gamma laws `gammaMeasure a r` of shape `a` and rate `r`: the density of
`gammaMeasure 2 r` at `x ≥ 0` is `r ^ 2 * x * exp (- r x)`; the moment of order `q ≥ 0` is at most
`((a + q) / r) ^ q`; the mass of `(0, x]` is at least of order `x ^ a` for small `x`; and the sums
of `n` independent variables with a common gamma law are unlikely to be much smaller than `n`.

## Main statements

* `ProbabilityTheory.gammaPDF_two`: the density of `Gamma(2, r)` on `[0, ∞)`.
* `ProbabilityTheory.integral_rpow_gammaMeasure_le`: `E[X ^ q] ≤ ((a + q) / r) ^ q` for
  `X ∼ Gamma(a, r)` and `q ≥ 0`.
* `ProbabilityTheory.rpow_mul_exp_neg_div_Gamma_le_measureReal_Ioc_gammaMeasure`:
  `P(0 < X ≤ x) ≥ (r x) ^ a * exp (- r x) / Γ(a + 1)` for `X ∼ Gamma(a, r)` and `x ≥ 0`.
* `ProbabilityTheory.measureReal_sum_gammaMeasure_le_mul_card_le`: the Chernoff bound
  `P(∑_{i ∈ s} X i ≤ β #s) ≤ (e (r β) ^ a) ^ #s` for independent `X i ∼ Gamma(a, r)` and `β > 0`.
* `ProbabilityTheory.measureReal_exists_sum_gammaMeasure_lt_mul_le`: all the partial sums
  `∑_{i < s} X i` are at least `β s` with probability at least `1 - 2 e (r β) ^ a`, for `β > 0` with
  `e (r β) ^ a ≤ 1 / 2`.
-/

public section

open MeasureTheory Set Real

namespace ProbabilityTheory

variable {a r : ℝ}

/-- The density of `Gamma(2, r)` on `[0, ∞)` is `r ^ 2 * x * exp (- r x)`. -/
theorem gammaPDF_two {x : ℝ} (hx : 0 ≤ x) :
    gammaPDF 2 r x = ENNReal.ofReal (r ^ 2 * x * exp (-(r * x))) := by
  rw [gammaPDF_of_nonneg hx, Real.Gamma_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two, div_one]

/-- The moment of order `q ≥ 0` of the gamma law of shape `a > 0` and rate `r > 0` is at most
`((a + q) / r) ^ q`. -/
theorem integral_rpow_gammaMeasure_le (ha : 0 < a) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    ∫ x, x ^ q ∂gammaMeasure a r ≤ ((a + q) / r) ^ q := by
  rw [TauCeti.Probability.integral_rpow_gammaMeasure ha hr (by linarith),
    div_le_iff₀ (Gamma_pos_of_pos ha), rpow_neg hr.le, div_rpow (by positivity) hr.le]
  calc (r ^ q)⁻¹ * Gamma (a + q) ≤ (r ^ q)⁻¹ * ((a + q) ^ q * Gamma a) := by
        gcongr
        exact Gamma_add_le_add_rpow_mul_Gamma ha hq
    _ = (a + q) ^ q / r ^ q * Gamma a := by ring

/-- The gamma law of shape `a > 0` and rate `r > 0` gives `(0, x]` mass at least
`(r x) ^ a * exp (- r x) / Γ(a + 1)`, for `x ≥ 0`. -/
theorem rpow_mul_exp_neg_div_Gamma_le_measureReal_Ioc_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    {x : ℝ} (hx : 0 ≤ x) :
    (r * x) ^ a * exp (-(r * x)) / Gamma (a + 1) ≤ (gammaMeasure a r).real (Ioc 0 x) := by
  simpa [TauCeti.Probability.measureReal_Ioc_gammaMeasure ha hr hx] using
    LMLExplore.rpow_mul_exp_neg_div_Gamma_le_regularizedGamma ha (mul_nonneg hr.le hx)

/-- **Chernoff bound for the lower tail of a sum of gamma variables**: for independent
`X i ∼ Gamma(a, r)` and `β > 0`, `P(∑_{i ∈ s} X i ≤ β #s) ≤ (e (r β) ^ a) ^ #s`. -/
theorem measureReal_sum_gammaMeasure_le_mul_card_le {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (ha : 0 < a) (hr : 0 < r)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure a r) P) {β : ℝ} (hβ : 0 < β) (s : Finset ι) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ β * s.card} ≤ (exp 1 * (r * β) ^ a) ^ s.card := by
  have := h_indep.isProbabilityMeasure
  have ht : -β⁻¹ < r := (neg_lt_zero.2 (inv_pos.2 hβ)).trans hr
  -- Chernoff's method at `t = -1 / β`
  have hmgf (i : ι) : mgf (X i) P (-β⁻¹) = (1 + (r * β)⁻¹) ^ (-a) := by
    rw [← mgf_id_map (hX i).aemeasurable, (hX i).map_eq,
      TauCeti.Probability.mgf_id_gammaMeasure ha hr ht]
    congr 1
    field_simp
    ring
  have hmgf_sum : mgf (∑ i ∈ s, X i) P (-β⁻¹) = ((1 + (r * β)⁻¹) ^ (-a)) ^ s.card := by
    rw [h_indep.mgf_sum₀ (fun i ↦ (hX i).aemeasurable), Finset.prod_congr rfl fun i _ ↦ hmgf i,
      Finset.prod_const]
  have hint : Integrable (fun ω ↦ exp (-β⁻¹ * (∑ i ∈ s, X i) ω)) P := by
    by_contra h
    rw [mgf_undef h] at hmgf_sum
    exact (pow_pos (by positivity : 0 < (1 + (r * β)⁻¹) ^ (-a)) s.card).ne hmgf_sum
  have h := measure_le_le_exp_mul_mgf (β * s.card) (neg_nonpos.2 (inv_nonneg.2 hβ.le)) hint
  simp only [hmgf_sum, Finset.sum_apply] at h
  refine h.trans ?_
  rw [show -(-β⁻¹) * (β * s.card) = s.card * 1 by field_simp, exp_natCast_mul, ← mul_pow]
  gcongr
  rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
  gcongr
  exact inv_le_of_inv_le₀ (by positivity) (by linarith)

/-- **All the empirical means of gamma variables are bounded below**: for independent
`X i ∼ Gamma(a, r)` and `β > 0` with `e (r β) ^ a ≤ 1 / 2`, some partial sum `∑_{i < s} X i` is
below `β s` with probability at most `2 e (r β) ^ a`. -/
theorem measureReal_exists_sum_gammaMeasure_lt_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (ha : 0 < a) (hr : 0 < r)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure a r) P) {β : ℝ} (hβ : 0 < β)
    (hβr : exp 1 * (r * β) ^ a ≤ 1 / 2) :
    P.real {ω | ∃ s : ℕ, ∑ i ∈ Finset.range s, X i ω < β * s} ≤ 2 * (exp 1 * (r * β) ^ a) := by
  have := h_indep.isProbabilityMeasure
  set q := exp 1 * (r * β) ^ a
  have hq : 0 < q := by positivity
  have hsub : {ω | ∃ s : ℕ, ∑ i ∈ Finset.range s, X i ω < β * s} ⊆
      ⋃ s : ℕ, {ω | ∑ i ∈ Finset.range (s + 1), X i ω ≤ β * (Finset.range (s + 1)).card} := by
    rintro ω ⟨_ | s, hs⟩
    · simp at hs
    · exact mem_iUnion.2 ⟨s, by simpa using hs.le⟩
  have hsum : HasSum (fun s : ℕ ↦ q ^ (s + 1)) (q * (1 - q)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_lt_one hq.le (by linarith)).mul_left q
  have hle : P (⋃ s : ℕ, {ω | ∑ i ∈ Finset.range (s + 1), X i ω ≤
      β * (Finset.range (s + 1)).card}) ≤ ENNReal.ofReal (q * (1 - q)⁻¹) := by
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun s ↦ ?_)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using
      measureReal_sum_gammaMeasure_le_mul_card_le h_indep ha hr hX hβ (Finset.range (s + 1))
  have hq1 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc _ ≤ q * (1 - q)⁻¹ :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hq.le (inv_nonneg.2 (by linarith)))
          ((measure_mono hsub).trans hle)
    _ ≤ 2 * q := by nlinarith

end ProbabilityTheory
