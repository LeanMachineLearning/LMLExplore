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
import LMLExplore.Analysis.SpecificLimits.Normed
import LMLExplore.Probability.Moments.MGF.Dominated
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Gamma laws: density of shape two, fractional moments, tails and comparisons

Facts about Mathlib's gamma laws `gammaMeasure a r` of shape `a` and rate `r`: the density of
`gammaMeasure 2 r` at `x ≥ 0` is `r ^ 2 * x * exp (- r x)`; the moment of order `q ≥ 0` is at most
`((a + q) / r) ^ q`; the rate and the level play symmetric roles in the lower tail; the mass of
`(0, x]` is at least of order `x ^ a` for small `x`; the sums of `n` independent variables with a
common gamma law are unlikely to be much smaller than `n`; Chernoff's bound holds for the upper
tail; and two gamma laws of the same shape are compared, through a bound on the ratio of their
densities and through the probability that independent variables with these laws are not in the
order of their means.

## Main statements

* `ProbabilityTheory.gammaPDF_two`: the density of `Gamma(2, r)` on `[0, ∞)`.
* `ProbabilityTheory.integral_rpow_gammaMeasure_le`: `E[X ^ q] ≤ ((a + q) / r) ^ q` for
  `X ∼ Gamma(a, r)` and `q ≥ 0`.
* `ProbabilityTheory.gammaMeasure_Iic_comm`: `P(X ≤ y) = P(Y ≤ x)` for `X ∼ Gamma(a, x)` and
  `Y ∼ Gamma(a, y)`.
* `ProbabilityTheory.rpow_mul_exp_neg_div_Gamma_le_measureReal_Ioc_gammaMeasure`:
  `P(0 < X ≤ x) ≥ (r x) ^ a * exp (- r x) / Γ(a + 1)` for `X ∼ Gamma(a, r)` and `x ≥ 0`.
* `ProbabilityTheory.measureReal_sum_gammaMeasure_le_mul_card_le`: the Chernoff bound
  `P(∑_{i ∈ s} X i ≤ β #s) ≤ (e (r β) ^ a) ^ #s` for independent `X i ∼ Gamma(a, r)` and `β > 0`.
* `ProbabilityTheory.measureReal_exists_sum_gammaMeasure_lt_mul_le`: all the partial sums
  `∑_{i < s} X i` are at least `β s` with probability at least `1 - 2 e (r β) ^ a`, for `β > 0` with
  `e (r β) ^ a ≤ 1 / 2`.
* `ProbabilityTheory.measureReal_Ici_gammaMeasure_le`: Chernoff's bound
  `P(X ≥ x) ≤ exp (-(r x - a - a log (r x / a)))` for `X ∼ Gamma(a, r)` and `x ≥ a / r`.
* `ProbabilityTheory.integral_id_gammaMeasure_eq_div`,
  `ProbabilityTheory.integral_id_gammaMeasure_pos`: the mean of `Gamma(a, r)` is `a / r`, and it is
  positive.
* `ProbabilityTheory.gammaMeasure_le_smul_gammaMeasure`:
  `Gamma(a, r) ≤ (r / s) ^ a • Gamma(a, s)` for `0 < s ≤ r`.
* `ProbabilityTheory.lintegral_gammaMeasure_Iic_gammaMeasure_le`,
  `ProbabilityTheory.lintegral_gammaMeasure_Ioi_gammaMeasure_le`: for independent
  `X ∼ Gamma(a, r)` and `Y ∼ Gamma(a, s)`, `P(X ≤ Y) ≤ (4 r s / (r + s) ^ 2) ^ a` if `0 < r ≤ s`,
  and `P(X > Y) ≤ (4 r s / (r + s) ^ 2) ^ a` if `0 < s ≤ r`.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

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

/-- **The rate and the level play symmetric roles in the lower tail of a gamma law**: for
`x, y > 0`, the gamma law of shape `a` and rate `x` gives `(-∞, y]` the mass that the gamma law of
shape `a` and rate `y` gives `(-∞, x]`. -/
theorem gammaMeasure_Iic_comm {x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    gammaMeasure a x (Iic y) = gammaMeasure a y (Iic x) := by
  have := isProbabilityMeasure_gammaMeasure ha hx
  have := isProbabilityMeasure_gammaMeasure ha hy
  rw [← ofReal_measureReal, ← ofReal_measureReal,
    TauCeti.Probability.measureReal_Iic_gammaMeasure ha hx,
    TauCeti.Probability.measureReal_Iic_gammaMeasure ha hy, mul_comm]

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
  have ht : -β⁻¹ < r := (neg_lt_zero.2 (inv_pos.2 hβ)).trans hr
  -- Chernoff's method at `t = -1 / β`
  refine (h_indep.measureReal_sum_le_le_exp_mul_mgf_pow (Λ := univ)
    (fun i _ ↦ ((hX i).identDistrib HasLaw.id).mgfDominatedOn) (β * s.card) (mem_univ _)
    (neg_nonpos.2 (inv_nonneg.2 hβ.le))
    (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr ht)).trans ?_
  have hmgf : mgf id (gammaMeasure a r) (-β⁻¹) = (1 + (r * β)⁻¹) ^ (-a) := by
    rw [TauCeti.Probability.mgf_id_gammaMeasure ha hr ht]
    congr 1
    field_simp
    ring
  rw [hmgf, show -(-β⁻¹) * (β * s.card) = s.card * 1 by field_simp, exp_natCast_mul, ← mul_pow]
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
  have hsum := LMLExplore.hasSum_pow_succ_of_lt_one hq.le (by linarith)
  have hle : P (⋃ s : ℕ, {ω | ∑ i ∈ Finset.range (s + 1), X i ω ≤
      β * (Finset.range (s + 1)).card}) ≤ ENNReal.ofReal (q / (1 - q)) := by
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun s ↦ ?_)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using
      measureReal_sum_gammaMeasure_le_mul_card_le h_indep ha hr hX hβ (Finset.range (s + 1))
  have hq1 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc _ ≤ q / (1 - q) :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg hq.le (by linarith))
          ((measure_mono hsub).trans hle)
    _ ≤ 2 * q := by
        rw [div_eq_mul_inv]
        nlinarith

/-- **Chernoff's bound for the upper tail of a gamma law**: for `x ≥ a / r`, the gamma law of shape
`a` and rate `r` gives `[x, ∞)` a mass at most `exp (-(r x - a - a log (r x / a)))`. -/
theorem measureReal_Ici_gammaMeasure_le {x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : a / r ≤ x) :
    (gammaMeasure a r).real (Ici x) ≤ exp (-(r * x - a - a * log (r * x / a))) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hx0 : 0 < x := (div_pos ha hr).trans_le hx
  have hu : 0 ≤ r - a / x := by
    rw [sub_nonneg, div_le_iff₀ hx0, mul_comm]
    exact (div_le_iff₀ hr).1 hx
  have hur : r - a / x < r := sub_lt_self r (div_pos ha hx0)
  refine (measure_ge_le_exp_cgf (X := id) x hu
    (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr hur)).trans_eq ?_
  have h1 : 1 - (r - a / x) / r = (r * x / a)⁻¹ := by field_simp; ring
  rw [TauCeti.Probability.cgf_id_gammaMeasure ha hr hur, h1, log_inv]
  congr 1
  field_simp
  ring

/-- The mean of the gamma law of shape `a > 0` and rate `r > 0`, as the expectation of `id`, is
`a / r`. -/
lemma integral_id_gammaMeasure_eq_div (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r)[id] = a / r := by
  simpa only [id_eq] using TauCeti.Probability.integral_id_gammaMeasure ha hr

/-- The mean of a gamma law of positive shape and rate is positive. -/
lemma integral_id_gammaMeasure_pos (ha : 0 < a) (hr : 0 < r) : 0 < (gammaMeasure a r)[id] := by
  rw [integral_id_gammaMeasure_eq_div ha hr]
  exact div_pos ha hr

/-- **A gamma law is dominated by the gamma law of the same shape and a smaller rate**: for
`0 < s ≤ r`, the gamma law of shape `a > 0` and rate `r` is at most `(r / s) ^ a` times the gamma
law of shape `a` and rate `s`. -/
theorem gammaMeasure_le_smul_gammaMeasure (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    gammaMeasure a r ≤ ENNReal.ofReal ((r / s) ^ a) • gammaMeasure a s := by
  have hr : 0 < r := hs.trans_le hsr
  have hm : Measurable (gammaPDF a s) := (measurable_gammaPDFReal a s).ennreal_ofReal
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a s,
    ← withDensity_smul _ hm]
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hG := Gamma_pos_of_pos ha
  rw [Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_rpow hr.le hs.le]
  have hexp : exp (-(r * x)) ≤ exp (-(s * x)) := by gcongr
  calc r ^ a / Gamma a * x ^ (a - 1) * exp (-(r * x))
      ≤ r ^ a / Gamma a * x ^ (a - 1) * exp (-(s * x)) := by gcongr
    _ = _ := by field_simp

/-- **Comparison of two independent gamma variables of the same shape**: for `X ∼ Gamma(a, r)` and
`Y ∼ Gamma(a, s)` independent, with `0 < r ≤ s`, so that `X` has the larger mean,
`P(X ≤ Y) = E[P(X ≤ y)|_{y = Y}] ≤ (4 r s / (r + s) ^ 2) ^ a`. -/
theorem lintegral_gammaMeasure_Iic_gammaMeasure_le (ha : 0 < a) {s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) :
    ∫⁻ y, gammaMeasure a r (Iic y) ∂gammaMeasure a s ≤
      ENNReal.ofReal ((4 * r * s / (r + s) ^ 2) ^ a) := by
  have hs : 0 < s := hr.trans_le hrs
  have := isProbabilityMeasure_gammaMeasure ha hr
  set t := (s - r) / 2 with ht
  have ht0 : 0 ≤ t := by linarith
  have hts : t < s := by linarith
  have hint := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hs hts
  have hintr := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr
    (show -t < r by linarith)
  calc ∫⁻ y, gammaMeasure a r (Iic y) ∂gammaMeasure a s
      ≤ ∫⁻ y, ENNReal.ofReal (exp (t * y) * mgf id (gammaMeasure a r) (-t)) ∂gammaMeasure a s := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [Iic_def] using measure_le_le_exp_mul_mgf (X := id) y (neg_nonpos.2 ht0) hintr
    _ = ENNReal.ofReal (mgf id (gammaMeasure a s) t * mgf id (gammaMeasure a r) (-t)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.mul_const _)
          (.of_forall fun y ↦ mul_nonneg (exp_pos _).le mgf_nonneg), integral_mul_const]
        simp only [mgf, id_eq]
    _ = _ := by
        rw [TauCeti.Probability.mgf_id_gammaMeasure ha hs hts,
          TauCeti.Probability.mgf_id_gammaMeasure ha hr (by linarith), ← mul_rpow
          (by rw [sub_nonneg, div_le_one hs]; exact hts.le)
          (by rw [neg_div, sub_neg_eq_add]; positivity), rpow_neg_eq_inv_rpow]
        congr 2
        rw [ht]
        have h1 : 1 - (s - r) / 2 / s = (r + s) / (2 * s) := by field_simp; ring
        have h2 : 1 - -((s - r) / 2) / r = (r + s) / (2 * r) := by field_simp; ring
        rw [h1, h2]
        field_simp
        ring

/-- **Comparison of two independent gamma variables of the same shape**: for `X ∼ Gamma(a, r)` and
`Y ∼ Gamma(a, s)` independent, with `0 < s ≤ r`, so that `Y` has the larger mean,
`P(X > Y) = E[P(X > y)|_{y = Y}] ≤ (4 r s / (r + s) ^ 2) ^ a`. -/
theorem lintegral_gammaMeasure_Ioi_gammaMeasure_le (ha : 0 < a) {s : ℝ} (hs : 0 < s)
    (hsr : s ≤ r) :
    ∫⁻ y, gammaMeasure a r (Ioi y) ∂gammaMeasure a s ≤
      ENNReal.ofReal ((4 * r * s / (r + s) ^ 2) ^ a) := by
  have := isProbabilityMeasure_gammaMeasure ha hs
  have := isProbabilityMeasure_gammaMeasure ha (hs.trans_le hsr)
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  calc ∫⁻ y, gammaMeasure a r (Ioi y) ∂gammaMeasure a s
      = ∫⁻ x, gammaMeasure a s (Iio x) ∂gammaMeasure a r :=
        (Measure.prod_apply hm).symm.trans (Measure.prod_apply_symm hm)
    _ ≤ ∫⁻ x, gammaMeasure a s (Iic x) ∂gammaMeasure a r := by
        gcongr
        exact Iio_subset_Iic_self
    _ ≤ _ := (lintegral_gammaMeasure_Iic_gammaMeasure_le ha hs hsr).trans_eq (by ring_nf)

end ProbabilityTheory
