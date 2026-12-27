/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Basic
import LMLExplore.MeasureTheory.Function.L1Space.Integrable

/-!
# Central moments, measurability of generating functions and Chernoff bounds

Small general facts about moments, moment-generating functions and tail probabilities of real random
variables, shared by the concentration inequalities of the library. Tau Ceti provides the product
formula for the moment-generating function of a sum of independent random variables over a
`Finset` (`ProbabilityTheory.iIndepFun.mgf_sum_of_aemeasurable`) and the union bound over both
tails (`TauCeti.measureReal_le_abs_le_add`).

## Main statements

* `ProbabilityTheory.centralMoment_eq_sum_moment`: under a finite measure, the central moment of
  order `k` of a random variable in `L^k` is a combination of its moments of order at most `k`.
* `ProbabilityTheory.measurable_mgf`, `ProbabilityTheory.measurable_cgf`: for an s-finite measure,
  the moment-generating and cumulant generating functions are measurable functions of their
  argument.
* `ProbabilityTheory.measureReal_ge_le_exp_of_mgf_le`: Chernoff's bound
  `P(ε ≤ Y) ≤ exp (-t ε + K)` when `exp (t Y)` is integrable, `mgf Y μ t ≤ exp K` and `t ≥ 0`.
* `ProbabilityTheory.ofReal_mgf`: when `exp (t X)` is integrable, the moment-generating function
  at `t` is the lower Lebesgue integral of `exp (t X)`.
* `ProbabilityTheory.mgf_mono_of_ae_nonneg`: the moment-generating function of an a.e. nonnegative
  random variable is nondecreasing in its argument, up to a point where `exp (t X)` is integrable.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Central moments from moments**: under a finite measure, the central moment of order `k` of a
random variable `X` in `L^k` is the binomial combination
`∑ j ≤ k, μ[X ^ j] (-μ[X]) ^ (k - j) (k.choose j)` of its moments of order at most `k`. -/
theorem centralMoment_eq_sum_moment [IsFiniteMeasure μ] {X : Ω → ℝ} {k : ℕ} (hX : MemLp X k μ) :
    centralMoment X k μ =
      ∑ j ∈ Finset.range (k + 1), moment X j μ * (-μ[X]) ^ (k - j) * k.choose j := by
  have hint (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      Integrable (fun ω ↦ X ω ^ j * (-μ[X]) ^ (k - j) * k.choose j) μ :=
    ((hX.integrable_pow_of_le (Finset.mem_range_succ_iff.1 hj)).mul_const _).mul_const _
  have h (ω : Ω) : (X ω - μ[X]) ^ k =
      ∑ j ∈ Finset.range (k + 1), X ω ^ j * (-μ[X]) ^ (k - j) * k.choose j := by
    rw [sub_eq_add_neg, add_pow]
  simp only [centralMoment, moment, Pi.pow_apply, Pi.sub_apply, h, integral_finsetSum _ hint,
    integral_mul_const]

/-- The moment-generating function of an almost-everywhere measurable random variable under an
s-finite measure is a measurable function of its argument. -/
@[fun_prop]
theorem measurable_mgf [SFinite μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) : Measurable (mgf X μ) := by
  have h_eq : mgf X μ = mgf (hX.mk X) μ := funext fun _ ↦ mgf_congr hX.ae_eq_mk
  rw [h_eq]
  have h : Measurable fun p : ℝ × Ω ↦ exp (p.1 * hX.mk X p.2) :=
    measurable_exp.comp (measurable_fst.mul (hX.measurable_mk.comp measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- The cumulant generating function of an almost-everywhere measurable random variable under an
s-finite measure is a measurable function of its argument. -/
@[fun_prop]
theorem measurable_cgf [SFinite μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) : Measurable (cgf X μ) := by
  unfold cgf
  exact (measurable_mgf hX).log

/-- **Chernoff's bound**: if `exp (t Y)` is integrable and the moment-generating function of `Y`
at `t ≥ 0` is at most `exp K`, then `P(ε ≤ Y) ≤ exp (-t ε + K)`. -/
theorem measureReal_ge_le_exp_of_mgf_le [IsFiniteMeasure μ] {Y : Ω → ℝ} {t ε K : ℝ}
    (ht : 0 ≤ t) (h_int : Integrable (fun ω ↦ exp (t * Y ω)) μ) (hK : mgf Y μ t ≤ exp K) :
    μ.real {ω | ε ≤ Y ω} ≤ exp (-t * ε + K) := by
  refine (measure_ge_le_exp_mul_mgf ε ht h_int).trans ?_
  rw [exp_add]
  gcongr

/-- When `exp (t X)` is integrable, the moment-generating function of `X` at `t` is the lower
Lebesgue integral of `exp (t X)`. -/
theorem ofReal_mgf {X : Ω → ℝ} {t : ℝ} (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    ENNReal.ofReal (mgf X μ t) = ∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ ↦ (exp_pos _).le)

/-- The moment-generating function of an almost-everywhere nonnegative random variable is
nondecreasing in its argument: `mgf X μ a ≤ mgf X μ b` for `a ≤ b` when `exp (b X)` is
integrable. -/
theorem mgf_mono_of_ae_nonneg {X : Ω → ℝ} {a b : ℝ} (hX : 0 ≤ᵐ[μ] X)
    (hb : Integrable (fun ω ↦ exp (b * X ω)) μ) (hab : a ≤ b) : mgf X μ a ≤ mgf X μ b := by
  by_cases ha : Integrable (fun ω ↦ exp (a * X ω)) μ
  · refine integral_mono_ae ha hb ?_
    filter_upwards [hX] with ω hω
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hω)
  · rw [mgf_undef ha]
    exact mgf_nonneg

end ProbabilityTheory
