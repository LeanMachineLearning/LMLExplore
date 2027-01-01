/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.Vague
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Integral.Exp.Damped
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Measure.Vague

/-!
# The continuity theorem for Laplace transforms of measures

Let `μs i` and `μ` be measures on `ℝ` carried by `[0, ∞)`, with finite Laplace transforms
`c ↦ ∫ exp (-(c * x))` at a real number `c₀`. Their total masses may be infinite. If the Laplace
transforms of `μs i` converge to that of `μ` at the points `c₀, c₀ + 1, c₀ + 2, …`, then `μs i`
converges vaguely to `μ`, and `μs i (-∞, x] → μ (-∞, x]` at every `x` that is not an atom of `μ`.
This is the extended continuity theorem of [Fel71, §XIII.1], for a limit that is known to be a
Laplace transform. It turns limits of Laplace transforms into limits of masses, as in Karamata's
Tauberian theorem.

## Main statements

* `MeasureTheory.tendstoVaguely_of_tendsto_integral_exp_neg`: vague convergence.
* `MeasureTheory.tendsto_measure_Iic_of_tendsto_integral_exp_neg`: convergence of the masses of
  `(-∞, x]`.

## Implementation notes

With the variable `u = exp (-x)` in `(0, 1]`, a continuous function with compact support is
`exp (-(c₀ * x)) * g (exp (-x))`, for a continuous `g` on `[0, 1]`. Weierstrass' theorem replaces
`g` by a polynomial `p`, up to an error `ε * exp (-(c₀ * x))`, and the integral of
`exp (-(c₀ * x)) * p (exp (-x))` is a linear combination of the values of the Laplace transform at
`c₀, c₀ + 1, c₀ + 2, …`. For `c₀ = 1`, this is the argument of Karamata [Kar30], and the same
approximation proves the density of the functions `x ↦ exp (-(n + 1) x)` in `L¹(0, ∞)` in Tau Ceti
(`TauCeti.topologicalClosure_span_exp_neg_natCast_add_one_mul_eq_top`).

## References

* [Fel71] W. Feller, *An Introduction to Probability Theory and Its Applications*, Volume II,
  2nd ed., Wiley, 1971.
* [Kar30] J. Karamata, *Über die Hardy–Littlewoodschen Umkehrungen des Abelschen
  Stetigkeitssatzes*, Math. Z. 32 (1930), 319–320.
-/

public section

open Filter Set Polynomial
open scoped CompactlySupported Topology

namespace MeasureTheory

variable {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ} {μ : Measure ℝ} {c₀ : ℝ}

/-! ### Approximation by polynomials in `exp (-x)` -/

/-- A continuous function with compact support is, on `[0, ∞)`, the product of `exp (-(c₀ * x))`
and of a polynomial in `exp (-x)`, up to an error at most `ε * exp (-(c₀ * x))`. -/
private lemma exists_polynomial_abs_exp_neg_mul_eval_sub_le (c₀ : ℝ) (f : C_c(ℝ, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x, 0 ≤ x →
      |Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x)) - f x| ≤ ε * Real.exp (-(c₀ * x)) := by
  -- for `g x = f x * exp ((c₀ - 1) * x)`, the function `u ↦ g (-log u) / u` is continuous, since it
  -- vanishes near `0`
  have hF : Continuous fun u ↦
      f (-Real.log u) * Real.exp ((c₀ - 1) * -Real.log u) * u⁻¹ := by
    refine continuous_iff_continuousAt.2 fun u ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu
    · have h0 : f =ᶠ[cocompact ℝ] 0 := by
        simpa [hasCompactSupport_iff_eventuallyEq] using f.hasCompactSupport
      have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℝ), f (-Real.log u) = 0 :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero).eventually
          (h0.filter_mono atTop_le_cocompact)
      refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with u hu
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · simp [hu hu0]
    · have hg : Continuous fun x ↦ f x * Real.exp ((c₀ - 1) * x) := by fun_prop
      exact (hg.continuousAt.comp (Real.continuousAt_log hu).neg).mul (continuousAt_inv₀ hu)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hF.continuousOn ε hε
  refine ⟨p, fun x hx ↦ ?_⟩
  have h := (hp (Real.exp (-x)) ⟨(Real.exp_pos _).le, by simpa using hx⟩).le
  have hfx : f x = Real.exp (-(c₀ * x)) * (f (-Real.log (Real.exp (-x))) *
      Real.exp ((c₀ - 1) * -Real.log (Real.exp (-x))) * (Real.exp (-x))⁻¹) := by
    have h1 : Real.exp (-(c₀ * x)) * (Real.exp ((c₀ - 1) * x) * Real.exp x) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    rw [Real.log_exp, neg_neg, ← Real.exp_neg, neg_neg]
    linear_combination -f x * h1
  rw [hfx, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  gcongr

private lemma exp_neg_mul_eval_exp_neg (p : ℝ[X]) (x : ℝ) :
    Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x)) =
      ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * Real.exp (-((c₀ + n) * x)) := by
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
  ring_nf

private lemma integrable_coeff_mul_exp_neg (h0 : ∀ᵐ x ∂μ, 0 ≤ x)
    (hμ : Integrable (fun x ↦ Real.exp (-(c₀ * x))) μ) (p : ℝ[X]) (n : ℕ) :
    Integrable (fun x ↦ p.coeff n * Real.exp (-((c₀ + n) * x))) μ := by
  have h := TauCeti.integrable_exp_neg_mul_smul_of_le (G := fun _ ↦ (1 : ℝ)) (σ := c₀)
    (x := c₀ + n) (by simpa using hμ) h0 (by simp)
  simp only [smul_eq_mul, mul_one, neg_mul] at h
  exact h.const_mul _

private lemma integrable_exp_neg_mul_eval (h0 : ∀ᵐ x ∂μ, 0 ≤ x)
    (hμ : Integrable (fun x ↦ Real.exp (-(c₀ * x))) μ) (p : ℝ[X]) :
    Integrable (fun x ↦ Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x))) μ := by
  simp only [exp_neg_mul_eval_exp_neg]
  exact integrable_finsetSum _ fun n _ ↦ integrable_coeff_mul_exp_neg h0 hμ p n

/-- The integral of `exp (-(c₀ * x)) * p (exp (-x))` in terms of the Laplace transform. -/
private lemma integral_exp_neg_mul_eval (h0 : ∀ᵐ x ∂μ, 0 ≤ x)
    (hμ : Integrable (fun x ↦ Real.exp (-(c₀ * x))) μ) (p : ℝ[X]) :
    ∫ x, Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x)) ∂μ =
      ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * ∫ x, Real.exp (-((c₀ + n) * x)) ∂μ := by
  simp only [exp_neg_mul_eval_exp_neg]
  rw [integral_finsetSum _ fun n _ ↦ integrable_coeff_mul_exp_neg h0 hμ p n]
  simp only [integral_const_mul]

private lemma isLocallyFiniteMeasure_of_integrable_exp_neg
    (hμ : Integrable (fun x ↦ Real.exp (-(c₀ * x))) μ) : IsLocallyFiniteMeasure μ :=
  Measure.isLocallyFiniteMeasure_of_integrable_of_continuous (by fun_prop)
    (fun x ↦ Real.exp_pos (-(c₀ * x))) hμ

/-- The bound of `exists_polynomial_abs_exp_neg_mul_eval_sub_le`, integrated. -/
private lemma abs_integral_exp_neg_mul_eval_sub_le (h0 : ∀ᵐ x ∂μ, 0 ≤ x)
    (hμ : Integrable (fun x ↦ Real.exp (-(c₀ * x))) μ) {f : C_c(ℝ, ℝ)} {ε : ℝ} {p : ℝ[X]}
    (hp : ∀ x, 0 ≤ x →
      |Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x)) - f x| ≤ ε * Real.exp (-(c₀ * x))) :
    |∫ x, Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x)) ∂μ - ∫ x, f x ∂μ| ≤
      ε * ∫ x, Real.exp (-(c₀ * x)) ∂μ := by
  have := isLocallyFiniteMeasure_of_integrable_exp_neg hμ
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [← integral_sub (integrable_exp_neg_mul_eval h0 hμ p) hf, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hμ.const_mul ε) ?_
  filter_upwards [h0] with x hx using hp x hx

/-! ### The continuity theorem -/

/-- **Continuity theorem for Laplace transforms** [Fel71, §XIII.1], vague convergence. Let
`μs i` and `μ` be measures carried by `[0, ∞)`, with a finite integral of `exp (-(c₀ * x))` for a
real number `c₀`. If the Laplace transforms `∫ exp (-(c * x)) ∂μs i` converge to that of `μ` at the
points `c = c₀, c₀ + 1, c₀ + 2, …`, then `μs i` converges vaguely to `μ`. -/
theorem tendstoVaguely_of_tendsto_integral_exp_neg (h0 : ∀ᶠ i in l, ∀ᵐ x ∂μs i, 0 ≤ x)
    (hμ0 : ∀ᵐ x ∂μ, 0 ≤ x) (hint : ∀ᶠ i in l, Integrable (fun x ↦ Real.exp (-(c₀ * x))) (μs i))
    (hμ : Integrable (fun x ↦ Real.exp (-(c₀ * x))) μ)
    (h : ∀ n : ℕ, Tendsto (fun i ↦ ∫ x, Real.exp (-((c₀ + n) * x)) ∂μs i) l
      (𝓝 (∫ x, Real.exp (-((c₀ + n) * x)) ∂μ))) :
    TendstoVaguely μs l μ := by
  refine tendstoVaguely_iff.2 fun f ↦ Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  have h1 : Tendsto (fun i ↦ ∫ x, Real.exp (-(c₀ * x)) ∂μs i) l
      (𝓝 (∫ x, Real.exp (-(c₀ * x)) ∂μ)) := by simpa using h 0
  set M := ∫ x, Real.exp (-(c₀ * x)) ∂μ
  obtain ⟨ε, hε, hεM⟩ := exists_pos_mul_lt (by positivity : 0 < δ / 3) (M + 1)
  obtain ⟨p, hp⟩ := exists_polynomial_abs_exp_neg_mul_eval_sub_le c₀ f hε
  have hplim : Tendsto (fun i ↦ ∫ x, Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x)) ∂μs i) l
      (𝓝 (∫ x, Real.exp (-(c₀ * x)) * p.eval (Real.exp (-x)) ∂μ)) := by
    rw [integral_exp_neg_mul_eval hμ0 hμ]
    refine (tendsto_finsetSum _ fun n _ ↦ (h n).const_mul (p.coeff n)).congr' ?_
    filter_upwards [h0, hint] with i hi0 hi using (integral_exp_neg_mul_eval hi0 hi p).symm
  filter_upwards [h0, hint, h1.eventually_lt_const (lt_add_one M),
    Metric.tendsto_nhds.1 hplim (δ / 3) (by positivity)] with i hi0 hi hiM hip
  -- the three errors are less than `δ / 3`
  have h2 := abs_integral_exp_neg_mul_eval_sub_le hi0 hi hp
  have h3 := abs_integral_exp_neg_mul_eval_sub_le hμ0 hμ hp
  have h4 : ε * ∫ x, Real.exp (-(c₀ * x)) ∂μs i ≤ ε * (M + 1) := by gcongr
  have h5 : ε * M ≤ ε * (M + 1) := by gcongr; linarith
  rw [Real.dist_eq, abs_lt] at hip ⊢
  rw [abs_le] at h2 h3
  constructor <;> linarith

/-- **Continuity theorem for Laplace transforms** [Fel71, §XIII.1], convergence of the masses.
Let `μs i` and `μ` be measures carried by `[0, ∞)`, with a finite integral of `exp (-(c₀ * x))`
for a real number `c₀`. If the Laplace transforms `∫ exp (-(c * x)) ∂μs i` converge to that of `μ`
at the points `c = c₀, c₀ + 1, c₀ + 2, …`, then `μs i (-∞, x] → μ (-∞, x]` for every
`x` with `μ {x} = 0`. -/
theorem tendsto_measure_Iic_of_tendsto_integral_exp_neg (h0 : ∀ᶠ i in l, ∀ᵐ x ∂μs i, 0 ≤ x)
    (hμ0 : ∀ᵐ x ∂μ, 0 ≤ x) (hint : ∀ᶠ i in l, Integrable (fun x ↦ Real.exp (-(c₀ * x))) (μs i))
    (hμ : Integrable (fun x ↦ Real.exp (-(c₀ * x))) μ)
    (h : ∀ n : ℕ, Tendsto (fun i ↦ ∫ x, Real.exp (-((c₀ + n) * x)) ∂μs i) l
      (𝓝 (∫ x, Real.exp (-((c₀ + n) * x)) ∂μ))) {x : ℝ} (hx : μ {x} = 0) :
    Tendsto (fun i ↦ μs i (Iic x)) l (𝓝 (μ (Iic x))) := by
  classical
  have := isLocallyFiniteMeasure_of_integrable_exp_neg hμ
  -- replace `μs i` by `0` for the indices `i` at which it is not locally finite
  set ν : ι → Measure ℝ := fun i ↦ if IsLocallyFiniteMeasure (μs i) then μs i else 0
  have hν : ν =ᶠ[l] μs := by
    filter_upwards [hint] with i hi
    exact ite_eq_left (isLocallyFiniteMeasure_of_integrable_exp_neg hi)
  have (i : ι) : IsLocallyFiniteMeasure (ν i) := by
    simp only [ν]
    split_ifs <;> infer_instance
  have hvague : TendstoVaguely ν l μ := tendstoVaguely_iff.2 fun f ↦
    (tendstoVaguely_iff.1 (tendstoVaguely_of_tendsto_integral_exp_neg h0 hμ0 hint hμ h) f).congr'
      (hν.symm.fun_comp fun ρ ↦ ∫ x, f x ∂ρ)
  -- for a measure carried by `[0, ∞)`, the mass of `(-∞, x]` is that of `[-1, x]`
  have hIcc {ρ : Measure ℝ} (hρ : ∀ᵐ y ∂ρ, 0 ≤ y) : ρ (Icc (-1) x) = ρ (Iic x) := by
    refine measure_congr ?_
    filter_upwards [hρ] with y hy
    rw [mem_Icc, mem_Iic, and_iff_right (neg_one_lt_zero.le.trans hy)]
  have hfront : μ (frontier (Icc (-1) x)) = 0 := by
    have hμ1 : μ {-1} = 0 := by
      refine measure_mono_null (singleton_subset_iff.2 ?_) (ae_iff.1 hμ0)
      norm_num
    refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null hμ1 hx)
    rw [isClosed_Icc.frontier_eq, interior_Icc] at hy
    rwa [Icc_sdiff_Ioo_same (hy.1.1.trans hy.1.2)] at hy
  rw [← hIcc hμ0]
  refine (Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
    (tendstoVaguely_iff.1 hvague) measurableSet_Icc (by simpa using isCompact_Icc)
    hfront).congr' ?_
  filter_upwards [hν, h0] with i hi hi0
  rw [hi, hIcc hi0]

end MeasureTheory
