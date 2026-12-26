/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import LMLExplore.MeasureTheory.Measure.WithDensity

/-!
# Hölder's inequality with exponents summing to one, Cauchy–Schwarz, and Jensen's inequality

Mathlib states Hölder's inequality with two exponents `p, q ≥ 0` such that `p + q = 1` for
lower Lebesgue integrals (`ENNReal.lintegral_mul_norm_pow_le`). We record its form for Bochner
integrals of nonnegative integrable real functions. Applied to `f = exp F` and `g = exp G`, it is
the log-convexity of `θ ↦ ∫ exp θ`, hence the convexity of log-partition functions. Its case of a
constant second function is Jensen's inequality for `x ↦ x ^ p`, `0 ≤ p ≤ 1`, which we state for
lower integrals and without measurability. Its case `p = q = 1 / 2` is the Cauchy–Schwarz
inequality, which we state for lower integrals as `(∫⁻ h) ^ 2 ≤ (∫⁻ f) * ∫⁻ g` for functions with
`h ^ 2 ≤ f * g`. It shows that the second moment of a probability density is at least `1`.

Mathlib's form with finitely many exponents (`ENNReal.lintegral_prod_norm_pow_le`) bounds the
integrals against a geometric mixture `μ.withDensity (∏ i ∈ s, f i ^ w i)` of measures with
densities, for weights `w i ≥ 0` summing to one, by the weighted geometric mean of the integrals
against the measures `μ.withDensity (f i)`. In particular a geometric mixture of finite measures
is finite. These two lemmas are extracted from the proof of
`EValuesResearch.mem_iidSaturation_withDensity_prod_rpow` in
`EValuesResearch/Results/Saturation.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`. A measure is absolutely continuous with respect to a geometric
mixture exactly when it is with respect to every factor of positive weight, since the mixture
vanishes exactly where such a factor does; this is extracted from the proof of
`ProbabilityTheory.klIntegral_withDensity_prod_rpow`, adapted from the same paper project.

## Main statements

* `MeasureTheory.lintegral_rpow_le_rpow_lintegral_mul`: for `0 ≤ p ≤ 1`,
  `∫⁻ f ^ p ≤ (∫⁻ f) ^ p * μ univ ^ (1 - p)`.
* `MeasureTheory.lintegral_ofReal_exp_neg_mul_le_of_le`: its consequence for exponential weights,
  `∫⁻ exp (-(η * L)) ≤ exp (-(η * c))` implies `∫⁻ exp (-(η' * L)) ≤ exp (-(η' * c))` for
  `0 ≤ η' ≤ η` under a probability measure.
* `MeasureTheory.sq_lintegral_le_lintegral_mul_lintegral`: if `h ^ 2 ≤ f * g` almost everywhere,
  with `f` and `g` almost everywhere measurable, then `(∫⁻ h) ^ 2 ≤ (∫⁻ f) * ∫⁻ g`.
* `MeasureTheory.sq_lintegral_mul_le_lintegral_div_mul_lintegral_mul`: the same inequality with a
  weight, `(∫⁻ f * g) ^ 2 ≤ (∫⁻ f ^ 2 / w) * ∫⁻ w * g ^ 2`, for almost everywhere measurable
  functions with `w` almost everywhere nonzero and `∫⁻ w * g ^ 2` finite.
* `MeasureTheory.one_le_lintegral_withDensity_self`: for a probability measure `μ` and an almost
  everywhere measurable `g` with `1 ≤ ∫⁻ g ∂μ`, `1 ≤ ∫⁻ g ∂μ.withDensity g`.
* `MeasureTheory.integral_rpow_mul_rpow_le`: for `f, g ≥ 0` integrable and `p, q ≥ 0` with
  `p + q = 1`, `∫ f ^ p * g ^ q ≤ (∫ f) ^ p * (∫ g) ^ q`.
* `MeasureTheory.lintegral_withDensity_prod_rpow_le`: Hölder's inequality for geometric mixtures
  of measures,
  `∫⁻ g ∂μ.withDensity (∏ i ∈ s, f i ^ w i) ≤ ∏ i ∈ s, (∫⁻ g ∂μ.withDensity (f i)) ^ w i`.
* `MeasureTheory.isFiniteMeasure_withDensity_prod_rpow`: a geometric mixture of finite measures is
  finite.
* `MeasureTheory.absolutelyContinuous_withDensity_prod_rpow_iff`: `ν` is absolutely continuous
  with respect to a geometric mixture exactly when it is with respect to every factor of positive
  weight.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **Jensen's inequality for `x ↦ x ^ p`**, `0 ≤ p ≤ 1`, in the form of a lower integral: for
every measure `μ` and function `f : α → ℝ≥0∞`, `∫⁻ f ^ p ≤ (∫⁻ f) ^ p * μ univ ^ (1 - p)`. The
function `f` need not be measurable. -/
lemma lintegral_rpow_le_rpow_lintegral_mul (f : α → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ x, f x ^ p ∂μ ≤ (∫⁻ x, f x ∂μ) ^ p * μ Set.univ ^ (1 - p) := by
  rcases hp.eq_or_lt with rfl | hp0
  · simp
  -- a measurable `φ ≤ f ^ p` with the same lower integral, so that `φ ^ p⁻¹ ≤ f`
  obtain ⟨φ, hφ, hφf, hφe⟩ := exists_measurable_le_lintegral_eq μ fun x ↦ f x ^ p
  have hφp (x : α) : φ x ^ p⁻¹ ≤ f x := by
    simpa [← ENNReal.rpow_mul, hp0.ne'] using ENNReal.rpow_le_rpow (hφf x) (inv_nonneg.2 hp)
  have h := ENNReal.lintegral_mul_norm_pow_le (hφ.pow_const p⁻¹).aemeasurable
    (aemeasurable_const (μ := μ) (b := 1)) hp (sub_nonneg.2 hp1) (add_sub_cancel p 1)
  simp only [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, ENNReal.one_rpow,
    mul_one, lintegral_one] at h
  rw [hφe]
  exact h.trans (by gcongr; exact hφp _)

/-- **Jensen's inequality for exponential weights at a smaller rate**: for a probability measure
`μ`, a function `L : α → ℝ` and rates `0 ≤ η' ≤ η`, the bound
`∫⁻ exp (-(η * L)) dμ ≤ exp (-(η * c))` implies `∫⁻ exp (-(η' * L)) dμ ≤ exp (-(η' * c))`. -/
lemma lintegral_ofReal_exp_neg_mul_le_of_le [IsProbabilityMeasure μ] {L : α → ℝ} {c η η' : ℝ}
    (hη' : 0 ≤ η') (hle : η' ≤ η)
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (-(η * L x))) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(η * c)))) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(η' * L x))) ∂μ ≤ ENNReal.ofReal (Real.exp (-(η' * c))) := by
  rcases hη'.eq_or_lt with rfl | hη'0
  · simp
  have hη : 0 < η := hη'0.trans_le hle
  have hpow (x : ℝ) : ENNReal.ofReal (Real.exp (-(η' * x))) =
      ENNReal.ofReal (Real.exp (-(η * x))) ^ (η' / η) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    field_simp
  simp_rw [hpow]
  -- Jensen's inequality for `x ↦ x ^ (η' / η)`
  refine (lintegral_rpow_le_rpow_lintegral_mul _ (by positivity)
    ((div_le_one hη).2 hle)).trans ?_
  rw [measure_univ, ENNReal.one_rpow, mul_one]
  gcongr

/-- **The Cauchy–Schwarz inequality** for lower integrals: if `h ^ 2 ≤ f * g` almost everywhere,
with `f` and `g` almost everywhere measurable, then `(∫⁻ h) ^ 2 ≤ (∫⁻ f) * ∫⁻ g`. The function `h`
need not be measurable. -/
lemma sq_lintegral_le_lintegral_mul_lintegral {f g h : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hle : ∀ᵐ x ∂μ, h x ^ 2 ≤ f x * g x) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have hsq (x : ℝ≥0∞) : (x ^ (2⁻¹ : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_mul_natCast]
    simp
  calc (∫⁻ x, h x ∂μ) ^ 2
  _ ≤ (∫⁻ x, f x ^ (2⁻¹ : ℝ) * g x ^ (2⁻¹ : ℝ) ∂μ) ^ 2 := by
      gcongr ?_ ^ 2
      refine lintegral_mono_ae (hle.mono fun x hx ↦ ?_)
      rwa [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, hsq, hsq]
  _ ≤ ((∫⁻ x, f x ∂μ) ^ (2⁻¹ : ℝ) * (∫⁻ x, g x ∂μ) ^ (2⁻¹ : ℝ)) ^ 2 := by
      gcongr
      exact ENNReal.lintegral_mul_norm_pow_le hf hg (by norm_num) (by norm_num) (by norm_num)
  _ = (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by rw [mul_pow, hsq, hsq]

/-- **The Cauchy–Schwarz inequality with a weight** for lower integrals: for almost everywhere
measurable functions `f`, `g` and `w`, with `w` almost everywhere nonzero and `∫⁻ w * g ^ 2` finite,
`(∫⁻ f * g) ^ 2 ≤ (∫⁻ f ^ 2 / w) * ∫⁻ w * g ^ 2`. The weight `w` can be infinite. -/
lemma sq_lintegral_mul_le_lintegral_div_mul_lintegral_mul {f g w : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) (hfin : ∫⁻ x, w x * g x ^ 2 ∂μ ≠ ∞) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 / w x ∂μ) * ∫⁻ x, w x * g x ^ 2 ∂μ := by
  have hwg : AEMeasurable (fun x ↦ w x * g x ^ 2) μ := hw.mul (hg.pow_const 2)
  refine sq_lintegral_le_lintegral_mul_lintegral ((hf.pow_const 2).div hw) hwg ?_
  filter_upwards [hw0, ae_lt_top' hwg hfin] with x hx0 hx
  rcases eq_or_ne (w x) ∞ with hwx | hwx
  · -- where the weight is infinite, `g` vanishes
    have hgx : g x = 0 := by
      by_contra h0
      simp [hwx, h0] at hx
    simp [hgx]
  · rw [← mul_assoc, ENNReal.div_mul_cancel hx0 hwx, mul_pow]

/-- **The second moment of a probability density is at least `1`.** If `g` is almost everywhere
measurable, with an integral at least `1` with respect to a probability measure `μ`, then the
integral of `g` against the measure of density `g`, which is `∫⁻ g ^ 2 ∂μ`, is at least `1`. -/
lemma one_le_lintegral_withDensity_self [IsProbabilityMeasure μ] {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (h : 1 ≤ ∫⁻ x, g x ∂μ) : 1 ≤ ∫⁻ x, g x ∂μ.withDensity g := by
  calc 1 ≤ (∫⁻ x, g x ∂μ) ^ 2 := one_le_pow₀ h
  _ ≤ (∫⁻ x, (g * g) x ∂μ) * ∫⁻ _, 1 ∂μ :=
      sq_lintegral_le_lintegral_mul_lintegral (hg.mul hg) aemeasurable_const
        (ae_of_all _ fun x ↦ by rw [Pi.mul_apply, mul_one, sq])
  _ = ∫⁻ x, g x ∂μ.withDensity g := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hg hg, lintegral_one, measure_univ, mul_one]

/-- **Hölder's inequality** for nonnegative integrable real functions, with two exponents `p, q ≥ 0`
such that `p + q = 1`: `∫ f ^ p * g ^ q ≤ (∫ f) ^ p * (∫ g) ^ q`. -/
lemma integral_rpow_mul_rpow_le {f g : α → ℝ} (hf_nonneg : 0 ≤ᵐ[μ] f) (hg_nonneg : 0 ≤ᵐ[μ] g)
    (hf : Integrable f μ) (hg : Integrable g μ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    ∫ x, f x ^ p * g x ^ q ∂μ ≤ (∫ x, f x ∂μ) ^ p * (∫ x, g x ∂μ) ^ q := by
  have h_holder := ENNReal.lintegral_mul_norm_pow_le hf.1.aemeasurable.ennreal_ofReal
    hg.1.aemeasurable.ennreal_ofReal hp hq hpq
  have h_meas : AEStronglyMeasurable (fun x ↦ f x ^ p * g x ^ q) μ :=
    ((hf.1.aemeasurable.pow_const p).mul (hg.1.aemeasurable.pow_const q)).aestronglyMeasurable
  have h_nonneg : 0 ≤ᵐ[μ] fun x ↦ f x ^ p * g x ^ q := by
    filter_upwards [hf_nonneg, hg_nonneg] with x hfx hgx
    exact mul_nonneg (Real.rpow_nonneg hfx p) (Real.rpow_nonneg hgx q)
  rw [integral_eq_lintegral_of_nonneg_ae h_nonneg h_meas,
    integral_eq_lintegral_of_nonneg_ae hf_nonneg hf.1,
    integral_eq_lintegral_of_nonneg_ae hg_nonneg hg.1, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono ?_ ((lintegral_congr_ae ?_).trans_le h_holder)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp hf.lintegral_lt_top.ne)
      (ENNReal.rpow_ne_top_of_nonneg hq hg.lintegral_lt_top.ne)
  · filter_upwards [hf_nonneg, hg_nonneg] with x hfx hgx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hfx p), ENNReal.ofReal_rpow_of_nonneg hfx hp,
      ENNReal.ofReal_rpow_of_nonneg hgx hq]

/-- **Hölder's inequality for geometric mixtures of measures.** For weights `w i ≥ 0` summing to
one over `s`, the integral of `g` against the measure with density `∏ i ∈ s, f i ^ w i` with
respect to `μ` is at most the weighted geometric mean `∏ i ∈ s, (∫⁻ g ∂μ.withDensity (f i)) ^ w i`
of its integrals against the measures with densities `f i`. This is
`ENNReal.lintegral_prod_norm_pow_le` for the measure `μ.withDensity g`. -/
theorem lintegral_withDensity_prod_rpow_le {ι : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ x, g x ∂μ.withDensity (fun x ↦ ∏ i ∈ s, f i x ^ w i) ≤
      ∏ i ∈ s, (∫⁻ x, g x ∂μ.withDensity (f i)) ^ w i := by
  rw [lintegral_withDensity_comm hg
    (Finset.aemeasurable_fun_prod _ fun i hi ↦ (hf i hi).pow_const _)]
  refine (ENNReal.lintegral_prod_norm_pow_le s
    (fun i hi ↦ (hf i hi).mono_ac (withDensity_absolutelyContinuous μ g)) hw hw0).trans_eq ?_
  exact Finset.prod_congr rfl fun i hi ↦ by rw [lintegral_withDensity_comm (hf i hi) hg]

/-- A geometric mixture of finite measures is finite: for weights `w i ≥ 0` summing to one over
`s`, if the measures `μ.withDensity (f i)`, `i ∈ s`, are finite, so is
`μ.withDensity (∏ i ∈ s, f i ^ w i)`, by Hölder's inequality. -/
theorem isFiniteMeasure_withDensity_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hfin : ∀ i ∈ s, IsFiniteMeasure (μ.withDensity (f i))) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ∏ i ∈ s, f i x ^ w i) := by
  refine ⟨?_⟩
  have h := lintegral_withDensity_prod_rpow_le s hf hw hw0 aemeasurable_const (g := 1)
  simp only [Pi.one_apply, lintegral_one] at h
  refine h.trans_lt (ENNReal.prod_lt_top fun i hi ↦ ?_)
  have := hfin i hi
  exact ENNReal.rpow_lt_top_of_nonneg (hw0 i hi) (measure_ne_top _ _)

/-- A measure `ν` is absolutely continuous with respect to a geometric mixture
`μ.withDensity (∏ i ∈ s, f i ^ w i)`, for weights `w i ≥ 0` summing to one over `s`, exactly when
it is absolutely continuous with respect to every factor `μ.withDensity (f i)` of positive weight:
the density of the mixture vanishes exactly where the density of such a factor does. -/
theorem absolutelyContinuous_withDensity_prod_rpow_iff {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) {ν : Measure α} :
    ν ≪ μ.withDensity (fun x ↦ ∏ i ∈ s, f i x ^ w i) ↔
      ∀ i ∈ s, 0 < w i → ν ≪ μ.withDensity (f i) := by
  have hgm : AEMeasurable (fun x ↦ ∏ i ∈ s, f i x ^ w i) μ :=
    Finset.aemeasurable_fun_prod _ fun i hi ↦ (hf i hi).pow_const _
  -- the mixture vanishes where a factor of positive weight vanishes, and only there
  have hg0 (x : α) (hx : ∏ i ∈ s, f i x ^ w i ≠ 0) (i : ι) (hi : i ∈ s) (hwi : 0 < w i) :
      f i x ≠ 0 := fun h0 ↦
    hx (Finset.prod_eq_zero hi (by rw [h0, ENNReal.zero_rpow_of_pos hwi]))
  have hg_ne (x : α) (hx : ∀ i ∈ s, 0 < w i → f i x ≠ 0) : ∏ i ∈ s, f i x ^ w i ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i hi h ↦ ?_
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h0, hpos⟩ | ⟨-, hneg⟩
    · exact hx i hi hpos h0
    · linarith [hw0 i hi]
  constructor
  · -- the mixture is absolutely continuous with respect to every factor of positive weight
    refine fun hν i hi hwi ↦ hν.trans (Measure.ae_le_iff_absolutelyContinuous.1 fun A hA ↦ ?_)
    have hA' := (ae_withDensity_iff' (hf i hi)).1 (Filter.eventually_mem_set.2 hA)
    refine Filter.eventually_mem_set.1 ((ae_withDensity_iff' hgm).2 ?_)
    filter_upwards [hA'] with x hx hgx using hx (hg0 x hgx i hi hwi)
  · intro h
    obtain ⟨j, hjs, hj⟩ : ∃ j ∈ s, 0 < w j := by
      by_contra! h'
      linarith [Finset.sum_nonpos h']
    have hνμ : ν ≪ μ := (h j hjs hj).trans (withDensity_absolutelyContinuous _ _)
    refine Measure.ae_le_iff_absolutelyContinuous.1 fun A hA ↦ Filter.eventually_mem_set.1 ?_
    have hA' := (ae_withDensity_iff' hgm).1 (Filter.eventually_mem_set.2 hA)
    have hall : ∀ᵐ x ∂ν, ∀ i ∈ s, 0 < w i → f i x ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro i hi
      by_cases hwi : 0 < w i
      · filter_upwards [(h i hi hwi).ae_le
          ((ae_withDensity_iff' (hf i hi)).2 (ae_of_all _ fun _ h ↦ h))] with x hx _ using hx
      · exact ae_of_all _ fun _ h' ↦ absurd h' hwi
    filter_upwards [hνμ.ae_le hA', hall] with x hx hx' using hx (hg_ne x hx')

end MeasureTheory
