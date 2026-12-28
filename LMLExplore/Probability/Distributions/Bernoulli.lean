/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import LMLExplore.Analysis.Convex.Integral
public import LMLExplore.Topology.UnitInterval
public import Statlib.ForMathlib.Probability.Distributions.Bernoulli

/-!
# Bernoulli laws: absolute continuity, boundedness, sub-Gaussianity and mixtures

This file complements Statlib's `Statlib.ForMathlib.Probability.Distributions.Bernoulli`, which
provides the Lebesgue integral against a Bernoulli law `Ber(x, y, p)`, its symmetry
`ProbabilityTheory.bernoulliMeasure_swap`, its mixtures
`ProbabilityTheory.bernoulliMeasure_eq_smul_add_smul` and the Markov kernel
`ProbabilityTheory.bernoulliKernel x y` from the unit interval.

For `x ≠ y`, `Ber(x, y, p) ≪ Ber(x, y, q)` exactly when `p` puts no mass on a point that `q`
ignores. Being supported on two points, a Bernoulli law gives every real function exponential
moments of all orders, and tilting it by `exp ∘ f` gives the Bernoulli law on the same two points
whose odds are multiplied by `exp (f x - f y)`.

The real two-point law `Ber(x, y, p)` is supported on the interval between `x` and `y`, hence, by
Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`), it is
`(|x - y| / 2) ^ 2`-sub-Gaussian around its mean `p x + (1 - p) y`. For `Ber((1 : ℝ), 0, p)` these
are the two noise assumptions (rewards in `[0, 1]` and `1 / 4`-sub-Gaussian rewards) under which
stochastic bandit algorithms are analysed.

Drawing a point `x` from a law `ρ` on `[0, 1]` and then an observation from the Bernoulli law
`Ber(1, 0, x)` of mean `x` gives an observation with the Bernoulli law of mean `∫ x ∂ρ`: the Markov
kernel `x ↦ Ber(1, 0, x)` thus sends each law on `[0, 1]` to the Bernoulli law of its mean, and the
data processing inequality uses it to compare laws on `[0, 1]` with Bernoulli laws of the same
means.

## Main definitions

* `LMLExplore.bernoulliKernel`: the Markov kernel `x ↦ Ber(1, 0, x)` on `ℝ`, the parameter being
  clamped to `[0, 1]`; it is `ProbabilityTheory.bernoulliKernel 1 0` precomposed with the clamp.

## Main statements

* `ProbabilityTheory.bernoulliMeasure_true_false_real_singleton`: `Ber(true, false, p)` has mass
  `p` at `true` and `1 - p` at `false`.
* `ProbabilityTheory.lintegral_id_bernoulliMeasure_ofReal`: the mean of a Bernoulli law on two
  points of `ℝ≥0∞`.
* `ProbabilityTheory.exists_lintegral_id_eq_one`: every finite `e : ℝ≥0∞` is charged by a
  Bernoulli law on `ℝ≥0∞` of mean `1`.
* `ProbabilityTheory.exists_pi_lintegral_id_eq_one`: every point with finite coordinates is
  charged by a product of laws on `ℝ≥0∞` of mean `1`.
* `ProbabilityTheory.bernoulliMeasure_absolutelyContinuous_of_imp`: if `q = 0 → p = 0` and
  `q = 1 → p = 1`, then `Ber(x, y, p) ≪ Ber(x, y, q)`.
* `ProbabilityTheory.bernoulliMeasure_absolutelyContinuous_iff`: for `x ≠ y`,
  `Ber(x, y, p) ≪ Ber(x, y, q)` if and only if `q = 0 → p = 0` and `q = 1 → p = 1`.
* `ProbabilityTheory.integrableExpSet_bernoulliMeasure`: every real function has exponential
  moments of all orders under `Ber(x, y, p)`.
* `ProbabilityTheory.tilted_bernoulliMeasure`: tilting `Ber(x, y, p)` by `exp ∘ f` gives
  `Ber(x, y, p')` with `p' = p exp (f x) / (p exp (f x) + (1 - p) exp (f y))`.
* `LMLExplore.ae_eq_or_eq_bernoulliMeasure`: `Ber(x, y, p)`-almost every point is `x` or `y`, when
  the singletons are measurable.
* `LMLExplore.ae_mem_uIcc_bernoulliMeasure`: for real `x` and `y`, `Ber(x, y, p)`-almost every point
  lies in `Set.uIcc x y`.
* `LMLExplore.hasSubgaussianMGF_bernoulliMeasure`: `Ber(x, y, p)` is
  `(|x - y| / 2) ^ 2`-sub-Gaussian around `p x + (1 - p) y`.
* `LMLExplore.bernoulliKernel_comp`: for a law `ρ` on `[0, 1]`, the mixture
  `bernoulliKernel ∘ₘ ρ` of the Bernoulli laws `Ber(1, 0, x)` over `x ∼ ρ` is the Bernoulli law of
  mean `∫ x ∂ρ`.
-/

public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {x y : X} {p q : I}

/-- A Bernoulli law is absolutely continuous with respect to the Bernoulli law on the same two
points with parameter `q` whenever it puts no mass on a point that the second law ignores. Unlike
`ProbabilityTheory.bernoulliMeasure_absolutelyContinuous`, this needs neither `x ≠ y` nor
`q ∉ {0, 1}`. -/
theorem bernoulliMeasure_absolutelyContinuous_of_imp (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    Ber(x, y, p) ≪ Ber(x, y, q) := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [bernoulliMeasure_apply q hs] at hνs
  rw [bernoulliMeasure_apply p hs]
  split_ifs at hνs ⊢ with hx hy hy
  · simp at hνs
  · rw [ENNReal.coe_eq_zero, unitInterval.toNNReal_eq_zero] at hνs ⊢
    exact h0 hνs
  · rw [ENNReal.coe_eq_zero, unitInterval.toNNReal_eq_zero, unitInterval.symm_eq_zero] at hνs ⊢
    exact h1 hνs
  · rfl

/-- Absolute continuity between two Bernoulli laws on two distinct points: `Ber(x, y, p)` is
absolutely continuous with respect to `Ber(x, y, q)` if and only if `p` vanishes when `q` does
and `p = 1` when `q = 1`. -/
theorem bernoulliMeasure_absolutelyContinuous_iff [MeasurableSingletonClass X] (hxy : x ≠ y) :
    Ber(x, y, p) ≪ Ber(x, y, q) ↔ (q = 0 → p = 0) ∧ (q = 1 → p = 1) := by
  refine ⟨fun h ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩,
    fun h ↦ bernoulliMeasure_absolutelyContinuous_of_imp h.1 h.2⟩
  · simpa [hxy.symm] using h (s := {x}) (by simp [hq, hxy.symm])
  · simpa [hxy, unitInterval.symm_eq_zero] using h (s := {y}) (by simp [hq, hxy])

/-- The real masses of the Bernoulli law `Ber(true, false, p)` on `Bool`: `p` at `true` and
`1 - p` at `false`. -/
@[simp]
lemma bernoulliMeasure_true_false_real_singleton (p : I) (b : Bool) :
    Ber(true, false, p).real {b} = if b then (p : ℝ) else 1 - p := by
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp)
      (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp)
      (by simp)

/-- The mean of the Bernoulli law on two points `ENNReal.ofReal a` and `ENNReal.ofReal b` of
`ℝ≥0∞`, for `a, b ≥ 0`, is `ENNReal.ofReal (p a + (1 - p) b)`. -/
lemma lintegral_id_bernoulliMeasure_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : I) :
    ∫⁻ z, z ∂Ber(ENNReal.ofReal a, ENNReal.ofReal b, p) =
      ENNReal.ofReal (p * a + (1 - p) * b) := by
  have hp : 0 ≤ (1 : ℝ) - p := sub_nonneg.2 p.property.2
  rw [lintegral_bernoulliMeasure, ← ENNReal.ofReal_mul p.property.1, ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (mul_nonneg p.property.1 ha) (mul_nonneg hp hb)]

/-- Every finite `e` is charged by a probability measure on `ℝ≥0∞` of mean `1`: a Bernoulli law
on `e` and a second point. -/
theorem exists_lintegral_id_eq_one {e : ℝ≥0∞} (he : e ≠ ∞) :
    ∃ ρ : Measure ℝ≥0∞, IsProbabilityMeasure ρ ∧ ∫⁻ x, x ∂ρ = 1 ∧ ρ {e} ≠ 0 := by
  rcases le_or_gt e 1 with he1 | he1
  · -- the law with weights `1 / 2` on `e` and on `2 - e`
    refine ⟨Ber(e, 2 - e, ⟨2⁻¹, by norm_num, by norm_num⟩), inferInstance, ?_, ?_⟩
    · have h2 : e + (2 - e) = 2 := add_tsub_cancel_of_le (he1.trans one_le_two)
      rw [lintegral_bernoulliMeasure, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← mul_add, h2,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    · rw [bernoulliMeasure_apply _ (measurableSet_singleton e)]
      split_ifs <;> norm_num [unitInterval.coe_toNNReal_eq_ofReal] at *
  · -- the law with weights `1 / e` on `e` and `1 - 1 / e` on `0`
    have he0 : e ≠ 0 := (zero_lt_one.trans he1).ne'
    have hpos : 0 < e.toReal := ENNReal.toReal_pos he0 he
    refine ⟨Ber(e, 0, ⟨e.toReal⁻¹, by positivity, inv_le_one_of_one_le₀ ?_⟩), inferInstance, ?_,
      ?_⟩
    · simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top he).2 he1.le
    · rw [lintegral_bernoulliMeasure, mul_zero, add_zero, ENNReal.ofReal_inv_of_pos hpos,
        ENNReal.ofReal_toReal he, ENNReal.inv_mul_cancel he0 he]
    · rw [bernoulliMeasure_apply_singleton_left he0]
      exact (ENNReal.ofReal_pos.2 (inv_pos.2 hpos)).ne'

/-- Every point with finite coordinates is charged by a product of probability measures on `ℝ≥0∞`
of mean `1`: a product of Bernoulli laws (`exists_lintegral_id_eq_one`). -/
theorem exists_pi_lintegral_id_eq_one {ι : Type*} [Fintype ι] (e : ι → ℝ≥0) :
    ∃ μ : ι → Measure ℝ≥0∞, (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, ∫⁻ z, z ∂μ i = 1) ∧
      Measure.pi μ {fun i ↦ (e i : ℝ≥0∞)} ≠ 0 := by
  choose μ hμ hmean hμe using fun i ↦ exists_lintegral_id_eq_one (ENNReal.coe_ne_top (r := e i))
  refine ⟨μ, hμ, hmean, ?_⟩
  rw [Measure.pi_singleton]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hμe i

/-- Every real function has exponential moments of all orders under a Bernoulli law. -/
@[simp]
lemma integrableExpSet_bernoulliMeasure [MeasurableSingletonClass X] (x y : X) (p : I)
    (T : X → ℝ) : integrableExpSet T Ber(x, y, p) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ integrable_bernoulliMeasure x y p _

/-- Tilting the Bernoulli law `Ber(x, y, p)` by `exp ∘ f` gives the Bernoulli law on the same two
points with parameter `p exp (f x) / (p exp (f x) + (1 - p) exp (f y))`. -/
theorem tilted_bernoulliMeasure [MeasurableSingletonClass X] (x y : X) (p : I) (f : X → ℝ) :
    Ber(x, y, p).tilted f =
      Ber(x, y, ⟨p * Real.exp (f x) / (p * Real.exp (f x) + (1 - p) * Real.exp (f y)),
        unitInterval.div_mem (by have := p.property.1; positivity)
          (by have := p.property.1; have := unitInterval.one_sub_nonneg p; positivity)
          (le_add_of_nonneg_right (by have := unitInterval.one_sub_nonneg p; positivity))⟩) := by
  -- the normalizing constant `∫ exp ∘ f` is positive, since `p` and `1 - p` are not both zero
  have hZ : 0 < p * Real.exp (f x) + (1 - p) * Real.exp (f y) := by
    rcases (unitInterval.nonneg p).lt_or_eq with hp | hp
    · have := unitInterval.one_sub_nonneg p
      positivity
    · simp [← hp, Real.exp_pos]
  -- both measures are combinations of the Dirac masses at `x` and `y`: compare the weights
  rw [Measure.tilted, integral_bernoulliMeasure]
  simp only [bernoulliMeasure_def, smul_eq_mul, withDensity_add_measure, ENNReal.smul_def,
    withDensity_smul_measure, dirac_withDensity, smul_smul]
  congr 2
  all_goals simp only [ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  · rw [← ENNReal.ofReal_mul (unitInterval.nonneg p), mul_div_assoc]
  · rw [← ENNReal.ofReal_mul (unitInterval.one_sub_nonneg p)]
    congr 1
    field_simp
    ring

end ProbabilityTheory

namespace LMLExplore

/-- Almost every point of the Bernoulli law `Ber(x, y, p)` is `x` or `y`. -/
lemma ae_eq_or_eq_bernoulliMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x y : X) (p : I) : ∀ᵐ z ∂Ber(x, y, p), z = x ∨ z = y := by
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p (by measurability) (by simp) (by simp)

/-- Almost every point of the real Bernoulli law `Ber(x, y, p)` lies between `x` and `y`. -/
lemma ae_mem_uIcc_bernoulliMeasure (x y : ℝ) (p : I) :
    ∀ᵐ z ∂Ber(x, y, p), z ∈ Set.uIcc x y :=
  (ae_eq_or_eq_bernoulliMeasure x y p).mono (by rintro z (rfl | rfl) <;> simp)

/-- The real Bernoulli law `Ber(x, y, p)` is `(|x - y| / 2) ^ 2`-sub-Gaussian around its mean
`p x + (1 - p) y`. -/
lemma hasSubgaussianMGF_bernoulliMeasure (x y : ℝ) (p : I) :
    HasSubgaussianMGF (fun z ↦ z - (p * x + (1 - p) * y)) ((‖x - y‖₊ / 2) ^ 2) Ber(x, y, p) := by
  have h := hasSubgaussianMGF_of_mem_Icc aemeasurable_id (ae_mem_uIcc_bernoulliMeasure x y p)
  have hc : ‖x ⊔ y - x ⊓ y‖₊ = ‖x - y‖₊ := by
    ext
    simp [max_sub_min_eq_abs']
  simpa only [id_eq, integral_bernoulliMeasure, smul_eq_mul, hc] using h

/-- The Markov kernel `x ↦ Ber(1, 0, x)` on `ℝ`, sending `x` to the Bernoulli law of mean `x`. It is
the kernel `ProbabilityTheory.bernoulliKernel 1 0` on the unit interval, precomposed with the clamp
`Set.projIcc 0 1`, so that it is defined on all of `ℝ`. -/
noncomputable def bernoulliKernel : Kernel ℝ ℝ :=
  (ProbabilityTheory.bernoulliKernel (1 : ℝ) 0).comap (Set.projIcc 0 1 zero_le_one)
    continuous_projIcc.measurable

@[simp]
lemma bernoulliKernel_apply (x : ℝ) :
    bernoulliKernel x = Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one x) := by
  rw [bernoulliKernel, Kernel.comap_apply, ProbabilityTheory.bernoulliKernel_apply]

instance : IsMarkovKernel bernoulliKernel :=
  ⟨fun x ↦ by rw [bernoulliKernel_apply]; infer_instance⟩

/-- For a probability measure `ρ` on `ℝ` supported on `[0, 1]`, the mixture
`bernoulliKernel ∘ₘ ρ` of the Bernoulli laws `Ber(1, 0, x)` over `x ∼ ρ` is the Bernoulli law of
mean `∫ x ∂ρ`. This is `ProbabilityTheory.bernoulliKernel_comp_eq_bernoulliMeasure` for the image
of `ρ` under the clamp `Set.projIcc 0 1`. -/
theorem bernoulliKernel_comp {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Set.Icc 0 1) :
    bernoulliKernel ∘ₘ ρ = Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one ρ[id]) := by
  have hp : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  have hmem : ρ[id] ∈ Set.Icc (0 : ℝ) 1 := integral_id_mem_Icc_of_ae_mem_Icc hρ
  -- The clamp fixes `ρ`-almost every point, so the image of `ρ` under it has mean `ρ[id]`.
  have hmean : ((Set.projIcc 0 1 zero_le_one ρ[id] : I) : ℝ) =
      ∫ q, (q : ℝ) ∂ρ.map (Set.projIcc 0 1 zero_le_one) := by
    rw [Set.projIcc_of_mem _ hmem, integral_map hp.aemeasurable (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hρ] with x hx
    simp [Set.projIcc_of_mem _ hx]
  rw [bernoulliKernel, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, bernoulliKernel_comp_eq_bernoulliMeasure _ _ _ hmean]

end LMLExplore
