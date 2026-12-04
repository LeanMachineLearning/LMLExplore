/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Monotone.Monovary
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Algebra.Order.Ring.Canonical

/-!
# Monotone likelihood ratios and stochastic dominance

A family of densities `p i`, `i : ι`, with respect to a measure `μ` has a *monotone likelihood
ratio* in a statistic `t : 𝓨 → α` if, for `i < j`, the likelihood ratio `p j / p i` is a
nondecreasing function of `t`. It is written in the cross-product form
`p j y * p i y' ≤ p j y' * p i y` whenever `t y ≤ t y'`, which needs no division.

The main consequence is stochastic dominance: if `μ.withDensity p` and `μ.withDensity q` are
probability measures and the likelihood ratio `q / p` is nondecreasing in `t`, the expectation of
a measurable function `f` that varies monotonically with `t` (`Monovary f t`) is larger under
`μ.withDensity q`, for `f` with values in `[0, ∞]` and, with the extended integral, in
`[-∞, ∞]`. The statistic `t` need not be measurable.

## Main definitions

* `ProbabilityTheory.HasMonotoneLikelihoodRatio p t`: the densities `p i` have a monotone
  likelihood ratio in `t`.

## Main statements

* `ProbabilityTheory.lintegral_mul_mul_lintegral_le_of_monovary`: for densities `p` and `q` of any
  masses whose likelihood ratio `q / p` is nondecreasing in `t`, and `f` varying monotonically
  with `t`, `(∫⁻ p f) (∫⁻ q) ≤ (∫⁻ q f) (∫⁻ p)`.
* `ProbabilityTheory.lintegral_withDensity_le_of_monovary`,
  `ProbabilityTheory.lintegral_withDensity_le_of_antivary`,
  `ProbabilityTheory.eintegral_withDensity_le_of_monovary`: stochastic dominance between the
  probability measures `μ.withDensity p` and `μ.withDensity q`, for functions with values in
  `[0, ∞]` that vary monotonically or oppositely with `t`, and for functions with values in
  `[-∞, ∞]` that vary monotonically with `t`.
* `ProbabilityTheory.HasMonotoneLikelihoodRatio.mul_le_mul`: under a monotone likelihood ratio,
  the likelihood ratio of `p j` to `p i` is nondecreasing in `t` for all `i ≤ j`, the hypothesis of
  the statements above.
* `ProbabilityTheory.HasMonotoneLikelihoodRatio.monovary_div`: the likelihood ratio `p j / p i`,
  `i ≤ j`, varies monotonically with `t` where `p i` is positive and finite.
* `ProbabilityTheory.hasMonotoneLikelihoodRatio_ofReal_exp`: the densities
  `y ↦ exp (η T(y) - c(η))` of a one-parameter exponential family have a monotone likelihood ratio
  in `T`.

## Implementation notes

The statements and proofs are adapted from
`Grunwald2024Safe/ForLMLExplore/Probability/MonotoneLikelihoodRatio.lean` in
`RemyDegenne/Grunwald2024Safe` at commit `e8c8a9c4eb2b`. Stochastic dominance integrates over
pairs `(y, y')` the rearrangement inequality `(f y' - f y) (q y' p y - q y p y') ≥ 0`, written
without subtractions (`CanonicallyOrderedAdd.mul_add_mul_le_mul_add_mul`).

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι ι' 𝓨 α : Type*} {m𝓨 : MeasurableSpace 𝓨} {μ : Measure 𝓨}

/-! ### Two densities -/

section TwoDensities

variable [LinearOrder α] {p q : 𝓨 → ℝ≥0∞} {t : 𝓨 → α}

/-- The pointwise inequality behind stochastic dominance: if the likelihood ratio `q / p` is
nondecreasing in `t` and `f` varies monotonically with `t`, then
`p y' f y' q y + p y f y q y' ≤ q y' f y' p y + q y f y p y'`. -/
private lemma mul_add_mul_le_of_monovary
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞} (hf : Monovary f t)
    (y y' : 𝓨) :
    p y' * f y' * q y + p y * f y * q y' ≤ q y' * f y' * p y + q y * f y * p y' := by
  rcases lt_trichotomy (t y) (t y') with h | h | h
  · calc p y' * f y' * q y + p y * f y * q y' = f y * (q y' * p y) + f y' * (q y * p y') := by
          ring
    _ ≤ f y * (q y * p y') + f y' * (q y' * p y) :=
          CanonicallyOrderedAdd.mul_add_mul_le_mul_add_mul (hf h) (hpq h.le)
    _ = q y' * f y' * p y + q y * f y * p y' := by ring
  · have h_eq : q y * p y' = q y' * p y := le_antisymm (hpq h.le) (hpq h.ge)
    refine le_of_eq ?_
    calc p y' * f y' * q y + p y * f y * q y' = f y' * (q y * p y') + f y * (q y' * p y) := by
          ring
    _ = f y' * (q y' * p y) + f y * (q y * p y') := by rw [h_eq]
    _ = q y' * f y' * p y + q y * f y * p y' := by ring
  · calc p y' * f y' * q y + p y * f y * q y' = f y' * (q y * p y') + f y * (q y' * p y) := by
          ring
    _ ≤ f y' * (q y' * p y) + f y * (q y * p y') :=
          CanonicallyOrderedAdd.mul_add_mul_le_mul_add_mul (hf h) (hpq h.le)
    _ = q y' * f y' * p y + q y * f y * p y' := by ring

/-- The integral over pairs `(y, y')` of `p y' f y' q y + p y f y q y'` is
`2 (∫⁻ p f) (∫⁻ q)`. -/
private lemma lintegral_lintegral_mul_add_mul (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    {f : 𝓨 → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ y, ∫⁻ y', p y' * f y' * q y + p y * f y * q y' ∂μ ∂μ =
      2 * ((∫⁻ y, p y * f y ∂μ) * ∫⁻ y, q y ∂μ) := by
  calc ∫⁻ y, ∫⁻ y', p y' * f y' * q y + p y * f y * q y' ∂μ ∂μ
  _ = ∫⁻ y, (∫⁻ y', p y' * f y' ∂μ) * q y + p y * f y * ∫⁻ y', q y' ∂μ ∂μ := by
    refine lintegral_congr fun y ↦ ?_
    rw [lintegral_add_left' (by fun_prop), lintegral_mul_const'' _ (by fun_prop),
      lintegral_const_mul'' _ hq]
  _ = (∫⁻ y', p y' * f y' ∂μ) * ∫⁻ y, q y ∂μ + (∫⁻ y, p y * f y ∂μ) * ∫⁻ y', q y' ∂μ := by
    rw [lintegral_add_left' (by fun_prop), lintegral_const_mul'' _ hq,
      lintegral_mul_const'' _ (by fun_prop)]
  _ = 2 * ((∫⁻ y, p y * f y ∂μ) * ∫⁻ y, q y ∂μ) := by ring

/-- **Stochastic dominance under a monotone likelihood ratio**, for two densities `p` and `q` with
respect to `μ` and any masses: if the likelihood ratio `q / p` is nondecreasing in `t`, written
`q y * p y' ≤ q y' * p y` whenever `t y ≤ t y'`, and `f` varies monotonically with `t`, then
`(∫⁻ p f) (∫⁻ q) ≤ (∫⁻ q f) (∫⁻ p)`. -/
theorem lintegral_mul_mul_lintegral_le_of_monovary (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞}
    (hf_meas : AEMeasurable f μ) (hf : Monovary f t) :
    (∫⁻ y, p y * f y ∂μ) * ∫⁻ y, q y ∂μ ≤ (∫⁻ y, q y * f y ∂μ) * ∫⁻ y, p y ∂μ := by
  have h : ∫⁻ y, ∫⁻ y', p y' * f y' * q y + p y * f y * q y' ∂μ ∂μ ≤
      ∫⁻ y, ∫⁻ y', q y' * f y' * p y + q y * f y * p y' ∂μ ∂μ :=
    lintegral_mono fun y ↦ lintegral_mono fun y' ↦ mul_add_mul_le_of_monovary hpq hf y y'
  rw [lintegral_lintegral_mul_add_mul hp hq hf_meas,
    lintegral_lintegral_mul_add_mul hq hp hf_meas] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h

variable [IsProbabilityMeasure (μ.withDensity p)] [IsProbabilityMeasure (μ.withDensity q)]

/-- **Stochastic dominance under a monotone likelihood ratio** [GdHK24, proof of Proposition 3].
Let `μ.withDensity p` and `μ.withDensity q` be probability measures whose likelihood ratio `q / p`
is nondecreasing in `t`, written `q y * p y' ≤ q y' * p y` whenever `t y ≤ t y'`. The expectation
of a measurable `f` with values in `[0, ∞]` that varies monotonically with `t` is at least as large
under `μ.withDensity q` as under `μ.withDensity p`. -/
theorem lintegral_withDensity_le_of_monovary (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞}
    (hf_meas : AEMeasurable f μ) (hf : Monovary f t) :
    ∫⁻ y, f y ∂μ.withDensity p ≤ ∫⁻ y, f y ∂μ.withDensity q := by
  have h_one (p : 𝓨 → ℝ≥0∞) [IsProbabilityMeasure (μ.withDensity p)] : ∫⁻ y, p y ∂μ = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using measure_univ (μ := μ.withDensity p)
  have h := lintegral_mul_mul_lintegral_le_of_monovary hp hq hpq hf_meas hf
  rw [h_one p, h_one q, mul_one, mul_one] at h
  rwa [lintegral_withDensity_eq_lintegral_mul₀ hp hf_meas,
    lintegral_withDensity_eq_lintegral_mul₀ hq hf_meas]

/-- **Stochastic dominance under a monotone likelihood ratio**, for a function varying oppositely
to `t`: under the hypotheses of `lintegral_withDensity_le_of_monovary`, the expectation of a
measurable `f` with values in `[0, ∞]` that varies oppositely to `t` is at most as large under
`μ.withDensity q` as under `μ.withDensity p`. -/
theorem lintegral_withDensity_le_of_antivary (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞}
    (hf_meas : AEMeasurable f μ) (hf : Antivary f t) :
    ∫⁻ y, f y ∂μ.withDensity q ≤ ∫⁻ y, f y ∂μ.withDensity p :=
  -- The likelihood ratio `p / q` is nondecreasing in the reversed statistic `toDual ∘ t`.
  lintegral_withDensity_le_of_monovary (t := OrderDual.toDual ∘ t) hq hp
    (fun y y' h ↦ by
      rw [mul_comm (p y), mul_comm (p y')]
      exact hpq (OrderDual.toDual_le_toDual.mp h))
    hf_meas (monovary_toDual_right.mpr hf)

/-- **Stochastic dominance under a monotone likelihood ratio**, for the extended integral: under
the hypotheses of `lintegral_withDensity_le_of_monovary`, the extended integral of a measurable
`f` with values in `[-∞, ∞]` that varies monotonically with `t` is at least as large under
`μ.withDensity q` as under `μ.withDensity p`. -/
theorem eintegral_withDensity_le_of_monovary (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → EReal}
    (hf_meas : AEMeasurable f μ) (hf : Monovary f t) :
    ∫ᵉ y, f y ∂μ.withDensity p ≤ ∫ᵉ y, f y ∂μ.withDensity q := by
  -- The positive part of `f` varies monotonically with `t`, and its negative part oppositely.
  refine EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
  · exact lintegral_withDensity_le_of_monovary hp hq hpq (by fun_prop)
      (hf.comp_monotone_left fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)
  · exact lintegral_withDensity_le_of_antivary hp hq hpq (by fun_prop)
      (hf.comp_antitone_left (f' := fun x : EReal ↦ (-x).toENNReal)
        fun _ _ h ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))

end TwoDensities

/-! ### Families with a monotone likelihood ratio -/

/-- A family of densities `p i`, `i : ι`, has a *monotone likelihood ratio* in the statistic `t`
if, for `i < j`, the likelihood ratio `p j / p i` is a nondecreasing function of `t`. It is written
without divisions: `p j y * p i y' ≤ p j y' * p i y` whenever `t y ≤ t y'`. -/
def HasMonotoneLikelihoodRatio [Preorder ι] [Preorder α] (p : ι → 𝓨 → ℝ≥0∞) (t : 𝓨 → α) :
    Prop :=
  ∀ ⦃i j⦄, i < j → ∀ ⦃y y'⦄, t y ≤ t y' → p j y * p i y' ≤ p j y' * p i y

/-- The definition of a monotone likelihood ratio, in its cross-product form. -/
theorem hasMonotoneLikelihoodRatio_iff [Preorder ι] [Preorder α] {p : ι → 𝓨 → ℝ≥0∞}
    {t : 𝓨 → α} :
    HasMonotoneLikelihoodRatio p t ↔
      ∀ ⦃i j⦄, i < j → ∀ ⦃y y'⦄, t y ≤ t y' → p j y * p i y' ≤ p j y' * p i y :=
  Iff.rfl

namespace HasMonotoneLikelihoodRatio

variable {p : ι → 𝓨 → ℝ≥0∞} {t : 𝓨 → α} {i j : ι}

/-- Under a monotone likelihood ratio, the likelihood ratio `p j / p i` is nondecreasing in `t`
for all `i ≤ j`, including `i = j`: `p j y * p i y' ≤ p j y' * p i y` whenever `t y ≤ t y'`. -/
protected theorem mul_le_mul [PartialOrder ι] [Preorder α] (h : HasMonotoneLikelihoodRatio p t)
    (hij : i ≤ j) {y y' : 𝓨} (hyy' : t y ≤ t y') : p j y * p i y' ≤ p j y' * p i y := by
  rcases hij.lt_or_eq with hij | rfl
  · exact h hij hyy'
  · rw [mul_comm]

/-- A monotone likelihood ratio is preserved by a strictly monotone reparametrization, for
instance the restriction to a subset of the parameters. -/
theorem comp_strictMono [Preorder ι] [Preorder ι'] [Preorder α]
    (h : HasMonotoneLikelihoodRatio p t) {g : ι' → ι} (hg : StrictMono g) :
    HasMonotoneLikelihoodRatio (p ∘ g) t :=
  fun _ _ hij _ _ hyy' ↦ h (hg hij) hyy'

/-- Under a monotone likelihood ratio, the likelihood ratio `p j / p i`, `i ≤ j`, varies
monotonically with `t` where `p i` is positive and finite. -/
theorem monovary_div [PartialOrder ι] [LinearOrder α] (h : HasMonotoneLikelihoodRatio p t)
    (hij : i ≤ j) (hp_zero : ∀ y, p i y ≠ 0) (hp_top : ∀ y, p i y ≠ ∞) :
    Monovary (fun y ↦ p j y / p i y) t := fun y y' hyy' ↦ by
  -- Divide `p j y * p i y' ≤ p j y' * p i y` by `p i y * p i y'`.
  calc p j y / p i y = p j y * p i y' * ((p i y)⁻¹ * (p i y')⁻¹) := by
        rw [div_eq_mul_inv, mul_comm (p i y)⁻¹, ← mul_assoc, mul_assoc (p j y),
          ENNReal.mul_inv_cancel (hp_zero y') (hp_top y'), mul_one]
  _ ≤ p j y' * p i y * ((p i y)⁻¹ * (p i y')⁻¹) := by gcongr ?_ * _; exact h.mul_le_mul hij hyy'.le
  _ = p j y' / p i y' := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_assoc (p j y'),
          ENNReal.mul_inv_cancel (hp_zero y) (hp_top y), mul_one]

end HasMonotoneLikelihoodRatio

/-- The densities `y ↦ exp (η T(y) - c(η))` of a one-parameter exponential family in its natural
parametrization, with any normalization `c`, have a monotone likelihood ratio in the statistic
`T`. -/
theorem hasMonotoneLikelihoodRatio_ofReal_exp (T : 𝓨 → ℝ) (c : ℝ → ℝ) :
    HasMonotoneLikelihoodRatio (fun η y ↦ ENNReal.ofReal (Real.exp (η * T y - c η))) T := by
  intro η η' hη y y' hy
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr hη.le) (sub_nonneg.mpr hy)]

end ProbabilityTheory
