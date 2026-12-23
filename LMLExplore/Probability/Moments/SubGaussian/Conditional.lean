/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.HasCondDistrib
public import LMLExplore.Probability.Moments.MGF.Conditional
public import LMLExplore.Probability.Moments.SubGaussian.Basic

/-!
# Conditionally sub-Gaussian variables on any measurable space

A real random variable `X` is conditionally `c`-sub-Gaussian given a sub-σ-algebra `m` under a
measure `μ` when `E[exp (t X) | m] ≤ exp (c t ^ 2 / 2)` almost surely, for every `t`. Mathlib's
`ProbabilityTheory.HasCondSubgaussianMGF` states the bound for the regular conditional law of `X`
given `m`, which it obtains from the assumption that the underlying space is standard Borel.

`LMLExplore.IsCondSubgaussian m X c μ` states it on any measurable space, in the set-integral form:
for every `t`, the *bet* `exp (t X - c t ^ 2 / 2)` is a conditional e-variable given `m`
(`ProbabilityTheory.IsCondEVar`), that is, a measurable function whose lower integral over every
`m`-measurable set is at most the measure of the set. For a finite measure and a measurable `X`,
this is the integrability of the exponentials `exp (t X)` with the bound on their conditional
expectations. If moreover the space is standard Borel, it is Mathlib's notion. It is the case
`ψ t = c t ^ 2 / 2`, `Λ = ℝ` of the conditionally sub-`ψ` variables (`LMLExplore.IsCondSubPsi`).

The null set outside which the conditional bound holds may depend on `t`. The bound nevertheless
extends to a parameter known given `m`: for an `m`-measurable `θ`, the bet
`exp (θ X - c θ ^ 2 / 2)` is a conditional e-variable given `m`. This is the only property of the
conditional laws that the exponential supermartingales of sub-Gaussian sums with predictable
weights use.

## Main definitions

* `LMLExplore.IsCondSubgaussian m X c μ`: under `μ`, `X` is conditionally `c`-sub-Gaussian given
  `m`.

## Main statements

* `LMLExplore.isCondSubPsi_iff_isCondSubgaussian`: `X` is conditionally sub-`ψ` on `ℝ` given `m`
  for `ψ t = c t ^ 2 / 2` exactly when it is conditionally `c`-sub-Gaussian given `m`.
* `LMLExplore.isCondSubgaussian_iff_condExp_le`: for a finite measure, `X` is conditionally
  `c`-sub-Gaussian given `m` exactly when it is measurable, the exponentials `exp (t X)` are
  integrable, and `μ[exp (t X) | m] ≤ exp (c t ^ 2 / 2)` almost everywhere for every `t`.
* `LMLExplore.isCondSubgaussian_iff_hasCondSubgaussianMGF`: on a standard Borel space with a finite
  measure, a measurable `X` is conditionally `c`-sub-Gaussian given `m` exactly when it satisfies
  Mathlib's `HasCondSubgaussianMGF`.
* `LMLExplore.IsCondSubgaussian.isCondEVar_exp_mul_sub`: the bet at an `m`-measurable parameter.
* `ProbabilityTheory.HasSubgaussianMGF.isCondSubgaussian_of_indep`: a measurable `c`-sub-Gaussian
  variable independent of `m` is conditionally `c`-sub-Gaussian given `m`.
* `ProbabilityTheory.HasCondDistrib.isCondSubgaussian_sub`: if `Y` has conditional distribution `κ`
  given `X` and almost every `κ x` is `c`-sub-Gaussian around `g x`, then `Y - g ∘ X` is
  conditionally `c`-sub-Gaussian given `X`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 5.3 and Chapter 20 (conditionally sub-Gaussian noise).
* The statements for independent variables and for conditional distributions are adapted, with
  different proofs, from the formalization for `HasCondSubgaussianMGF` in the LMLPapers project
  (`LMLPapers/LeanMachineLearning/ForMathlib/Probability/Moments/SubGaussian.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace LMLExplore

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c c' : ℝ≥0}

/-- Under the measure `μ`, the variable `X` is conditionally `c`-sub-Gaussian given the σ-algebra
`m`: for every `t`, the bet `exp (t X - c t ^ 2 / 2)` is a conditional e-variable given `m`, that
is, it is measurable with lower integral at most `μ s` over every `m`-measurable set `s`. -/
def IsCondSubgaussian (m : MeasurableSpace Ω) (X : Ω → ℝ) (c : ℝ≥0) (μ : Measure[mΩ] Ω) : Prop :=
  ∀ t : ℝ, IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (t * X ω - c * t ^ 2 / 2))) m {μ}

theorem isCondSubgaussian_iff : IsCondSubgaussian m X c μ ↔
    ∀ t : ℝ, IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (t * X ω - c * t ^ 2 / 2))) m {μ} :=
  Iff.rfl

/-- **Conditionally sub-Gaussian variables are conditionally sub-`ψ`** for `ψ t = c t ^ 2 / 2` and
all the real parameters `t`, and conversely. -/
theorem isCondSubPsi_iff_isCondSubgaussian :
    IsCondSubPsi m X (fun t ↦ c * t ^ 2 / 2) univ μ ↔ IsCondSubgaussian m X c μ := by
  simp only [isCondSubPsi_iff, isCondSubgaussian_iff, mem_univ, true_imp_iff]

namespace IsCondSubgaussian

/-- A conditionally sub-Gaussian variable is measurable. -/
theorem measurable (h : IsCondSubgaussian m X c μ) : Measurable X := by
  -- `X` is read off the bet at the parameter `1`
  have h1 := (((h 1).measurable.ennreal_toReal.log).add_const (c * 1 ^ 2 / 2 : ℝ))
  simpa [ENNReal.toReal_ofReal (exp_pos _).le] using h1

/-- A conditionally sub-Gaussian variable given `m` is one given every coarser σ-algebra. -/
theorem of_le (hm : m' ≤ m) (h : IsCondSubgaussian m X c μ) : IsCondSubgaussian m' X c μ :=
  fun t ↦ (h t).of_le hm

/-- Conditional sub-Gaussianity is monotone in the variance proxy. -/
theorem mono (hc : c ≤ c') (h : IsCondSubgaussian m X c μ) : IsCondSubgaussian m X c' μ :=
  isCondSubPsi_iff_isCondSubgaussian.1 <|
    (isCondSubPsi_iff_isCondSubgaussian.2 h).mono subset_rfl fun t _ ↦ by gcongr

/-- The opposite of a conditionally sub-Gaussian variable is conditionally sub-Gaussian, with the
same variance proxy. -/
theorem neg (h : IsCondSubgaussian m X c μ) : IsCondSubgaussian m (fun ω ↦ -X ω) c μ := fun t ↦ by
  simpa using h (-t)

/-- **Conditionally sub-Gaussian bets at a known parameter.** If `X` is conditionally
`c`-sub-Gaussian given a sub-σ-algebra `m` and `θ` is `m`-measurable, then the bet
`exp (θ X - c θ ^ 2 / 2)` is a conditional e-variable given `m`. -/
theorem isCondEVar_exp_mul_sub (h : IsCondSubgaussian m X c μ) (hm : m ≤ mΩ) {θ : Ω → ℝ}
    (hθ : Measurable[m] θ) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (θ ω * X ω - c * θ ω ^ 2 / 2))) m {μ} := by
  have hX := h.measurable
  have hθ' : Measurable θ := hθ.mono hm le_rfl
  exact isCondEVar_apply_of_lowerSemicontinuousOn (Λ := univ)
    (F := fun t ω ↦ ENNReal.ofReal (exp (t * X ω - c * t ^ 2 / 2))) hm (fun t _ ↦ h t)
    (fun ω ↦ (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _) hθ (fun _ ↦ mem_univ _) (by fun_prop)

end IsCondSubgaussian

/-- **Conditional sub-Gaussianity as a bound on conditional expectations.** For a finite measure,
`X` is conditionally `c`-sub-Gaussian given a sub-σ-algebra `m` if and only if it is measurable and,
for every `t`, `exp (t X)` is integrable with conditional expectation given `m` at most
`exp (c t ^ 2 / 2)` almost everywhere. -/
theorem isCondSubgaussian_iff_condExp_le [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    IsCondSubgaussian m X c μ ↔ Measurable X ∧ ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) μ ∧
      μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp (c * t ^ 2 / 2) := by
  -- the bet at `t` is `exp (t X)` divided by the constant `exp (c t ^ 2 / 2)`
  have h_eq (t : ℝ) : (fun ω ↦ exp (t * X ω - c * t ^ 2 / 2)) =
      (exp (c * t ^ 2 / 2))⁻¹ • fun ω ↦ exp (t * X ω) := by
    ext ω
    simp [exp_sub, div_eq_inv_mul]
  have h_int (t : ℝ) : Integrable (fun ω ↦ exp (t * X ω - c * t ^ 2 / 2)) μ ↔
      Integrable (fun ω ↦ exp (t * X ω)) μ := by
    rw [h_eq, integrable_smul_iff (inv_ne_zero (exp_pos _).ne')]
  have h_le (t : ℝ) : μ[fun ω ↦ exp (t * X ω - c * t ^ 2 / 2) | m] ≤ᵐ[μ] 1 ↔
      μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp (c * t ^ 2 / 2) := by
    rw [h_eq]
    refine Filter.eventually_congr ?_
    filter_upwards [condExp_smul (μ := μ) (exp (c * t ^ 2 / 2))⁻¹ (fun ω ↦ exp (t * X ω)) m]
      with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul, Pi.one_apply, inv_mul_le_one₀ (exp_pos _)]
  refine ⟨fun h ↦ ⟨h.measurable, fun t ↦ ?_⟩, fun ⟨hX, h⟩ t ↦ ?_⟩
  · have hX := h.measurable
    have hi : Integrable (fun ω ↦ exp (t * X ω - c * t ^ 2 / 2)) μ := by
      refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (.of_forall fun _ ↦ (exp_pos _).le)).1 (ne_top_of_le_ne_top (measure_ne_top μ univ) ?_)
      simpa using (h t).setLIntegral_le μ rfl univ .univ
    refine ⟨(h_int t).1 hi, (h_le t).1 ?_⟩
    exact ((isCondEVar_ofReal_iff_condExp_le hm (by rintro _ rfl; infer_instance)
      (by rintro _ rfl; exact hi) (by rintro _ rfl; exact .of_forall fun _ ↦ (exp_pos _).le)).1
        (h t)).2 μ rfl
  · exact isCondEVar_ofReal_of_condExp_le hm (by fun_prop) ((h_int t).2 (h t).1)
      (.of_forall fun _ ↦ (exp_pos _).le) ((h_le t).2 (h t).2)

/-- **Agreement with Mathlib's conditional sub-Gaussianity.** On a standard Borel space with a
finite measure, a measurable variable `X` is conditionally `c`-sub-Gaussian given a sub-σ-algebra
`m` if and only if it satisfies Mathlib's `HasCondSubgaussianMGF`, stated for the regular
conditional law given `m`. -/
theorem isCondSubgaussian_iff_hasCondSubgaussianMGF [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    {hm : m ≤ mΩ} (hX : Measurable X) :
    IsCondSubgaussian m X c μ ↔ HasCondSubgaussianMGF m hm X c μ := by
  rw [isCondSubgaussian_iff_condExp_le hm]
  refine ⟨fun h ↦ .of_ae_trim_condExp_le (fun t ↦ (h.2 t).1) fun q ↦ ?_,
    fun h ↦ ⟨hX, fun t ↦ ⟨h.integrable_exp_mul t, h.ae_condExp_le t⟩⟩⟩
  exact (StronglyMeasurable.ae_le_trim_iff hm stronglyMeasurable_condExp
    stronglyMeasurable_const).2 (h.2 q).2

end LMLExplore

namespace ProbabilityTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {c : ℝ≥0}

/-- **Independence gives conditional sub-Gaussianity.** If `X` is measurable, `c`-sub-Gaussian and
independent of the sub-σ-algebra `m`, then `X` is conditionally `c`-sub-Gaussian given `m`. -/
theorem HasSubgaussianMGF.isCondSubgaussian_of_indep {X : Ω → ℝ} (h : HasSubgaussianMGF X c μ)
    (hm : m ≤ mΩ) (hX : Measurable X)
    (h_indep : Indep (MeasurableSpace.comap X inferInstance) m μ) :
    LMLExplore.IsCondSubgaussian m X c μ :=
  LMLExplore.isCondSubPsi_iff_isCondSubgaussian.1 <|
    (LMLExplore.hasMGFBound_iff_hasSubgaussianMGF.2 h).isCondSubPsi_of_indep hX hm h_indep

/-- **Conditional sub-Gaussianity from a conditional distribution.** If `Y` has conditional
distribution `κ` given `X` and, for almost every value `x` of `X`, `y ↦ y - g x` is
`c`-sub-Gaussian under `κ x`, then `Y - g ∘ X` is conditionally `c`-sub-Gaussian given the
σ-algebra generated by `X`. -/
theorem HasCondDistrib.isCondSubgaussian_sub [SFinite μ] {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}
    {X : Ω → 𝓧} {Y : Ω → ℝ} {κ : Kernel 𝓧 ℝ} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ μ)
    (hX : Measurable X) (hY : Measurable Y) {g : 𝓧 → ℝ} (hg : Measurable g)
    (hκ : ∀ᵐ x ∂μ.map X, HasSubgaussianMGF (fun y ↦ y - g x) c (κ x)) :
    LMLExplore.IsCondSubgaussian (m𝓧.comap X) (fun ω ↦ Y ω - g (X ω)) c μ := by
  refine LMLExplore.isCondSubgaussian_iff.2 fun t ↦ ⟨by fun_prop, ?_⟩
  simp only [mem_singleton_iff, forall_eq]
  rintro _ ⟨B, hB, rfl⟩
  calc ∫⁻ ω in X ⁻¹' B, ENNReal.ofReal (exp (t * (Y ω - g (X ω)) - c * t ^ 2 / 2)) ∂μ
  _ = ∫⁻ ω in X ⁻¹' B, ∫⁻ y, ENNReal.ofReal (exp (t * (y - g (X ω)) - c * t ^ 2 / 2)) ∂κ (X ω) ∂μ :=
    (h.restrict_preimage hB).lintegral_comp_prodMk_eq_lintegral_lintegral
      (g := fun p ↦ ENNReal.ofReal (exp (t * (p.2 - g p.1) - c * t ^ 2 / 2))) (by fun_prop)
  _ ≤ ∫⁻ _ in X ⁻¹' B, 1 ∂μ := by
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hX.aemeasurable hκ] with ω hω
    exact hω.lintegral_exp_mul_sub_le_one t
  _ = μ (X ⁻¹' B) := setLIntegral_one _

end ProbabilityTheory
