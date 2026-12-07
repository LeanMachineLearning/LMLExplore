/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.EValues.SubPsi
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Distributions.ExponentialFamily.Gaussian
import LMLExplore.Probability.Moments.Tilted

/-!
# The numeraire under an exponential tilt, and sub-ψ nulls

Let `ρ` be a member of the effective null of a null `S`, and `X` a random variable whose moment
generating function under `ρ` at `t` is `exp c`. If the bet `ω ↦ exp (t X ω - c)` is an e-variable
for `S`, it is the numeraire of `S` under the exponential tilt `ρ.tilted (t * X ·)`, and the
reverse information projection of `ρ.tilted (t * X ·)` on `S` is `ρ`. The bet is the density of
the tilt with respect to `ρ` (`ProbabilityTheory.tilted_mul_eq_withDensity_of_mgf_eq_exp`), and a
bet with mean `1` under a member of the effective null is the numeraire against the measure it has
as density with respect to that member
(`ProbabilityTheory.isNumeraire_withDensity_of_mem_effectiveSet`).

For `ψ : ℝ → ℝ` and a set of parameters `Λ ⊆ ℝ`, the sub-ψ bets are the exponentials
`x ↦ exp (t x - ψ t)`, `t ∈ Λ` (`ProbabilityTheory.subPsiBets ψ Λ`), and a sub-ψ null is a null
on the line under which they are e-variables, that is, a null `S` contained in their polar
`polarNull (subPsiBets ψ Λ)`. The sub-ψ null itself is the set of probability measures in that
polar, those whose moment generating function is at most `exp ψ` on `Λ`. For a member `ρ` of the
effective null whose moment generating function at a parameter `t ∈ Λ` is `exp (ψ t)`, that is,
`exp (t x)` is `ρ`-integrable and `cgf id ρ t = ψ t`, the case `X = id`, `c = ψ t` gives the
numeraire `x ↦ exp (t x - ψ t)` under `ρ.tilted (t * ·)` and the reverse information projection
`ρ`.

The one-sided `σ2`-sub-Gaussian null (`ProbabilityTheory.oneSidedSubgaussianNull`) is the sub-ψ
null of `ψ t = σ2 t ^ 2 / 2` and `Λ = [0, ∞)`
(`ProbabilityTheory.oneSidedSubgaussianNull_eq_polarNull_inter`). The centred Gaussian law
`𝒩(0, σ2)` belongs to it, its cumulant generating function is `ψ`, and for `σ2 ≠ 0` its tilt by
the parameter `m / σ2` is `𝒩(m, σ2)` (`LMLExplore.gaussianReal_tilted_sub_div_mul`). So for
`m ≥ 0` the numeraire under `𝒩(m, σ2)` is `x ↦ exp (m x / σ2 - m ^ 2 / (2 σ2))` and the reverse
information projection is `𝒩(0, σ2)` [LRR25, §5.3], which the paper states for `σ2 = 1` and
`m > 0`. The statements for sub-ψ nulls generalize this example.

## Main statements

* `ProbabilityTheory.isNumeraire_exp_mul_sub_tilted`: if `mgf X ρ t = exp c` for a member `ρ` of
  the effective null of `S` and the bet `ω ↦ exp (t X ω - c)` is an e-variable for `S`, this bet
  is the numeraire of `S` under `ρ.tilted (t * X ·)`.
* `ProbabilityTheory.ripr_tilted_mul_eq_self`: if moreover the members of `S` have mass at most
  `1`, the reverse information projection of `ρ.tilted (t * X ·)` on `S` is `ρ`.
* `ProbabilityTheory.isNumeraire_exp_mul_sub_tilted_of_subset_polarNull`: for a sub-ψ null `S`, a
  member `ρ` of its effective null and `t ∈ Λ` with `mgf id ρ t = exp (ψ t)`, the bet
  `x ↦ exp (t x - ψ t)` is the numeraire of `S` under `ρ.tilted (t * ·)`, a generalization of
  [LRR25, §5.3].
* `ProbabilityTheory.ripr_tilted_mul_eq_self_of_subset_polarNull`: if moreover the members of `S`
  have mass at most `1`, the reverse information projection of `ρ.tilted (t * ·)` on `S` is `ρ`.
* `ProbabilityTheory.isNumeraire_oneSidedSubgaussianNull_gaussianReal`,
  `ProbabilityTheory.ripr_oneSidedSubgaussianNull_gaussianReal`: for `σ2 ≠ 0` and `m ≥ 0`, the
  numeraire of the one-sided `σ2`-sub-Gaussian null under `𝒩(m, σ2)` is
  `x ↦ exp (m x / σ2 - m ^ 2 / (2 σ2))`, and the reverse information projection is `𝒩(0, σ2)`.

## Implementation notes

The Gaussian statements are adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/SubGaussian/Numeraire.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `98e5f2c17dfc` (Apache 2.0), which proves them
directly through the criterion for generated nulls [LRR25, Corollary 4.2]. Here they are the
case `ρ = 𝒩(0, σ2)` of the statements for sub-ψ nulls.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, §5.3.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Exponential tilts -/

section Tilt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {ρ : Measure Ω} {X : Ω → ℝ}
  {t c : ℝ}

/-- **The numeraire under an exponential tilt.** Let `ρ` be a member of the effective null of `S`
whose moment generating function of `X` at `t` is `exp c`, and suppose that the bet
`ω ↦ exp (t X ω - c)` is an e-variable for `S`. Then this bet is the numeraire of `S` under the
exponential tilt `ρ.tilted (t * X ·)`. -/
theorem isNumeraire_exp_mul_sub_tilted
    (hX : IsEVar (fun ω ↦ ENNReal.ofReal (exp (t * X ω - c))) S) (hρ : ρ ∈ effectiveSet S)
    (hc : mgf X ρ t = exp c) :
    IsNumeraire (fun ω ↦ ENNReal.ofReal (exp (t * X ω - c))) S (ρ.tilted (t * X ·)) := by
  have hQ := isProbabilityMeasure_tilted_mul_of_mgf_pos ((exp_pos c).trans_eq hc.symm)
  rw [tilted_mul_eq_withDensity_of_mgf_eq_exp hc] at hQ ⊢
  refine isNumeraire_withDensity_of_mem_effectiveSet hX hρ ?_
  rw [← withDensity_apply_univ, measure_univ]

/-- **The reverse information projection of an exponential tilt.** Let `S` be a null of measures
of mass at most `1`, let `ρ` be a member of its effective null whose moment generating function of
`X` at `t` is `exp c`, and suppose that the bet `ω ↦ exp (t X ω - c)` is an e-variable for `S`.
Then the reverse information projection of `ρ.tilted (t * X ·)` on `S` is `ρ`. -/
theorem ripr_tilted_mul_eq_self (hX : IsEVar (fun ω ↦ ENNReal.ofReal (exp (t * X ω - c))) S)
    (hS_le : ∀ P ∈ S, P univ ≤ 1) (hρ : ρ ∈ effectiveSet S) (hc : mgf X ρ t = exp c) :
    ripr (ρ.tilted (t * X ·)) S = ρ := by
  have hX_inv : Measurable fun ω ↦ (ENNReal.ofReal (exp (t * X ω - c)))⁻¹ :=
    hX.measurable.inv
  rw [(isNumeraire_exp_mul_sub_tilted hX hρ hc).ripr_eq hS_le,
    tilted_mul_eq_withDensity_of_mgf_eq_exp hc, ← withDensity_mul ρ hX.measurable hX_inv]
  -- The density of `ripr` with respect to `ρ` is the bet times its inverse, that is `1`.
  refine (withDensity_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans withDensity_one
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (exp_pos _)).ne' ENNReal.ofReal_ne_top

end Tilt

/-! ### Sub-ψ nulls -/

section SubPsi

variable {S : Set (Measure ℝ)} {ρ : Measure ℝ} {ψ : ℝ → ℝ} {Λ : Set ℝ} {t : ℝ}

/-- **The numeraire of a sub-ψ null under an exponential tilt**, a generalization of
[LRR25, §5.3]. Let `S` be a null on the line under which every sub-ψ bet `x ↦ exp (s x - ψ s)`,
`s ∈ Λ`, has mean at most `1`, and let `ρ` be a member of the effective null of `S` whose moment
generating function at `t ∈ Λ` is `exp (ψ t)`. Then the bet `x ↦ exp (t x - ψ t)` is the numeraire
of `S` under the exponential tilt `ρ.tilted (t * ·)`. -/
theorem isNumeraire_exp_mul_sub_tilted_of_subset_polarNull (hS : S ⊆ polarNull (subPsiBets ψ Λ))
    (hρ : ρ ∈ effectiveSet S) (ht : t ∈ Λ) (hψ : mgf id ρ t = exp (ψ t)) :
    IsNumeraire (fun x ↦ ENNReal.ofReal (exp (t * x - ψ t))) S (ρ.tilted (t * ·)) :=
  -- `X := fun x ↦ x` rather than `id`, so that the tilt is literally `ρ.tilted (t * ·)`.
  isNumeraire_exp_mul_sub_tilted (X := fun x ↦ x)
    ((isEVar_polarNull (by fun_prop) (exp_mem_subPsiBets ht)).anti_set hS) hρ hψ

/-- **The reverse information projection of an exponential tilt on a sub-ψ null**, a
generalization of [LRR25, §5.3]. Let `S` be a null on the line of measures of mass at most `1`
under which every sub-ψ bet `x ↦ exp (s x - ψ s)`, `s ∈ Λ`, has mean at most `1`, and let `ρ` be a
member of the effective null of `S` whose moment generating function at `t ∈ Λ` is `exp (ψ t)`.
Then the reverse information projection of `ρ.tilted (t * ·)` on `S` is `ρ`. -/
theorem ripr_tilted_mul_eq_self_of_subset_polarNull (hS : S ⊆ polarNull (subPsiBets ψ Λ))
    (hS_le : ∀ P ∈ S, P univ ≤ 1) (hρ : ρ ∈ effectiveSet S) (ht : t ∈ Λ)
    (hψ : mgf id ρ t = exp (ψ t)) :
    ripr (ρ.tilted (t * ·)) S = ρ :=
  -- `X := fun x ↦ x` rather than `id`, so that the tilt is literally `ρ.tilted (t * ·)`.
  ripr_tilted_mul_eq_self (X := fun x ↦ x)
    ((isEVar_polarNull (by fun_prop) (exp_mem_subPsiBets ht)).anti_set hS) hS_le hρ hψ

end SubPsi

/-! ### The one-sided sub-Gaussian null under a Gaussian alternative -/

section Gaussian

variable {σ2 : ℝ≥0} {m : ℝ}

/-- **The numeraire of the one-sided sub-Gaussian null under a Gaussian alternative**
[LRR25, §5.3]. For `σ2 ≠ 0` and `m ≥ 0`, the numeraire of the one-sided `σ2`-sub-Gaussian null
under `𝒩(m, σ2)` is `x ↦ exp (m x / σ2 - m ^ 2 / (2 σ2))`. -/
theorem isNumeraire_oneSidedSubgaussianNull_gaussianReal (hσ : σ2 ≠ 0) (hm : 0 ≤ m) :
    IsNumeraire (fun x ↦ ENNReal.ofReal (exp (m / σ2 * x - m ^ 2 / (2 * σ2))))
      (oneSidedSubgaussianNull σ2) (gaussianReal m σ2) := by
  have h := isNumeraire_exp_mul_sub_tilted_of_subset_polarNull (t := (m - 0) / σ2)
    ((oneSidedSubgaussianNull_eq_polarNull_inter σ2).le.trans inter_subset_left)
    (subset_effectiveSet (gaussianReal_mem_oneSidedSubgaussianNull σ2))
    (mem_Ici.2 (div_nonneg (sub_nonneg.2 hm) σ2.coe_nonneg)) (by simp [mgf_id_gaussianReal])
  rw [LMLExplore.gaussianReal_tilted_sub_div_mul 0 hσ, sub_zero] at h
  convert h using 5
  field_simp

/-- **The reverse information projection of a Gaussian law on the one-sided sub-Gaussian null**
[LRR25, §5.3]. For `σ2 ≠ 0` and `m ≥ 0`, the reverse information projection of `𝒩(m, σ2)` on the
one-sided `σ2`-sub-Gaussian null is `𝒩(0, σ2)`. -/
theorem ripr_oneSidedSubgaussianNull_gaussianReal (hσ : σ2 ≠ 0) (hm : 0 ≤ m) :
    ripr (gaussianReal m σ2) (oneSidedSubgaussianNull σ2) = gaussianReal 0 σ2 := by
  have h := ripr_tilted_mul_eq_self_of_subset_polarNull (t := (m - 0) / σ2)
    ((oneSidedSubgaussianNull_eq_polarNull_inter σ2).le.trans inter_subset_left)
    (fun P hP ↦ (isProbabilityMeasure_of_mem_oneSidedSubgaussianNull hP).measure_univ.le)
    (subset_effectiveSet (gaussianReal_mem_oneSidedSubgaussianNull σ2))
    (mem_Ici.2 (div_nonneg (sub_nonneg.2 hm) σ2.coe_nonneg)) (by simp [mgf_id_gaussianReal])
  rwa [LMLExplore.gaussianReal_tilted_sub_div_mul 0 hσ] at h

end Gaussian

end ProbabilityTheory
