/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf
public import LMLExplore.EValues.Numeraire
public import LMLExplore.Probability.Distributions.ProdBernoulli
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The numeraire of independent coins against i.i.d. coins

An observation is a vector of independent coins indexed by a finite type `ι`, with law
`prodBernoulli θ` for parameters `θ` in the cube `[0, 1] ^ ι`. The null hypothesis is that the
coins are identically distributed: its members are laws `prodBernoulli fun _ ↦ p` of i.i.d.
coins. For `ι = Fin 2`, these are the two-sample tests of two proportions, the `2 × 2`
contingency tables of [TLG21].

Let `m = 𝔼 i, θ i` be the average of the parameters. For every null `S` of laws of i.i.d. coins
that contains `prodBernoulli fun _ ↦ m`, the likelihood ratio of `prodBernoulli θ` against
`prodBernoulli fun _ ↦ m` is the numeraire of `S` under `prodBernoulli θ`, and the largest
expected logarithm of an e-variable for `S` is `klDiv (prodBernoulli θ) (prodBernoulli fun _ ↦ m)`
[GdHK24, Example 2; TLG21]. For `θ` in the open cube, `prodBernoulli fun _ ↦ m` is the reverse
information projection of `prodBernoulli θ` on `S`.

The likelihood ratio is an e-variable for all the laws of i.i.d. coins: under the coins of
parameter `p`, its expectation is `∏ i, (1 + u i)` with
`u i = (p - m) (θ i - m) / (m (1 - m))`, and `∑ i, u i = 0` since `m` is the average of the
`θ i` (`ProbabilityTheory.lintegral_prodBernoulli_div_prodBernoulli_le_one`). When `m` is `0` or
`1`, every coin has the parameter `m`, and the likelihood ratio is at most one. A likelihood
ratio against a member of the null that is an e-variable is the numeraire
(`ProbabilityTheory.isNumeraire_of_ae_eq_rnDeriv`).

With strata, each stratum having its own parameter under the null, the numeraire of the products
of the nulls of two strata is the product of the numeraires of the strata, by Statlib's
`ProbabilityTheory.IsNumeraire.prod`, and so by induction for finitely many strata.

## Main statements

* `ProbabilityTheory.isEVar_prodBernoulli_div_prodBernoulli_expect`: the likelihood ratio of
  `prodBernoulli θ` against the i.i.d. coins of the average parameter is an e-variable for all
  the laws of i.i.d. coins.
* `ProbabilityTheory.isNumeraire_prodBernoulli_div_prodBernoulli_expect`: it is the numeraire of
  every null of laws of i.i.d. coins that contains the coins of the average parameter
  [GdHK24, Example 2].
* `ProbabilityTheory.maxEPower_prodBernoulli_eq_klDiv`: the largest expected logarithm of an
  e-variable for such a null is the relative entropy to the coins of the average parameter.
* `ProbabilityTheory.ripr_prodBernoulli`: for parameters in the open cube, the coins of the
  average parameter are the reverse information projection.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5, Example 2.
* [TLG21] R. Turner, A. Ly and P. Grünwald, *Generic e-variables for exact sequential k-sample
  tests that allow for optional stopping*, arXiv:2106.02693v3.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal BigOperators

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {θ : ι → ℝ} {S : Set (Measure (ι → Bool))}

/-- The average of parameters in the closed cube lies in `[0, 1]`. -/
private lemma expect_mem_Icc (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1) : 𝔼 i, θ i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.expect_nonneg fun i _ ↦ (hθ i (mem_univ i)).1, ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact Finset.expect_le Finset.univ_nonempty fun i _ ↦ (hθ i (mem_univ i)).2

/-- If the average of parameters in the closed cube is `0` or `1`, every parameter is equal to
it. -/
private lemma eq_const_expect (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1)
    (h : 𝔼 i, θ i ∉ Ioo (0 : ℝ) 1) : θ = fun _ ↦ 𝔼 i, θ i := by
  obtain ⟨h0, h1⟩ := expect_mem_Icc hθ
  rcases h0.eq_or_lt with h0 | h0
  · -- the parameters are nonnegative with average `0`
    rw [← h0]
    exact (Fintype.expect_eq_zero_iff_of_nonneg fun i ↦ (hθ i (mem_univ i)).1).1 h0.symm
  have h1 : 𝔼 i, θ i = 1 := le_antisymm h1 (not_lt.1 fun h1 ↦ h ⟨h0, h1⟩)
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at h1
  -- the `1 - θ i` are nonnegative with average `0`
  have h1' : 𝔼 i, (1 - θ i) = 0 := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const, h1, sub_self]
  have := (Fintype.expect_eq_zero_iff_of_nonneg fun i ↦ sub_nonneg.2 (hθ i (mem_univ i)).2).1 h1'
  rw [h1]
  funext i
  linarith [show 1 - θ i = 0 from congrFun this i]

/-- The deviations of parameters from their average sum to `0`. -/
private lemma sum_sub_expect (θ : ι → ℝ) : ∑ i, (θ i - 𝔼 j, θ j) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.card_smul_expect, sub_self]

/-- The members of a null of laws of i.i.d. coins are probability measures. -/
private lemma measure_univ_le_one (hS : S ⊆ range fun p : ℝ ↦ prodBernoulli fun _ : ι ↦ p) :
    ∀ P ∈ S, P univ ≤ 1 := by
  intro P hP
  obtain ⟨p, rfl⟩ := hS hP
  exact prob_le_one

/-- The law of independent coins with parameters `θ` in the closed cube is absolutely continuous
with respect to the law of i.i.d. coins with the average parameter. -/
theorem prodBernoulli_absolutelyContinuous_expect (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1) :
    prodBernoulli θ ≪ prodBernoulli fun _ ↦ 𝔼 i, θ i := by
  by_cases h : 𝔼 i, θ i ∈ Ioo (0 : ℝ) 1
  · exact prodBernoulli_absolutelyContinuous θ fun _ _ ↦ h
  · conv_lhs => rw [eq_const_expect hθ h]

/-- **The likelihood ratio against the i.i.d. coins of the average parameter is an e-variable for
the i.i.d. coins.** For parameters `θ` in the closed cube, the likelihood ratio of
`prodBernoulli θ` against `prodBernoulli fun _ ↦ 𝔼 i, θ i` is an e-variable for the laws
`prodBernoulli fun _ ↦ p` of i.i.d. coins, `p` real. -/
theorem isEVar_prodBernoulli_div_prodBernoulli_expect (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1) :
    IsEVar (fun x ↦ prodBernoulli θ {x} / prodBernoulli (fun _ ↦ 𝔼 i, θ i) {x})
      (range fun p : ℝ ↦ prodBernoulli fun _ : ι ↦ p) := by
  refine ⟨measurable_of_countable _, ?_⟩
  rintro _ ⟨p, rfl⟩
  beta_reduce
  by_cases h : 𝔼 i, θ i ∈ Ioo (0 : ℝ) 1
  · -- the coins of parameter `p`, clamped to `[0, 1]`
    rw [← prodBernoulli_projIcc fun _ : ι ↦ p]
    set q : ℝ := (projIcc 0 1 zero_le_one p : ℝ)
    refine lintegral_prodBernoulli_div_prodBernoulli_le_one hθ (fun _ _ ↦ h)
      (fun _ _ ↦ (projIcc 0 1 zero_le_one p).property) (le_of_eq ?_)
    -- the sum is `(q - m) / (m (1 - m))` times the sum of the deviations `θ i - m`
    calc ∑ i, (q - 𝔼 j, θ j) * (θ i - 𝔼 j, θ j) / ((𝔼 j, θ j) * (1 - 𝔼 j, θ j))
        = (q - 𝔼 j, θ j) / ((𝔼 j, θ j) * (1 - 𝔼 j, θ j)) * ∑ i, (θ i - 𝔼 j, θ j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [sum_sub_expect, mul_zero]
  · -- every coin has the average parameter, and the likelihood ratio is at most one
    rw [← eq_const_expect hθ h]
    calc ∫⁻ x, prodBernoulli θ {x} / prodBernoulli θ {x} ∂(prodBernoulli fun _ : ι ↦ p)
        ≤ ∫⁻ _, 1 ∂(prodBernoulli fun _ : ι ↦ p) :=
          lintegral_mono fun _ ↦ ENNReal.div_self_le_one
      _ = 1 := by simp

/-- The likelihood ratio of `prodBernoulli θ` against `prodBernoulli fun _ ↦ 𝔼 i, θ i` is
`prodBernoulli θ`-almost everywhere the Radon–Nikodym derivative. -/
private lemma prodBernoulli_div_prodBernoulli_expect_ae_eq_rnDeriv
    (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1) :
    (fun x ↦ prodBernoulli θ {x} / prodBernoulli (fun _ ↦ 𝔼 i, θ i) {x}) =ᵐ[prodBernoulli θ]
      (prodBernoulli θ).rnDeriv (prodBernoulli fun _ ↦ 𝔼 i, θ i) := by
  -- almost every point is an atom of `prodBernoulli θ`, hence of the coins of the average
  filter_upwards [ae_iff_of_countable.2 fun x (hx : prodBernoulli θ {x} ≠ 0) ↦ hx] with x hx
  exact (Measure.rnDeriv_eq_measure_singleton_div
    (fun h ↦ hx (prodBernoulli_absolutelyContinuous_expect hθ h)) (measure_ne_top _ _)).symm

/-- **The numeraire of independent coins against i.i.d. coins** [GdHK24, Example 2; TLG21]. Let
`θ` be parameters in the closed cube, and `S` a null of laws `prodBernoulli fun _ ↦ p` of i.i.d.
coins that contains the coins of the average parameter `𝔼 i, θ i`. The likelihood ratio of
`prodBernoulli θ` against `prodBernoulli fun _ ↦ 𝔼 i, θ i` is the numeraire of `S` under
`prodBernoulli θ`. -/
theorem isNumeraire_prodBernoulli_div_prodBernoulli_expect (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1)
    (hS : S ⊆ range fun p : ℝ ↦ prodBernoulli fun _ : ι ↦ p)
    (hmem : (prodBernoulli fun _ ↦ 𝔼 i, θ i) ∈ S) :
    IsNumeraire (fun x ↦ prodBernoulli θ {x} / prodBernoulli (fun _ ↦ 𝔼 i, θ i) {x}) S
      (prodBernoulli θ) :=
  isNumeraire_of_ae_eq_rnDeriv (measure_univ_le_one hS)
    ((isEVar_prodBernoulli_div_prodBernoulli_expect hθ).anti_set hS) (subset_effectiveSet hmem)
    (prodBernoulli_absolutelyContinuous_expect hθ)
    (prodBernoulli_div_prodBernoulli_expect_ae_eq_rnDeriv hθ)

/-- **The largest e-power of independent coins against i.i.d. coins.** Under the hypotheses of
`isNumeraire_prodBernoulli_div_prodBernoulli_expect`, the largest expected logarithm under
`prodBernoulli θ` of an e-variable for `S` is the relative entropy from `prodBernoulli θ` to the
coins of the average parameter. -/
theorem maxEPower_prodBernoulli_eq_klDiv (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1)
    (hS : S ⊆ range fun p : ℝ ↦ prodBernoulli fun _ : ι ↦ p)
    (hmem : (prodBernoulli fun _ ↦ 𝔼 i, θ i) ∈ S) :
    maxEPower (prodBernoulli θ) S = klDiv (prodBernoulli θ) (prodBernoulli fun _ ↦ 𝔼 i, θ i) := by
  -- the numeraires of `S` and of the simple null of the average agree almost everywhere
  rw [← maxEPower_singleton_eq_klDiv, maxEPower_def, maxEPower_def,
    (isNumeraire_prodBernoulli_div_prodBernoulli_expect hθ hS hmem).maxUtility_eq_eintegral,
    (isNumeraire_rnDeriv (prodBernoulli_absolutelyContinuous_expect hθ)).maxUtility_eq_eintegral]
  exact eintegral_congr_ae ((prodBernoulli_div_prodBernoulli_expect_ae_eq_rnDeriv hθ).mono
    fun _ hx ↦ congrArg ENNReal.log hx)

/-- **The reverse information projection of independent coins on i.i.d. coins**
[GdHK24, Example 2]. Let `θ` be parameters in the open cube, and `S` a null of laws
`prodBernoulli fun _ ↦ p` of i.i.d. coins that contains the coins of the average parameter
`𝔼 i, θ i`. The reverse information projection of `prodBernoulli θ` on `S` is
`prodBernoulli fun _ ↦ 𝔼 i, θ i`. -/
theorem ripr_prodBernoulli (hθ : θ ∈ univ.pi fun _ ↦ Ioo 0 1)
    (hS : S ⊆ range fun p : ℝ ↦ prodBernoulli fun _ : ι ↦ p)
    (hmem : (prodBernoulli fun _ ↦ 𝔼 i, θ i) ∈ S) :
    ripr (prodBernoulli θ) S = prodBernoulli fun _ ↦ 𝔼 i, θ i := by
  have hθ' : θ ∈ univ.pi fun _ ↦ Icc 0 1 := fun i _ ↦ Ioo_subset_Icc_self (hθ i (mem_univ i))
  exact (isNumeraire_prodBernoulli_div_prodBernoulli_expect hθ' hS hmem).ripr_eq_of_ae_eq_rnDeriv
    (measure_univ_le_one hS)
    (prodBernoulli_div_prodBernoulli_expect_ae_eq_rnDeriv hθ')
    (prodBernoulli_absolutelyContinuous_expect hθ') (prodBernoulli_absolutelyContinuous _ hθ)

end ProbabilityTheory
