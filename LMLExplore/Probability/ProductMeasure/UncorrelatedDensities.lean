/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.Moments.Variance
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# A product measure is dominated by an average of products with uncorrelated densities

Let `μ i` be probability measures indexed by a finite type `κ`, and for `j` in a finite nonempty
type `ι` let `ν j i` be finite measures that are at least the measure of density `f j i ≥ 0` with
respect to `μ i`. Assume that the densities of two different laws `j` and `k` are nonpositively
correlated at every coordinate: `∫ f j i ∂μ i = p i` does not depend on `j`, and
`∫ f j i * f k i ∂μ i ≤ p i ^ 2`. Then the product of the `μ i` is dominated by the average over `j`
of the products of the `ν j i`, up to the factor `2 / ∏ i, p i`, except on an event of probability
at most `4 (∏ i, v i) / N`, where `N` is the number of laws and `v i * p i ^ 2` bounds the second
moments of the densities `f j i`.

So an average of products can be much larger than each of the products: if the densities vary, the
product of the densities of one law is typically much smaller than its mean `∏ i, p i`, while the
average over enough laws is at least half this mean, with high probability. This is the second
moment method: the products `x ↦ ∏ i, f j i (x i)` are random variables of mean `∏ i, p i` with
nonpositive covariances and with second moments at most `∏ i, v i * p i ^ 2`, and the bound is
Chebyshev's inequality for their sum.

## Main statements

* `MeasureTheory.Measure.exists_restrict_pi_le_smul_sum_pi`: the domination outside an event of
  small probability, for square integrable densities.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderRate/General.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`, which bounds the expected logarithm of an
average of products of two-valued densities.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {Ω : κ → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {f : ι → ∀ i, Ω i → ℝ} {p v : κ → ℝ}

/-- **Chebyshev's inequality for a sum of products of uncorrelated densities.** The sum of the
products `∏ i, f j i (x i)` is at most half its mean with probability at most
`4 (∏ i, v i) / N`, where `N` is the number of products. -/
private lemma measure_sum_prod_le_le (hf : ∀ j i, MemLp (f j i) 2 (μ i))
    (hf0 : ∀ j i, 0 ≤ᵐ[μ i] f j i) (hp : ∀ i, 0 < p i) (h1 : ∀ j i, ∫ x, f j i x ∂μ i = p i)
    (h2 : ∀ j k, j ≠ k → ∀ i, ∫ x, f j i x * f k i x ∂μ i ≤ p i ^ 2)
    (hv : ∀ j i, ∫ x, f j i x ^ 2 ∂μ i ≤ v i * p i ^ 2) :
    Measure.pi μ {x | ∑ j, ∏ i, f j i (x i) ≤ Fintype.card ι * (∏ i, p i) / 2} ≤
      ENNReal.ofReal (4 * (∏ i, v i) / Fintype.card ι) := by
  set X : ι → (∀ i, Ω i) → ℝ := fun j x ↦ ∏ i, f j i (x i)
  have hX (j : ι) : MemLp (X j) 2 (Measure.pi μ) := TauCeti.memLp_pi_prod (hf j)
  have hmean (j : ι) : ∫ x, X j x ∂Measure.pi μ = ∏ i, p i := by
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun i _ ↦ h1 j i
  have hprod (j k : ι) : ∫ x, (X j * X k) x ∂Measure.pi μ = ∏ i, ∫ x, f j i x * f k i x ∂μ i := by
    rw [← integral_fintype_prod_eq_prod]
    simp only [X, Pi.mul_apply, Finset.prod_mul_distrib]
  have hp0 : 0 < ∏ i, p i := Finset.prod_pos fun i _ ↦ hp i
  have hN : 0 < (Fintype.card ι : ℝ) := by simp [Fintype.card_pos]
  -- the products are nonpositively correlated, and the variance of their sum is small
  have hcov : ((Finset.univ : Finset ι) : Set ι).Pairwise
      fun j k ↦ cov[X j, X k; Measure.pi μ] ≤ 0 := fun j _ k _ hjk ↦ by
    beta_reduce
    rw [covariance_eq_sub (hX j) (hX k), hmean, hmean, hprod, sub_nonpos, ← sq, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg_of_ae ?_) fun i _ ↦ h2 j k hjk i
    filter_upwards [hf0 j i, hf0 k i] with x hj hk using mul_nonneg hj hk
  have hvar : Var[∑ j, X j; Measure.pi μ] ≤
      Fintype.card ι * ((∏ i, v i) * (∏ i, p i) ^ 2) := by
    refine (variance_sum_le_sum_variance (fun j _ ↦ hX j) hcov).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
    refine (variance_le_expectation_sq (hX j).aestronglyMeasurable).trans ?_
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, sq (X j), hprod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun x ↦ mul_self_nonneg _) fun i _ ↦ ?_
    simpa only [sq] using hv j i
  have hE : ∫ x, (∑ j, X j) x ∂Measure.pi μ = Fintype.card ι * ∏ i, p i := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ ↦ (hX j).integrable one_le_two]
    simp [hmean]
  -- Chebyshev's inequality
  have hcheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun j _ ↦ hX j)
    (c := Fintype.card ι * (∏ i, p i) / 2) (by positivity)
  rw [hE] at hcheb
  refine (measure_mono fun x hx ↦ ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [mem_ofPred_eq] at hx ⊢
    rw [Finset.sum_apply, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · calc _ ≤ Fintype.card ι * ((∏ i, v i) * (∏ i, p i) ^ 2) /
          (Fintype.card ι * (∏ i, p i) / 2) ^ 2 := by gcongr
      _ = 4 * (∏ i, v i) / Fintype.card ι := by field_simp; ring

/-- **A product measure is dominated by an average of products with uncorrelated densities**,
outside an event of small probability [EVR26, Note 60, proof of Theorem 12]. Let `μ i` be
probability measures indexed by a finite type, and for `j` in a finite nonempty type let `ν j i` be
finite measures that are at least the measure of density `f j i` with respect to `μ i`. The
functions `f j i` are measurable, almost everywhere nonnegative and square integrable under `μ i`.
Their means are `p i > 0` for every `j`, the means of the products `f j i * f k i` are at most
`p i ^ 2` for `j ≠ k`, and their second moments are at most `v i * p i ^ 2`. Then there is a
measurable event `B` on which the product of the `μ i` is at most `2 / ∏ i, p i` times the average
over `j` of the products of the `ν j i`, and whose complement has probability at most
`4 (∏ i, v i) / N`, where `N` is the number of indices `j`. -/
theorem exists_restrict_pi_le_smul_sum_pi {ν : ι → ∀ i, Measure (Ω i)}
    [∀ j i, IsFiniteMeasure (ν j i)] (hfm : ∀ j i, Measurable (f j i))
    (hf : ∀ j i, MemLp (f j i) 2 (μ i)) (hf0 : ∀ j i, 0 ≤ᵐ[μ i] f j i) (hp : ∀ i, 0 < p i)
    (h1 : ∀ j i, ∫ x, f j i x ∂μ i = p i)
    (h2 : ∀ j k, j ≠ k → ∀ i, ∫ x, f j i x * f k i x ∂μ i ≤ p i ^ 2)
    (hv : ∀ j i, ∫ x, f j i x ^ 2 ∂μ i ≤ v i * p i ^ 2)
    (hν : ∀ j i, (μ i).withDensity (fun x ↦ ENNReal.ofReal (f j i x)) ≤ ν j i) :
    ∃ B, MeasurableSet B ∧ Measure.pi μ Bᶜ ≤ ENNReal.ofReal (4 * (∏ i, v i) / Fintype.card ι) ∧
      (Measure.pi μ).restrict B ≤ ENNReal.ofReal (2 / ∏ i, p i) •
        (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ j, Measure.pi (ν j) := by
  set a : ℝ := Fintype.card ι * (∏ i, p i) / 2 with ha
  have hp0 : 0 < ∏ i, p i := Finset.prod_pos fun i _ ↦ hp i
  have hN : 0 < (Fintype.card ι : ℝ) := by simp [Fintype.card_pos]
  have ha0 : 0 < a := by positivity
  have hm : Measurable fun x : ∀ i, Ω i ↦ ∑ j, ∏ i, f j i (x i) := by fun_prop
  have hB : MeasurableSet {x : ∀ i, Ω i | a < ∑ j, ∏ i, f j i (x i)} :=
    measurableSet_lt measurable_const hm
  refine ⟨_, hB, ?_, ?_⟩
  · simpa only [compl_ofPred, not_lt] using measure_sum_prod_le_le hf hf0 hp h1 h2 hv
  have hc : ENNReal.ofReal (2 / ∏ i, p i) * (Fintype.card ι : ℝ≥0∞)⁻¹ = (ENNReal.ofReal a)⁻¹ := by
    rw [ha, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN, ← ENNReal.ofReal_inv_of_pos
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  -- on the event, the sum of the products of the densities is at least `a`
  refine Measure.le_iff.2 fun s hs ↦ ?_
  simp only [Measure.restrict_apply hs, _root_.smul_apply, smul_eq_mul]
  rw [← mul_assoc, hc, mul_comm, ← div_eq_mul_inv]
  rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using ha0)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  calc ENNReal.ofReal a * Measure.pi μ (s ∩ {x | a < ∑ j, ∏ i, f j i (x i)})
  _ ≤ ENNReal.ofReal a * (Measure.pi μ).restrict s {x | ENNReal.ofReal a ≤
      ∑ j, ∏ i, ENNReal.ofReal (f j i (x i))} := by
    rw [inter_comm, ← Measure.restrict_apply hB]
    gcongr 1
    refine measure_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_all_iff.2 fun j ↦ Measure.ae_pi_of_ae (hf0 j)] with x hx hxB
    refine (ENNReal.ofReal_le_ofReal hxB.le).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.prod_nonneg fun i _ ↦ hx j i]
    exact Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hx j i
  _ ≤ ∫⁻ x in s, ∑ j, ∏ i, ENNReal.ofReal (f j i (x i)) ∂Measure.pi μ :=
    mul_meas_ge_le_lintegral (by fun_prop) _
  _ = ∑ j, (Measure.pi μ).withDensity (fun x ↦ ∏ i, ENNReal.ofReal (f j i (x i))) s := by
    rw [lintegral_finsetSum _ fun j _ ↦ by fun_prop]
    simp only [withDensity_apply _ hs]
  _ ≤ ∑ j, Measure.pi (ν j) s := by
    gcongr with j
    exact withDensity_prod_le_pi (f := fun i y ↦ ENNReal.ofReal (f j i y))
      (fun i ↦ (hfm j i).ennreal_ofReal) (hν j)
  _ = (∑ j, Measure.pi (ν j)) s := by simp

end MeasureTheory.Measure
