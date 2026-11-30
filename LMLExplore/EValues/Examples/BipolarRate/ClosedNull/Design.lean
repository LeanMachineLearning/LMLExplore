/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Countable
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
import LMLExplore.Data.EReal.Basic
import LMLExplore.Data.EReal.Operations
import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic
import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.PointwiseClosure
import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli

/-!
# One and two sources with the weakly closed null: the rate of the designs

Let `Q` be a probability measure on `ℕ` that charges every point and, for `j : ℕ`, let
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`, so that the bipolar rate of `Q` against the i.i.d. null of
the laws `P_j` is `log 2` while `KL(Q, P_j) = ∞` for every `j`
(`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic`).

With one source, of law `Q` for the instance and of the laws `P_j` for the set of instances, the
rate of the designs is the bipolar rate `D* = log 2`, and the entropy constant is infinite
[EVR26, Note 41, Example 6].

Add a second source, with laws on `ℕ`: for probability measures `R₁` and `R₂` on `ℕ`, the instance
is `μ = (Q, R₁)` and the set of instances is `Λ = {(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}`. Only the second
source distinguishes `μ` from `(Q, R₂)`, and only the first one distinguishes it from the instances
`(P_j, R₁)` [EVR26, Note 41, Example 6′].

* The entropy constant `⨆ w ∈ Δ, ⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)`, over the weights
  `w = (w₁, w₂)`, is `k = KL(R₁, R₂)`: for `w₁ > 0` the instances `(P_j, R₁)` are at infinite
  weighted relative entropy, and the supremum is approached as `w₁ → 0`.
* The rate of the designs is `D* = (1 / log 2 + 1 / k)⁻¹`, in `[0, ∞]`. It is smaller than the
  entropy constant when `R₁ ≠ R₂`.

For the Bernoulli laws `R₁ = Ber(1/2)` and `R₂ = Ber(1/5)` on `{1, 0} ⊆ ℕ`, the entropy constant
is `kl(1/2, 1/5) = log (5/4) ≈ 0.223`, and the rate of the designs
`D* = (1 / log 2 + 1 / log (5/4))⁻¹ ≈ 0.169` is smaller: the entropy constant `1 / T*` of [GK16] is
not the rate of the designs [EVR26, Note 41, Example 6′].

## Main definitions

* `ProbabilityTheory.closedNullTwoSources Q R₁ R₂`: the set `Λ` of instances.

## Main statements

In these statements `Q` charges every point, unless stated otherwise.

* `ProbabilityTheory.designRate_cond_dirac_mixtures` and
  `ProbabilityTheory.iSup_weightedKLInf_cond_dirac_mixtures`: with one source, the rate of the
  designs is `log 2`, for a probability measure `Q`, and the entropy constant is infinite.
* `ProbabilityTheory.iSup_weightedKLInf_closedNullTwoSources`: the entropy constant is
  `KL(R₁, R₂)`, for σ-finite measures `Q` and `R₁`.
* `ProbabilityTheory.instancePointwiseClosure_closedNullTwoSources`: the pointwise closure of `Λ`
  is `Λ` with `(Q / 2, R₁)` added, for every probability measure `Q`.
* `ProbabilityTheory.designRate_closedNullTwoSources`: the rate of the designs is
  `(1 / log 2 + 1 / KL(R₁, R₂))⁻¹`, for probability measures `Q`, `R₁` and `R₂`.
* `ProbabilityTheory.designRate_closedNullTwoSources_lt_iSup_weightedKLInf`: the rate of the
  designs is smaller than the entropy constant, for probability measures `Q` and `R₁ ≠ R₂`.
* `ProbabilityTheory.iSup_weightedKLInf_closedNullTwoSources_bernoulli` and
  `ProbabilityTheory.designRate_closedNullTwoSources_bernoulli`: for `R₁ = Ber(1/2)` and
  `R₂ = Ber(1/5)`, the entropy constant is `log (5/4)` and the rate of the designs is
  `(1 / log 2 + 1 / log (5/4))⁻¹`.

## Implementation notes

Both constants are maximins over the weights of two costs, one for each source: the entropy
constant is `sup_w min (w₁ ∞) (w₂ k)` and the rate of the designs is
`sup_w min (w₁ log 2) (w₂ k)`. They are values of the maximin
`sup_w min (w₁ a) (w₂ b) = (1 / a + 1 / b)⁻¹` of two weighted entries `a, b ∈ [0, ∞]`. The costs of
the rate of the designs come from the formula on a countable alphabet
(`ProbabilityTheory.designRate_eq_iSup_iInf_sum_mul_klIntegral_of_countable`): the pointwise
closure of `Λ` adds the instance `(Q / 2, R₁)`, the limit of the instances `(P_j, R₁)`, and
`klIntegral Q (Q / 2) = log 2`.

[EVR26, Note 41, Example 6′] takes `Q {x} = 2 ^ (-(x + 1))`, the laws `P_j` for `j ≥ 1` and the
Bernoulli laws, and proves the upper bound on `D*`; here `Q` is any law that charges every point,
the null is the one of `LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic`, and the second
source has any two laws on `ℕ`. The statements and proofs for two sources are adapted from
`EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 41, *The lower bound at the bipolar rate, with several arms*,
  Examples 6 and 6′ and Section 8.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Q R₁ R₂ : Measure ℕ}

/-! ### The instances -/

/-- The set of instances `Λ = {(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}` with two sources, for
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`: the laws of the first source are those of the weakly closed
null on `ℕ`, or `Q` when the second source has the law `R₂` [EVR26, Note 41, Example 6′]. -/
noncomputable def closedNullTwoSources (Q R₁ R₂ : Measure ℕ) : Set (Fin 2 → Measure ℕ) :=
  insert ![Q, R₂] (range fun j : ℕ ↦
    ![(2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1), R₁])

/-- The set of instances `Λ` is `{(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}`. -/
theorem closedNullTwoSources_def (Q R₁ R₂ : Measure ℕ) :
    closedNullTwoSources Q R₁ R₂ = insert ![Q, R₂] (range fun j : ℕ ↦
      ![(2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1), R₁]) :=
  (rfl)

/-- The members of `Λ` are `(Q, R₂)` and the instances `(P_j, R₁)`. -/
@[simp]
theorem mem_closedNullTwoSources_iff {ν : Fin 2 → Measure ℕ} :
    ν ∈ closedNullTwoSources Q R₁ R₂ ↔ ν = ![Q, R₂] ∨ ∃ j : ℕ,
      ![(2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1), R₁] = ν :=
  Iff.rfl

/-- The sources of the instance `(P, R)` of two probability measures are probability measures. -/
private lemma isProbabilityMeasure_pair (P R : Measure ℕ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] (a : Fin 2) : IsProbabilityMeasure (![P, R] a) := by
  revert a
  simpa [Fin.forall_fin_two] using ⟨inferInstance, inferInstance⟩

/-- If the probability measure `Q` is not a point mass and `R₁`, `R₂` are probability measures,
the members of `Λ` are instances of probability measures. -/
theorem isProbabilityMeasure_of_mem_closedNullTwoSources [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂] (hQ : ∀ j, Q {j}ᶜ ≠ 0)
    {ν : Fin 2 → Measure ℕ} (hν : ν ∈ closedNullTwoSources Q R₁ R₂) (a : Fin 2) :
    IsProbabilityMeasure (ν a) := by
  rcases mem_closedNullTwoSources_iff.1 hν with rfl | ⟨j, rfl⟩
  · exact isProbabilityMeasure_pair Q R₂ a
  · have := isProbabilityMeasure_cond_dirac_mixture (hQ j)
    exact isProbabilityMeasure_pair _ R₁ a

/-- **The pointwise closure of the two sources.** If `Q` is a probability measure on `ℕ`, the
pointwise closure of `Λ = {(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}` is `Λ` with the instance `(Q / 2, R₁)`
added. -/
theorem instancePointwiseClosure_closedNullTwoSources (Q R₁ R₂ : Measure ℕ)
    [IsProbabilityMeasure Q] :
    instancePointwiseClosure (closedNullTwoSources Q R₁ R₂) =
      insert ![(2⁻¹ : ℝ≥0∞) • Q, R₁] (closedNullTwoSources Q R₁ R₂) := by
  rw [closedNullTwoSources_def, instancePointwiseClosure_insert, insert_comm,
    instancePointwiseClosure_range_of_tendsto]
  exact Fin.forall_fin_two.2
    ⟨tendsto_cond_dirac_mixtures_singleton, fun _ ↦ tendsto_const_nhds⟩

/-! ### The entropy constant and the rate of the designs -/

/-- The maximin of two weighted entries `a`, `b` in `[0, ∞]` over the weights of two sources. -/
private lemma iSup_simplex_min_ofReal_mul (a b : ℝ≥0∞) :
    ⨆ w ∈ LMLExplore.simplex (Fin 2), min (ENNReal.ofReal (w 0) * a) (ENNReal.ofReal (w 1) * b) =
      (a⁻¹ + b⁻¹)⁻¹ := by
  simpa [Fin.univ_succ, iInf_or, iInf_inf_eq, mul_comm] using
    LMLExplore.iSup_iInf_mul_ofReal_eq_inv_sum_inv Finset.univ ![a, b]

/-- **The entropy constant of the two sources** [EVR26, Note 41, Example 6′]. If `Q` and `R₁` are
σ-finite measures on `ℕ` and `Q` charges every point, the entropy constant
`⨆ w ∈ Δ, Ψ_w(μ) = ⨆ w ∈ Δ, ⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)` of the instance `μ = (Q, R₁)`
against `Λ = {(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}` is `KL(R₁, R₂)`. -/
theorem iSup_weightedKLInf_closedNullTwoSources [SigmaFinite Q] [SigmaFinite R₁]
    (hQ : ∀ x, Q {x} ≠ 0) :
    ⨆ w ∈ LMLExplore.simplex (Fin 2), weightedKLInf ![Q, R₁] (closedNullTwoSources Q R₁ R₂)
      (fun a ↦ (w a).toNNReal) = klDiv R₁ R₂ := by
  have hP (j : ℕ) := klDiv_of_not_ac (not_absolutelyContinuous_cond_dirac_mixture (hQ j))
  have h (w : Fin 2 → ℝ) :
      weightedKLInf ![Q, R₁] (closedNullTwoSources Q R₁ R₂) (fun a ↦ (w a).toNNReal) =
        min (ENNReal.ofReal (w 0) * ⊤) (ENNReal.ofReal (w 1) * klDiv R₁ R₂) := by
    rw [weightedKLInf_def, closedNullTwoSources_def, iInf_insert, iInf_range]
    simp [hP, min_comm, ENNReal.ofNNReal_toNNReal]
  simp_rw [h, iSup_simplex_min_ofReal_mul]
  simp

/-- For nonnegative weights `w`, the smallest `∑ a, w a * klIntegral (μ a) (ν a)` over the
pointwise closure of `Λ` is `min (w₁ log 2) (w₂ KL(R₁, R₂))`, if `Q` charges every point. -/
private lemma iInf_sum_mul_klIntegral_closedNullTwoSources [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂] (hQ : ∀ x, Q {x} ≠ 0) {w : Fin 2 → ℝ}
    (hw : ∀ a, 0 ≤ w a) :
    ⨅ ν ∈ instancePointwiseClosure (closedNullTwoSources Q R₁ R₂),
      ∑ a, (w a : EReal) * klIntegral (![Q, R₁] a) (ν a) =
        ((min (ENNReal.ofReal (w 0) * ENNReal.ofReal (Real.log 2))
          (ENNReal.ofReal (w 1) * klDiv R₁ R₂) : ℝ≥0∞) : EReal) := by
  -- the divergences from the sources of `μ` to those of the members of the closure
  have hP (j : ℕ) := klIntegral_of_not_ac (not_absolutelyContinuous_cond_dirac_mixture (hQ j))
  have hR : klIntegral R₁ R₂ = klDiv R₁ R₂ := klIntegral_eq_klDiv (by simp)
  have hQ2 : klIntegral Q ((2⁻¹ : ℝ≥0∞) • Q) = (ENNReal.ofReal (Real.log 2) : ℝ≥0∞) := by
    rw [klIntegral_smul_right_self (by simp) (by simp), EReal.coe_ennreal_ofReal,
      max_eq_left (Real.log_nonneg one_le_two)]
    simp [Real.log_inv]
  -- the instances `(P_j, R₁)` cost more than their limit `(Q / 2, R₁)`
  have hle : (w 0 : EReal) * (ENNReal.ofReal (Real.log 2) : ℝ≥0∞) ≤ w 0 * ⊤ :=
    mul_le_mul_of_nonneg_left le_top (EReal.coe_nonneg.2 (hw 0))
  rw [EReal.coe_ennreal_strictMono.monotone.map_min, EReal.coe_ennreal_ofReal_mul (hw 0),
    EReal.coe_ennreal_ofReal_mul (hw 1)]
  calc ⨅ ν ∈ instancePointwiseClosure (closedNullTwoSources Q R₁ R₂),
      ∑ a, (w a : EReal) * klIntegral (![Q, R₁] a) (ν a)
  _ = min ((w 0 : EReal) * (ENNReal.ofReal (Real.log 2) : ℝ≥0∞))
      (min ((w 1 : EReal) * klDiv R₁ R₂) (w 0 * ⊤)) := by
    rw [instancePointwiseClosure_closedNullTwoSources, closedNullTwoSources_def]
    rw [iInf_insert, iInf_insert, iInf_range]
    simp [hP, hR, hQ2]
  _ = min ((w 0 : EReal) * (ENNReal.ofReal (Real.log 2) : ℝ≥0∞))
      ((w 1 : EReal) * klDiv R₁ R₂) := by
    rw [min_comm (_ * _) (_ * ⊤), ← min_assoc, min_eq_left hle]

/-- **The rate of the designs of the two sources** [EVR26, Note 41, Example 6′]. If `Q` is a
probability measure on `ℕ` that charges every point and `R₁`, `R₂` are probability measures on `ℕ`,
the rate of the designs of the instance `μ = (Q, R₁)` against
`Λ = {(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}` is `(1 / log 2 + 1 / KL(R₁, R₂))⁻¹`, in `[0, ∞]`. -/
theorem designRate_closedNullTwoSources [IsProbabilityMeasure Q] [IsProbabilityMeasure R₁]
    [IsProbabilityMeasure R₂] (hQ : ∀ x, Q {x} ≠ 0) :
    designRate ![Q, R₁] (closedNullTwoSources Q R₁ R₂) =
      (((ENNReal.ofReal (Real.log 2))⁻¹ + (klDiv R₁ R₂)⁻¹)⁻¹ : ℝ≥0∞) := by
  have := isProbabilityMeasure_pair Q R₁
  have hQc (j : ℕ) : Q {j}ᶜ ≠ 0 := fun h ↦ hQ (j + 1) (measure_mono_null (by simp) h)
  rw [designRate_eq_iSup_iInf_sum_mul_klIntegral_of_countable _ fun _ ↦
      isProbabilityMeasure_of_mem_closedNullTwoSources hQc,
    iSup_congr fun w ↦ iSup_congr fun hw ↦
      iInf_sum_mul_klIntegral_closedNullTwoSources hQ (LMLExplore.mem_simplex_iff.1 hw).1,
    ← EReal.coe_ennreal_biSup (LMLExplore.simplex_nonempty _), iSup_simplex_min_ofReal_mul]

/-- **The rate of the designs is below the entropy constant** [EVR26, Note 41, Example 6′]. If `Q`
is a probability measure on `ℕ` that charges every point and `R₁ ≠ R₂` are probability measures on
`ℕ`, the rate of the designs of the instance `μ = (Q, R₁)` against
`Λ = {(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}` is smaller than the entropy constant `⨆ w ∈ Δ, Ψ_w(μ)`: the
entropy bound `designRate_le_iSup_weightedKLInf` is strict. -/
theorem designRate_closedNullTwoSources_lt_iSup_weightedKLInf [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂] (hQ : ∀ x, Q {x} ≠ 0) (hR : R₁ ≠ R₂) :
    designRate ![Q, R₁] (closedNullTwoSources Q R₁ R₂) <
      ((⨆ w ∈ LMLExplore.simplex (Fin 2), weightedKLInf ![Q, R₁] (closedNullTwoSources Q R₁ R₂)
        (fun a ↦ (w a).toNNReal) : ℝ≥0∞) : EReal) := by
  rw [designRate_closedNullTwoSources hQ, iSup_weightedKLInf_closedNullTwoSources hQ,
    EReal.coe_ennreal_lt_coe_ennreal_iff]
  rw [ENNReal.inv_lt_iff_inv_lt, add_comm]
  exact ENNReal.lt_add_right (ENNReal.inv_ne_top.2 (klDiv_eq_zero_iff.not.2 hR)) (by simp)

/-! ### One source -/

section OneSource

variable {α : Type*} [Unique α]

/-- **The rate of the designs of one source** [EVR26, Note 41, Example 6]. If `Q` is a probability
measure on `ℕ` that charges every point, the rate of the designs of the instance with one source of
law `Q` against the instances of laws `P_j`, `j : ℕ`, is `log 2`. -/
theorem designRate_cond_dirac_mixtures [IsProbabilityMeasure Q] (hQ : ∀ x, Q {x} ≠ 0) :
    designRate (fun _ : α ↦ Q) (range fun (j : ℕ) (_ : α) ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) = (Real.log 2 : ℝ) := by
  have hQc (j : ℕ) : Q {j}ᶜ ≠ 0 := fun h ↦ hQ (j + 1) (measure_mono_null (by simp) h)
  rw [designRate_unique, ← range_comp]
  · exact bipolarRate_cond_dirac_mixtures hQ
  · rintro _ ⟨j, rfl⟩ a
    have := isProbabilityMeasure_cond_dirac_mixture (hQc j)
    exact prob_le_one

/-- **The entropy constant of one source** [EVR26, Note 41, Example 6]. If `Q` charges every point,
the entropy constant of the instance with one source of law `Q` against the instances of laws `P_j`,
`j : ℕ`, is infinite. -/
theorem iSup_weightedKLInf_cond_dirac_mixtures (hQ : ∀ x, Q {x} ≠ 0) :
    ⨆ w ∈ LMLExplore.simplex α, weightedKLInf (fun _ : α ↦ Q) (range fun (j : ℕ) (_ : α) ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1))
        (fun a ↦ (w a).toNNReal) = ⊤ := by
  refine eq_top_iff.2 (le_iSup₂_of_le (fun _ ↦ 1) (LMLExplore.mem_simplex_iff.2 ?_) ?_)
  · simp
  · rw [weightedKLInf_def, iInf_range]
    simp [klDiv_of_not_ac (not_absolutelyContinuous_cond_dirac_mixture (hQ _))]

end OneSource

/-! ### The Bernoulli laws `Ber(1/2)` and `Ber(1/5)` -/

/-- The binary relative entropy `kl(1/2, 1/5)` is `log (5/4)`. -/
private lemma klBer_inv_two_inv_five :
    LMLExplore.klBer 2⁻¹ 5⁻¹ = ENNReal.ofReal (Real.log (5 / 4)) := by
  rw [LMLExplore.klBer_eq_ofReal_klBerReal (by norm_num) (by norm_num)
    (LMLExplore.klBer_ne_top (by norm_num)), klBerReal_apply]
  congr 1
  -- `kl(1/2, 1/5) = (log (5/2) + log (5/8)) / 2 = log (5/4)`
  have h1 : (2⁻¹ / 5⁻¹ : ℝ) = 5 / 2 := by norm_num
  have h2 : ((1 - 2⁻¹) / (1 - 5⁻¹) : ℝ) = 5 / 8 := by norm_num
  have h : Real.log (5 / 2) + Real.log (5 / 8) = 2 * Real.log (5 / 4) := by
    rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h1, h2]
  linarith

/-- **The entropy constant with a Bernoulli source** [EVR26, Note 41, Example 6′]. If `Q` is a
σ-finite measure on `ℕ` that charges every point, the entropy constant of the instance
`μ = (Q, Ber(1/2))` against `Λ = {(Q, Ber(1/5))} ∪ {(P_j, Ber(1/2)) | j : ℕ}`, with the Bernoulli
laws on `{1, 0} ⊆ ℕ`, is `kl(1/2, 1/5) = log (5/4)`. -/
theorem iSup_weightedKLInf_closedNullTwoSources_bernoulli [SigmaFinite Q]
    (hQ : ∀ x, Q {x} ≠ 0) :
    ⨆ w ∈ LMLExplore.simplex (Fin 2),
      weightedKLInf ![Q, Ber((1 : ℕ), 0, ⟨2⁻¹, by norm_num, by norm_num⟩)]
        (closedNullTwoSources Q Ber((1 : ℕ), 0, ⟨2⁻¹, by norm_num, by norm_num⟩)
          Ber((1 : ℕ), 0, ⟨5⁻¹, by norm_num, by norm_num⟩)) (fun a ↦ (w a).toNNReal) =
      ENNReal.ofReal (Real.log (5 / 4)) := by
  rw [iSup_weightedKLInf_closedNullTwoSources hQ, LMLExplore.klDiv_bernoulliMeasure one_ne_zero,
    klBer_inv_two_inv_five]

/-- **The rate of the designs with a Bernoulli source** [EVR26, Note 41, Example 6′]. If `Q` is a
probability measure on `ℕ` that charges every point, the rate of the designs of the instance
`μ = (Q, Ber(1/2))` against `Λ = {(Q, Ber(1/5))} ∪ {(P_j, Ber(1/2)) | j : ℕ}`, with the Bernoulli
laws on `{1, 0} ⊆ ℕ`, is `(1 / log 2 + 1 / log (5/4))⁻¹`. -/
theorem designRate_closedNullTwoSources_bernoulli [IsProbabilityMeasure Q]
    (hQ : ∀ x, Q {x} ≠ 0) :
    designRate ![Q, Ber((1 : ℕ), 0, ⟨2⁻¹, by norm_num, by norm_num⟩)]
        (closedNullTwoSources Q Ber((1 : ℕ), 0, ⟨2⁻¹, by norm_num, by norm_num⟩)
          Ber((1 : ℕ), 0, ⟨5⁻¹, by norm_num, by norm_num⟩)) =
      (((Real.log 2)⁻¹ + (Real.log (5 / 4))⁻¹)⁻¹ : ℝ) := by
  have h1 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have h : ((ENNReal.ofReal (Real.log 2))⁻¹ + (ENNReal.ofReal (Real.log (5 / 4)))⁻¹)⁻¹ =
      ENNReal.ofReal ((Real.log 2)⁻¹ + (Real.log (5 / 4))⁻¹)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [designRate_closedNullTwoSources hQ, LMLExplore.klDiv_bernoulliMeasure one_ne_zero,
    klBer_inv_two_inv_five, h]
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]

end ProbabilityTheory
