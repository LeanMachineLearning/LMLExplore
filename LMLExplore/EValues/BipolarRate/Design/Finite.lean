/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
import LMLExplore.EValues.BipolarRate.Design.Saturation.Attainment
import LMLExplore.EValues.BipolarRate.Finite
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence

/-!
# The rate and the growth of the designs on a finite alphabet

Finitely many sources `a : α` produce observations in a common measurable space `𝓧`, an instance
is a family `μ : α → Measure 𝓧` of probability measures, and `Λ` is a set of such instances. The
rate `D* = designRate μ Λ` of the designs is the best expected logarithm per observation of an
e-variable of the table of a design (`ProbabilityTheory.designRate`). It is at most the entropy
constant

  `v(μ, Λ) = ⨆ w ∈ Δ, ⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)`

over the probability vectors `w` (`ProbabilityTheory.designRate_le_iSup_weightedKLInf`),
which is the inverse `1 / T*` of the characteristic time of [GK16] when `Λ` is the set of the
alternatives to the single correct answer of a model of an identification task
(`LMLExplore.Identification.IdentTask.designRate_eq_inv_charTime_of_finite`). On a finite
alphabet the two constants are equal [DS26, Proposition 6.14], and the growth
`designGrowth μ Λ x` of the designs proportional to `x : α → ℝ≥0` is the entropy bound
`Ψ_x(μ) = ⨅ ν ∈ Λ, ∑ a, x a * klDiv (μ a) (ν a)` (`ProbabilityTheory.weightedKLInf`)
[EVR26, Note 41, Section 6].

Both equalities are the case of a finite alphabet of the attainment of the growth on every
measurable space (`ProbabilityTheory.exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le`):
there is a family `S` of measures of mass at most one with
`∑ a, x a * klIntegral (μ a) (S a) ≤ designGrowth μ Λ x` whose laws are below limits of the laws of
members of `Λ` along one ultrafilter. When the σ-algebra is finite, for every `c < 1` some `ν ∈ Λ`
then satisfies `c • S a ≤ ν a` for every source `a`, and the factor `c` costs only `log c⁻¹` in the
relative entropies. So `Ψ_x(μ)` is at most the growth. The rate is at least the growth of the
designs proportional to every probability vector
(`ProbabilityTheory.designGrowth_toNNReal_le_designRate`).

The table of a design `r` lives on a finite alphabet, where the bipolar rate is the infimum of the
relative entropies to the members of the null (`ProbabilityTheory.bipolarRate_eq_klInf_of_finite`),
so by the tensorization of the relative entropy (`ProbabilityTheory.klDiv_designLaw`) its bipolar
rate is `⨅ ν ∈ Λ, ∑ a, r a * klDiv (μ a) (ν a)`.

## Main statements

* `ProbabilityTheory.bipolarRate_designLaw_eq_iInf_sum_mul_klDiv_of_finite`: on a finite
  alphabet, the bipolar rate of the tables of a design `r` is
  `⨅ ν ∈ Λ, ∑ a, r a * klDiv (μ a) (ν a)`.
* `ProbabilityTheory.designGrowth_eq_weightedKLInf_of_finite_measurableSet`,
  `ProbabilityTheory.designGrowth_eq_weightedKLInf_of_finite`: with finitely many measurable sets,
  in particular on a finite alphabet, the growth of the designs proportional to `x` is the entropy
  bound.
* `ProbabilityTheory.designRate_eq_iSup_weightedKLInf_of_finite_measurableSet`,
  `ProbabilityTheory.designRate_eq_iSup_weightedKLInf_of_finite`: with finitely many measurable
  sets, in particular on a finite alphabet, the rate of the designs is the entropy constant.

## Implementation notes

The statements on a finite alphabet are adapted from
`EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 41, *The lower bound at the bipolar rate, with several arms*.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [Fintype α] {m𝓧 : MeasurableSpace 𝓧} {Λ : Set (α → Measure 𝓧)}

/-- **The bipolar rate of the tables of a design on a finite alphabet.** On a finite type, with
any σ-algebra, the bipolar rate of the tables of the design `r` against the tables of the
instances of `Λ` is `⨅ ν ∈ Λ, ∑ a, r a * klDiv (μ a) (ν a)`, with `0 * ∞ = 0`
[DS26, Proposition 6.14]. -/
theorem bipolarRate_designLaw_eq_iInf_sum_mul_klDiv_of_finite [Finite 𝓧] (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (r : α → ℕ) :
    bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) =
      ((⨅ ν ∈ Λ, ∑ a, (r a : ℝ≥0∞) * klDiv (μ a) (ν a) : ℝ≥0∞) : EReal) := by
  have hS : ∀ P ∈ (fun ν ↦ designLaw ν r) '' Λ, IsProbabilityMeasure P := by
    rintro _ ⟨ν, hν, rfl⟩
    have := hΛ ν hν
    infer_instance
  rw [bipolarRate_eq_klInf_of_finite _ _ (fun P hP ↦ (hS P hP).measure_univ.le),
    klInf_eq_coe_iInf_klDiv fun P hP ↦ by have := hS P hP; simp, iInf_image]
  congr 1
  refine iInf_congr fun ν ↦ iInf_congr fun hν ↦ ?_
  have := hΛ ν hν
  exact klDiv_designLaw μ ν r

/-- **The growth of the designs on a finite σ-algebra is the entropy bound.** On a space with
finitely many measurable sets, the growth of the designs proportional to `x : α → ℝ≥0` is
`designGrowth μ Λ x = Ψ_x(μ) = ⨅ ν ∈ Λ, ∑ a, x a * klDiv (μ a) (ν a)`, with `0 * ∞ = 0`
[DS26, Proposition 6.14]. -/
theorem designGrowth_eq_weightedKLInf_of_finite_measurableSet
    (h𝓧 : {s : Set 𝓧 | MeasurableSet s}.Finite) (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (x : α → ℝ≥0) :
    designGrowth μ Λ x = (weightedKLInf μ Λ x : EReal) := by
  refine le_antisymm (designGrowth_le_weightedKLInf hΛ x) ?_
  by_cases hx : designGrowth μ Λ x = ⊤
  · exact le_top.trans_eq hx.symm
  obtain ⟨𝓥, S, h𝓥, hS1, hSn, hS⟩ :=
    exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le μ
      (fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) hx
  refine (weightedKLInf_le_sum_mul_klIntegral_of_forall_exists_smul_le hΛ hS1
    (fun c hc ↦ ?_) x).trans hS
  have (a : α) : IsFiniteMeasure (S a) := ⟨(hS1 a).trans_lt ENNReal.one_lt_top⟩
  -- `S a` is below the limit of the `ν a` on each of the finitely many measurable sets
  have h : ∀ᶠ ν in (𝓥 : Filter (α → Measure 𝓧)), ∀ a, c • S a ≤ ν a :=
    eventually_all.2 fun a ↦ eventually_smul_le_of_measure_le_liminf h𝓧 (fun B hB ↦
      (le_ultrafilterContent_of_designLaw_le hSn a hB).trans_eq
        (tendsto_ultrafilterContent 𝓥 _ B).liminf_eq.symm) hc
  exact (h.and h𝓥).exists.imp fun ν hν ↦ hν.symm

/-- **The rate of the designs on a finite σ-algebra is the entropy constant.** On a space with
finitely many measurable sets, the rate of the designs of an instance `μ` against any set `Λ` of
instances is `⨆ w ∈ Δ, Ψ_w(μ) = ⨆ w ∈ Δ, ⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)` over the
probability vectors `w`, with `0 * ∞ = 0` [DS26, Proposition 6.14]. -/
theorem designRate_eq_iSup_weightedKLInf_of_finite_measurableSet
    (h𝓧 : {s : Set 𝓧 | MeasurableSet s}.Finite) (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) :
    designRate μ Λ = ((⨆ w ∈ LMLExplore.simplex α,
      weightedKLInf μ Λ (fun a ↦ (w a).toNNReal) : ℝ≥0∞) : EReal) := by
  refine le_antisymm (designRate_le_iSup_weightedKLInf hΛ) ?_
  rw [← EReal.coe_toENNReal (designRate_nonneg μ Λ), EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup₂_le fun w hw ↦ ?_
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal (designRate_nonneg μ Λ),
    ← designGrowth_eq_weightedKLInf_of_finite_measurableSet h𝓧 μ hΛ]
  exact designGrowth_toNNReal_le_designRate hw
/-- **The growth of the designs on a finite alphabet is the entropy bound.** On a finite type,
with any σ-algebra, the growth of the designs proportional to `x : α → ℝ≥0` is
`designGrowth μ Λ x = Ψ_x(μ) = ⨅ ν ∈ Λ, ∑ a, x a * klDiv (μ a) (ν a)`, with `0 * ∞ = 0`
[DS26, Proposition 6.14]. -/
theorem designGrowth_eq_weightedKLInf_of_finite [Finite 𝓧] (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (x : α → ℝ≥0) :
    designGrowth μ Λ x = (weightedKLInf μ Λ x : EReal) :=
  designGrowth_eq_weightedKLInf_of_finite_measurableSet (Set.toFinite _) μ hΛ x

/-- **The rate of the designs on a finite alphabet is the entropy constant.** On a finite type,
with any σ-algebra, the rate of the designs of an instance `μ` against any set `Λ` of instances is
`⨆ w ∈ Δ, Ψ_w(μ) = ⨆ w ∈ Δ, ⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)` over the probability
vectors `w`, with `0 * ∞ = 0` [DS26, Proposition 6.14]. With `Λ` the alternatives to the
single correct answer of a model of an identification task, this is `D* = 1 / T*` [GK16]
(`LMLExplore.Identification.IdentTask.designRate_eq_inv_charTime_of_finite`). -/
theorem designRate_eq_iSup_weightedKLInf_of_finite [Finite 𝓧] (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) :
    designRate μ Λ = ((⨆ w ∈ LMLExplore.simplex α,
      weightedKLInf μ Λ (fun a ↦ (w a).toNNReal) : ℝ≥0∞) : EReal) :=
  designRate_eq_iSup_weightedKLInf_of_finite_measurableSet (Set.toFinite _) μ hΛ

end ProbabilityTheory
