/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
import LMLExplore.EValues.BipolarRate.Finite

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

Both equalities come from the bipolar rates of the tables of the designs. The table of a design
`r` lives on a finite alphabet, where the bipolar rate is the smallest relative entropy to the
null (`ProbabilityTheory.bipolarRate_eq_klInf_of_finite`), so by the tensorization of the
relative entropy (`ProbabilityTheory.klDiv_designLaw`) its bipolar rate is
`⨅ ν ∈ Λ, ∑ a, r a * klDiv (μ a) (ν a)`. Whenever the bipolar rates of the tables of the designs
`r ≠ 0` are `⨅ s ∈ S, ∑ a, r a * k s a` for a family of costs `k s : α → ℝ≥0∞`, the rate of the
designs is `⨆ w ∈ Δ, ⨅ s ∈ S, ∑ a, w a * k s a` [EVR26, Note 41, Section 5]
(`ProbabilityTheory.designRate_eq_iSup_iInf_of_bipolarRate_designLaw_eq`). Whenever the bipolar
rates of the tables of the designs `⌈q x⌉` proportional to `x` are at least `q L` for every large
`q`, the growth of the designs proportional to `x` is at least `L`
(`ProbabilityTheory.le_designGrowth_of_eventually_mul_le_bipolarRate_designLaw`).

## Main statements

* `ProbabilityTheory.bipolarRate_designLaw_eq_iInf_sum_mul_klDiv_of_finite`: on a finite
  alphabet, the bipolar rate of the tables of a design `r` is
  `⨅ ν ∈ Λ, ∑ a, r a * klDiv (μ a) (ν a)`.
* `ProbabilityTheory.designRate_eq_iSup_weightedKLInf_of_finite`: on a finite alphabet, the
  rate of the designs is the entropy constant.
* `ProbabilityTheory.designGrowth_eq_weightedKLInf_of_finite`: on a finite alphabet, the
  growth of the designs proportional to `x` is the entropy bound.

## Implementation notes

The lower bound on the growth takes the designs `⌈q x⌉` on the support of `x`. Since the bound
`⨅ ν ∈ Λ, ∑ a, x a * klDiv (μ a) (ν a)` is monotone and positively homogeneous in `x`
(`ProbabilityTheory.mul_weightedKLInf_le_of_forall_mul_le`), no concavity or continuity of the
bound in `x` is used. The statements and proofs are adapted from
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
  rw [bipolarRate_eq_klInf_of_finite _ _ hS,
    klInf_eq_coe_iInf_klDiv fun P hP ↦ by have := hS P hP; simp, iInf_image]
  congr 1
  refine iInf_congr fun ν ↦ iInf_congr fun hν ↦ ?_
  have := hΛ ν hν
  exact klDiv_designLaw μ ν r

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
  (designRate_eq_iSup_iInf_of_bipolarRate_designLaw_eq μ
    (fun ν hν a ↦ have := hΛ ν hν a; inferInstance) fun r _ ↦
    bipolarRate_designLaw_eq_iInf_sum_mul_klDiv_of_finite μ hΛ r).trans
      (by simp only [weightedKLInf_def, ENNReal.ofNNReal_toNNReal])

/-- **The growth of the designs on a finite alphabet is the entropy bound.** On a finite type,
with any σ-algebra, the growth of the designs proportional to `x : α → ℝ≥0` is
`designGrowth μ Λ x = Ψ_x(μ) = ⨅ ν ∈ Λ, ∑ a, x a * klDiv (μ a) (ν a)`, with `0 * ∞ = 0`
[DS26, Proposition 6.14]. -/
theorem designGrowth_eq_weightedKLInf_of_finite [Finite 𝓧] (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (x : α → ℝ≥0) :
    designGrowth μ Λ x = (weightedKLInf μ Λ x : EReal) := by
  refine le_antisymm (designGrowth_le_weightedKLInf hΛ x)
    (le_designGrowth_of_eventually_mul_le_bipolarRate_designLaw hΛ (.of_forall fun q ↦ ?_))
  rw [bipolarRate_designLaw_eq_iInf_sum_mul_klDiv_of_finite μ hΛ,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  -- the bound is monotone and positively homogeneous in the proportions
  simpa only [weightedKLInf_def, ENNReal.coe_natCast] using
    mul_weightedKLInf_le_of_forall_mul_le (κ := μ) (Λ := Λ) (t := q) (x := x)
      (y := fun a ↦ (proportionalDesign x 0 q a : ℝ≥0)) fun a ↦ by
        exact_mod_cast mul_le_proportionalDesign x 0 q a

end ProbabilityTheory
