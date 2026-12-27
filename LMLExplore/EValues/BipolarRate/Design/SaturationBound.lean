/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.EValues.BipolarRate.Design.Saturation
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.Data.EReal.Operations
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import Mathlib.Data.EReal.BigOperators

/-!
# Relative entropies to the design saturation bound the rates

Finitely many sources `a : α` produce observations, `μ` is an instance of probability measures
`μ a`, and `Λ` is a set of instances of measures of mass at most one. For a member `S` of the design
saturation of `Λ`, an e-variable of the table of a design `n ≠ 0` for `Λ` is one for the law of this
table under `S`. So its expected logarithm under `μ` is at most the relative entropy between the two
laws of the table, which is `∑ a, n a * klIntegral (μ a) (S a)`. The same bound holds for the growth
of the designs proportional to a vector `x`, for the bipolar rate of the tables of a design and for
the rate of the designs:
`designRate μ Λ ≤ ⨆ w ∈ Δ, ⨅ S ∈ designSaturation Λ, ∑ a, w a * klIntegral (μ a) (S a)`.

These are the easy halves of the formulas for the growth and for the rate of the designs
[EVR26, Note 58, Lemma 0]. They are at least as good as the bounds by the relative entropies to the
instances of `Λ` (`ProbabilityTheory.designRate_le_iSup_weightedKLInf`), since the design saturation
contains `Λ`. The rate of the designs is zero exactly when `μ` is in the design saturation: this is
the extension to several sources of
`ProbabilityTheory.bipolarRate_eq_zero_iff_mem_iidSaturation`.

## Main statements

* `ProbabilityTheory.designValue_le_sum_mul_klIntegral_of_mem_designSaturation`: the bound on the
  value of a design.
* `ProbabilityTheory.designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation`: the bound on the
  growth of the designs proportional to a vector.
* `ProbabilityTheory.bipolarRate_designLaw_le_sum_mul_klIntegral_of_mem_designSaturation`: the bound
  on the bipolar rate of the tables of a design.
* `ProbabilityTheory.designRate_le_iSup_iInf_designSaturation`: the bound on the rate of the
  designs.
* `ProbabilityTheory.designRate_eq_zero_iff_mem_designSaturation`: the rate of the designs of `μ` is
  zero exactly when `μ` is in the design saturation.

## Implementation notes

The bounds are adapted from `EValuesResearch/Results/SingleLetterRate/Lemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the instances are families of probability
measures.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 1.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [Fintype α] {m𝓧 : MeasurableSpace 𝓧} {Λ : Set (α → Measure 𝓧)}
  {S : α → Measure 𝓧}

/-- **The value of a design is at most the relative entropy to a member of the design saturation**
[EVR26, Note 58, Lemma 0]. For an instance `μ` of probability measures and a set `Λ` of instances of
measures of mass at most one, the value of a design `n ≠ 0` is at most
`∑ a, n a * klIntegral (μ a) (S a)` for every member `S` of the design saturation of `Λ`. -/
theorem designValue_le_sum_mul_klIntegral_of_mem_designSaturation (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1)
    (hS : S ∈ designSaturation Λ) {n : α → ℕ} (hn : n ≠ 0) :
    designValue μ Λ n ≤ ∑ a, (n a : EReal) * klIntegral (μ a) (S a) := by
  obtain ⟨_, hSn⟩ := mem_designSaturation_iff.1 hS
  have hS1 (a : α) : S a univ ≤ 1 :=
    measure_univ_le_one_of_mem_designSaturation (fun ν hν ↦ hΛ ν hν a) hS
  rw [← klIntegral_designLaw, ← maxEPower_singleton (designLaw_univ_le_one hS1 n), designValue_def,
    ← maxEPower_effectiveSet]
  exact maxEPower_anti (singleton_subset_iff.2 (hSn n hn))

/-- The relative entropies to the components of a member of the design saturation, for instances of
measures of mass at most one, are the values in `EReal` of their images in `ℝ≥0∞`. -/
private lemma coe_sum_mul_toENNReal_klIntegral (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1)
    (hS : S ∈ designSaturation Λ) (x : α → ℝ≥0∞) :
    ((∑ a, x a * (klIntegral (μ a) (S a)).toENNReal : ℝ≥0∞) : EReal) =
      ∑ a, (x a : EReal) * klIntegral (μ a) (S a) := by
  rw [EReal.coe_ennreal_finsetSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal
    (klIntegral_nonneg_of_mem_designSaturation (fun ν hν ↦ hΛ ν hν a) hS (μ a))]

/-- **The growth of the designs is at most the relative entropy to a member of the design
saturation** [EVR26, Note 58, Lemma 0]. For an instance `μ` of probability measures and a nonempty
set `Λ` of instances of measures of mass at most one, the growth of the designs proportional to `x`
is at most `∑ a, x a * klIntegral (μ a) (S a)` for every member `S` of the design saturation of `Λ`,
with `0 * ⊤ = 0`. -/
theorem designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1) (hne : Λ.Nonempty)
    (hS : S ∈ designSaturation Λ) (x : α → ℝ≥0) :
    designGrowth μ Λ x ≤ ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (S a) := by
  refine (designGrowth_le_sum_mul_of_forall_designValue_le
    (w := fun a ↦ (klIntegral (μ a) (S a)).toENNReal) (fun n ↦ ?_) x).trans_eq
      (coe_sum_mul_toENNReal_klIntegral μ hΛ hS fun a ↦ x a)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [designValue_zero μ hne]
  · rw [coe_sum_mul_toENNReal_klIntegral μ hΛ hS]
    exact_mod_cast designValue_le_sum_mul_klIntegral_of_mem_designSaturation μ hΛ hS hn

/-- **The bipolar rate of the tables of a design is at most the relative entropy to a member of the
design saturation** [EVR26, Note 58, Lemma 0]. For an instance `μ` and a set `Λ` of instances, of
probability measures, the bipolar rate of the tables of a design `r ≠ 0` is at most
`∑ a, r a * klIntegral (μ a) (S a)` for every member `S` of the design saturation of `Λ`. -/
theorem bipolarRate_designLaw_le_sum_mul_klIntegral_of_mem_designSaturation (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (hS : S ∈ designSaturation Λ) {r : α → ℕ} (hr : r ≠ 0) :
    bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) ≤
      ∑ a, (r a : EReal) * klIntegral (μ a) (S a) := by
  have hΛ1 : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1 := fun ν hν a ↦ (hΛ ν hν a).measure_univ.le
  refine bipolarRate_le_iff.2 fun m hm ↦ ?_
  -- `m` tables of the design `r` are the table of the design `m • r`
  rw [maxLogGrowth_designLaw μ hΛ r m, EReal.mul_sum_of_nonneg fun a _ ↦ mul_nonneg (by positivity)
    (klIntegral_nonneg_of_mem_designSaturation (fun ν hν ↦ hΛ1 ν hν a) hS (μ a))]
  refine (designValue_le_sum_mul_klIntegral_of_mem_designSaturation μ hΛ1 hS
    (smul_ne_zero hm hr)).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, EReal.natCast_mul, mul_assoc]

/-- **The rate of the designs is at most the value of the game against the design saturation**
[EVR26, Note 58]. For an instance `μ` of probability measures and a set `Λ` of instances of measures
of mass at most one, the rate of the designs is at most
`⨆ w ∈ Δ, ⨅ S ∈ designSaturation Λ, ∑ a, w a * klIntegral (μ a) (S a)`, over the probability vectors
`w`, with `0 * ⊤ = 0`. There is at least one source: with none, the supremum over the empty simplex
is `⊥`, while the rate of the designs is `0`. -/
theorem designRate_le_iSup_iInf_designSaturation [Nonempty α] (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1) :
    designRate μ Λ ≤ ⨆ w ∈ LMLExplore.simplex α, ⨅ S ∈ designSaturation Λ,
      ∑ a, (w a : EReal) * klIntegral (μ a) (S a) := by
  -- the weighted relative entropies, as values in `EReal` of numbers in `ℝ≥0∞`
  have hcoe (x : α → ℝ≥0∞) : ((⨅ S ∈ designSaturation Λ,
      ∑ a, x a * (klIntegral (μ a) (S a)).toENNReal : ℝ≥0∞) : EReal) =
        ⨅ S ∈ designSaturation Λ, ∑ a, (x a : EReal) * klIntegral (μ a) (S a) := by
    simp_rw [EReal.coe_ennreal_iInf]
    exact iInf_congr fun S ↦ iInf_congr fun hS ↦ coe_sum_mul_toENNReal_klIntegral μ hΛ hS x
  refine (designRate_le_iSup_iInf_of_forall_designValue_le (S := designSaturation Λ)
    (k := fun S a ↦ (klIntegral (μ a) (S a)).toENNReal) fun n hn ↦ ?_).trans_eq ?_
  · rw [hcoe]
    refine le_iInf₂ fun S hS ↦ ?_
    exact_mod_cast designValue_le_sum_mul_klIntegral_of_mem_designSaturation μ hΛ hS hn
  · rw [EReal.coe_ennreal_biSup (LMLExplore.simplex_nonempty α)]
    refine iSup_congr fun w ↦ iSup_congr fun hw ↦ (hcoe _).trans ?_
    simp_rw [EReal.coe_ennreal_ofReal, max_eq_left ((LMLExplore.mem_simplex_iff.1 hw).1 _)]

/-- **The rate of the designs is zero exactly on the design saturation.** For an instance `μ` of
probability measures and a set `Λ` of instances of measures of mass at most one, the rate of the
designs is `0` exactly when `μ` is in the design saturation of `Λ`, that is, when no e-variable of
the table of any design `n ≠ 0` has expectation larger than one under `μ`. -/
theorem designRate_eq_zero_iff_mem_designSaturation (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1) :
    designRate μ Λ = 0 ↔ μ ∈ designSaturation Λ := by
  -- the value of a design is the largest e-power of its table, which is zero on the effective null
  have h (n : α → ℕ) : designValue μ Λ n = 0 ↔
      designLaw μ n ∈ effectiveSet ((fun ν ↦ designLaw ν n) '' Λ) := by
    rw [designValue_def]
    exact maxEPower_eq_zero_iff_mem_effectiveSet
      (forall_mem_image.2 fun ν hν ↦ designLaw_univ_le_one (hΛ ν hν) n)
  rw [mem_designSaturation_iff_of_measure_univ_le_one hΛ]
  refine ⟨fun h0 n hn ↦ (h n).1 (le_antisymm ?_ (designValue_nonneg μ hΛ n)), fun hμ ↦
    le_antisymm ((designRate_le_iff le_rfl).2 fun n hn ↦ ?_) (designRate_nonneg μ Λ)⟩
  · simpa [h0] using designValue_le_mul_designRate μ Λ hn
  · rw [(h n).2 (hμ n hn), mul_zero]

end ProbabilityTheory
