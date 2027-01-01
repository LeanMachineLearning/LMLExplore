/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import LMLExplore.InformationTheory.KullbackLeibler.UniformSemicontinuity
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.KullbackLeibler
import LMLExplore.Probability.LargeDeviations.EmpiricalAverage

/-!
# Laws with uniform exponents

Events of `n` independent observations whose probability under a law `μ` tends to `1` have
probability at least about `exp (-n KL(μ, P))` under another law `P`. The law `μ` has *uniform
exponents* relative to a set `S` of laws if, up to `ε > 0`, one sequence of events reaches this
exponent for all the laws `P ∈ S` at once, from a number of observations that does not depend on
`P`: the events have probability tending to `1` under `μ`, and at most
`exp (-n ((1 - ε) KL(μ, P) - ε))`
under every `P ∈ S`, for all large `n`. For each arm of a bandit model, relative to the laws of the
same arm in the other models, this is the condition under which [EVR26, Note 59, Section 6]
expresses the rates of identification with relative entropies.

The events of this file are neighborhoods of `μ` defined by means: the empirical means of finitely
many functions are close to their means under `μ`. They have probability tending to `1` under `μ` by
the law of large numbers. By the non-asymptotic Sanov bound, their exponent under `P` is at least
the infimum of `KL(R, P)` over the laws `R` that give close means to the functions, so it is enough
that the relative entropy `KL(·, P)` is lower semicontinuous at `μ` for these neighborhoods,
uniformly in `P ∈ S`. This holds, for all the laws `P`, if there are finitely many measurable sets,
and in one-parameter exponential families.

## Main definitions

* `ProbabilityTheory.HasUniformExponents μ S`: the law `μ` has uniform exponents relative to `S`.

## Main statements

* `ProbabilityTheory.hasUniformExponents_of_forall_mul_klDiv_le`: uniform exponents from the uniform
  semicontinuity of the relative entropy with respect to the means of finitely many functions.
* `ProbabilityTheory.hasUniformExponents_of_finite_measurableSet`,
  `ProbabilityTheory.hasUniformExponents_of_finite`: on a finite alphabet, every law has uniform
  exponents relative to every set of laws.
* `ProbabilityTheory.hasUniformExponents_expFamily`: in a one-parameter exponential family, the
  members with a natural parameter in the interior have uniform exponents relative to the family.

## Implementation notes

The exponent is an extended real, since `KL(μ, P)` may be infinite: the bound is then `0` for
`ε < 1` and `n ≠ 0`.

The results are adapted from `EValuesResearch/Results/SeveralAnswers/UniformExponents.lean` and
`EValuesResearch/ForLMLExplore/Probability/LargeDeviations/MeanNeighborhood.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the definition is about the arms of an
identification task, and the natural parameters are in the interior.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 6 and Lemma 14.
-/

public section

open MeasureTheory InformationTheory Filter TauCeti
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {μ : Measure 𝓧} {S S' : Set (Measure 𝓧)}

/-- A law `μ` has *uniform exponents* relative to a set `S` of laws if for every `ε > 0` there are
events `E n` of `n` independent observations whose probability under `μ` tends to `1` and whose
probability under every `P ∈ S` is at most `exp (-n ((1 - ε) KL(μ, P) - ε))`, for all `n` larger
than an integer that does not depend on `P`. -/
def HasUniformExponents (μ : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ E : (n : ℕ) → Set (Fin n → 𝓧), (∀ n, MeasurableSet (E n)) ∧
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ) (E n)) atTop (𝓝 1) ∧
    ∀ᶠ n : ℕ in atTop, ∀ P ∈ S, (Measure.pi fun _ : Fin n ↦ P) (E n) ≤
      EReal.exp (-(n * ((ENNReal.ofReal (1 - ε) * klDiv μ P : ℝ≥0∞) - ε)))

lemma hasUniformExponents_iff :
    HasUniformExponents μ S ↔ ∀ ε : ℝ, 0 < ε → ∃ E : (n : ℕ) → Set (Fin n → 𝓧),
      (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ) (E n)) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ P ∈ S, (Measure.pi fun _ : Fin n ↦ P) (E n) ≤
        EReal.exp (-(n * ((ENNReal.ofReal (1 - ε) * klDiv μ P : ℝ≥0∞) - ε))) :=
  (Iff.rfl)

/-- A law with uniform exponents relative to a set of laws has uniform exponents relative to its
subsets. -/
lemma HasUniformExponents.mono (h : HasUniformExponents μ S) (hS : S' ⊆ S) :
    HasUniformExponents μ S' := fun ε hε ↦ by
  obtain ⟨E, hE, hμ, hP⟩ := h ε hε
  exact ⟨E, hE, hμ, hP.mono fun n hn P hPS ↦ hn P (hS hPS)⟩

/-- **Uniform exponents from uniform semicontinuity.** Let `f i` be finitely many measurable and
`μ`-integrable functions. Suppose that for every `ε > 0` there is `r > 0` such that
`(1 - ε) KL(μ, P) ≤ KL(R, P) + ε` for all `P ∈ S` and all the laws `R` that integrate the `f i`,
with means within `r` of the ones under `μ`. Then `μ` has uniform exponents relative to `S`. -/
theorem hasUniformExponents_of_forall_mul_klDiv_le [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {ι : Type*} [Finite ι] {f : ι → 𝓧 → ℝ}
    (hf : ∀ i, Measurable (f i)) (hfμ : ∀ i, Integrable (f i) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ P ∈ S, ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      (∀ i, Integrable (f i) R ∧ |∫ x, f i x ∂R - ∫ x, f i x ∂μ| ≤ r) →
        ENNReal.ofReal (1 - ε) * klDiv μ P ≤ klDiv R P + ENNReal.ofReal ε) :
    HasUniformExponents μ S := by
  intro ε hε
  obtain ⟨r, hr, h⟩ := h ε hε
  refine ⟨fun n ↦ {x | ∀ i, |(∑ j, f i (x j)) / n - ∫ x, f i x ∂μ| ≤ r},
    measurableSet_setOf_forall_abs_sum_div_sub_le hf _ r,
    tendsto_measure_pi_forall_abs_sum_div_sub_le hf hfμ fun i ↦ by simpa using hr,
    .of_forall fun n P hP ↦ ?_⟩
  have := hS P hP
  refine measure_pi_forall_abs_sum_div_sub_le_le_exp hf (fun R hR hRf ↦ ?_) n
  have hle := EReal.coe_ennreal_le_coe_ennreal_iff.2 (h P hP R hR hRf)
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hε.le] at hle
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ε)) (.inl (EReal.coe_ne_top ε))).2 hle

/-- **Uniform exponents on a space with finitely many measurable sets**
[EVR26, Note 59, Lemma 14, item 2]. If the σ-algebra is finite, every probability measure has
uniform exponents relative to every set of probability measures. The relative entropies may be
infinite. -/
theorem hasUniformExponents_of_finite_measurableSet (h𝓧 : {s : Set 𝓧 | MeasurableSet s}.Finite)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    HasUniformExponents μ S := by
  have := h𝓧.to_subtype
  -- the functions are the indicators of the measurable sets
  refine hasUniformExponents_of_forall_mul_klDiv_le hS
    (f := fun s : {s : Set 𝓧 | MeasurableSet s} ↦ (s : Set 𝓧).indicator 1)
    (fun s ↦ measurable_one.indicator s.prop) (fun s ↦ (integrable_const 1).indicator s.prop)
    fun ε hε ↦ ?_
  obtain ⟨r, hr, h⟩ := exists_forall_mul_klDiv_le_of_finite_measurableSet h𝓧 μ hε
  refine ⟨r, hr, fun P hP R hR hRμ ↦ ?_⟩
  have := hS P hP
  refine h R P hR inferInstance fun s hs _ ↦ ?_
  have hRs := (hRμ ⟨s, hs⟩).2
  simp only [integral_indicator_one hs] at hRs
  linarith [(abs_le.1 hRs).1]

/-- **Uniform exponents on a finite alphabet** [EVR26, Note 59, Lemma 14, item 2]. On a finite type,
with any σ-algebra, every probability measure has uniform exponents relative to every set of
probability measures. The relative entropies may be infinite. -/
theorem hasUniformExponents_of_finite [Finite 𝓧] (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) : HasUniformExponents μ S :=
  hasUniformExponents_of_finite_measurableSet (Set.toFinite _) μ hS

/-- **Uniform exponents in a one-parameter exponential family**
[EVR26, Note 59, Lemma 14, item 3]. A member of the exponential family of `ρ ≠ 0` and `T`, with a
natural parameter in the interior, has uniform exponents relative to the set of all the members of
the family, the ones with a natural parameter that is not in the interior included. -/
theorem hasUniformExponents_expFamily {ρ : Measure 𝓧} [NeZero ρ] {T : 𝓧 → ℝ} {η₀ : ℝ}
    (hη₀ : η₀ ∈ interior (integrableExpSet T ρ)) :
    HasUniformExponents (ρ.expFamily T η₀) (ρ.expFamily T '' integrableExpSet T ρ) := by
  have := Measure.isProbabilityMeasure_expFamily (interior_subset hη₀)
  -- the statistic is almost everywhere equal to a measurable function `T'`
  obtain ⟨T', hT', hTT'⟩ := aemeasurable_of_mem_interior_integrableExpSet hη₀
  have hae {R : Measure 𝓧} (hR : R ≪ ρ) : T' =ᵐ[R] T := hR.ae_eq hTT'.symm
  have hae₀ := hae (Measure.expFamily_absolutelyContinuous ρ T η₀)
  refine hasUniformExponents_of_forall_mul_klDiv_le (f := fun _ : Unit ↦ T') ?_ (fun _ ↦ hT')
    (fun _ ↦ (Measure.integrable_expFamily hη₀).congr hae₀.symm) fun ε hε ↦ ?_
  · rintro _ ⟨η, hη, rfl⟩
    exact Measure.isProbabilityMeasure_expFamily hη
  -- the uniform semicontinuity for vector statistics, applied to a real statistic
  rw [← naturalParameterSpace_eq_integrableExpSet] at hη₀
  obtain ⟨r, hr, h⟩ := Measure.exists_forall_mul_klDiv_exponentialFamilyMeasure_le hη₀ hε
  simp only [naturalParameterSpace_eq_integrableExpSet,
    Measure.exponentialFamilyMeasure_eq_expFamily, Real.norm_eq_abs] at h
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨η, hη, rfl⟩ R hR hRT
  by_cases hRη : R ≪ ρ.expFamily T η
  · have haeR := hae (hRη.trans (Measure.expFamily_absolutelyContinuous ρ T η))
    refine h η hη R hR ((hRT ()).1.congr haeR) ?_
    rw [← integral_congr_ae haeR, ← integral_congr_ae hae₀]
    exact (hRT ()).2
  · simp [klDiv_of_not_ac hRη]

end ProbabilityTheory
