/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Basic

/-!
# Semicontinuity of the relative entropy, uniform in the second argument

For a fixed `ξ`, the relative entropy `KL(ν ‖ ξ)` is lower semicontinuous in `ν`, for instance for
the setwise convergence. This file gives neighborhoods of a law `μ` that serve all the measures `ξ`
at once: for `ε > 0`, every law `ν` of the neighborhood satisfies
`(1 - ε) KL(μ ‖ ξ) ≤ KL(ν ‖ ξ) + ε`
for every finite measure `ξ`, also when `KL(μ ‖ ξ)` is infinite. The factor `1 - ε` cannot be
dropped in general: for two laws `μ ≠ ν` on two points, `KL(μ ‖ ξ) - KL(ν ‖ ξ)` is not bounded
above in `ξ`.

* On every measurable space, the laws `ν ≥ t • μ`, for some `t < 1` that depends on `ε` only.
* On a space with finitely many measurable sets, for instance a finite alphabet, the laws `ν` whose
  masses of the measurable sets charged by `μ` are at least those under `μ` minus some `r > 0`.

For exponential families, and `ξ` in the family, the laws under which the mean of the statistic is
close to its mean under `μ` are such a neighborhood: see
`MeasureTheory.Measure.exists_forall_mul_klDiv_exponentialFamilyMeasure_le`.

## Main statements

* `InformationTheory.exists_lt_one_forall_mul_klDiv_le_of_smul_le`: the laws `ν ≥ t • μ`.
* `InformationTheory.exists_forall_mul_klDiv_le_of_finite_measurableSet`: the spaces with finitely
  many measurable sets.

## Implementation notes

The statement on finite alphabets is adapted from
`EValuesResearch/ForLMLExplore/Probability/LargeDeviations/MeanNeighborhood.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measurable sets are the points.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Lemma 14, item 2.
-/

public section

open MeasureTheory Filter Real
open scoped ENNReal NNReal Topology

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α}

/-- **Uniform semicontinuity for the laws above a multiple of `μ`.** For every `ε > 0` there is
`t < 1` such that `(1 - ε) KL(μ ‖ ξ) ≤ KL(ν ‖ ξ) + ε` for all probability measures `μ` and `ν` with
`t • μ ≤ ν` and every finite measure `ξ`. -/
theorem exists_lt_one_forall_mul_klDiv_le_of_smul_le {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ≥0, t < 1 ∧ ∀ μ ν ξ : Measure α, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      IsFiniteMeasure ξ → t • μ ≤ ν →
      ENNReal.ofReal (1 - ε) * klDiv μ ξ ≤ klDiv ν ξ + ENNReal.ofReal ε := by
  -- a weight `t < 1` with `1 - ε ≤ t` and `h(t) ≤ ε`, for `h` the binary entropy
  obtain ⟨t, ⟨ht0, ht1⟩, htε, hth⟩ :
      ∃ t : ℝ, t ∈ Set.Ioo 0 1 ∧ 1 - ε < t ∧ binEntropy t < ε := by
    have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), binEntropy t < ε :=
      (binEntropy_continuous.continuousAt.eventually_lt_const (by simpa using hε)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht, ht'⟩, htε⟩ := ((h1.and (Ioo_mem_nhdsLT zero_lt_one)).and
      (Ioo_mem_nhdsLT (sub_lt_self 1 hε))).exists
    exact ⟨t, ht', htε.1, ht⟩
  lift t to ℝ≥0 using ht0.le
  refine ⟨t, by exact_mod_cast ht1, fun μ ν ξ _ _ _ hle ↦ ?_⟩
  calc ENNReal.ofReal (1 - ε) * klDiv μ ξ
  _ ≤ t * klDiv μ ξ := by
    gcongr
    exact ENNReal.ofReal_le_of_le_toReal htε.le
  _ ≤ klDiv ν ξ + ENNReal.ofReal (binEntropy t) := mul_klDiv_le_klDiv_add_binEntropy hle
  _ ≤ klDiv ν ξ + ENNReal.ofReal ε := by gcongr

/-- **Uniform semicontinuity on a space with finitely many measurable sets.** Let `μ` be a
probability measure on a space whose σ-algebra is finite, for instance on a finite type. For every
`ε > 0` there is `r > 0` such that `(1 - ε) KL(μ ‖ ξ) ≤ KL(ν ‖ ξ) + ε` for every finite measure `ξ`
and every probability measure `ν` with `ν s ≥ μ s - r` for all the measurable sets `s` charged by
`μ`. This is a step of the proof of [EVR26, Note 59, Lemma 14, item 2]. -/
theorem exists_forall_mul_klDiv_le_of_finite_measurableSet
    (hα : {s : Set α | MeasurableSet s}.Finite) (μ : Measure α) [IsProbabilityMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ ν ξ : Measure α, IsProbabilityMeasure ν → IsFiniteMeasure ξ →
      (∀ s, MeasurableSet s → 0 < μ.real s → μ.real s ≤ ν.real s + r) →
      ENNReal.ofReal (1 - ε) * klDiv μ ξ ≤ klDiv ν ξ + ENNReal.ofReal ε := by
  obtain ⟨t, ht, htε⟩ := exists_lt_one_forall_mul_klDiv_le_of_smul_le (α := α) hε
  have ht' : (0 : ℝ) < 1 - t := sub_pos.2 (by exact_mod_cast ht)
  -- the smallest positive mass of a measurable set
  obtain ⟨s₀, ⟨-, hs₀⟩, hmin⟩ := Set.exists_min_image {s | MeasurableSet s ∧ 0 < μ.real s} μ.real
    (hα.subset fun s hs ↦ hs.1) ⟨Set.univ, .univ, by simp⟩
  refine ⟨(1 - t) * μ.real s₀, by positivity, fun ν ξ _ _ hν ↦ htε μ ν ξ ‹_› ‹_› ‹_› ?_⟩
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with h0 | h0
  · simp [(measureReal_eq_zero_iff).1 h0.symm]
  rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul t.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (hmin s ⟨hs, h0⟩) ht'.le
  linarith [hν s hs h0]

end InformationTheory
