/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
import LMLExplore.Probability.Moments.RateFunction

/-!
# Semicontinuity of the relative entropy to the members of an exponential family

Let `ρ_η` be the members of the exponential family of a measure `ρ` and a statistic `T`, and let
`η₀` be in the interior of the natural parameters. For `ε > 0`, the laws `R` under which the mean of
`T` is close to its mean under `ρ_η₀` satisfy
`(1 - ε) KL(ρ_η₀, ρ_η) ≤ KL(R, ρ_η) + ε`
for all the members `ρ_η` of the family at once, also at the natural parameters `η` that are not in
the interior, for which `T` may have no mean. The laws `R` need not be in the family. For the
relative entropy to all the laws on a finite alphabet, see
`InformationTheory.exists_forall_mul_klDiv_le_of_finite_measurableSet`.

The relative entropy `KL(R, ρ_η)` is at least `KL(ρ_η₀, ρ_η) - (η - η₀) (∫ T dR - ∫ T dρ_η₀)`. The
last term is not bounded in `η`, but the relative entropy `KL(ρ_η₀, ρ_η)` grows at least linearly in
`|η - η₀|`.

## Main statements

* `MeasureTheory.Measure.exists_forall_abs_sub_le_mul_one_add_klDiv`: the linear growth of
  `KL(ρ_η₀, ρ_η)` in `|η - η₀|`, for a statistic that is not almost everywhere constant.
* `MeasureTheory.Measure.exists_forall_mul_klDiv_expFamily_le`: the uniform semicontinuity.

## Implementation notes

The uniform semicontinuity is adapted from
`EValuesResearch/ForLMLExplore/Probability/LargeDeviations/MeanNeighborhood.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The proof of the linear growth is different: it
compares the log-partition function to its tangent lines at two points on both sides of `η₀`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Lemma 14, item 3.
-/

public section

open ProbabilityTheory InformationTheory Set

open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ} {η₀ : ℝ}

/-- **The relative entropy from a member grows at least linearly in the natural parameter.** If the
statistic is not almost everywhere constant and `η₀` is in the interior of the natural parameters,
there is a constant `C` with `|η - η₀| ≤ C (1 + KL(ρ_η₀, ρ_η))` for every natural parameter `η`. -/
lemma exists_forall_abs_sub_le_mul_one_add_klDiv (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hη₀ : η₀ ∈ interior (integrableExpSet T ρ)) :
    ∃ C > 0, ∀ η ∈ integrableExpSet T ρ,
      |η - η₀| ≤ C * (1 + (klDiv (ρ.expFamily T η₀) (ρ.expFamily T η)).toReal) := by
  -- natural parameters `η₀ - s` and `η₀ + s` of the interior
  obtain ⟨s, hs0, hs⟩ := Metric.isOpen_iff.1 isOpen_interior η₀ hη₀
  replace hs0 : 0 < s / 2 := by positivity
  replace hs (u : ℝ) (hu : |u| = s / 2) : η₀ + u ∈ interior (integrableExpSet T ρ) :=
    hs (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, hu]; linarith)
  set s := s / 2
  have hs₁ := hs s (abs_of_pos hs0)
  have hs₂ := hs (-s) (by rw [abs_neg, abs_of_pos hs0])
  -- the mean of `T` is strictly larger at `η₀ + s`, and strictly smaller at `η₀ - s`
  obtain ⟨d, hd, hd₁, hd₂⟩ : ∃ d > 0, d ≤ deriv (cgf T ρ) (η₀ + s) - deriv (cgf T ρ) η₀ ∧
      d ≤ deriv (cgf T ρ) η₀ - deriv (cgf T ρ) (η₀ + -s) := by
    have h₁ := strictMonoOn_deriv_cgf hT hη₀ hs₁ (by linarith)
    have h₂ := strictMonoOn_deriv_cgf hT hs₂ hη₀ (by linarith)
    exact ⟨_, lt_min (sub_pos.2 h₁) (sub_pos.2 h₂), min_le_left _ _, min_le_right _ _⟩
  refine ⟨s + 1 / d, by positivity, fun η hη ↦ ?_⟩
  have hK := toReal_klDiv_expFamily hη₀ hη
  have hK0 : 0 ≤ (klDiv (ρ.expFamily T η₀) (ρ.expFamily T η)).toReal := ENNReal.toReal_nonneg
  set K := (klDiv (ρ.expFamily T η₀) (ρ.expFamily T η)).toReal
  suffices h : d * (|η - η₀| - s) ≤ K by
    have h' : |η - η₀| - s ≤ K / d := (le_div_iff₀' hd).2 h
    calc |η - η₀|
    _ ≤ s + K / d := by linarith
    _ ≤ s + K / d + (s * K + 1 / d) := le_add_of_nonneg_right (by positivity)
    _ = (s + 1 / d) * (1 + K) := by ring
  rcases le_total (|η - η₀|) s with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.2 h)).trans hK0
  -- the tangent lines of the log-partition function at `η₀` and at `η₀ ± s`
  rcases le_total 0 (η - η₀) with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    have h₁ := cgf_add_deriv_cgf_mul_sub_le_cgf hη₀ (interior_subset hs₁)
    have h₂ := cgf_add_deriv_cgf_mul_sub_le_cgf hs₁ hη
    have h₃ := mul_le_mul_of_nonneg_right hd₁ (sub_nonneg.2 h)
    linarith
  · rw [abs_of_nonpos h0] at h ⊢
    have h₁ := cgf_add_deriv_cgf_mul_sub_le_cgf hη₀ (interior_subset hs₂)
    have h₂ := cgf_add_deriv_cgf_mul_sub_le_cgf hs₂ hη
    have h₃ := mul_le_mul_of_nonneg_right hd₂ (sub_nonneg.2 h)
    linarith

/-- **Semicontinuity of the relative entropy to the members of an exponential family, uniform in
the member.** For `η₀` in the interior of the natural parameters and `ε > 0`, there is `r > 0` such
that `(1 - ε) KL(ρ_η₀, ρ_η) ≤ KL(R, ρ_η) + ε` for every natural parameter `η` and every probability
measure `R` that integrates the statistic, with a mean within `r` of its mean under `ρ_η₀`. This is
a step of the proof of [EVR26, Note 59, Lemma 14, item 3]. -/
theorem exists_forall_mul_klDiv_expFamily_le (hη₀ : η₀ ∈ interior (integrableExpSet T ρ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ η ∈ integrableExpSet T ρ, ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      Integrable T R → |∫ x, T x ∂R - ∫ x, T x ∂(ρ.expFamily T η₀)| ≤ r →
      ENNReal.ofReal (1 - ε) * klDiv (ρ.expFamily T η₀) (ρ.expFamily T η) ≤
        klDiv R (ρ.expFamily T η) + ENNReal.ofReal ε := by
  by_cases hT : ∃ c, T =ᵐ[ρ] fun _ ↦ c
  · obtain ⟨c, hc⟩ := hT
    exact ⟨1, one_pos, fun η _ R _ _ _ ↦ by
      simp [expFamily_eq_expFamily_of_ae_eq_const hc η₀ η]⟩
  push Not at hT
  obtain ⟨C, hC, hCη⟩ := exists_forall_abs_sub_le_mul_one_add_klDiv hT hη₀
  refine ⟨ε / C, by positivity, fun η hη R _ hTR hr ↦ ?_⟩
  rw [integral_expFamily hη₀] at hr
  set K := (klDiv (ρ.expFamily T η₀) (ρ.expFamily T η)).toReal with hK
  have hK' : klDiv (ρ.expFamily T η₀) (ρ.expFamily T η) = ENNReal.ofReal K := by
    rw [hK, toReal_klDiv_expFamily hη₀ hη, klDiv_expFamily hη₀ hη]
  -- `KL(R, ρ_η) ≥ KL(ρ_η₀, ρ_η) + (η₀ - η) (∫ T dR - ∫ T dρ_η₀)`
  have hR : ENNReal.ofReal (K + (η₀ - η) * (∫ x, T x ∂R - deriv (cgf T ρ) η₀)) ≤
      klDiv R (ρ.expFamily T η) := by
    have hη₀' : η + (η₀ - η) ∈ integrableExpSet T ρ := by
      rw [add_sub_cancel]
      exact interior_subset hη₀
    refine le_trans (le_of_eq ?_) ((LMLExplore.ofReal_le_rateFunction (t := η₀ - η) (by
      rwa [integrableExpSet_expFamily hη, mem_preimage]) _).trans
        (LMLExplore.rateFunction_integral_le_klDiv hTR))
    rw [cgf_expFamily hη hη₀', add_sub_cancel, hK, toReal_klDiv_expFamily hη₀ hη]
    congr 1
    ring
  -- the last term is at least `- ε (1 + KL(ρ_η₀, ρ_η))`
  have hle : -(ε * (1 + K)) ≤ (η₀ - η) * (∫ x, T x ∂R - deriv (cgf T ρ) η₀) := by
    refine (abs_le.1 ?_).1
    calc |(η₀ - η) * (∫ x, T x ∂R - deriv (cgf T ρ) η₀)|
    _ ≤ C * (1 + K) * (ε / C) := by
      rw [abs_mul, abs_sub_comm]
      gcongr
      exact hCη η hη
    _ = ε * (1 + K) := by field_simp
  rw [hK', ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  calc ENNReal.ofReal ((1 - ε) * K)
  _ ≤ ENNReal.ofReal (K + (η₀ - η) * (∫ x, T x ∂R - deriv (cgf T ρ) η₀) + ε) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  _ ≤ klDiv R (ρ.expFamily T η) + ENNReal.ofReal ε := ENNReal.ofReal_add_le.trans (by gcongr)

end MeasureTheory.Measure
