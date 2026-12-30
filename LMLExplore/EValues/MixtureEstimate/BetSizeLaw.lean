/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MixtureEstimate.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import LMLExplore.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Probability.Density

/-!
# Symmetric mixing laws with a prescribed set of bet sizes

The mixture estimate of a mean depends on a mixing measure `π` on the bets `l ∈ [-1, 1]`. This file
builds symmetric mixing laws with a continuous density, for which the sizes `|l|` of the bets are in
a prescribed bounded open set `U`: the density at `l` is proportional to the weight
`φ |l| * dist (|l|, Uᶜ)`, for a function `φ` that is continuous on `[0, ∞)` and positive on `U`. The
weight is continuous, positive exactly when `|l| ∈ U`, and `φ` prescribes how fast it decreases near
`0`.

Suppose that `U` is contained in `(0, 1)` and that it meets `(0, ε)` for every `ε > 0`. Then the
density is `0` at `0`, but the law charges both sides of `0`, so that the mixture estimates are
consistent (`ProbabilityTheory.ChargesBothSidesOfZero.ae_tendsto_of_isMixtureEstimate`). When `U` is
a union of intervals `(L k, 2 * L k)` whose scales `L k` decrease very fast to `0`, for a function
`φ` that also decreases very fast at `0`, the mixture estimates can be far from the empirical mean
[EVR26, Note 65, Theorem 3.3].

## Main definitions

* `ProbabilityTheory.betSizeWeight φ U`: the weight `l ↦ φ |l| * dist (|l|, Uᶜ)`.
* `ProbabilityTheory.betSizeLaw φ U`: the measure whose density is this weight, divided by its
  integral.

## Main statements

The function `φ` is continuous on `[0, ∞)` and positive on `U`.

* `ProbabilityTheory.continuous_betSizeWeight`, `ProbabilityTheory.betSizeWeight_pos_iff`: the
  weight is continuous, and if `U ≠ ℝ` is open, it is positive exactly when `|l| ∈ U`.
* `ProbabilityTheory.betSizeWeight_le`, `ProbabilityTheory.le_betSizeWeight`: the weight is at most
  `φ |l| * |l|` if `0 ∉ U`, and at least `φ |l| * r` if the open ball of center `|l|` and radius `r`
  is contained in `U ≠ ℝ`.
* `ProbabilityTheory.isProbabilityMeasure_betSizeLaw`: the law is a probability measure if `U` is
  open and bounded and contains a nonnegative number.
* `ProbabilityTheory.isNegInvariant_betSizeLaw`: the law is symmetric, for all `φ` and `U`.
* `ProbabilityTheory.measureReal_betSizeLaw`: the mass of a measurable set is the integral of the
  weight on it, divided by its integral over `ℝ`.
* `ProbabilityTheory.ae_abs_mem_betSizeLaw`: the size of almost every bet is in `U`.
* `ProbabilityTheory.chargesBothSidesOfZero_betSizeLaw_iff`: for `U` open and bounded, the law
  charges both sides of `0` if and only if `U` meets `(0, ε)` for every `ε > 0`.

## Implementation notes

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/CubicBias.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open MeasureTheory Set
open Bornology (IsBounded)

namespace ProbabilityTheory

variable {φ : ℝ → ℝ} {U : Set ℝ} {l r : ℝ}

/-! ### The weight of a bet -/

/-- The **weight of the bet** `l` for the set `U` of the bet sizes and the function `φ`: the product
of `φ |l|` and of the distance of `|l|` to the complement of `U`. -/
noncomputable def betSizeWeight (φ : ℝ → ℝ) (U : Set ℝ) (l : ℝ) : ℝ :=
  φ |l| * Metric.infDist |l| Uᶜ

/-- The formula that defines the weight of a bet. -/
lemma betSizeWeight_def (φ : ℝ → ℝ) (U : Set ℝ) (l : ℝ) :
    betSizeWeight φ U l = φ |l| * Metric.infDist |l| Uᶜ := (rfl)

/-- Two opposite bets have the same weight. -/
@[simp]
lemma betSizeWeight_neg (φ : ℝ → ℝ) (U : Set ℝ) (l : ℝ) :
    betSizeWeight φ U (-l) = betSizeWeight φ U l := by
  simp only [betSizeWeight_def, abs_neg]

/-- The weight of a bet depends only on its size. -/
@[simp]
lemma betSizeWeight_abs (φ : ℝ → ℝ) (U : Set ℝ) (l : ℝ) :
    betSizeWeight φ U |l| = betSizeWeight φ U l := by
  simp only [betSizeWeight_def, abs_abs]

/-- The weight of a bet whose size is not in `U` is `0`. -/
lemma betSizeWeight_eq_zero (hl : |l| ∉ U) : betSizeWeight φ U l = 0 := by
  rw [betSizeWeight_def, Metric.infDist_zero_of_mem hl, mul_zero]

/-- If `φ` is nonnegative on `U`, then the weights are nonnegative. -/
lemma betSizeWeight_nonneg (hφ : ∀ s ∈ U, 0 ≤ φ s) (l : ℝ) : 0 ≤ betSizeWeight φ U l := by
  by_cases hl : |l| ∈ U
  · exact mul_nonneg (hφ _ hl) Metric.infDist_nonneg
  · exact (betSizeWeight_eq_zero hl).ge

/-- If `U ≠ ℝ` is open and `φ` is positive on `U`, then the weight of a bet is positive exactly when
its size is in `U`. -/
lemma betSizeWeight_pos_iff (hU : IsOpen U) (hU' : U ≠ univ) (hφ : ∀ s ∈ U, 0 < φ s) :
    0 < betSizeWeight φ U l ↔ |l| ∈ U := by
  refine ⟨fun h ↦ by_contra fun hl ↦ h.ne' (betSizeWeight_eq_zero hl), fun hl ↦ ?_⟩
  exact mul_pos (hφ _ hl) ((hU.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.2 hU')).1
    (notMem_compl_iff.2 hl))

/-- If `φ` is continuous on `[0, ∞)`, then the weight is a continuous function of the bet. -/
lemma continuous_betSizeWeight (hφ : ContinuousOn φ (Ici 0)) (U : Set ℝ) :
    Continuous (betSizeWeight φ U) :=
  (hφ.comp_continuous continuous_abs abs_nonneg).mul
    ((Metric.continuous_infDist_pt _).comp continuous_abs)

/-- If `0 ∉ U` and `φ |l|` is nonnegative, then the weight of the bet `l` is at most
`φ |l| * |l|`. -/
lemma betSizeWeight_le (hU : 0 ∉ U) (hφ : 0 ≤ φ |l|) : betSizeWeight φ U l ≤ φ |l| * |l| := by
  refine mul_le_mul_of_nonneg_left ((Metric.infDist_le_dist_of_mem hU).trans_eq ?_) hφ
  rw [Real.dist_eq, sub_zero, abs_abs]

/-- If the open ball of center `|l|` and radius `r` is contained in `U ≠ ℝ` and `φ |l|` is
nonnegative, then the weight of the bet `l` is at least `φ |l| * r`. -/
lemma le_betSizeWeight (hU : U ≠ univ) (hr : Metric.ball |l| r ⊆ U) (hφ : 0 ≤ φ |l|) :
    φ |l| * r ≤ betSizeWeight φ U l := by
  refine mul_le_mul_of_nonneg_left ((Metric.le_infDist (nonempty_compl.2 hU)).2 fun y hy ↦ ?_) hφ
  by_contra! h
  exact hy (hr (Metric.mem_ball'.2 h))

/-- If `U` is bounded, then the weight has a compact support. -/
lemma hasCompactSupport_betSizeWeight (hU : IsBounded U) (φ : ℝ → ℝ) :
    HasCompactSupport (betSizeWeight φ U) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  refine .intro (isCompact_closedBall 0 R) fun l hl ↦ betSizeWeight_eq_zero fun h ↦ hl ?_
  simpa using hR h

/-- If `U` is bounded and `φ` is continuous on `[0, ∞)`, then the weight is integrable. -/
lemma integrable_betSizeWeight (hφ : ContinuousOn φ (Ici 0)) (hU : IsBounded U) :
    Integrable (betSizeWeight φ U) :=
  (continuous_betSizeWeight hφ U).integrable_of_hasCompactSupport
    (hasCompactSupport_betSizeWeight hU φ)

/-- If `U` is open and bounded and contains a nonnegative number, and if `φ` is continuous on
`[0, ∞)` and positive on `U`, then the integral of the weight is positive. -/
lemma integral_betSizeWeight_pos (hφ : ContinuousOn φ (Ici 0)) (hφ' : ∀ s ∈ U, 0 < φ s)
    (hU : IsOpen U) (hUb : IsBounded U) (hne : (U ∩ Ici 0).Nonempty) :
    0 < ∫ l, betSizeWeight φ U l := by
  obtain ⟨s, hs, hs0⟩ := hne
  have hU' : U ≠ univ := by rintro rfl; exact NormedSpace.unbounded_univ ℝ ℝ hUb
  refine (continuous_betSizeWeight hφ U).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_betSizeWeight hUb φ) (betSizeWeight_nonneg fun s hs ↦ (hφ' s hs).le)
    (x := s) (((betSizeWeight_pos_iff hU hU' hφ').2 ?_).ne')
  rwa [abs_of_nonneg hs0]

/-! ### The mixing law -/

/-- The **mixing law with the bet sizes** `U` and the function `φ`: its density with respect to the
Lebesgue measure is `betSizeWeight φ U`, divided by its integral. -/
noncomputable def betSizeLaw (φ : ℝ → ℝ) (U : Set ℝ) : Measure ℝ :=
  volume.withDensity fun l ↦ ENNReal.ofReal (betSizeWeight φ U l / ∫ s, betSizeWeight φ U s)

/-- The density of the mixing law. -/
lemma betSizeLaw_def (φ : ℝ → ℝ) (U : Set ℝ) :
    betSizeLaw φ U = volume.withDensity
      fun l ↦ ENNReal.ofReal (betSizeWeight φ U l / ∫ s, betSizeWeight φ U s) := (rfl)

/-- The mixing law is symmetric: it is invariant under `l ↦ -l`. -/
instance isNegInvariant_betSizeLaw (φ : ℝ → ℝ) (U : Set ℝ) : (betSizeLaw φ U).IsNegInvariant :=
  Measure.isNegInvariant_withDensity fun l ↦ by rw [betSizeWeight_neg]

/-- If `U` is open and bounded and contains a nonnegative number, and if `φ` is continuous on
`[0, ∞)` and positive on `U`, then the mixing law is a probability measure. -/
lemma isProbabilityMeasure_betSizeLaw (hφ : ContinuousOn φ (Ici 0)) (hφ' : ∀ s ∈ U, 0 < φ s)
    (hU : IsOpen U) (hUb : IsBounded U) (hne : (U ∩ Ici 0).Nonempty) :
    IsProbabilityMeasure (betSizeLaw φ U) :=
  isProbabilityMeasure_withDensity_ofReal_div_integral
    (ae_of_all _ (betSizeWeight_nonneg fun s hs ↦ (hφ' s hs).le))
    (integral_betSizeWeight_pos hφ hφ' hU hUb hne).ne'

private lemma measurable_betSizeLaw_density (hφ : ContinuousOn φ (Ici 0)) (U : Set ℝ) :
    Measurable fun l ↦ ENNReal.ofReal (betSizeWeight φ U l / ∫ s, betSizeWeight φ U s) :=
  ((continuous_betSizeWeight hφ U).measurable.div_const _).ennreal_ofReal

/-- If `φ` is continuous on `[0, ∞)` and nonnegative on `U`, then the mass of a measurable set for
the mixing law is the integral of the weight on this set, divided by its integral. -/
lemma measureReal_betSizeLaw (hφ : ContinuousOn φ (Ici 0)) (hφ' : ∀ s ∈ U, 0 ≤ φ s) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (betSizeLaw φ U).real S = (∫ l in S, betSizeWeight φ U l) / ∫ l, betSizeWeight φ U l := by
  rw [betSizeLaw_def, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ fun l ↦
    div_nonneg (betSizeWeight_nonneg hφ' l) (integral_nonneg (betSizeWeight_nonneg hφ'))) hS
    ((continuous_betSizeWeight hφ U).measurable.div_const _).aemeasurable, integral_div]

/-- If `φ` is continuous on `[0, ∞)`, then the size of almost every bet for the mixing law is in
`U`. -/
lemma ae_abs_mem_betSizeLaw (hφ : ContinuousOn φ (Ici 0)) (U : Set ℝ) :
    ∀ᵐ l ∂betSizeLaw φ U, |l| ∈ U := by
  rw [betSizeLaw_def, ae_withDensity_iff (measurable_betSizeLaw_density hφ U)]
  refine ae_of_all _ fun l hl ↦ by_contra fun h ↦ hl ?_
  rw [betSizeWeight_eq_zero h, zero_div, ENNReal.ofReal_zero]

/-- If `U` is open and bounded, and if `φ` is continuous on `[0, ∞)` and positive on `U`, then the
mixing law charges both sides of `0` if and only if `U` meets `(0, ε)` for every `ε > 0`. -/
theorem chargesBothSidesOfZero_betSizeLaw_iff (hφ : ContinuousOn φ (Ici 0))
    (hφ' : ∀ s ∈ U, 0 < φ s) (hU : IsOpen U) (hUb : IsBounded U) :
    ChargesBothSidesOfZero (betSizeLaw φ U) ↔ ∀ ε > 0, (U ∩ Ioo 0 ε).Nonempty := by
  rw [chargesBothSidesOfZero_iff_of_isNegInvariant]
  refine forall₂_congr fun ε _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨l, hl, hlU⟩ :=
      ((frequently_ae_mem_iff.2 h.ne').and_eventually (ae_abs_mem_betSizeLaw hφ U)).exists
    exact ⟨l, by rwa [abs_of_pos hl.1] at hlU, hl⟩
  · have hU' : U ≠ univ := by rintro rfl; exact NormedSpace.unbounded_univ ℝ ℝ hUb
    have hI := integral_betSizeWeight_pos hφ hφ' hU hUb
      (h.mono (inter_subset_inter_right U fun l (hl : l ∈ Ioo 0 ε) ↦ hl.1.le))
    rw [pos_iff_ne_zero, betSizeLaw_def, Ne,
      withDensity_apply_eq_zero (measurable_betSizeLaw_density hφ U)]
    refine (((hU.inter isOpen_Ioo).measure_pos volume h).trans_le (measure_mono ?_)).ne'
    rintro l ⟨hlU, hl⟩
    refine ⟨(ENNReal.ofReal_pos.2 (div_pos ?_ hI)).ne', hl⟩
    rwa [betSizeWeight_pos_iff hU hU' hφ', abs_of_pos hl.1]

end ProbabilityTheory
