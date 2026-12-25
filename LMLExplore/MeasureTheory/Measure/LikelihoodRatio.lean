/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The likelihood ratio of two measures

The likelihood ratio `q / p` of a measure `Q` against a measure `P` is the quotient of their
densities with respect to `Q + P`, with values in `[0, ∞]`. It is `∞` where `p = 0 < q`, a set that
`Q` can charge when it is not absolutely continuous with respect to `P`.

Almost everywhere under `P`, it is the Radon–Nikodym derivative `Q.rnDeriv P`. Under `Q`, this
derivative says nothing on the part of `Q` that is singular with respect to `P`, while the
likelihood ratio is `∞` there. So statements about `q / p` under `Q`, such as the formula
`KL(Q, P) = 𝔼_Q[log (q / p)]` or changes of measure from `Q` to `P`, need no absolute continuity.

The measures are σ-finite in all the statements.

## Main definitions

* `MeasureTheory.likelihoodRatio Q P`: the likelihood ratio, a function with values in `ℝ≥0∞`.

## Main statements

* `MeasureTheory.likelihoodRatio_ae_eq_rnDeriv_div_rnDeriv`: it is the quotient of the densities
  with respect to any σ-finite measure that dominates `Q` and `P`, almost everywhere under both.
  `MeasureTheory.likelihoodRatio_withDensity_ae_eq` is the case of two measures given by densities.
* `MeasureTheory.likelihoodRatio_ae_eq_rnDeriv`: almost everywhere under `P`, it is the
  Radon–Nikodym derivative `Q.rnDeriv P`.
* `MeasureTheory.likelihoodRatio_ae_eq_ofReal_exp_llr`: when `Q ≪ P`, it is almost everywhere under
  `Q` the exponential of the log-likelihood ratio.
* `MeasureTheory.likelihoodRatio_inv_ae_eq`: its inverse is the likelihood ratio of `P` against `Q`.
* `MeasureTheory.ae_likelihoodRatio_ne_top`, `MeasureTheory.ae_likelihoodRatio_ne_zero`: it is
  finite almost everywhere under `P` and positive almost everywhere under `Q`.
  `MeasureTheory.absolutelyContinuous_iff_ae_likelihoodRatio_ne_top`: it is finite almost everywhere
  under `Q` exactly when `Q ≪ P`.
* `MeasureTheory.withDensity_likelihoodRatio`: where it is finite, it is the density of `Q` with
  respect to `P`. Hence `MeasureTheory.withDensity_likelihoodRatio_le` and
  `MeasureTheory.withDensity_likelihoodRatio_inv_le`: the measures `(q / p) P` and `(p / q) Q` are
  at most `Q` and `P`.
* `MeasureTheory.lintegral_mul_likelihoodRatio_add_setLIntegral`: the change of measure for
  integrals, with a term for the set where the likelihood ratio is infinite.
* `MeasureTheory.likelihoodRatio_eq_div_of_measure_singleton_ne_zero`: at an atom of `Q + P`, it is
  the quotient of the masses.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/LikelihoodRatio.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measures are finite in most
statements.

## Tags

likelihood ratio, Radon–Nikodym derivative, change of measure
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q P : Measure Ω}

/-- The **likelihood ratio** `q / p` of a measure `Q` against a measure `P`: the quotient of the
densities `q` and `p` of the two measures with respect to `Q + P`. It is `∞` where `p = 0 < q`, a
set that `Q` can charge when it is not absolutely continuous with respect to `P`. -/
noncomputable def likelihoodRatio (Q P : Measure Ω) (ω : Ω) : ℝ≥0∞ :=
  Q.rnDeriv (Q + P) ω / P.rnDeriv (Q + P) ω

/-- The definition of the likelihood ratio. -/
lemma likelihoodRatio_def (Q P : Measure Ω) :
    likelihoodRatio Q P = fun ω ↦ Q.rnDeriv (Q + P) ω / P.rnDeriv (Q + P) ω := (rfl)

/-- The likelihood ratio is measurable. -/
@[fun_prop]
lemma measurable_likelihoodRatio (Q P : Measure Ω) : Measurable (likelihoodRatio Q P) :=
  (Measure.measurable_rnDeriv _ _).div (Measure.measurable_rnDeriv _ _)

private lemma absolutelyContinuous_add_left (Q P : Measure Ω) : Q ≪ Q + P :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)

private lemma absolutelyContinuous_add_right (Q P : Measure Ω) : P ≪ Q + P :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)

/-- The densities of two measures with respect to their sum have sum `1`. -/
private lemma ae_rnDeriv_add_eq_one (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    ∀ᵐ ω ∂(Q + P), Q.rnDeriv (Q + P) ω + P.rnDeriv (Q + P) ω = 1 := by
  filter_upwards [Measure.rnDeriv_add' Q P (Q + P), Measure.rnDeriv_self (Q + P)] with ω h1 h2
  rw [← h2, h1, Pi.add_apply]

/-- **The likelihood ratio does not depend on the reference measure**: for every σ-finite measure
`ξ` that dominates `Q` and `P`, it is almost everywhere, under `Q` and under `P`, the quotient of
their densities with respect to `ξ`. -/
theorem likelihoodRatio_ae_eq_rnDeriv_div_rnDeriv [SigmaFinite Q] [SigmaFinite P] {ξ : Measure Ω}
    [SigmaFinite ξ] (hQ : Q ≪ ξ) (hP : P ≪ ξ) :
    likelihoodRatio Q P =ᵐ[Q + P] fun ω ↦ Q.rnDeriv ξ ω / P.rnDeriv ξ ω := by
  have h : Q + P ≪ ξ := .add_left hQ hP
  filter_upwards [h.ae_le (Measure.rnDeriv_mul_rnDeriv (absolutelyContinuous_add_left Q P)),
    h.ae_le (Measure.rnDeriv_mul_rnDeriv (absolutelyContinuous_add_right Q P)),
    Measure.rnDeriv_pos h, h.ae_le (Measure.rnDeriv_lt_top (Q + P) ξ)] with ω h1 h2 h3 h4
  rw [← h1, ← h2, Pi.mul_apply, Pi.mul_apply, ENNReal.mul_div_mul_right _ _ h3.ne' h4.ne,
    likelihoodRatio_def]

/-- The likelihood ratio of two measures given by densities `f` and `g` with respect to a common
measure is `f / g`, almost everywhere under both. -/
theorem likelihoodRatio_withDensity_ae_eq {ξ : Measure Ω} [SigmaFinite ξ] {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f ξ) (hg : AEMeasurable g ξ) [SigmaFinite (ξ.withDensity f)]
    [SigmaFinite (ξ.withDensity g)] :
    likelihoodRatio (ξ.withDensity f) (ξ.withDensity g)
      =ᵐ[ξ.withDensity f + ξ.withDensity g] fun ω ↦ f ω / g ω := by
  have hfξ := withDensity_absolutelyContinuous ξ f
  have hgξ := withDensity_absolutelyContinuous ξ g
  filter_upwards [likelihoodRatio_ae_eq_rnDeriv_div_rnDeriv hfξ hgξ,
    (hfξ.add_left hgξ).ae_le (Measure.rnDeriv_withDensity₀ ξ hf),
    (hfξ.add_left hgξ).ae_le (Measure.rnDeriv_withDensity₀ ξ hg)] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- The inverse of the likelihood ratio of `Q` against `P` is the likelihood ratio of `P` against
`Q`, almost everywhere under both. -/
theorem likelihoodRatio_inv_ae_eq (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    (fun ω ↦ (likelihoodRatio Q P ω)⁻¹) =ᵐ[Q + P] likelihoodRatio P Q := by
  filter_upwards [ae_rnDeriv_add_eq_one Q P] with ω h
  have hq : Q.rnDeriv (Q + P) ω ≠ ∞ := fun hq ↦ by simp [hq] at h
  have hp : P.rnDeriv (Q + P) ω ≠ ∞ := fun hp ↦ by simp [hp] at h
  rw [likelihoodRatio_def, likelihoodRatio_def, add_comm P Q]
  refine ENNReal.inv_div (.inl hp) ?_
  by_contra! h0
  simp [h0] at h

/-- The likelihood ratio of a measure against itself is almost everywhere `1`. -/
theorem likelihoodRatio_self_ae_eq (P : Measure Ω) [SigmaFinite P] :
    likelihoodRatio P P =ᵐ[P] 1 := by
  filter_upwards [(absolutelyContinuous_add_left P P).ae_le (ae_rnDeriv_add_eq_one P P)] with ω h
  exact ENNReal.div_self (fun h0 ↦ by simp [h0] at h) fun h0 ↦ by simp [h0] at h

/-- Almost everywhere under `P`, the likelihood ratio of `Q` against `P` is the Radon–Nikodym
derivative `Q.rnDeriv P`. -/
theorem likelihoodRatio_ae_eq_rnDeriv (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    likelihoodRatio Q P =ᵐ[P] Q.rnDeriv P :=
  (Measure.rnDeriv_eq_div' (absolutelyContinuous_add_right Q P)).symm

/-- The likelihood ratio of `Q` against `P` is finite almost everywhere under `P`. -/
theorem ae_likelihoodRatio_ne_top (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    ∀ᵐ ω ∂P, likelihoodRatio Q P ω ≠ ∞ := by
  filter_upwards [likelihoodRatio_ae_eq_rnDeriv Q P, Measure.rnDeriv_ne_top Q P] with ω h1 h2
  rwa [h1]

/-- The likelihood ratio of `Q` against `P` is positive almost everywhere under `Q`. -/
theorem ae_likelihoodRatio_ne_zero (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    ∀ᵐ ω ∂Q, likelihoodRatio Q P ω ≠ 0 := by
  filter_upwards [ae_likelihoodRatio_ne_top P Q,
    (absolutelyContinuous_add_left Q P).ae_le (likelihoodRatio_inv_ae_eq Q P)] with ω h1 h2
  rwa [← h2, ENNReal.inv_ne_top] at h1

/-- The set where the likelihood ratio is finite is measurable. -/
lemma measurableSet_likelihoodRatio_ne_top (Q P : Measure Ω) :
    MeasurableSet {ω | likelihoodRatio Q P ω ≠ ∞} :=
  (measurable_likelihoodRatio Q P (measurableSet_singleton ∞)).compl

/-- **The likelihood ratio as a density**: the restriction of `Q` to the set where the likelihood
ratio of `Q` against `P` is finite has the likelihood ratio as density with respect to `P`. -/
theorem withDensity_likelihoodRatio (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    P.withDensity (likelihoodRatio Q P) = Q.restrict {ω | likelihoodRatio Q P ω ≠ ∞} := by
  have hs := measurableSet_likelihoodRatio_ne_top Q P
  have hQ := absolutelyContinuous_add_left Q P
  have hP := absolutelyContinuous_add_right Q P
  -- both measures have a density with respect to `Q + P`
  have h1 : P.withDensity (likelihoodRatio Q P) =
      (Q + P).withDensity (P.rnDeriv (Q + P) * likelihoodRatio Q P) := by
    rw [withDensity_mul _ (Measure.measurable_rnDeriv _ _) (measurable_likelihoodRatio Q P),
      Measure.withDensity_rnDeriv_eq _ _ hP]
  have h2 : Q.restrict {ω | likelihoodRatio Q P ω ≠ ∞} = (Q + P).withDensity
      ({ω | likelihoodRatio Q P ω ≠ ∞}.indicator (Q.rnDeriv (Q + P))) := by
    rw [withDensity_indicator hs, ← restrict_withDensity hs, Measure.withDensity_rnDeriv_eq _ _ hQ]
  rw [h1, h2]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top P (Q + P), Measure.rnDeriv_lt_top Q (Q + P)] with ω hp hq
  simp only [Pi.mul_apply, Set.indicator_apply, Set.mem_ofPred_eq, likelihoodRatio_def]
  rcases eq_or_ne (P.rnDeriv (Q + P) ω) 0 with h0 | h0
  · rcases eq_or_ne (Q.rnDeriv (Q + P) ω) 0 with h0' | h0' <;> simp [h0, h0', ENNReal.div_zero]
  · rw [ite_eq_left (ENNReal.div_lt_top hq.ne h0).ne, ENNReal.mul_div_cancel h0 hp.ne]

/-- The measure with density the likelihood ratio of `Q` against `P` with respect to `P` is at most
`Q`. -/
theorem withDensity_likelihoodRatio_le (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    P.withDensity (likelihoodRatio Q P) ≤ Q :=
  (withDensity_likelihoodRatio Q P).trans_le Measure.restrict_le_self

/-- The measure with density the inverse of the likelihood ratio of `Q` against `P` with respect to
`Q` is at most `P`. -/
theorem withDensity_likelihoodRatio_inv_le (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    Q.withDensity (fun ω ↦ (likelihoodRatio Q P ω)⁻¹) ≤ P :=
  (withDensity_congr_ae ((absolutelyContinuous_add_left Q P).ae_le
    (likelihoodRatio_inv_ae_eq Q P))).trans_le (withDensity_likelihoodRatio_le P Q)

/-- **Change of measure without absolute continuity**: an integral under `Q` is the integral under
`P` with the likelihood ratio as a factor, plus the integral under `Q` on the set where the
likelihood ratio is infinite. -/
theorem lintegral_mul_likelihoodRatio_add_setLIntegral (Q P : Measure Ω) [SigmaFinite Q]
    [SigmaFinite P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ ω, likelihoodRatio Q P ω * f ω ∂P + ∫⁻ ω in {ω | likelihoodRatio Q P ω = ∞}, f ω ∂Q =
      ∫⁻ ω, f ω ∂Q := by
  have h := lintegral_withDensity_eq_lintegral_mul₀ (measurable_likelihoodRatio Q P).aemeasurable hf
  simp only [Pi.mul_apply] at h
  rw [← h, withDensity_likelihoodRatio, add_comm]
  exact lintegral_add_compl f (measurable_likelihoodRatio Q P (measurableSet_singleton ∞))

/-- `Q` is absolutely continuous with respect to `P` exactly when the likelihood ratio of `Q`
against `P` is finite almost everywhere under `Q`. -/
theorem absolutelyContinuous_iff_ae_likelihoodRatio_ne_top [SigmaFinite Q] [SigmaFinite P] :
    Q ≪ P ↔ ∀ᵐ ω ∂Q, likelihoodRatio Q P ω ≠ ∞ := by
  refine ⟨fun h ↦ h.ae_le (ae_likelihoodRatio_ne_top Q P), fun h ↦ ?_⟩
  have hQ : Q.restrict {ω | likelihoodRatio Q P ω ≠ ∞} = Q := Measure.restrict_eq_self_of_ae_mem h
  rw [← hQ, ← withDensity_likelihoodRatio]
  exact withDensity_absolutelyContinuous _ _

/-- When `Q ≪ P`, the likelihood ratio is almost everywhere under `Q` the exponential of the
log-likelihood ratio. -/
theorem likelihoodRatio_ae_eq_ofReal_exp_llr [SigmaFinite Q] [SigmaFinite P] (hQP : Q ≪ P) :
    likelihoodRatio Q P =ᵐ[Q] fun ω ↦ ENNReal.ofReal (Real.exp (llr Q P ω)) := by
  filter_upwards [hQP.ae_le (likelihoodRatio_ae_eq_rnDeriv Q P), exp_llr_of_ac Q P hQP,
    hQP.ae_le (Measure.rnDeriv_lt_top Q P)] with ω h1 h2 h3
  rw [h1, h2, ENNReal.ofReal_toReal h3.ne]

/-- At a point charged by `Q` or by `P`, the likelihood ratio is the quotient of the masses. -/
theorem likelihoodRatio_eq_div_of_measure_singleton_ne_zero [SigmaFinite Q] [SigmaFinite P] {ω : Ω}
    (hω : (Q + P) {ω} ≠ 0) : likelihoodRatio Q P ω = Q {ω} / P {ω} := by
  rw [likelihoodRatio_def]
  dsimp only
  rw [← ENNReal.mul_div_mul_right _ _ hω (measure_singleton_lt_top).ne,
    Measure.rnDeriv_mul_measure_singleton hω, Measure.rnDeriv_mul_measure_singleton hω]

end MeasureTheory
