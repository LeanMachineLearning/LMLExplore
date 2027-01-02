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
* `MeasureTheory.inv_likelihoodRatio_ae_eq`: its inverse is the likelihood ratio of `P` against `Q`.
* `MeasureTheory.ae_likelihoodRatio_ne_top`, `MeasureTheory.ae_likelihoodRatio_ne_zero`: it is
  finite almost everywhere under `P` and positive almost everywhere under `Q`.
  `MeasureTheory.absolutelyContinuous_iff_ae_likelihoodRatio_ne_top`: it is finite almost everywhere
  under `Q` exactly when `Q ≪ P`.
* `MeasureTheory.withDensity_likelihoodRatio`, `MeasureTheory.withDensity_inv_likelihoodRatio`:
  where it is finite, it is the density of `Q` with respect to `P`, and where it is positive, its
  inverse is the density of `P` with respect to `Q`. Hence
  `MeasureTheory.withDensity_likelihoodRatio_le` and
  `MeasureTheory.withDensity_inv_likelihoodRatio_le`: the measures `(q / p) P` and `(p / q) Q` are
  at most `Q` and `P`.
* `MeasureTheory.ae_likelihoodRatio_ne_zero_imp_iff`: a property holds almost everywhere under `P`
  where it is positive if and only if it holds almost everywhere under `Q` where it is finite.
* `MeasureTheory.lintegral_likelihoodRatio_mul_add_setLIntegral`: the change of measure for
  integrals, with a term for the set where the likelihood ratio is infinite, and no measurability
  assumption on the integrand.
* `MeasureTheory.lintegral_le_mul_of_likelihoodRatio_le`,
  `MeasureTheory.mul_lintegral_le_of_le_likelihoodRatio`: a bound `c` on the likelihood ratio where
  `f ≠ 0`, finite and `Q`-almost everywhere for the upper bound, `P`-almost everywhere for the lower
  bound, bounds `∫⁻ f ∂Q` by `c * ∫⁻ f ∂P`.
* `MeasureTheory.tendsto_iSup_measure_lt_likelihoodRatio_iff`: for a finite measure `Q`, the sets of
  small `P`-measure have a small `Q`-measure, uniformly over `P ∈ S`, if and only if
  `⨆ P ∈ S, Q {q / p > c}` tends to `0` as `c → ∞`.
* `MeasureTheory.likelihoodRatio_eq_div_of_measure_singleton_ne_zero`: at an atom of `Q + P`, it is
  the quotient of the masses.
* `MeasureTheory.inv_prod_likelihoodRatio_mul_prod_measure_singleton_le`: at points `x i`, the
  product of the masses under measures `Q i`, divided by the product of the likelihood ratios of
  `Q i` against `P i`, is at most the product of the masses under the `P i`.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/LikelihoodRatio.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measures are finite in most
statements. `MeasureTheory.tendsto_iSup_measure_lt_likelihoodRatio_iff` is not in that file.

## Tags

likelihood ratio, Radon–Nikodym derivative, change of measure
-/

public section

open Filter
open scoped ENNReal NNReal Topology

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

/-- **The likelihood ratio does not depend on the reference measure**: for every σ-finite measure
`ξ` that dominates `Q` and `P`, it is almost everywhere, under `Q` and under `P`, the quotient of
their densities with respect to `ξ`. -/
theorem likelihoodRatio_ae_eq_rnDeriv_div_rnDeriv [SigmaFinite Q] [SigmaFinite P] {ξ : Measure Ω}
    [SigmaFinite ξ] (hQ : Q ≪ ξ) (hP : P ≪ ξ) :
    likelihoodRatio Q P =ᵐ[Q + P] fun ω ↦ Q.rnDeriv ξ ω / P.rnDeriv ξ ω :=
  (Measure.rnDeriv_div_rnDeriv_eq_div_rnDeriv_add hQ hP).symm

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
theorem inv_likelihoodRatio_ae_eq (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    (fun ω ↦ (likelihoodRatio Q P ω)⁻¹) =ᵐ[Q + P] likelihoodRatio P Q := by
  filter_upwards [Measure.rnDeriv_add_rnDeriv_ae_eq_one Q P] with ω h
  have hq : Q.rnDeriv (Q + P) ω ≠ ∞ := fun hq ↦ by simp [hq] at h
  have hp : P.rnDeriv (Q + P) ω ≠ ∞ := fun hp ↦ by simp [hp] at h
  rw [likelihoodRatio_def, likelihoodRatio_def, add_comm P Q]
  refine ENNReal.inv_div (.inl hp) ?_
  by_contra! h0
  simp [h0] at h

/-- The likelihood ratio of a measure against itself is almost everywhere `1`. -/
theorem likelihoodRatio_self_ae_eq (P : Measure Ω) [SigmaFinite P] :
    likelihoodRatio P P =ᵐ[P] 1 := by
  filter_upwards [(Measure.AbsolutelyContinuous.rfl.add_right P).ae_le
    (Measure.rnDeriv_add_rnDeriv_ae_eq_one P P)] with ω h
  exact ENNReal.div_self (fun h0 ↦ by simp [h0] at h) fun h0 ↦ by simp [h0] at h

/-- Almost everywhere under `P`, the likelihood ratio of `Q` against `P` is the Radon–Nikodym
derivative `Q.rnDeriv P`. -/
theorem likelihoodRatio_ae_eq_rnDeriv (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    likelihoodRatio Q P =ᵐ[P] Q.rnDeriv P :=
  (Measure.rnDeriv_eq_div' (Measure.AbsolutelyContinuous.rfl.add_right' Q)).symm

/-- The likelihood ratio of `Q` against `P` is finite almost everywhere under `P`. -/
theorem ae_likelihoodRatio_ne_top (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    ∀ᵐ ω ∂P, likelihoodRatio Q P ω ≠ ∞ := by
  filter_upwards [likelihoodRatio_ae_eq_rnDeriv Q P, Measure.rnDeriv_ne_top Q P] with ω h1 h2
  rwa [h1]

/-- The likelihood ratio of `Q` against `P` is positive almost everywhere under `Q`. -/
theorem ae_likelihoodRatio_ne_zero (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    ∀ᵐ ω ∂Q, likelihoodRatio Q P ω ≠ 0 := by
  filter_upwards [ae_likelihoodRatio_ne_top P Q,
    (Measure.AbsolutelyContinuous.rfl.add_right P).ae_le (inv_likelihoodRatio_ae_eq Q P)]
    with ω h1 h2
  rwa [← h2, ENNReal.inv_ne_top] at h1

/-- The set where the likelihood ratio is finite is measurable. -/
lemma measurableSet_likelihoodRatio_ne_top (Q P : Measure Ω) :
    MeasurableSet {ω | likelihoodRatio Q P ω ≠ ∞} :=
  (measurable_likelihoodRatio Q P (measurableSet_singleton ∞)).compl

/-- The set where the likelihood ratio is positive is measurable. -/
lemma measurableSet_likelihoodRatio_ne_zero (Q P : Measure Ω) :
    MeasurableSet {ω | likelihoodRatio Q P ω ≠ 0} :=
  (measurable_likelihoodRatio Q P (measurableSet_singleton 0)).compl

/-- **The likelihood ratio as a density**: the restriction of `Q` to the set where the likelihood
ratio of `Q` against `P` is finite has the likelihood ratio as density with respect to `P`. -/
theorem withDensity_likelihoodRatio (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    P.withDensity (likelihoodRatio Q P) = Q.restrict {ω | likelihoodRatio Q P ω ≠ ∞} := by
  have hs := measurableSet_likelihoodRatio_ne_top Q P
  have hQ : Q ≪ Q + P := .add_right .rfl P
  have hP : P ≪ Q + P := .add_right' .rfl Q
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
`Q` is the restriction of `P` to the set where the likelihood ratio is positive. -/
theorem withDensity_inv_likelihoodRatio (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    Q.withDensity (fun ω ↦ (likelihoodRatio Q P ω)⁻¹) =
      P.restrict {ω | likelihoodRatio Q P ω ≠ 0} := by
  have h := inv_likelihoodRatio_ae_eq Q P
  rw [withDensity_congr_ae ((Measure.AbsolutelyContinuous.rfl.add_right P).ae_le h),
    withDensity_likelihoodRatio]
  refine Measure.restrict_congr_set ?_
  filter_upwards [(Measure.AbsolutelyContinuous.rfl.add_right' Q).ae_le h] with ω hω
  simp only [← hω, ne_eq, ENNReal.inv_eq_top]

/-- The measure with density the inverse of the likelihood ratio of `Q` against `P` with respect to
`Q` is at most `P`. -/
theorem withDensity_inv_likelihoodRatio_le (Q P : Measure Ω) [SigmaFinite Q] [SigmaFinite P] :
    Q.withDensity (fun ω ↦ (likelihoodRatio Q P ω)⁻¹) ≤ P :=
  (withDensity_inv_likelihoodRatio Q P).trans_le Measure.restrict_le_self

/-- A property holds `P`-almost everywhere where the likelihood ratio of `Q` against `P` is positive
if and only if it holds `Q`-almost everywhere where the likelihood ratio is finite. -/
theorem ae_likelihoodRatio_ne_zero_imp_iff [SigmaFinite Q] [SigmaFinite P] {p : Ω → Prop} :
    (∀ᵐ ω ∂P, likelihoodRatio Q P ω ≠ 0 → p ω) ↔ ∀ᵐ ω ∂Q, likelihoodRatio Q P ω ≠ ∞ → p ω := by
  rw [← ae_withDensity_iff (measurable_likelihoodRatio Q P), withDensity_likelihoodRatio,
    ae_restrict_iff' (measurableSet_likelihoodRatio_ne_top Q P)]
  simp only [Set.mem_ofPred_eq]

/-- **Change of measure without absolute continuity**: an integral under `Q` is the integral under
`P` with the likelihood ratio as a factor, plus the integral under `Q` on the set where the
likelihood ratio is infinite. The integrand is not assumed to be measurable. -/
theorem lintegral_likelihoodRatio_mul_add_setLIntegral (Q P : Measure Ω) [SigmaFinite Q]
    [SigmaFinite P] (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, likelihoodRatio Q P ω * f ω ∂P + ∫⁻ ω in {ω | likelihoodRatio Q P ω = ∞}, f ω ∂Q =
      ∫⁻ ω, f ω ∂Q := by
  have h := lintegral_withDensity_eq_lintegral_mul_non_measurable P (measurable_likelihoodRatio Q P)
    ((ae_likelihoodRatio_ne_top Q P).mono fun _ hω ↦ hω.lt_top) f
  simp only [Pi.mul_apply] at h
  rw [← h, withDensity_likelihoodRatio, add_comm]
  exact lintegral_add_compl f (measurable_likelihoodRatio Q P (measurableSet_singleton ∞))

/-- If the likelihood ratio of `Q` against `P` is `Q`-almost everywhere at most `c ≠ ∞` where `f` is
not `0`, then the integral of `f` under `Q` is at most `c` times its integral under `P`. -/
theorem lintegral_le_mul_of_likelihoodRatio_le [SigmaFinite Q] [SigmaFinite P] {f : Ω → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ∀ᵐ ω ∂Q, f ω ≠ 0 → likelihoodRatio Q P ω ≤ c) :
    ∫⁻ ω, f ω ∂Q ≤ c * ∫⁻ ω, f ω ∂P := by
  have h0 : ∫⁻ ω in {ω | likelihoodRatio Q P ω = ∞}, f ω ∂Q = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff'
      (measurable_likelihoodRatio Q P (measurableSet_singleton ∞))).2 ?_)
    filter_upwards [h] with ω hω hωtop
    by_contra h0
    exact hc (top_le_iff.1 (hωtop.symm.trans_le (hω h0)))
  rw [← lintegral_likelihoodRatio_mul_add_setLIntegral Q P f, h0, add_zero,
    ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_likelihoodRatio_ne_zero_imp_iff.2 (h.mono fun _ hω _ ↦ hω)] with ω hω
  rcases eq_or_ne (f ω) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (likelihoodRatio Q P ω) 0 with h1 | h1
  · simp [h1]
  · exact mul_le_mul_left (hω h1 h0) _

/-- If the likelihood ratio of `Q` against `P` is `P`-almost everywhere at least `c` where `f` is
not `0`, then the integral of `f` under `Q` is at least `c` times its integral under `P`. -/
theorem mul_lintegral_le_of_le_likelihoodRatio [SigmaFinite Q] [SigmaFinite P] {f : Ω → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ᵐ ω ∂P, f ω ≠ 0 → c ≤ likelihoodRatio Q P ω) :
    c * ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, f ω ∂Q := by
  rw [← lintegral_likelihoodRatio_mul_add_setLIntegral Q P f]
  refine (lintegral_const_mul_le _ _).trans (le_add_right (lintegral_mono_ae ?_))
  filter_upwards [h] with ω hω
  rcases eq_or_ne (f ω) 0 with h0 | h0
  · simp [h0]
  · exact mul_le_mul_left (hω h0) _

/-- `Q` is absolutely continuous with respect to `P` exactly when the likelihood ratio of `Q`
against `P` is finite almost everywhere under `Q`. -/
theorem absolutelyContinuous_iff_ae_likelihoodRatio_ne_top [SigmaFinite Q] [SigmaFinite P] :
    Q ≪ P ↔ ∀ᵐ ω ∂Q, likelihoodRatio Q P ω ≠ ∞ := by
  refine ⟨fun h ↦ h.ae_le (ae_likelihoodRatio_ne_top Q P), fun h ↦ ?_⟩
  have hQ : Q.restrict {ω | likelihoodRatio Q P ω ≠ ∞} = Q := Measure.restrict_eq_self_of_ae_mem h
  rw [← hQ, ← withDensity_likelihoodRatio]
  exact withDensity_absolutelyContinuous _ _

/-- **Absolute continuity, uniform over the dominating measure.** For a finite measure `Q` and a set
`S` of σ-finite measures, the sets of small `P`-measure have a small `Q`-measure, uniformly over
`P ∈ S`, exactly when `⨆ P ∈ S, Q {q / p > c}` tends to `0` as `c → ∞`. -/
theorem tendsto_iSup_measure_lt_likelihoodRatio_iff [IsFiniteMeasure Q] {S : Set (Measure Ω)}
    (hS : ∀ P ∈ S, SigmaFinite P) :
    Tendsto (fun c : ℝ≥0 ↦ ⨆ P ∈ S, Q {ω | c < likelihoodRatio Q P ω}) atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S, ∀ s, MeasurableSet s → P s ≤ δ → Q s ≤ ε := by
  rw [ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨c, hc, hc₀⟩ :=
      ((h (ε / 2) (ENNReal.half_pos hε.ne')).and (eventually_gt_atTop 0)).exists
    refine ⟨ε / 2 / c, ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' ENNReal.coe_ne_top,
      fun P hP s hs hPs ↦ ?_⟩
    have := hS P hP
    have hsc : MeasurableSet (s \ {ω | c < likelihoodRatio Q P ω}) :=
      hs.diff (measurable_likelihoodRatio Q P measurableSet_Ioi)
    have h1 : Q (s \ {ω | c < likelihoodRatio Q P ω}) ≤
        c * P (s \ {ω | c < likelihoodRatio Q P ω}) := by
      simp only [← lintegral_indicator_one hsc]
      exact lintegral_le_mul_of_likelihoodRatio_le ENNReal.coe_ne_top
        (ae_of_all _ fun ω hω ↦ not_lt.1 (Set.mem_of_indicator_ne_zero hω).2)
    calc Q s
    _ ≤ Q (s \ {ω | c < likelihoodRatio Q P ω}) + Q {ω | c < likelihoodRatio Q P ω} :=
      (measure_mono (Set.subset_sdiff_union _ _)).trans (measure_union_le _ _)
    _ ≤ c * (ε / 2 / c) + ε / 2 := by
      grw [h1, measure_mono Set.sdiff_subset, hPs]
      gcongr
      exact (iSup₂_le_iff.1 hc) P hP
    _ ≤ ε := by grw [ENNReal.mul_div_le, ENNReal.add_halves]
  · obtain ⟨δ, hδ, h⟩ := h ε hε
    have hlim : Tendsto (fun c : ℝ≥0 ↦ Q Set.univ / c) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (ENNReal.tendsto_coe_nhds_top.2 tendsto_id)
        (.inr (measure_ne_top Q Set.univ))
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim δ hδ, eventually_gt_atTop 0] with c hc hc₀
    refine iSup₂_le fun P hP ↦ ?_
    have := hS P hP
    have hm : MeasurableSet {ω | c < likelihoodRatio Q P ω} :=
      measurable_likelihoodRatio Q P measurableSet_Ioi
    refine h P hP _ hm (le_trans ?_ hc)
    rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using hc₀.ne')) (.inl ENNReal.coe_ne_top),
      mul_comm, ← lintegral_indicator_one hm]
    exact (mul_lintegral_le_of_le_likelihoodRatio (ae_of_all _ fun ω hω ↦
      (Set.mem_ofPred_eq.mp (Set.mem_of_indicator_ne_zero hω)).le)).trans
        ((lintegral_indicator_one hm).trans_le (measure_mono (Set.subset_univ _)))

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

/-- **Change of measure at a point of a product**: at finitely many points `x i`, the product of the
masses under the measures `Q i`, divided by the product of the likelihood ratios of `Q i` against
`P i`, is at most the product of the masses under the `P i`. It can be smaller when some `x i` has
mass zero under `Q i`. -/
theorem inv_prod_likelihoodRatio_mul_prod_measure_singleton_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (s : Finset ι) (Q P : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (Q i)]
    [∀ i, SigmaFinite (P i)] (x : ∀ i, Ω i) :
    (∏ i ∈ s, likelihoodRatio (Q i) (P i) (x i))⁻¹ * ∏ i ∈ s, Q i {x i} ≤ ∏ i ∈ s, P i {x i} := by
  by_cases h0 : ∏ i ∈ s, Q i {x i} = 0
  · simp [h0]
  have hQ (i) (hi : i ∈ s) : Q i {x i} ≠ 0 := Finset.prod_ne_zero_iff.1 h0 i hi
  have hLR (i) (hi : i ∈ s) : likelihoodRatio (Q i) (P i) (x i) = Q i {x i} / P i {x i} :=
    likelihoodRatio_eq_div_of_measure_singleton_ne_zero (by simp [hQ i hi])
  rw [ENNReal.prod_inv_distrib fun i hi _ _ _ ↦ .inl ?_, ← Finset.prod_mul_distrib]
  · refine Finset.prod_le_prod fun i hi ↦ ?_
    rw [hLR i hi, ENNReal.inv_div (.inl measure_singleton_lt_top.ne) (.inr (hQ i hi))]
    exact ENNReal.mul_le_of_le_div le_rfl
  · rw [hLR i hi]
    exact (ENNReal.div_pos (hQ i hi) measure_singleton_lt_top.ne).ne'

end MeasureTheory
