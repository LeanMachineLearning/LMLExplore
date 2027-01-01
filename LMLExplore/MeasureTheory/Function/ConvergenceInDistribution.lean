/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Data.EReal.Basic
import LMLExplore.MeasureTheory.Function.UniformIntegrable
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Layercake
import LMLExplore.MeasureTheory.Measure.Interval
import LMLExplore.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Means, tails and scales along convergence in distribution

Let the variables `X i` converge in distribution to `Z`. They may be defined on different
probability spaces. This file compares the means of `X i` with the mean of `Z`:
- the means converge if the `X i` are uniformly integrable;
- without uniform integrability, Fatou's lemma remains: `E[‖Z‖] ≤ liminf E[‖X i‖]`;
- for real variables, a bound of the means in one direction needs the uniform integrability of one
  tail only: if the negative parts are uniformly integrable, then `E[Z] ≤ liminf E[X i]`.

The one-sided bound does not need the convergence in distribution, only the inequality
`P(y < Z) ≤ liminf P(y < X i)` for every real `y`: the `X i` are asymptotically stochastically
larger than `Z`. It is first stated for variables with values in `[-∞, ∞]` and for Statlib's
extended integral `∫ᵉ`, so that `E[Z]` may be infinite. By
`MeasureTheory.le_measure_liminf_of_limsup_measure_compl_le`, the inequality follows from
`limsup P(X i ≤ y) ≤ P(Z ≤ y)`.

Uniform integrability is stated in two ways. For variables on one probability space it is Mathlib's
`UnifIntegrable`; it is weaker than `UniformIntegrable`, which adds a bound on the norms in `L¹`.
For variables on different spaces it is the condition on the tails: for every `ε > 0` there is a
level `R` such that eventually `E[‖X i‖; R ≤ ‖X i‖] ≤ ε`, and for the negative parts, eventually
`E[-X i; X i ≤ -R] ≤ ε`.

The file also describes the convergence in distribution to a real variable `V` by the two families
of bounds `limsup P(X i ≤ y) ≤ P(V ≤ y)` and `limsup P(y ≤ X i) ≤ P(y ≤ V)`, for every real `y`.
Each family has a meaning of its own, and the two are often proved by different arguments. The level
`y` may be replaced by levels that converge to `y`, and the variables `X i` may be of the form
`(T i - c i) / s i` with `T i` valued in `[-∞, ∞]`.

Finally the file replaces a deterministic scale by an equivalent one, again for variables on
different probability spaces: if `T i / s i` converges in distribution and the scales `s` and `s'`
are equivalent, then `T i / s' i` has the same limit. Hence a limit that is proved for one scale can
be stated with a simpler equivalent of it. The same holds for one-sided bounds of the tails.

## Main statements

* `MeasureTheory.TendstoInDistribution.lintegral_comp_le_liminf`: **Fatou's lemma** for the
  convergence in distribution, `E[f Z] ≤ liminf E[f (X i)]` for a lower semicontinuous function `f`
  with values in `ℝ≥0∞`; `MeasureTheory.TendstoInDistribution.lintegral_eNorm_le_liminf` is the case
  of the norm.
* `MeasureTheory.TendstoInDistribution.tendsto_integral_of_forall_exists_setLIntegral_eNorm_le` and
  `MeasureTheory.TendstoInDistribution.tendsto_integral_of_unifIntegrable`: the means converge if
  the variables, with values in a separable normed space, are uniformly integrable.
* `MeasureTheory.TendstoInDistribution.integrable_of_forall_exists_setLIntegral_eNorm_le` and
  `MeasureTheory.TendstoInDistribution.integrable_of_unifIntegrable`: the limit is integrable.
* `MeasureTheory.eintegral_le_liminf_eintegral_of_forall_measure_lt_le_liminf_measure`: the
  one-sided bound, for variables with values in `[-∞, ∞]` that are asymptotically stochastically
  larger than `Z`, and
  `MeasureTheory.eventually_lt_integral_of_forall_measure_lt_le_liminf_measure`, for integrable real
  variables.
* `MeasureTheory.TendstoInDistribution.eintegral_comp_le_liminf`: the one-sided bound for `f (X i)`,
  with `f` a lower semicontinuous function with values in `[-∞, ∞]`.
* `MeasureTheory.TendstoInDistribution.eventually_lt_integral_of_unifIntegrable_negPart` and
  `MeasureTheory.TendstoInDistribution.eventually_integral_lt_of_unifIntegrable_posPart`: the
  one-sided bounds for real variables that converge in distribution.
* `MeasureTheory.TendstoInDistribution.limsup_measure_preimage_le_of_isClosed`: if the variables
  converge in distribution, then `limsup P(X i ∈ F) ≤ P(Z ∈ F)` for `F` closed;
  `MeasureTheory.TendstoInDistribution.limsup_measure_sub_mul_le_le` and
  `MeasureTheory.TendstoInDistribution.limsup_measure_le_sub_mul_le` are the bounds of the tails for
  variables bounded by `a i - U i` with probability tending to `1`, where `U i / r i` converges in
  distribution.
* `MeasureTheory.tendstoInDistribution_of_limsup_measure_le`: real variables converge in
  distribution to `V` if `limsup P(X i ≤ y) ≤ P(V ≤ y)` and `limsup P(y ≤ X i) ≤ P(y ≤ V)` for every
  `y`, along a countably generated filter;
  `MeasureTheory.tendstoInDistribution_toReal_sub_div_of_limsup_measure_le` is the version for
  variables with values in `[-∞, ∞]`, centered and scaled.
* `MeasureTheory.TendstoInDistribution.tendsto_measure_coe_toReal_ne`: if `(a i - T i) / r i`
  converges in distribution, for variables `T i` with values in `[-∞, ∞]` replaced by their real
  values, and if `a i / r i → ∞`, then `T i` is real with probability tending to `1`.
* `MeasureTheory.limsup_measure_le_of_monotone_of_tendsto` and
  `MeasureTheory.limsup_measure_le_of_antitone_of_tendsto`: in these bounds, a fixed level can be
  replaced by levels that converge to it.
* `MeasureTheory.TendstoInDistribution.inv_smul_of_isEquivalent` and
  `MeasureTheory.TendstoInDistribution.div_of_isEquivalent`: if `T i / s i` converges in
  distribution and the scales `s` and `s'` are equivalent, then `T i / s' i` has the same limit, for
  variables with values in a separable normed space and for real variables.
* `MeasureTheory.limsup_measure_le_add_mul_le_of_isEquivalent`: the one-sided bounds
  `limsup P(T i ≤ c i + y * s i) ≤ P(V ≤ y)` for every `y` remain true for a scale `s'` equivalent
  to `s` and eventually positive.

## Implementation notes

The means converge because the laws converge for the `1`-Wasserstein distance: Tau Ceti has this for
laws that converge weakly and whose first moments converge, along any filter, and the distance
between the means is at most the Wasserstein distance.

The one-sided bound is Fatou's lemma from the tails,
`MeasureTheory.lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure`, for the
positive parts of `X i + R`, with `R` so large that the negative parts of `X i + R` have small
means.

This file is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Function/ConvergenceInDistributionIntegral.lean` and
`EValuesResearch/ForLMLExplore/MeasureTheory/Function/ConvergenceInDistributionTail.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which have the statements for real variables on
one probability space and countably generated filters.
The changes of scale generalize two lemmas of
`EValuesResearch/Results/SecondOrderRate/SqrtScale.lean` in the same repository. The convergence in
distribution from the two families of bounds generalizes lemmas of `ConvergenceInDistributionTail`
at commit `d64e10e`.

## References

* [Bil95] P. Billingsley, *Probability and Measure*, 3rd ed., Wiley (1995), Section 25.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {ι E Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}

/-! ### One-sided bounds from the tails -/

section OneSided

/-- If the tail of `Y` below `-R` has mean at most `ε`, then the mean of the positive part of
`Y + R` is at most `E[Y] + R + ε`. -/
private lemma lintegral_toENNReal_add_le_eintegral_add {P : Measure Ω'} [IsProbabilityMeasure P]
    {Y : Ω' → EReal} (hY : AEMeasurable Y P) {R ε : ℝ≥0}
    (htail : ∫⁻ ω in {ω | Y ω ≤ -(R : ℝ)}, (-Y ω).toENNReal ∂P ≤ ε) :
    ∫⁻ ω, (Y ω + (R : ℝ)).toENNReal ∂P ≤ ∫ᵉ ω, Y ω ∂P + ((R + ε : ℝ) : EReal) := by
  have hneg : ∫⁻ ω, (-(Y ω + (R : ℝ))).toENNReal ∂P ≤ ε := by
    refine le_trans (le_trans (lintegral_mono fun ω ↦ ?_) (lintegral_indicator_le _ _)) htail
    by_cases hω : Y ω ≤ -(R : ℝ)
    · rw [indicator_of_mem (by exact hω)]
      exact EReal.toENNReal_le_toENNReal <| EReal.neg_le_neg_iff.2 <|
        le_add_of_nonneg_right (by positivity)
    · rw [EReal.toENNReal_of_nonpos]
      · exact zero_le
      have h0 : (-(R : ℝ) : EReal) + (R : ℝ) ≤ Y ω + (R : ℝ) := by gcongr; exact (not_le.1 hω).le
      rwa [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
        ← EReal.neg_le_zero] at h0
  lift ∫⁻ ω, (-(Y ω + (R : ℝ))).toENNReal ∂P to ℝ≥0
    using (hneg.trans_lt ENNReal.coe_lt_top).ne with N hN
  rw [EReal.coe_add, ← add_assoc, ← eintegral_add_const hY (by simp) (by simp),
    eintegral, ← hN, EReal.coe_nnreal_eq_coe_real]
  calc _ = _ := (EReal.sub_add_cancel (b := N)).symm
  _ ≤ _ := by gcongr; exact_mod_cast hneg

/-- **Fatou's lemma with one uniformly integrable tail.** Let the variables `X i` and `Z` have
values in `[-∞, ∞]`, with `P(y < Z) ≤ liminf P(y < X i)` for every real `y`: the `X i` are
asymptotically stochastically larger than `Z`. Suppose that the negative parts of the `X i` are
uniformly integrable: for every `ε > 0` there is `R` such that eventually
`E[-X i; X i ≤ -R] ≤ ε`. Then `E[Z] ≤ liminf E[X i]`. -/
theorem eintegral_le_liminf_eintegral_of_forall_measure_lt_le_liminf_measure
    {X : ∀ i, Ω i → EReal} {Z : Ω' → EReal} (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hZ : AEMeasurable Z μ')
    (h : ∀ y : ℝ, μ' {ω | y < Z ω} ≤ liminf (fun i ↦ μ i {ω | y < X i ω}) l)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ ω in {ω | X i ω ≤ -(R : ℝ)}, (-X i ω).toENNReal ∂μ i ≤ ε) :
    ∫ᵉ ω, Z ω ∂μ' ≤ liminf (fun i ↦ ∫ᵉ ω, X i ω ∂μ i) l := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨b, hcb, hb⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  rw [EReal.coe_lt_coe_iff] at hcb
  obtain ⟨R, hR⟩ := htail (b - c).toNNReal (by simpa)
  -- Step 1: Fatou's lemma for the positive parts of `X i + R`.
  have h1 : ∫⁻ ω, (Z ω + (R : ℝ)).toENNReal ∂μ' ≤
      liminf (fun i ↦ ∫⁻ ω, (X i ω + (R : ℝ)).toENNReal ∂μ i) l := by
    refine lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure
      (fun i ↦ ((hX i).add_const _).ereal_toENNReal) (hZ.add_const _).ereal_toENNReal fun t ↦ ?_
    induction t with
    | top => simp
    | coe t =>
      simpa only [EReal.lt_toENNReal_iff, EReal.coe_nnreal_eq_coe_real, EReal.coe_sub,
        EReal.sub_lt_iff (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))] using h (t - R)
  -- Step 2: eventually, the mean of the positive part of `X i + R` is at least `b + R`.
  have h2 : ∀ᶠ i in l, ((b + R : ℝ) : EReal) ≤ ∫⁻ ω, (X i ω + (R : ℝ)).toENNReal ∂μ i := by
    rcases le_or_gt (b + R) 0 with hbR | hbR
    · exact .of_forall fun i ↦ (EReal.coe_nonpos.2 hbR).trans (by positivity)
    have hofReal : (ENNReal.ofReal (b + R) : EReal) = ((b + R : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hbR.le]
    have hZR : ENNReal.ofReal (b + R) < ∫⁻ ω, (Z ω + (R : ℝ)).toENNReal ∂μ' := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, hofReal, ← eintegral_coe_ennreal, EReal.coe_add]
      refine (EReal.add_lt_add_right_coe hb R).trans_le ?_
      rw [← eintegral_add_const hZ (by simp) (by simp)]
      gcongr with ω
      exact EReal.coe_toENNReal_eq_max.ge.trans' (le_max_right _ _)
    refine (eventually_lt_of_lt_liminf (hZR.trans_le h1)).mono fun i hi ↦ ?_
    rw [← hofReal]
    exact_mod_cast hi.le
  -- Step 3: the negative part of `X i + R` has mean at most `b - c`.
  filter_upwards [hR, h2] with i hi hi'
  have h3 := EReal.sub_le_of_le_add (hi'.trans (lintegral_toENNReal_add_le_eintegral_add (hX i) hi))
  rwa [← EReal.coe_sub, Real.coe_toNNReal _ (sub_nonneg.2 hcb.le),
    show b + R - (R + (b - c)) = c by ring] at h3

/-- **Fatou's lemma with one uniformly integrable tail**, for integrable real variables. Suppose
that `P(y < Z) ≤ liminf P(y < X i)` for every real `y`, and that the negative parts of the `X i`
are uniformly integrable: for every `ε > 0` there is `R` such that eventually
`E[-X i; X i ≤ -R] ≤ ε`. Then every `c < E[Z]` is eventually less than `E[X i]`. -/
theorem eventually_lt_integral_of_forall_measure_lt_le_liminf_measure
    {X : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hXi : ∀ᶠ i in l, Integrable (X i) (μ i)) (hZ : Integrable Z μ')
    (h : ∀ y, μ' {ω | y < Z ω} ≤ liminf (fun i ↦ μ i {ω | y < X i ω}) l)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ ω in {ω | X i ω ≤ -R}, ENNReal.ofReal (-X i ω) ∂μ i ≤ ε) {c : ℝ}
    (hc : c < ∫ ω, Z ω ∂μ') : ∀ᶠ i in l, c < ∫ ω, X i ω ∂μ i := by
  have key := eintegral_le_liminf_eintegral_of_forall_measure_lt_le_liminf_measure (l := l)
    (fun i ↦ (hX i).coe_real_ereal) hZ.aemeasurable.coe_real_ereal (by simpa using h)
    (by simpa only [← EReal.coe_neg, EReal.coe_le_coe_iff, EReal.real_coe_toENNReal] using htail)
  rw [eintegral_eq_integral hZ] at key
  filter_upwards [eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 hc).trans_le key), hXi]
    with i hi hi'
  rwa [eintegral_eq_integral hi', EReal.coe_lt_coe_iff] at hi

end OneSided

namespace TendstoInDistribution

variable {mE : MeasurableSpace E} {X : ∀ i, Ω i → E} {Z : Ω' → E}

section Fatou

variable [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]

/-- **Portmanteau theorem** for open sets and variables that converge in distribution:
`P(Z ∈ G) ≤ liminf P(X i ∈ G)` for `G` open. -/
theorem measure_preimage_le_liminf_of_isOpen (h : TendstoInDistribution X l Z μ μ') {G : Set E}
    (hG : IsOpen G) : μ' (Z ⁻¹' G) ≤ liminf (fun i ↦ μ i (X i ⁻¹' G)) l := by
  simpa only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hG.measurableSet,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hG.measurableSet]
    using ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG

/-- **Portmanteau theorem** for closed sets and variables that converge in distribution:
`limsup P(X i ∈ F) ≤ P(Z ∈ F)` for `F` closed. -/
theorem limsup_measure_preimage_le_of_isClosed (h : TendstoInDistribution X l Z μ μ') {F : Set E}
    (hF : IsClosed F) : limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ μ' (Z ⁻¹' F) := by
  simpa only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF.measurableSet,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hF.measurableSet]
    using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF

/-- **Fatou's lemma for the convergence in distribution**: if the variables `X i` converge in
distribution to `Z` and `f` is lower semicontinuous with values in `ℝ≥0∞`, then
`E[f Z] ≤ liminf E[f (X i)]`. -/
theorem lintegral_comp_le_liminf (h : TendstoInDistribution X l Z μ μ') {f : E → ℝ≥0∞}
    (hf : LowerSemicontinuous f) :
    ∫⁻ ω, f (Z ω) ∂μ' ≤ liminf (fun i ↦ ∫⁻ ω, f (X i ω) ∂μ i) l :=
  lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure
    (fun i ↦ hf.measurable.comp_aemeasurable (h.forall_aemeasurable i))
    (hf.measurable.comp_aemeasurable h.aemeasurable_limit)
    fun t ↦ h.measure_preimage_le_liminf_of_isOpen (hf.isOpen_preimage t)

/-- **Fatou's lemma for the convergence in distribution, with one uniformly integrable tail.** Let
the variables `X i` converge in distribution to `Z`, and let `f` be lower semicontinuous with values
in `[-∞, ∞]`, such that the negative parts of the `f (X i)` are uniformly integrable: for every
`ε > 0` there is `R` such that eventually `E[-f (X i); f (X i) ≤ -R] ≤ ε`. Then
`E[f Z] ≤ liminf E[f (X i)]`. -/
theorem eintegral_comp_le_liminf (h : TendstoInDistribution X l Z μ μ') {f : E → EReal}
    (hf : LowerSemicontinuous f)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ ω in {ω | f (X i ω) ≤ -(R : ℝ)}, (-f (X i ω)).toENNReal ∂μ i ≤ ε) :
    ∫ᵉ ω, f (Z ω) ∂μ' ≤ liminf (fun i ↦ ∫ᵉ ω, f (X i ω) ∂μ i) l :=
  eintegral_le_liminf_eintegral_of_forall_measure_lt_le_liminf_measure
    (fun i ↦ hf.measurable.comp_aemeasurable (h.forall_aemeasurable i))
    (hf.measurable.comp_aemeasurable h.aemeasurable_limit)
    (fun y ↦ h.measure_preimage_le_liminf_of_isOpen (hf.isOpen_preimage y)) htail

end Fatou

section Means

variable [NormedAddCommGroup E] [OpensMeasurableSpace E]

/-- **Fatou's lemma for the convergence in distribution**, for the norm: if the variables `X i`
converge in distribution to `Z`, then `E[‖Z‖] ≤ liminf E[‖X i‖]` [Bil95, Theorem 25.11]. -/
theorem lintegral_eNorm_le_liminf (h : TendstoInDistribution X l Z μ μ') :
    ∫⁻ ω, ‖Z ω‖ₑ ∂μ' ≤ liminf (fun i ↦ ∫⁻ ω, ‖X i ω‖ₑ ∂μ i) l :=
  h.lintegral_comp_le_liminf continuous_eNorm.lowerSemicontinuous

/-- Uniform integrability gives uniformly small tails: if the `X i`, on one probability space,
converge in distribution and are uniformly integrable, then for every `ε > 0` there is a level `R`
such that eventually `E[‖X i‖; R ≤ ‖X i‖] ≤ ε`. A bound on the norms in `L¹` is not needed. -/
theorem exists_setLIntegral_eNorm_le_of_unifIntegrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → E}
    (h : TendstoInDistribution X l Z (fun _ ↦ P) μ') (hX : UnifIntegrable X 1 P) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ i in l, ∫⁻ ω in {ω | R ≤ ‖X i ω‖₊}, ‖X i ω‖ₑ ∂P ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := unifIntegrable_iff.1 hX ε hε
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto h.tendsto 0 hδ
  refine ⟨R, hR.mono fun i hi ↦ lintegral_eNorm_le_eLpNorm_one.trans (hδε i _ ?_)⟩
  have hs : MeasurableSet {y : E | R ≤ nnDist 0 y} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  rw [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hs] at hi
  simpa using hi

variable [SecondCountableTopology E]

/-- If the variables `X i` converge in distribution to `Z` along a nontrivial filter, and if for
every `ε > 0` there is a level `R` such that eventually `E[‖X i‖; R ≤ ‖X i‖] ≤ ε`, then `Z` is
integrable. -/
theorem integrable_of_forall_exists_setLIntegral_eNorm_le [l.NeBot]
    (h : TendstoInDistribution X l Z μ μ')
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ ω in {ω | R ≤ ‖X i ω‖₊}, ‖X i ω‖ₑ ∂μ i ≤ ε) : Integrable Z μ' := by
  obtain ⟨R, hR⟩ := htail 1 one_pos
  obtain ⟨C, hC⟩ := exists_eventually_lintegral_eNorm_le_of_eventually_setLIntegral_eNorm_le
    ENNReal.one_ne_top (.of_forall fun i ↦ prob_le_one) ENNReal.one_ne_top hR
  exact ⟨h.aemeasurable_limit.aestronglyMeasurable, h.lintegral_eNorm_le_liminf.trans_lt <|
    (liminf_le_of_frequently_le' hC.frequently).trans_lt ENNReal.coe_lt_top⟩

/-- **Convergence of the means along convergence in distribution** [Bil95, Theorem 25.12]. If the
variables `X i`, with values in a separable normed space, converge in distribution to `Z`, and if
for every `ε > 0` there is a level `R` such that eventually `E[‖X i‖; R ≤ ‖X i‖] ≤ ε`, then the
means of the `X i` converge to the mean of `Z`. The variables may be defined on different spaces. -/
theorem tendsto_integral_of_forall_exists_setLIntegral_eNorm_le [NormedSpace ℝ E]
    (h : TendstoInDistribution X l Z μ μ')
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ ω in {ω | R ≤ ‖X i ω‖₊}, ‖X i ω‖ₑ ∂μ i ≤ ε) :
    Tendsto (fun i ↦ ∫ ω, X i ω ∂μ i) l (𝓝 (∫ ω, Z ω ∂μ')) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hX := h.forall_aemeasurable
  have hZ := h.aemeasurable_limit
  have hZi := h.integrable_of_forall_exists_setLIntegral_eNorm_le htail
  have hXi : ∀ᶠ i in l, Integrable (X i) (μ i) := by
    obtain ⟨R, hR⟩ := htail 1 one_pos
    obtain ⟨C, hC⟩ := exists_eventually_lintegral_eNorm_le_of_eventually_setLIntegral_eNorm_le
      ENNReal.one_ne_top (.of_forall fun i ↦ prob_le_one) ENNReal.one_ne_top hR
    exact hC.mono fun i hi ↦ ⟨(hX i).aestronglyMeasurable, hi.trans_lt ENNReal.coe_lt_top⟩
  have hd : Measurable fun y : E ↦ edist 0 y ^ (1 : ℝ≥0∞).toReal :=
    ((continuous_const.edist continuous_id).measurable).pow_const _
  -- the first moments of the laws converge
  have hlim := TauCeti.tendsto_lintegral_edist_rpow (q := (1 : ℝ≥0∞).toReal) (by simp) h.tendsto 0
    fun ε hε ↦ by
      obtain ⟨R, hR⟩ := htail ε hε
      refine ⟨R, hR.mono fun i hi ↦ le_trans ?_ hi⟩
      have hs : MeasurableSet {y : E | R < nnDist 0 y} :=
        (isOpen_lt continuous_const (by fun_prop)).measurableSet
      rw [Measure.coe_toProbabilityMeasure, Measure.restrict_map_of_aemeasurable (hX i) hs,
        lintegral_map' hd.aemeasurable (hX i).restrict]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_zero_left]
      exact lintegral_mono_set fun ω (hω : R < nnDist 0 (X i ω)) ↦ by simpa using hω.le
  -- hence the laws converge for the `1`-Wasserstein distance
  have hW := TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
    one_ne_zero ENNReal.one_ne_top h.tendsto 0 (by
      rw [Measure.coe_toProbabilityMeasure, lintegral_map' hd.aemeasurable hZ]
      simpa only [ENNReal.toReal_one, ENNReal.rpow_one, edist_zero_left, eNorm_eq_nnNorm] using
        hZi.hasFiniteIntegral.ne) hlim
  refine tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hW (.of_forall fun i ↦ zero_le) (hXi.mono fun i hi ↦ ?_)
  have key := LipschitzWith.id.eNorm_integral_sub_integral_le_mul_wassersteinEDist_one one_ne_zero
    ((integrable_map_measure aestronglyMeasurable_id (hX i)).2 hi)
    ((integrable_map_measure aestronglyMeasurable_id hZ).2 hZi)
  rw [integral_map (hX i) aestronglyMeasurable_id, integral_map hZ aestronglyMeasurable_id] at key
  simpa only [eDist_eq_eNorm_sub, id_eq, Measure.coe_toProbabilityMeasure, ENNReal.coe_one, one_mul]
    using key

section UnifIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ι → Ω → E}

/-- If uniformly integrable variables `X i` converge in distribution to `Z` along a nontrivial
filter, then `Z` is integrable. -/
theorem integrable_of_unifIntegrable [l.NeBot] (h : TendstoInDistribution X l Z (fun _ ↦ P) μ')
    (hX : UnifIntegrable X 1 P) : Integrable Z μ' :=
  h.integrable_of_forall_exists_setLIntegral_eNorm_le
    fun _ hε ↦ h.exists_setLIntegral_eNorm_le_of_unifIntegrable hX hε

/-- **Convergence of the means along convergence in distribution** [Bil95, Theorem 25.12]. If
uniformly integrable variables `X i`, with values in a separable normed space, converge in
distribution to `Z`, then the means of the `X i` converge to the mean of `Z`. -/
theorem tendsto_integral_of_unifIntegrable [NormedSpace ℝ E]
    (h : TendstoInDistribution X l Z (fun _ ↦ P) μ') (hX : UnifIntegrable X 1 P) :
    Tendsto (fun i ↦ ∫ ω, X i ω ∂P) l (𝓝 (∫ ω, Z ω ∂μ')) :=
  h.tendsto_integral_of_forall_exists_setLIntegral_eNorm_le
    fun _ hε ↦ h.exists_setLIntegral_eNorm_le_of_unifIntegrable hX hε

end UnifIntegrable

end Means

section Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ι → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ}

/-- **Lower bound of the means, with uniformly integrable negative parts.** If integrable real
variables `X i` converge in distribution to an integrable `Z`, and if their negative parts are
uniformly integrable, then every `c < E[Z]` is eventually less than `E[X i]`. -/
theorem eventually_lt_integral_of_unifIntegrable_negPart
    (h : TendstoInDistribution X l Z (fun _ ↦ P) μ') (hXi : ∀ᶠ i in l, Integrable (X i) P)
    (hZ : Integrable Z μ') (hX : UnifIntegrable (fun i ω ↦ (X i ω)⁻) 1 P)
    (hc : c < ∫ ω, Z ω ∂μ') : ∀ᶠ i in l, c < ∫ ω, X i ω ∂P := by
  refine eventually_lt_integral_of_forall_measure_lt_le_liminf_measure h.forall_aemeasurable hXi hZ
    (fun y ↦ h.measure_preimage_le_liminf_of_isOpen isOpen_Ioi) (fun ε hε ↦ ?_) hc
  obtain ⟨R, hR⟩ :=
    (h.continuous_comp continuous_negPart).exists_setLIntegral_eNorm_le_of_unifIntegrable hX hε
  have hle (x : ℝ) : -x ≤ ‖x⁻‖ := (neg_le_negPart x).trans (le_abs_self _)
  refine ⟨R, hR.mono fun i hi ↦ le_trans ?_ hi⟩
  have hsub : {ω | X i ω ≤ -R} ⊆ {ω | R ≤ ‖(X i ω)⁻‖₊} := fun ω hω ↦
    NNReal.coe_le_coe.1 ((le_neg.1 hω).trans (hle _))
  refine (lintegral_mono_set hsub).trans (lintegral_mono fun ω ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hle _)

/-- **Upper bound of the means, with uniformly integrable positive parts.** If integrable real
variables `X i` converge in distribution to an integrable `Z`, and if their positive parts are
uniformly integrable, then every `c > E[Z]` is eventually greater than `E[X i]`. -/
theorem eventually_integral_lt_of_unifIntegrable_posPart
    (h : TendstoInDistribution X l Z (fun _ ↦ P) μ') (hXi : ∀ᶠ i in l, Integrable (X i) P)
    (hZ : Integrable Z μ') (hX : UnifIntegrable (fun i ω ↦ (X i ω)⁺) 1 P)
    (hc : ∫ ω, Z ω ∂μ' < c) : ∀ᶠ i in l, ∫ ω, X i ω ∂P < c := by
  have key := (h.continuous_comp continuous_neg).eventually_lt_integral_of_unifIntegrable_negPart
    (c := -c) (hXi.mono fun i hi ↦ hi.neg) hZ.neg (by simpa using hX)
    (by simpa [integral_neg] using hc)
  simpa [integral_neg] using key

end Real

end TendstoInDistribution

/-! ### Tails of real variables -/

section Tails

omit [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure μ']

variable {V : Ω' → ℝ} {y : ℝ}

/-- Let `A i x` be events that are eventually nondecreasing in the real level `x`, and let `V` be a
real variable, almost everywhere measurable for a finite measure. If `limsup P(A i x) ≤ P(V ≤ x)`
for levels `x > y` arbitrarily close to `y`, then `limsup P(A (u k) (z k)) ≤ P(V ≤ y)` for all
indices `u k` that tend to the filter of `i` and all levels `z k → y`. -/
theorem limsup_measure_le_of_monotone_of_tendsto [IsFiniteMeasure μ'] {A : ∀ i, ℝ → Set (Ω i)}
    (hA : ∀ᶠ i in l, Monotone (A i)) (hV : AEMeasurable V μ')
    (h : ∃ᶠ x in 𝓝[>] y, limsup (fun i ↦ μ i (A i x)) l ≤ μ' {ω | V ω ≤ x})
    {κ : Type*} {l' : Filter κ} {u : κ → ι} {z : κ → ℝ} (hu : Tendsto u l' l)
    (hz : Tendsto z l' (𝓝 y)) :
    limsup (fun k ↦ μ (u k) (A (u k) (z k))) l' ≤ μ' {ω | V ω ≤ y} := by
  have hlim : Tendsto (fun x ↦ μ' {ω | V ω ≤ x}) (𝓝[>] y) (𝓝 (μ' {ω | V ω ≤ y})) := by
    have h1 := tendsto_measure_Iic_nhdsGT (μ := μ'.map V) (a := y)
      ⟨y + 1, lt_add_one y, measure_ne_top _ _⟩
    simpa only [Measure.map_apply_of_aemeasurable hV measurableSet_Iic, preimage, mem_Iic] using h1
  refine ge_of_tendsto_of_frequently hlim <| (h.and_eventually self_mem_nhdsWithin).mono
    fun x hx ↦ (limsup_le_limsup ?_).trans ((hu.limsup_comp_le_limsup).trans hx.1)
  filter_upwards [hu.eventually hA, hz.eventually_le_const hx.2] with k hk hzk using
    measure_mono (hk hzk)

/-- Let `A i x` be events that are eventually nonincreasing in the real level `x`, and let `V` be a
real variable, almost everywhere measurable for a finite measure. If `limsup P(A i x) ≤ P(x ≤ V)`
for levels `x < y` arbitrarily close to `y`, then `limsup P(A (u k) (z k)) ≤ P(y ≤ V)` for all
indices `u k` that tend to the filter of `i` and all levels `z k → y`. -/
theorem limsup_measure_le_of_antitone_of_tendsto [IsFiniteMeasure μ'] {A : ∀ i, ℝ → Set (Ω i)}
    (hA : ∀ᶠ i in l, Antitone (A i)) (hV : AEMeasurable V μ')
    (h : ∃ᶠ x in 𝓝[<] y, limsup (fun i ↦ μ i (A i x)) l ≤ μ' {ω | x ≤ V ω})
    {κ : Type*} {l' : Filter κ} {u : κ → ι} {z : κ → ℝ} (hu : Tendsto u l' l)
    (hz : Tendsto z l' (𝓝 y)) :
    limsup (fun k ↦ μ (u k) (A (u k) (z k))) l' ≤ μ' {ω | y ≤ V ω} := by
  have h1 := limsup_measure_le_of_monotone_of_tendsto (A := fun i x ↦ A i (-x))
    (hA.mono fun i hi x x' hx ↦ hi (neg_le_neg hx)) hV.neg
    (tendsto_neg_nhdsLT.frequently (by simpa using h)) hu hz.neg
  simpa using h1

/-- The upper tail `P(x ≤ V)` of a real variable tends to `0` as `x → ∞`. -/
private lemma tendsto_measure_setOf_le_atTop [IsFiniteMeasure μ'] (hV : AEMeasurable V μ') :
    Tendsto (fun x : ℝ ↦ μ' {ω | x ≤ V ω}) atTop (𝓝 0) := by
  have h := (tendsto_measure_Ioi_atTop (μ'.map V)).comp (tendsto_atTop_add_const_right _ (-1)
    tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun x ↦ ?_
  simp only [Function.comp_apply, Measure.map_apply_of_aemeasurable hV measurableSet_Ioi, id_eq]
  exact measure_mono fun ω hω ↦ (by linarith : x + -1 < x).trans_le hω

/-- Real variables `X i` converge in distribution to `V`, along a countably generated filter, if
`limsup P(X i ≤ y) ≤ P(V ≤ y)` and `limsup P(y ≤ X i) ≤ P(y ≤ V)` for every real `y`. The variables
may be defined on different probability spaces. -/
theorem tendstoInDistribution_of_limsup_measure_le [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure μ'] [l.IsCountablyGenerated] {X : ∀ i, Ω i → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hV : AEMeasurable V μ')
    (h1 : ∀ y, limsup (fun i ↦ μ i {ω | X i ω ≤ y}) l ≤ μ' {ω | V ω ≤ y})
    (h2 : ∀ y, limsup (fun i ↦ μ i {ω | y ≤ X i ω}) l ≤ μ' {ω | y ≤ V ω}) :
    TendstoInDistribution X l V μ μ' := by
  refine (tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hX hV).2 fun x hx ↦ ?_
  rw [Measure.continuousAt_cdf_iff] at hx
  have h3 : Tendsto (fun i ↦ (μ i).map (X i) (Iic x)) l (𝓝 (μ'.map V (Iic x))) := by
    refine tendsto_measure_of_le_liminf_measure_of_limsup_measure_le Iio_subset_Iic_self
      subset_rfl (by rwa [Iic_sdiff_Iio, Icc_self]) ?_ ?_
    · refine le_measure_liminf_of_limsup_measure_compl_le measurableSet_Iio ?_
      simpa only [compl_Iio, Measure.map_apply_of_aemeasurable (hX _) measurableSet_Ici,
        Measure.map_apply_of_aemeasurable hV measurableSet_Ici, preimage, mem_Ici] using h2 x
    · simpa only [Measure.map_apply_of_aemeasurable (hX _) measurableSet_Iic,
        Measure.map_apply_of_aemeasurable hV measurableSet_Iic, preimage, mem_Iic] using h1 x
  simpa only [ProbabilityTheory.cdf_eq_real, measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3

/-- Let `U i / r i` converge in distribution to `V`, with scales `r i` that are eventually positive.
If `Φ i ≤ a i - U i` with probability tending to `1`, then
`limsup P(a i - y * r i ≤ Φ i) ≤ P(V ≤ y)` for every real `y`. -/
theorem TendstoInDistribution.limsup_measure_sub_mul_le_le [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure μ'] {U : ∀ i, Ω i → ℝ} {Φ : ∀ i, Ω i → EReal} {a r : ι → ℝ}
    (h : TendstoInDistribution (fun i ω ↦ U i ω / r i) l V μ μ') (hr : ∀ᶠ i in l, 0 < r i)
    (hΦ : Tendsto (fun i ↦ μ i {ω | ((a i - U i ω : ℝ) : EReal) < Φ i ω}) l (𝓝 0)) (y : ℝ) :
    limsup (fun i ↦ μ i {ω | ((a i - y * r i : ℝ) : EReal) ≤ Φ i ω}) l ≤ μ' {ω | V ω ≤ y} := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  calc limsup (fun i ↦ μ i {ω | ((a i - y * r i : ℝ) : EReal) ≤ Φ i ω}) l
  _ ≤ limsup (fun i ↦ μ i ((fun ω ↦ U i ω / r i) ⁻¹' Iic y) +
      μ i {ω | ((a i - U i ω : ℝ) : EReal) < Φ i ω}) l := by
    refine limsup_le_limsup (hr.mono fun i hi ↦ (measure_mono fun ω hω ↦ ?_).trans
      (measure_union_le _ _))
    refine (le_or_gt (Φ i ω) ((a i - U i ω : ℝ) : EReal)).imp (fun h1 ↦ ?_) id
    exact (div_le_iff₀ hi).2 (by linarith [EReal.coe_le_coe_iff.1 (le_trans hω h1)])
  _ ≤ μ' {ω | V ω ≤ y} + 0 := (ENNReal.limsup_add_le _ _).trans
    (add_le_add (h.limsup_measure_preimage_le_of_isClosed isClosed_Iic) hΦ.limsup_eq.le)
  _ = μ' {ω | V ω ≤ y} := add_zero _

/-- Let `U i / r i` converge in distribution to `V`, with scales `r i` that are eventually positive.
If `a i - U i ≤ Φ i` with probability tending to `1`, then
`limsup P(Φ i ≤ a i - y * r i) ≤ P(y ≤ V)` for every real `y`. -/
theorem TendstoInDistribution.limsup_measure_le_sub_mul_le [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure μ'] {U : ∀ i, Ω i → ℝ} {Φ : ∀ i, Ω i → EReal} {a r : ι → ℝ}
    (h : TendstoInDistribution (fun i ω ↦ U i ω / r i) l V μ μ') (hr : ∀ᶠ i in l, 0 < r i)
    (hΦ : Tendsto (fun i ↦ μ i {ω | Φ i ω < ((a i - U i ω : ℝ) : EReal)}) l (𝓝 0)) (y : ℝ) :
    limsup (fun i ↦ μ i {ω | Φ i ω ≤ ((a i - y * r i : ℝ) : EReal)}) l ≤ μ' {ω | y ≤ V ω} := by
  have h1 : TendstoInDistribution (fun i ω ↦ -U i ω / r i) l (fun ω ↦ -V ω) μ μ' := by
    simpa only [Function.comp_def, neg_div] using h.continuous_comp continuous_neg
  have hc (i : ι) (x : ℝ) : ((-a i - -x : ℝ) : EReal) = -((a i - x : ℝ) : EReal) := by
    rw [← EReal.coe_neg, neg_sub_neg, neg_sub]
  have h2 := h1.limsup_measure_sub_mul_le_le (Φ := fun i ω ↦ -Φ i ω) (a := fun i ↦ -a i) hr
    (by simpa only [hc, EReal.neg_lt_neg_iff] using hΦ) (-y)
  simpa only [neg_mul, hc, EReal.neg_le_neg_iff, neg_le_neg_iff] using h2

/-- Let `T i` be variables with values in `[-∞, ∞]`, and let `(a i - T i) / r i`, computed with the
real value of `T i`, converge in distribution. If `a i / r i → ∞`, then `T i` is real with
probability tending to `1`: the real value of an infinite `T i` is `0`. -/
theorem TendstoInDistribution.tendsto_measure_coe_toReal_ne [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure μ'] {T : ∀ i, Ω i → EReal} {a r : ι → ℝ}
    (h : TendstoInDistribution (fun i ω ↦ (a i - (T i ω).toReal) / r i) l V μ μ')
    (ha : Tendsto (fun i ↦ a i / r i) l atTop) :
    Tendsto (fun i ↦ μ i {ω | ((T i ω).toReal : EReal) ≠ T i ω}) l (𝓝 0) := by
  refine tendsto_of_le_liminf_of_limsup_le bot_le (ge_of_tendsto'
    (tendsto_measure_setOf_le_atTop h.aemeasurable_limit) fun x ↦ (limsup_le_limsup ?_).trans
      (h.limsup_measure_preimage_le_of_isClosed isClosed_Ici))
  filter_upwards [ha.eventually_ge_atTop x] with i hi
  refine measure_mono fun ω hω ↦ ?_
  have h0 : (T i ω).toReal = 0 := by
    by_contra h0
    exact hω (EReal.coe_toReal (fun h ↦ h0 (by simp [h])) fun h ↦ h0 (by simp [h]))
  simpa only [mem_preimage, mem_Ici, h0, sub_zero] using hi

/-- The bound of the lower tails in `tendstoInDistribution_toReal_sub_div_of_limsup_measure_le`. The
bounds of the upper tails are needed because the real value of `⊤` is `0`. -/
private lemma limsup_measure_toReal_sub_div_le_le [IsFiniteMeasure μ'] {T : ∀ i, Ω i → EReal}
    {c s : ι → ℝ} (hs : ∀ᶠ i in l, 0 < s i) (hV : AEMeasurable V μ')
    (h1 : limsup (fun i ↦ μ i {ω | T i ω ≤ ((c i + y * s i : ℝ) : EReal)}) l ≤ μ' {ω | V ω ≤ y})
    (h2 : ∀ x : ℝ, limsup (fun i ↦ μ i {ω | ((c i + x * s i : ℝ) : EReal) ≤ T i ω}) l ≤
      μ' {ω | x ≤ V ω}) :
    limsup (fun i ↦ μ i {ω | ((T i ω).toReal - c i) / s i ≤ y}) l ≤ μ' {ω | V ω ≤ y} := by
  -- Step 1: the probability that `T i = ⊤` tends to `0`, since `V` is finite.
  have htop : limsup (fun i ↦ μ i {ω | T i ω = ⊤}) l ≤ 0 := by
    refine ge_of_tendsto' (tendsto_measure_setOf_le_atTop hV) fun x ↦
      (limsup_le_limsup (.of_forall fun i ↦ ?_)).trans (h2 x)
    exact measure_mono fun ω hω ↦ le_top.trans_eq (mem_ofPred_eq.mp hω).symm
  -- Step 2: if `T i ≠ ⊤`, then `T i` is at most its real value.
  calc limsup (fun i ↦ μ i {ω | ((T i ω).toReal - c i) / s i ≤ y}) l
  _ ≤ limsup (fun i ↦ μ i {ω | T i ω ≤ ((c i + y * s i : ℝ) : EReal)} + μ i {ω | T i ω = ⊤}) l := by
    refine limsup_le_limsup (hs.mono fun i hi ↦ (measure_mono fun ω hω ↦ ?_).trans
      (measure_union_le _ _))
    rw [mem_ofPred_eq, div_le_iff₀ hi] at hω
    by_cases hT : T i ω = ⊤
    · exact .inr hT
    · exact .inl ((EReal.le_coe_toReal hT).trans (EReal.coe_le_coe_iff.2 (by linarith)))
  _ ≤ μ' {ω | V ω ≤ y} + 0 := (ENNReal.limsup_add_le _ _).trans (add_le_add h1 htop)
  _ = μ' {ω | V ω ≤ y} := add_zero _

/-- Let `T i` be variables with values in `[-∞, ∞]`, indexed along a countably generated filter,
with centers `c i` and scales `s i` that are eventually positive. If
`limsup P(T i ≤ c i + y * s i) ≤ P(V ≤ y)` and `limsup P(c i + y * s i ≤ T i) ≤ P(y ≤ V)` for every
real `y`, then `(T i - c i) / s i`, computed with the real value of `T i`, converges in distribution
to `V`. -/
theorem tendstoInDistribution_toReal_sub_div_of_limsup_measure_le
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure μ'] [l.IsCountablyGenerated]
    {T : ∀ i, Ω i → EReal} {c s : ι → ℝ} (hT : ∀ i, AEMeasurable (T i) (μ i))
    (hs : ∀ᶠ i in l, 0 < s i) (hV : AEMeasurable V μ')
    (h1 : ∀ y : ℝ, limsup (fun i ↦ μ i {ω | T i ω ≤ ((c i + y * s i : ℝ) : EReal)}) l ≤
      μ' {ω | V ω ≤ y})
    (h2 : ∀ y : ℝ, limsup (fun i ↦ μ i {ω | ((c i + y * s i : ℝ) : EReal) ≤ T i ω}) l ≤
      μ' {ω | y ≤ V ω}) :
    TendstoInDistribution (fun i ω ↦ ((T i ω).toReal - c i) / s i) l V μ μ' := by
  refine tendstoInDistribution_of_limsup_measure_le
    (fun i ↦ ((hT i).ereal_toReal.sub_const _).div_const _) hV
    (fun y ↦ limsup_measure_toReal_sub_div_le_le hs hV (h1 y) h2) fun y ↦ ?_
  have hc (i : ι) (x : ℝ) : ((-c i + x * s i : ℝ) : EReal) = -((c i + -x * s i : ℝ) : EReal) := by
    rw [← EReal.coe_neg]
    congr 1
    ring
  have h3 := limsup_measure_toReal_sub_div_le_le (T := fun i ω ↦ -T i ω) (c := fun i ↦ -c i)
    (y := -y) hs hV.neg (by simpa only [hc, EReal.neg_le_neg_iff, neg_neg, neg_le_neg_iff,
      Pi.neg_apply] using h2 y) fun x ↦ by
      simpa only [hc, EReal.neg_le_neg_iff, Pi.neg_apply, le_neg] using h1 (-x)
  have h4 (i : ι) (ω : Ω i) : ((-T i ω).toReal - -c i) / s i = -(((T i ω).toReal - c i) / s i) := by
    rw [EReal.toReal_neg_eq]
    ring
  simpa only [h4, Pi.neg_apply, neg_le_neg_iff] using h3

end Tails

/-! ### Equivalent scales -/

section Scale

open Asymptotics

/-- If `(s i)⁻¹ • T i` converges in distribution and the scales `s` and `s'` are equivalent, then
`(s' i)⁻¹ • T i` converges in distribution to the same limit. -/
theorem TendstoInDistribution.inv_smul_of_isEquivalent [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {T : ∀ i, Ω i → E} {V : Ω' → E}
    {s s' : ι → ℝ} (hs : s ~[l] s')
    (h : TendstoInDistribution (fun i ω ↦ (s i)⁻¹ • T i ω) l V μ μ')
    (hT : ∀ i, AEMeasurable (T i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ (s' i)⁻¹ • T i ω) l V μ μ' := by
  obtain ⟨φ, hφ, hsφ⟩ := hs.exists_eq_mul
  -- The law of `c • X` depends continuously on `c` and on the law of `X`.
  have h1 : Continuous fun p : ℝ × ProbabilityMeasure E ↦ p.2.map (p.1 • ·) :=
    ProbabilityMeasure.continuous_map_of_continuous_uncurry continuous_smul
  have h2 (ρ : ProbabilityMeasure E) : ρ.map ((1 : ℝ) • ·) = ρ := Subtype.ext (by simp)
  refine ⟨fun i ↦ (hT i).const_smul _, h.aemeasurable_limit,
    (((h1.tendsto _).comp (hφ.prodMk_nhds h.tendsto)).congr' ?_).trans (congrArg 𝓝 (h2 _)).le⟩
  filter_upwards [hsφ, hφ.eventually_ne one_ne_zero] with i hi hφi
  refine Subtype.ext ((ProbabilityMeasure.toMeasure_map _).trans
    ((AEMeasurable.map_map_of_aemeasurable (by fun_prop) (h.forall_aemeasurable i)).trans ?_))
  congr 1
  ext ω
  rw [Function.comp_apply, hi, Pi.mul_apply, mul_inv, mul_smul, smul_inv_smul₀ hφi]

/-- If the real variables `T i / s i` converge in distribution and the scales `s` and `s'` are
equivalent, then `T i / s' i` converges in distribution to the same limit. -/
theorem TendstoInDistribution.div_of_isEquivalent {T : ∀ i, Ω i → ℝ} {V : Ω' → ℝ} {s s' : ι → ℝ}
    (hs : s ~[l] s') (h : TendstoInDistribution (fun i ω ↦ T i ω / s i) l V μ μ')
    (hT : ∀ i, AEMeasurable (T i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ T i ω / s' i) l V μ μ' := by
  simp only [div_eq_inv_mul, ← smul_eq_mul] at h ⊢
  exact h.inv_smul_of_isEquivalent hs hT

/-- If the variables `T i` with values in `[-∞, ∞]` are asymptotically at least `c i + s i * V` in
law, in the sense that `limsup P(T i ≤ c i + y * s i) ≤ P(V ≤ y)` for every `y`, then the same
bounds hold for every scale `s'` equivalent to `s` and eventually positive. -/
theorem limsup_measure_le_add_mul_le_of_isEquivalent {ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {mΩ' : MeasurableSpace Ω'} {μ : ∀ i, Measure (Ω i)}
    {μ' : Measure Ω'} [IsFiniteMeasure μ'] {l : Filter ι} {T : ∀ i, Ω i → EReal} {V : Ω' → ℝ}
    {c s s' : ι → ℝ} (hs : s ~[l] s') (hs' : ∀ᶠ i in l, 0 < s' i) (hV : AEMeasurable V μ')
    (h : ∀ y : ℝ, limsup (fun i ↦ μ i {ω | T i ω ≤ ((c i + y * s i : ℝ) : EReal)}) l ≤
      μ' {ω | V ω ≤ y}) (y : ℝ) :
    limsup (fun i ↦ μ i {ω | T i ω ≤ ((c i + y * s' i : ℝ) : EReal)}) l ≤ μ' {ω | V ω ≤ y} := by
  have h1 := (isEquivalent_iff_tendsto_one (hs'.mono fun i hi ↦ hi.ne')).1 hs
  have hs0 : ∀ᶠ i in l, 0 < s i := by
    filter_upwards [h1.eventually_const_lt one_pos, hs'] with i hi hsi
    exact (div_pos_iff_of_pos_right hsi).1 hi
  have hz : Tendsto (fun i ↦ y * (s' i / s i)) l (𝓝 y) := by
    simpa using (h1.inv₀ one_ne_zero).const_mul y
  refine (limsup_congr ?_).trans_le (limsup_measure_le_of_monotone_of_tendsto
    (A := fun i x ↦ {ω | T i ω ≤ ((c i + x * s i : ℝ) : EReal)}) ?_ hV
    (Eventually.of_forall h).frequently tendsto_id hz)
  · filter_upwards [hs0] with i hi
    rw [id_eq, mul_div_assoc', div_mul_cancel₀ _ hi.ne']
  · filter_upwards [hs0] with i hi x x' hx ω hω
    exact le_trans hω (EReal.coe_le_coe_iff.2 (by gcongr))

end Scale

end MeasureTheory
