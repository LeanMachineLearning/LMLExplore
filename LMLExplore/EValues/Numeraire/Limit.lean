/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Admissible
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.Basic.ENNReal.Real
import LMLExplore.EValues.Numeraire
import LMLExplore.MeasureTheory.Integral.Lebesgue.Markov
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import LMLExplore.MeasureTheory.Measure.Interval

/-!
# Admissible e-variables as limits of numeraires

An admissible e-variable need not be a numeraire against any alternative
(`LMLExplore.EValues.Numeraire.Admissible`). This file proves that it is a limit of numeraires, as
an admissible decision rule is a limit of Bayes rules.

Let `E` be an e-variable for a null `S`, `μ` a member of the effective null, and `X` a numeraire
against the alternative `μ.withDensity E`. The numeraire inequality tested on `E`, together with
`∫⁻ X ∂μ ≤ 1`, gives the estimate `∫⁻ (X - E) ^ 2 / X ∂μ ≤ 1 - ∫⁻ E ∂μ`: the numeraire is close to
`E` when `E` is nearly exact under `μ`. There are two consequences.

* For every null of measures of mass at most one, `E` is an *extended numeraire*, a limit of
  numeraires `X k` in the sense that `∫⁻ E / X k ∂(Q k) → 1` for alternatives `Q k` proportional to
  `(P k).withDensity E` with `P k ∈ S`, exactly when its upper expectation is `1`. Every admissible
  e-variable is one, if the null has a nonzero member.
* For a dominated null, an admissible `E` is a quasi-sure limit of numeraires: the certificates of
  admissibility of `LMLExplore.EValues.EffectiveSet.Admissible` are multiples of bounded deficit
  whose densities tend to `∞`, so that `(X k - E) ^ 2 / X k` tends to `0` in measure.

The alternatives are normalized with Mathlib's conditioning on the whole space: for a finite
nonzero `Q`, `Q[|univ]` is the probability measure proportional to `Q`.

## Main statements

* `ProbabilityTheory.IsNumeraire.lintegral_sq_sub_div_le`: the estimate
  `∫⁻ (X - E) ^ 2 / X ∂μ ≤ 1 - ∫⁻ E ∂μ` for a numeraire `X` against `μ.withDensity E`
  [EVR26, Note 46, Theorem 8].
* `ProbabilityTheory.IsNumeraire.lintegral_le_lintegral_div`: for a numeraire `X` against the
  probability measure `Q` proportional to `μ.withDensity E`, `∫⁻ E ∂μ ≤ ∫⁻ E / X ∂Q`.
* `ProbabilityTheory.IsEVar.upperExp_eq_one_iff_exists_tendsto_lintegral_div`: for a null of
  measures of mass at most one, the e-variables of upper expectation `1` are the extended
  numeraires [EVR26, Note 45, Theorem 2].
* `ProbabilityTheory.IsAdmissibleEVar.upperExp_eq_one`: an admissible e-variable has upper
  expectation `1`, for a null of measures of mass at most one, not all zero.
* `ProbabilityTheory.IsEVar.tendstoInMeasure_of_tendsto_measure_rnDeriv_le`: the numeraires against
  the alternatives `(μ i).withDensity E` tend to `E` in `R`-measure when the measures `μ i` have
  multiples of bounded deficit whose densities with respect to `R` tend to `∞` in `R`-measure.
* `ProbabilityTheory.IsAdmissibleEVar.exists_tendstoInMeasure_numeraire`,
  `ProbabilityTheory.IsAdmissibleEVar.exists_tendsto_numeraire`: for a dominated null of measures
  of mass at most one, not all zero, an admissible e-variable is a limit of numeraires, in measure
  for a finite reference measure and quasi-surely [EVR26, Note 46, Theorem 8].

## Implementation notes

[EVR26, Note 46, Theorem 8] sets the numeraires to `0` on `{E = 0}` before letting them converge.
This is not needed: the estimate holds with the integral over the whole space, and on `{E = 0}` it
bounds the integral of `X` itself.

The convergence in measure is stated for the real parts, as `ℝ≥0∞` has no distance in Mathlib;
e-variables are finite almost everywhere for a reference measure.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 45
  (`results/45-admissible-evariables-extended-numeraires.md`) and Note 46
  (`results/46-admissibility-criterion.md`), of the paper project
  github.com/RemyDegenne/evalues_research, 2026.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, Proposition 2.13.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {R Q μ : Measure Ω}
  {E X : Ω → ℝ≥0∞} {l : Filter ι}

/-! ### The numeraire against an alternative of density an e-variable -/

/-- The integral of `E / X` against the measure of density `E`. -/
private lemma lintegral_div_withDensity (hE : Measurable E) (hX : Measurable X) :
    ∫⁻ ω, E ω / X ω ∂(μ.withDensity E) = ∫⁻ ω, E ω * (E ω / X ω) ∂μ :=
  lintegral_withDensity_eq_lintegral_mul μ hE (hE.div hX)

/-- The numeraire property of `X` against `μ.withDensity E`, tested on `E`. -/
private lemma IsNumeraire.lintegral_mul_div_le (hE : IsEVar E S)
    (hX : IsNumeraire X S (μ.withDensity E)) :
    ∫⁻ ω, E ω * (E ω / X ω) ∂μ ≤ ∫⁻ ω, E ω ∂μ := by
  have h := hX.lintegral_div_le_measure_univ hE
  rwa [withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_div_withDensity hE.measurable hX.measurable] at h

/-- **The distance from an e-variable to a numeraire** [EVR26, Note 46, Theorem 8]. Let `E` be an
e-variable for `S`, `μ` a member of the effective null of `S` and `X` a numeraire of `S` against
`μ.withDensity E`. The integral of `(X - E) ^ 2 / X` under `μ` is at most the deficit
`1 - ∫⁻ E ∂μ` of `E`. The square is that of the difference of the real parts. -/
theorem IsNumeraire.lintegral_sq_sub_div_le (hμ : μ ∈ effectiveSet S) (hE : IsEVar E S)
    (hX : IsNumeraire X S (μ.withDensity E)) :
    ∫⁻ ω, ENNReal.ofReal (((X ω).toReal - (E ω).toReal) ^ 2) / X ω ∂μ ≤ 1 - ∫⁻ ω, E ω ∂μ := by
  have hE_top : ∫⁻ ω, E ω ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hμ E hE)
  have hEm := hE.measurable
  have hXm := hX.measurable
  refine ENNReal.le_sub_of_add_le_right hE_top ?_
  rw [← ENNReal.add_le_add_iff_right hE_top, add_assoc, ← two_mul]
  calc ∫⁻ ω, ENNReal.ofReal (((X ω).toReal - (E ω).toReal) ^ 2) / X ω ∂μ + 2 * ∫⁻ ω, E ω ∂μ
      = ∫⁻ ω, ENNReal.ofReal (((X ω).toReal - (E ω).toReal) ^ 2) / X ω + 2 * E ω ∂μ := by
        rw [lintegral_add_right _ (hEm.const_mul 2), lintegral_const_mul _ hEm]
    _ ≤ ∫⁻ ω, X ω + E ω * (E ω / X ω) ∂μ :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_sq_sub_div_add_two_mul_le (X ω) (E ω)
    _ = ∫⁻ ω, X ω ∂μ + ∫⁻ ω, E ω * (E ω / X ω) ∂μ := lintegral_add_left hXm _
    _ ≤ 1 + ∫⁻ ω, E ω ∂μ := add_le_add (hμ X hX.isEVar) (hX.lintegral_mul_div_le hE)

/-- **An e-variable is almost a numeraire** (from [EVR26, Note 45, proof of Theorem 2]). Let `E` be
an e-variable for `S`, `μ` a member of the effective null of `S` and `X` a numeraire of `S` against
the probability measure `Q` proportional to `μ.withDensity E`. Then `∫⁻ E / X ∂Q`, which is at
most `1`, is at least `∫⁻ E ∂μ`. When this last integral is `0`, `Q` is the zero measure. -/
theorem IsNumeraire.lintegral_le_lintegral_div (hμ : μ ∈ effectiveSet S) (hE : IsEVar E S)
    (hX : IsNumeraire X S ((μ.withDensity E)[|univ])) :
    ∫⁻ ω, E ω ∂μ ≤ ∫⁻ ω, E ω / X ω ∂(μ.withDensity E)[|univ] := by
  rcases eq_or_ne (∫⁻ ω, E ω ∂μ) 0 with h0 | h0
  · simp [h0]
  have hE_top : ∫⁻ ω, E ω ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hμ E hE)
  have : IsFiniteMeasure (μ.withDensity E) := isFiniteMeasure_withDensity hE_top
  have hX' := isNumeraire_cond_univ_iff.1 hX
  have hEm := hE.measurable
  have hXm := hX.measurable
  have h_div : Measurable fun ω ↦ E ω * (E ω / X ω) := hEm.mul (hEm.div hXm)
  -- the Cauchy–Schwarz inequality for `E ^ 2 = X * (E * (E / X))`
  have h_cs : (∫⁻ ω, E ω ∂μ) ^ 2 ≤ (∫⁻ ω, X ω ∂μ) * ∫⁻ ω, E ω * (E ω / X ω) ∂μ := by
    refine sq_lintegral_le_lintegral_mul_lintegral hXm.aemeasurable h_div.aemeasurable ?_
    filter_upwards [ae_lt_top hXm ((hμ X hX.isEVar).trans_lt ENNReal.one_lt_top).ne,
      ae_lt_top h_div (ne_top_of_le_ne_top hE_top (hX'.lintegral_mul_div_le hE))] with ω h1 h2
    rcases eq_or_ne (X ω) 0 with hX0 | hX0
    · rcases eq_or_ne (E ω) 0 with hE0 | hE0
      · simp [hE0]
      · simp [hX0, ENNReal.div_zero hE0, hE0] at h2
    · rw [mul_left_comm, ENNReal.mul_div_cancel hX0 h1.ne, sq]
  rw [cond, Measure.restrict_univ, lintegral_smul_measure, smul_eq_mul,
    withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_div_withDensity hEm hXm, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl h0) (.inl hE_top), ← sq]
  exact h_cs.trans (mul_le_of_le_one_left' (hμ X hX.isEVar))

/-! ### Extended numeraires -/

/-- For a numeraire `X` of `S` against a probability measure `Q` and a measurable function `E`,
`∫⁻ E / X ∂Q` is at most the upper expectation of `E` under `S`. -/
theorem IsNumeraire.lintegral_div_le_upperExp [IsProbabilityMeasure Q] (hX : IsNumeraire X S Q)
    (hE : Measurable E) : ∫⁻ ω, E ω / X ω ∂Q ≤ upperExp S E := by
  rw [← lintegral_withDensity_inv_eq_lintegral_div hX.measurable.aemeasurable hE.aemeasurable,
    ← upperExp_effectiveSet hE]
  exact lintegral_le_upperExp hX.withDensity_inv_mem_effectiveSet

/-- **Extended numeraires** [EVR26, Note 45, Theorem 2]. For a null `S` of measures of mass at most
one, an e-variable `E` has upper expectation `1` exactly when it is a limit of numeraires in the
following sense: there are members `P k` of `S` with `∫⁻ E ∂(P k) ≠ 0` and numeraires `X k` against
the probability measures `Q k` proportional to `(P k).withDensity E` such that
`∫⁻ E / X k ∂(Q k)` tends to `1`. The upper expectation is the same under `S` and under its
effective null (`upperExp_effectiveSet`). -/
theorem IsEVar.upperExp_eq_one_iff_exists_tendsto_lintegral_div (hS : ∀ P ∈ S, P univ ≤ 1)
    (hE : IsEVar E S) :
    upperExp S E = 1 ↔ ∃ (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ≥0∞),
      (∀ k, P k ∈ S ∧ ∫⁻ ω, E ω ∂(P k) ≠ 0 ∧
        IsNumeraire (X k) S (((P k).withDensity E)[|univ])) ∧
      Tendsto (fun k ↦ ∫⁻ ω, E ω / X k ω ∂((P k).withDensity E)[|univ]) atTop (𝓝 1) := by
  have h_prob {P : Measure Ω} (hP : P ∈ S) (hP0 : ∫⁻ ω, E ω ∂P ≠ 0) :
      IsProbabilityMeasure ((P.withDensity E)[|univ]) :=
    have := isFiniteMeasure_withDensity
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hE.lintegral_le_one hP))
    cond_isProbabilityMeasure (by simpa using hP0)
  refine ⟨fun h ↦ ?_, fun ⟨P, X, hPX, hlim⟩ ↦ hE.upperExp_le_one.antisymm ?_⟩
  · -- members under which the expectation of `E` tends to `1`
    have h_ex (k : ℕ) : ∃ P ∈ S, 1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < ∫⁻ ω, E ω ∂P := by
      by_contra! h_le
      refine (upperExp_le_iff.2 h_le).not_gt ?_
      rw [h]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)
    choose P hP hPE using h_ex
    have hP0 (k : ℕ) : ∫⁻ ω, E ω ∂(P k) ≠ 0 := (zero_le.trans_lt (hPE k)).ne'
    have := fun k ↦ h_prob (hP k) (hP0 k)
    have hX (k : ℕ) := isNumeraire_numeraire (((P k).withDensity E)[|univ]) hS
    refine ⟨P, fun k ↦ numeraire (((P k).withDensity E)[|univ]) S,
      fun k ↦ ⟨hP k, hP0 k, hX k⟩, ?_⟩
    have h_lim : Tendsto (fun k : ℕ ↦ 1 - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (.inl ENNReal.one_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lim tendsto_const_nhds
      (fun k ↦ (hPE k).le.trans ((hX k).lintegral_le_lintegral_div
        (subset_effectiveSet (hP k)) hE)) fun k ↦ (hX k).lintegral_div_le_one hE
  · refine le_of_tendsto' hlim fun k ↦ ?_
    obtain ⟨hP, hP0, hX⟩ := hPX k
    have := h_prob hP hP0
    exact hX.lintegral_div_le_upperExp hE.measurable

/-- **An admissible e-variable has upper expectation `1`**, for a null of measures of mass at most
one, not all zero: the case of the whole space of [RW, Proposition 2.13]. With
`IsEVar.upperExp_eq_one_iff_exists_tendsto_lintegral_div`, every admissible e-variable of such a
null is an extended numeraire [EVR26, Note 45, Corollary 3]. -/
theorem IsAdmissibleEVar.upperExp_eq_one (hS : ∀ P ∈ S, P univ ≤ 1) (hne : ∃ P ∈ S, P ≠ 0)
    (hE : IsAdmissibleEVar E S) : upperExp S E = 1 := by
  refine hE.mem.upperExp_le_one.antisymm ?_
  rw [← hE.iSup_lintegral_eq_one hS .univ (by simpa using hne)]
  exact iSup₂_le fun P hP ↦ iSup_le fun _ ↦ lintegral_le_upperExp hP

/-! ### Dominated nulls -/

/-- **The numeraires of a certificate of admissibility converge** [EVR26, Note 46, Theorem 8]. Let
`E` be an e-variable for `S` and `R` a finite measure absolutely continuous with respect to `S`.
Let `μ i` be eventually in the effective null, with finite multiples `c i` whose deficits
`c i * (1 - ∫⁻ E ∂(μ i))` are eventually at most a finite `C`, and suppose that the densities of
`c i • μ i` with respect to `R` tend to `∞` in `R`-measure. Then numeraires `X i` against the
alternatives `(μ i).withDensity E` tend to `E` in `R`-measure. -/
theorem IsEVar.tendstoInMeasure_of_tendsto_measure_rnDeriv_le [IsFiniteMeasure R]
    (hRS : R.AbsolutelyContinuousSet S) (hE : IsEVar E S) {μ : ι → Measure Ω} {c : ι → ℝ≥0}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hμ : ∀ᶠ i in l, μ i ∈ effectiveSet S)
    (hc : ∀ᶠ i in l, c i * (1 - ∫⁻ ω, E ω ∂(μ i)) ≤ C)
    (h : ∀ M : ℝ≥0, Tendsto (fun i ↦ R {ω | (c i • μ i).rnDeriv R ω ≤ M}) l (𝓝 0))
    {X : ι → Ω → ℝ≥0∞} (hX : ∀ i, IsNumeraire (X i) S ((μ i).withDensity E)) :
    TendstoInMeasure R (fun i ω ↦ (X i ω).toReal) l fun ω ↦ (E ω).toReal := by
  have hEm := hE.measurable
  -- the integrals of `(X i - E) ^ 2 / X i` against `c i • μ i` are bounded
  have h_int : ∀ᶠ i in l, ∫⁻ ω, ENNReal.ofReal (((X i ω).toReal - (E ω).toReal) ^ 2) / X i ω
      ∂(c i • μ i) ≤ C := by
    filter_upwards [hμ, hc] with i hi hci
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact le_trans (by gcongr; exact (hX i).lintegral_sq_sub_div_le hi hE) hci
  have h_meas (i : ι) :
      Measurable fun ω ↦ ENNReal.ofReal (((X i ω).toReal - (E ω).toReal) ^ 2) / X i ω :=
    (((hX i).measurable.ennreal_toReal.sub hEm.ennreal_toReal).pow_const 2).ennreal_ofReal.div
      (hX i).measurable
  rw [tendstoInMeasure_iff_dist]
  refine fun δ hδ ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  -- a level `K` that `E` exceeds on a small set only
  obtain ⟨K, hK, hK0⟩ : ∃ K : ℝ, R {ω | K < (E ω).toReal} ≤ η / 2 ∧ 0 ≤ K := by
    have := tendsto_measure_Ioi_atTop (R.map fun ω ↦ (E ω).toReal)
    refine ((ENNReal.tendsto_nhds_zero.1 this _ hη2).and (eventually_ge_atTop 0)).exists.imp
      fun K hK ↦ ⟨?_, hK.2⟩
    rw [Measure.map_apply hEm.ennreal_toReal measurableSet_Ioi] at hK
    exact hK.1
  have h_lim := tendsto_measure_le_of_tendsto_measure_rnDeriv_le h h_meas hC h_int
    (ε := ENNReal.ofReal (δ ^ 2 / (K + δ))) (by simpa using by positivity)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h_lim _ hη2] with i hi
  calc R {ω | δ ≤ dist (X i ω).toReal (E ω).toReal}
      ≤ R ({ω | K < (E ω).toReal} ∪ {ω | ENNReal.ofReal (δ ^ 2 / (K + δ)) ≤
          ENNReal.ofReal (((X i ω).toReal - (E ω).toReal) ^ 2) / X i ω}) := by
        refine measure_mono_ae ?_
        filter_upwards [hRS.ae_ne_top (hX i).isEVar] with ω hω hδω
        refine (lt_or_ge K (E ω).toReal).imp_right fun hKω ↦ ?_
        exact ENNReal.ofReal_sq_div_add_le_ofReal_sq_sub_div hω hδ hKω hδω
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add hK hi)
    _ = η := ENNReal.add_halves η

/-- **An admissible e-variable of a dominated null is a limit of numeraires, in measure**
[EVR26, Note 46, Theorem 8]. Let `S` be a null of measures of mass at most one, not all zero, and
`R` a finite measure with the same null sets as `S`. For an admissible e-variable `E`, there are
finite mixtures `μ k` of members of `S`, with `∫⁻ E ∂(μ k) ≠ 0`, such that the numeraires against
the probability measures proportional to `(μ k).withDensity E` tend to `E` in `R`-measure. -/
theorem IsAdmissibleEVar.exists_tendstoInMeasure_numeraire [IsFiniteMeasure R]
    (hRS : R.AbsolutelyContinuousSet S) (hSR : ∀ P ∈ S, P ≪ R) (hS : ∀ P ∈ S, P univ ≤ 1)
    (hne : ∃ P ∈ S, P ≠ 0) (hE : IsAdmissibleEVar E S) :
    ∃ μ : ℕ → Measure Ω, (∀ k, μ k ∈ convexHull ℝ≥0∞ S ∧ ∫⁻ ω, E ω ∂(μ k) ≠ 0) ∧
      TendstoInMeasure R (fun k ω ↦ (numeraire (((μ k).withDensity E)[|univ]) S ω).toReal) atTop
        fun ω ↦ (E ω).toReal := by
  obtain ⟨P, hP, hP0⟩ := hne
  have hR0 : R univ ≠ 0 := fun h ↦ hP0 (by simpa [Measure.measure_univ_eq_zero.1 h] using hSR P hP)
  obtain ⟨μ, c, hμ, hc, h⟩ := hE.exists_tendsto_measure_rnDeriv_le hRS hSR ⟨P, hP⟩
  have hμ' (k : ℕ) : μ k ∈ effectiveSet S := convexHull_subset_effectiveSet (hμ k)
  -- eventually `E` has a nonzero integral: otherwise `c k ≤ 1` infinitely often, and the mass of
  -- `c k • μ k` does not tend to `∞`
  have h_ne : ∀ᶠ k in atTop, ∫⁻ ω, E ω ∂(μ k) ≠ 0 := by
    set D : ℕ → Ω → ℝ≥0∞ := fun k _ ↦ if ∫⁻ ω, E ω ∂(μ k) = 0 then 1 else 0
    have h_lim := tendsto_measure_le_of_tendsto_measure_rnDeriv_le h (D := D)
      (fun _ ↦ measurable_const) ENNReal.one_ne_top (.of_forall fun k ↦ ?_) one_ne_zero
    · filter_upwards [h_lim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hR0))] with k hk h0
      simp [D, h0] at hk
    · by_cases h0 : ∫⁻ ω, E ω ∂(μ k) = 0
      · simp only [D, h0, ite_true, lintegral_one, smul_apply, ENNReal.smul_def, smul_eq_mul]
        refine (mul_le_of_le_one_right' ?_).trans (by simpa [h0] using hc k)
        exact measure_univ_le_one_of_mem_effectiveSet hS (hμ' k)
      · simp [D, h0]
  have hX (k : ℕ) : IsNumeraire (numeraire (((μ k).withDensity E)[|univ]) S) S
      ((μ k).withDensity E) :=
    have := isFiniteMeasure_withDensity
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hμ' k E hE.mem))
    isNumeraire_cond_univ_iff.1 (isNumeraire_numeraire _ hS)
  have h_tendsto := hE.mem.tendstoInMeasure_of_tendsto_measure_rnDeriv_le hRS ENNReal.one_ne_top
    (.of_forall hμ') (.of_forall hc) h hX
  obtain ⟨N, hN⟩ := eventually_atTop.1 h_ne
  exact ⟨fun k ↦ μ (k + N), fun k ↦ ⟨hμ _, hN _ (Nat.le_add_left N k)⟩,
    h_tendsto.comp (tendsto_add_atTop_nat N)⟩

/-- **An admissible e-variable of a dominated null is a quasi-sure limit of numeraires**
[EVR26, Note 46, Theorem 8]. Let `S` be a null of measures of mass at most one, not all zero,
absolutely continuous with respect to an s-finite measure `ν`. For an admissible e-variable `E`,
there are finite mixtures `μ k` of members of `S`, with `∫⁻ E ∂(μ k) ≠ 0`, such that the numeraires
against the probability measures proportional to `(μ k).withDensity E` tend to `E` at quasi-every
point: almost surely under every member of `S`. -/
theorem IsAdmissibleEVar.exists_tendsto_numeraire {ν : Measure Ω} [SFinite ν]
    (hSν : ∀ P ∈ S, P ≪ ν) (hS : ∀ P ∈ S, P univ ≤ 1) (hne : ∃ P ∈ S, P ≠ 0)
    (hE : IsAdmissibleEVar E S) :
    ∃ μ : ℕ → Measure Ω, (∀ k, μ k ∈ convexHull ℝ≥0∞ S ∧ ∫⁻ ω, E ω ∂(μ k) ≠ 0) ∧
      ∀ᶠ ω in quasiSure S,
        Tendsto (fun k ↦ numeraire (((μ k).withDensity E)[|univ]) S ω) atTop (𝓝 (E ω)) := by
  obtain ⟨R, hR, hRS, hSR⟩ := Measure.exists_isFiniteMeasure_absolutelyContinuousSet hSν
  obtain ⟨μ, hμ, hlim⟩ := hE.exists_tendstoInMeasure_numeraire hRS hSR hS hne
  obtain ⟨ns, -, hns⟩ := hlim.exists_seq_tendsto_ae
  refine ⟨fun k ↦ μ (ns k), fun k ↦ hμ (ns k), eventually_quasiSure_iff.2 fun P hP ↦ ?_⟩
  have h_top : ∀ᵐ ω ∂R, ∀ k, numeraire (((μ (ns k)).withDensity E)[|univ]) S ω ≠ ∞ :=
    ae_all_iff.2 fun k ↦ hRS.ae_ne_top (isEVar_numeraire _ hS)
  filter_upwards [(hSR P hP).ae_le hns, (hSR P hP).ae_le h_top, hE.mem.ae_ne_top hP]
    with ω h1 h2 h3
  exact (ENNReal.tendsto_toReal_iff h2 h3).1 h1

end ProbabilityTheory
