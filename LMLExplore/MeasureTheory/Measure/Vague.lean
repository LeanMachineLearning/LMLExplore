/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import LMLExplore.MeasureTheory.Measure.Tight.ContinuousWeight
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Vague convergence of measures

Measures `μs i` on a topological space converge *vaguely* to `μ` along a filter if the integrals of
every continuous real function with compact support converge. Unlike convergence in distribution, it
applies to measures of infinite mass, and mass can escape at infinity: the Dirac masses at the
integers `n` converge vaguely to `0`.

## Main definitions

* `MeasureTheory.TendstoVaguely μs l μ`: the measures `μs i` converge vaguely to `μ` along `l`.

## Main statements

* `MeasureTheory.TendstoVaguely.unique`: a vague limit is unique among the regular measures.
* `MeasureTheory.TendstoVaguely.le_liminf_measure_of_isOpen`: the masses of the open sets are lower
  semicontinuous along vague limits, for a regular limit.
* `MeasureTheory.TendstoVaguely.limsup_measure_le_of_isCompact`: the masses of the compact sets are
  upper semicontinuous along vague limits, for measures finite on compact sets.
* `MeasureTheory.exists_subseq_tendstoVaguely`: on a locally compact second-countable Hausdorff
  space, a sequence of measures with bounded masses on each compact set has a subsequence that
  converges vaguely to a locally finite measure [Kal17].
* `MeasureTheory.exists_subseq_tendstoVaguely_of_measure_univ_le`: if the measures have mass at most
  `C < ∞`, so has the limit.
* `MeasureTheory.FiniteMeasure.tendsto_iff_tendstoVaguely_and_tendsto_mass`: convergence in
  distribution of finite measures is vague convergence with convergence of the total masses.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendstoVaguely`: between probability measures,
  convergence in distribution is vague convergence.

All these statements are on a locally compact Hausdorff space with its Borel σ-algebra; the
semicontinuity on compact sets and the last two need only a regular space in place of a Hausdorff
one. In the last two, the limit is inner regular for compact sets. A locally compact separable
metrizable space is the same as a locally compact second-countable Hausdorff space. On such a space
every locally finite measure is regular, and the regularity assumptions are instances.

## Implementation notes

* Vague convergence is a predicate along a filter, not a topology. The vague topology lives on the
  measures that are finite on compact sets, for which neither Mathlib nor Tau Ceti has a type;
  a predicate on `Measure X` applies to the measures at hand. By `tendsto_pi_nhds`, it is the
  convergence of the maps `f ↦ ∫ x, f x ∂μs i` in `C_c(X, ℝ) → ℝ`, for the product topology.
* The hypothesis "for every `f : C_c(X, ℝ)`, `Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))`"
  of Tau Ceti's theorems on vague limits is `tendstoVaguely_iff.1 h`. For instance,
  `Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported` gives the
  convergence of the masses of the relatively compact continuity sets.
* The definition does not ask that the measures be finite on compact sets. For a measure that is
  not, the integral of a non-integrable function is `0`, and the predicate has little meaning.
* The semicontinuity statements are adapted from
  `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/VagueCompactness.lean` in
  `RemyDegenne/evalues_research` at commit `6db2ef6`. That file proves vague compactness for
  probability measures, with the one-point compactification. Here the general statement comes from
  Prokhorov's theorem, applied to the measures multiplied by one continuous weight.

## References

* [Kal17] O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017.
-/

public section

open Filter Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal Topology

namespace MeasureTheory

variable {X ι κ : Type*} [TopologicalSpace X] {mX : MeasurableSpace X} {l : Filter ι}
  {μs : ι → Measure X} {μ ν : Measure X}

/-! ### Definition and first properties -/

/-- **Vague convergence** of the measures `μs i` to `μ` along the filter `l`: the integrals of every
continuous real function with compact support converge. It is meant for measures that are finite on
compact sets. -/
def TendstoVaguely (μs : ι → Measure X) (l : Filter ι) (μ : Measure X) : Prop :=
  ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))

/-- The measures `μs i` converge vaguely to `μ` if and only if the integrals of every continuous
real function with compact support converge. -/
theorem tendstoVaguely_iff : TendstoVaguely μs l μ ↔
    ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) :=
  Iff.rfl

/-- A constant family of measures converges vaguely to its value. -/
theorem tendstoVaguely_const : TendstoVaguely (fun _ ↦ μ) l μ :=
  fun _ ↦ tendsto_const_nhds

namespace TendstoVaguely

/-- Vague convergence along a filter implies vague convergence along every smaller filter. -/
theorem mono {l' : Filter ι} (hl : l' ≤ l) (h : TendstoVaguely μs l μ) : TendstoVaguely μs l' μ :=
  fun f ↦ (h f).mono_left hl

/-- If `μs i` converge vaguely to `μ` along `l` and `φ` tends to `l` along `k`, then `μs (φ j)`
converge vaguely to `μ` along `k`. This applies in particular to subsequences. -/
theorem comp {k : Filter κ} {φ : κ → ι} (h : TendstoVaguely μs l μ) (hφ : Tendsto φ k l) :
    TendstoVaguely (μs ∘ φ) k μ :=
  fun f ↦ (h f).comp hφ

/-- If `μs i` converge vaguely to `μ`, then `c • μs i` converge vaguely to `c • μ`. -/
theorem const_smul (h : TendstoVaguely μs l μ) (c : ℝ≥0∞) :
    TendstoVaguely (fun i ↦ c • μs i) l (c • μ) := fun f ↦ by
  simpa only [integral_smul_measure] using (h f).const_smul c.toReal

/-- On a locally compact Hausdorff space, two regular vague limits of the same measures along a
nontrivial filter are equal. -/
theorem unique [T2Space X] [LocallyCompactSpace X] [BorelSpace X] [l.NeBot] [μ.Regular]
    [ν.Regular] (hμ : TendstoVaguely μs l μ) (hν : TendstoVaguely μs l ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ tendsto_nhds_unique (hμ f) (hν f)

/-! ### Semicontinuity of the masses -/

/-- **The masses of the open sets are lower semicontinuous for vague convergence**: if the measures
`μs i` converge vaguely to a regular measure `μ`, then `μ U ≤ liminf μs i U` for every open set
`U`. -/
theorem le_liminf_measure_of_isOpen [T2Space X] [LocallyCompactSpace X] [BorelSpace X] [μ.Regular]
    (h : TendstoVaguely μs l μ) {U : Set X} (hU : IsOpen U) :
    μ U ≤ liminf (fun i ↦ μs i U) l := by
  rw [hU.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ le_of_forall_gt_imp_ge_of_dense fun C hC ↦ ?_
  -- Along the indices `i` with `μs i U ≤ C`, the bound `C` passes to the compact subsets of `U`.
  have hC' : ∃ᶠ i in l, μs i U ≤ C :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hC).mono fun _ hi ↦ hi.le
  have : (l ⊓ 𝓟 {i | μs i U ≤ C}).NeBot := frequently_iff_neBot.1 hC'
  exact hK.measure_le_of_tendsto_integral hU hKU
    (mem_inf_of_right (mem_principal_self {i | μs i U ≤ C})) (h.mono inf_le_left)

/-- **The masses of the compact sets are upper semicontinuous for vague convergence**: if measures
`μs i`, finite on compact sets, converge vaguely to `μ`, then `limsup μs i K ≤ μ K` for every
compact set `K`. The limit `μ` is finite on compact sets, and inner regular for compact sets on the
measurable sets of finite mass. -/
theorem limsup_measure_le_of_isCompact [RegularSpace X] [LocallyCompactSpace X] [BorelSpace X]
    [∀ i, IsFiniteMeasureOnCompacts (μs i)] [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] (h : TendstoVaguely μs l μ) {K : Set X} (hK : IsCompact K) :
    limsup (fun i ↦ μs i K) l ≤ μ K := by
  refine le_of_forall_gt fun r hr ↦ ?_
  simp only [hK.measure_eq_biInf_integral_hasCompactSupport μ, iInf_lt_iff] at hr
  obtain ⟨f, hf, hfc, hf1, hf0, hr⟩ := hr
  obtain ⟨r', hr', hr⟩ := exists_between hr
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt hr
  filter_upwards [((ENNReal.continuous_ofReal.tendsto _).comp
    (h ⟨⟨f, hf⟩, hfc⟩)).eventually_lt_const hr'] with i hi
  exact ((hf.integrable_of_hasCompactSupport hfc).measure_le_integral (.of_forall hf0)
    fun x hx ↦ (hf1 hx).ge).trans hi.le

end TendstoVaguely

/-! ### Compactness -/

section Compactness

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  {μs : ℕ → Measure X}

/-- **Vague compactness** [Kal17]. On a locally compact second-countable Hausdorff space, a sequence
of measures whose masses are bounded on each compact set has a subsequence that converges vaguely to
a locally finite measure. -/
theorem exists_subseq_tendstoVaguely (h : ∀ K, IsCompact K → ⨆ n, μs n K < ∞) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ), IsLocallyFiniteMeasure μ ∧ StrictMono φ ∧
      TendstoVaguely (μs ∘ φ) atTop μ := by
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  obtain ⟨w, hw, hw0, hw1, hwt⟩ :=
    exists_continuous_pos_withDensity_univ_le_one_and_isTightMeasureSet h
  exact TauCeti.exists_subseq_tendsto_integral_of_withDensity μs w hw hw0 1 (by simpa using hw1) hwt

/-- **Vague compactness for bounded masses** [Kal17]. On a locally compact second-countable
Hausdorff space, a sequence of measures of mass at most `C < ∞` has a subsequence that converges
vaguely to a measure of mass at most `C`. -/
theorem exists_subseq_tendstoVaguely_of_measure_univ_le {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ n, μs n univ ≤ C) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ), μ univ ≤ C ∧ StrictMono φ ∧
      TendstoVaguely (μs ∘ φ) atTop μ := by
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  obtain ⟨μ, φ, _, hφ, hμ⟩ := exists_subseq_tendstoVaguely fun K _ ↦
    (iSup_le fun n ↦ (measure_mono (subset_univ K)).trans (h n)).trans_lt hC.lt_top
  refine ⟨μ, φ, (hμ.le_liminf_measure_of_isOpen isOpen_univ).trans ?_, hφ, hμ⟩
  exact (liminf_le_liminf (.of_forall fun n ↦ h (φ n))).trans (liminf_const C).le

end Compactness

/-! ### Convergence in distribution -/

section Weak

variable [OpensMeasurableSpace X]

/-- Finite measures that converge in distribution converge vaguely. -/
theorem FiniteMeasure.tendstoVaguely_of_tendsto {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (h : Tendsto μs l (𝓝 μ)) : TendstoVaguely (fun i ↦ (μs i : Measure X)) l μ :=
  fun f ↦ tendsto_iff_forall_integral_tendsto.1 h f.toBoundedContinuousFunction

/-- Multiplying `f` by a function `χ` with values in `[0, 1]` changes its integral by at most the
product of `‖f‖` and of the integral of `1 - χ`. -/
private lemma abs_integral_sub_integral_mul_le [IsFiniteMeasure ν] (f : X →ᵇ ℝ) {χ : C_c(X, ℝ)}
    (hχ : ∀ x, χ x ∈ Icc 0 1) :
    |∫ x, f x ∂ν - ∫ x, χ x * f x ∂ν| ≤ ‖f‖ * (ν.real univ - ∫ x, χ x ∂ν) := by
  have hf : Integrable f ν := f.integrable ν
  have hχf : Integrable (fun x ↦ χ x * f x) ν :=
    hf.bdd_mul (c := 1) χ.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      simpa [abs_le] using ⟨by linarith [(hχ x).1], (hχ x).2⟩)
  have h1χ : Integrable (fun x ↦ 1 - χ x) ν := (integrable_const _).sub χ.integrable
  have h1 : ν.real univ - ∫ x, χ x ∂ν = ∫ x, 1 - χ x ∂ν := by
    simp [integral_sub (integrable_const _) (χ.integrable (μ := ν))]
  rw [← integral_sub hf hχf, h1, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h1χ.const_mul _) (.of_forall fun x ↦ ?_)
  have h2 : f x - χ x * f x = f x * (1 - χ x) := by ring
  rw [h2, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (hχ x).2)]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (sub_nonneg.2 (hχ x).2)

variable [RegularSpace X] [LocallyCompactSpace X]

/-- The mass of a finite measure is approximated by the integrals of the continuous functions with
compact support and values in `[0, 1]`. -/
private lemma exists_measureReal_univ_sub_integral_lt [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] {η : ℝ} (hη : 0 < η) :
    ∃ χ : C_c(X, ℝ), (∀ x, χ x ∈ Icc 0 1) ∧ ν.real univ - ∫ x, χ x ∂ν < η := by
  obtain ⟨K, -, hK, hKη⟩ := MeasurableSet.univ.exists_isCompact_lt_add (measure_ne_top ν univ)
    (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨χ, hχ1, hχ⟩ : ∃ χ : C_c(X, ℝ), EqOn χ 1 K ∧ ∀ x, χ x ∈ Icc 0 1 :=
    let ⟨χ, hχ1, hχc, _, hχ⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    ⟨⟨χ, hχc⟩, hχ1, hχ⟩
  refine ⟨χ, hχ, sub_lt_iff_lt_add'.2 ?_⟩
  refine ENNReal.toReal_lt_of_lt_ofReal ?_
  rw [ENNReal.ofReal_add (integral_nonneg fun x ↦ (hχ x).1) hη.le]
  refine hKη.trans_le ?_
  gcongr
  exact χ.integrable.measure_le_integral (.of_forall fun x ↦ (hχ x).1) fun x hx ↦ (hχ1 hx).ge

/-- **Vague convergence and convergence of the masses.** On a locally compact regular space, finite
measures converge in distribution to a finite measure `μ`, inner regular for compact sets, if and
only if they converge vaguely to `μ` and their total masses converge to the mass of `μ`. -/
theorem FiniteMeasure.tendsto_iff_tendstoVaguely_and_tendsto_mass {μs : ι → FiniteMeasure X}
    {μ : FiniteMeasure X} [(μ : Measure X).InnerRegularCompactLTTop] :
    Tendsto μs l (𝓝 μ) ↔ TendstoVaguely (fun i ↦ (μs i : Measure X)) l μ ∧
      Tendsto (fun i ↦ (μs i).mass) l (𝓝 μ.mass) := by
  refine ⟨fun h ↦ ⟨tendstoVaguely_of_tendsto h, h.mass⟩, fun ⟨h, hm⟩ ↦ ?_⟩
  refine tendsto_iff_forall_integral_tendsto.2 fun f ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hm' : Tendsto (fun i ↦ (μs i : Measure X).real univ) l (𝓝 ((μ : Measure X).real univ)) := by
    simpa using NNReal.tendsto_coe.2 hm
  -- A function `χ` with compact support whose integral is close to the mass of the limit.
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (by positivity : 0 < ε / 4) ‖f‖
  obtain ⟨χ, hχ, hχμ⟩ := exists_measureReal_univ_sub_integral_lt (ν := (μ : Measure X)) hη
  have hχε : ‖f‖ * ((μ : Measure X).real univ - ∫ x, χ x ∂μ) < ε / 4 := by
    refine lt_of_le_of_lt ?_ hηε
    gcongr
  let g : C_c(X, ℝ) := ⟨χ.toContinuousMap * f.toContinuousMap, χ.hasCompactSupport.mul_right⟩
  filter_upwards [((hm'.sub (h χ)).const_mul ‖f‖).eventually_lt_const hχε,
    Metric.tendsto_nhds.1 (h g) (ε / 2) (half_pos hε)] with i hi hgi
  have h1 := abs_integral_sub_integral_mul_le (ν := (μs i : Measure X)) f hχ
  have h2 := abs_integral_sub_integral_mul_le (ν := (μ : Measure X)) f hχ
  have hg (ν : Measure X) : ∫ x, g x ∂ν = ∫ x, χ x * f x ∂ν := by simp [g]
  rw [Real.dist_eq] at hgi ⊢
  rw [hg, hg] at hgi
  simp only [abs_lt, abs_le] at *
  constructor <;> linarith

/-- On a locally compact regular space, probability measures converge in distribution to a
probability measure `μ`, inner regular for compact sets, if and only if they converge vaguely to
`μ`. -/
theorem ProbabilityMeasure.tendsto_iff_tendstoVaguely {μs : ι → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} [(μ : Measure X).InnerRegularCompactLTTop] :
    Tendsto μs l (𝓝 μ) ↔ TendstoVaguely (fun i ↦ (μs i : Measure X)) l μ := by
  have : (μ.toFiniteMeasure : Measure X).InnerRegularCompactLTTop := by
    rwa [μ.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  rw [tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds,
    FiniteMeasure.tendsto_iff_tendstoVaguely_and_tendsto_mass]
  simp [tendsto_const_nhds]

end Weak

end MeasureTheory
