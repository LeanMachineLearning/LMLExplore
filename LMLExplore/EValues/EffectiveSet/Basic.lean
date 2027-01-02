/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.EVariable
public import LMLExplore.EValues.Null.Polar
public import LMLExplore.EValues.PVariable
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import LMLExplore.MeasureTheory.Measure.AddContent.Ultrafilter
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence

/-!
# The effective null

The effective null of a null hypothesis `S : Set (Measure Ω)` is Statlib's `effectiveSet S`: the
measures `μ` under which every e-variable `X` for `S` has `∫⁻ X ∂μ ≤ 1`. It is the set over which
the duality `maxEPower_eq_klInf_effectiveSet` minimizes, and it describes the
alternatives that a null can be tested against: e-variables cannot distinguish `S` from its
effective null, and every measure outside its effective null is detected by a level-`α` test.

This file proves the structural properties of the effective null on any measurable space, with no
dominating measure and no convexity. Unless stated otherwise below, the results hold for any set of
measures `S`. The effective null is the polar `polarNull {X | IsEVar X S}` of the e-variables of
`S` (`effectiveSet_eq_polarNull`), so that its monotonicity, convexity, solidity and closure under
setwise limits are those of every polar (`LMLExplore.EValues.Null.Polar`). Statlib's
`isEVar_effectiveSet_iff` and `effectiveSet_effectiveSet` say that `S` and its effective null have
the same e-variables and the same effective null.

## Main statements

* `ProbabilityTheory.comp_mem_effectiveSet`: the effective null contains every mixture `κ ∘ₘ π` of
  members of the effective null over a measure `π` of mass at most `1`, in particular every
  mixture of members of `S` over a probability measure (with Statlib's `subset_effectiveSet`).
* `ProbabilityTheory.comp_mem_effectiveSet_image`: for a kernel `κ` and a set `Θ₀` of parameters,
  the effective null of `κ '' Θ₀` contains the Bayes mixtures `κ ∘ₘ W` over the measures `W` of
  mass at most `1` that vanish off `Θ₀`.
* `ProbabilityTheory.convex_effectiveSet`, `ProbabilityTheory.convexHull_subset_effectiveSet`: the
  effective null is convex and contains the convex hull of `S`.
* `ProbabilityTheory.effectiveSet_eq_of_subset_of_subset_effectiveSet`,
  `ProbabilityTheory.effectiveSet_convexHull`: a set of measures between a null and its effective
  null, for instance the convex hull of the null, has the same effective null.
* `ProbabilityTheory.isSigmaConvex_effectiveSet`: the effective null contains the countable
  mixtures of its members.
* `ProbabilityTheory.isLowerSet_effectiveSet`: the effective null is solid.
* `ProbabilityTheory.smul_mem_effectiveSet_smul`: the effective null of `c • S` contains the
  multiples `c • μ` of the members `μ` of the effective null of `S`, for every `c`.
* `ProbabilityTheory.mem_effectiveSet_of_measure_le_liminf`,
  `ProbabilityTheory.mem_effectiveSet_of_tendsto`: the effective null is closed under setwise
  convergence, along any filter, and more generally contains every measure `μ` with
  `μ s ≤ liminf (μs · s)` for every measurable `s`, for a net `μs` eventually in it.
* `ProbabilityTheory.mem_effectiveSet_of_le_ultrafilterContent`: the effective null contains every
  measure below the limit content, along an ultrafilter, of measures eventually in it.
* `ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_measure_le_liminf`: along a countably
  generated filter, for σ-finite measures, the `n`-fold product of such a `μ` for a family `μs`
  eventually in `S` is in the effective null of the `n`-sample null of `S`.
* `ProbabilityTheory.withDensity_mem_effectiveSet_of_le_liminf`: **Fatou's lemma for the
  effective null**: for any measure `μ`, a measure whose density with respect to `μ` is almost
  everywhere at most the limit inferior of the densities of members of the effective null is in
  the effective null.
* `ProbabilityTheory.effectiveSet_empty`: the effective null of `∅` is `{0}`.
* `ProbabilityTheory.absolutelyContinuousSet_of_mem_effectiveSet`: every member of the effective
  null is absolutely continuous with respect to `S`
  (`MeasureTheory.Measure.AbsolutelyContinuousSet`).
* `ProbabilityTheory.absolutelyContinuous_of_mem_effectiveSet`: if every member of `S` is
  absolutely continuous with respect to `μ`, so is every member of the effective null.
* `ProbabilityTheory.upperExp_effectiveSet`: a measurable function has the same upper expectation
  under `S` and under its effective null.
* `ProbabilityTheory.measure_le_iSup_of_mem_effectiveSet`: every member of the effective null gives
  a measurable set at most the supremum of its measures under the members of `S` (one inequality
  of [RR26, Lemma 3.8]).
* `ProbabilityTheory.le_of_mem_effectiveSet`: if every member of `S` is setwise at most a measure
  `ν`, so is every member of the effective null.
* `ProbabilityTheory.IsEVar.le_one_of_dirac_mem_effectiveSet`: an e-variable is at most `1` at
  every point whose point mass is in the effective null.
* `ProbabilityTheory.mem_effectiveSet_of_measure_univ_le_one`: if the effective null contains every
  point mass, it contains every measure of mass at most `1`.
* `ProbabilityTheory.isEVar_iff_of_forall_dirac_mem_effectiveSet`,
  `ProbabilityTheory.effectiveSet_eq_setOf_measure_univ_le_one`: if moreover the members of `S`
  have mass at most `1`, the e-variables are the measurable functions at most `1` and the effective
  null is the set of all measures of mass at most `1` (the general form of [LRR25, Example 4.4]).
  No measurable singletons are needed.
* `ProbabilityTheory.exists_isEVar_le_lt_lintegral_of_notMem_effectiveSet`: a measure outside the
  effective null of `S` is detected by a bounded e-variable.
* `ProbabilityTheory.mem_effectiveSet_iff_forall_le_natCast`: a measure is in the effective null of
  `S` exactly when the e-variables for `S` bounded by integers have expectation at most `1` under
  it.
* `ProbabilityTheory.isTest_effectiveSet_iff`: the tests of level `α` for the effective null of
  `S` are the tests of level `α` for `S`.
* `ProbabilityTheory.exists_powered_test_iff`: a measure `Q` admits, for some `α ∈ (0, 1)`, a
  level-`α` test for `S` with power larger than `α` under `Q` exactly when `Q` is not in the
  effective null of `S` [RW, Theorem 6.10].
* `ProbabilityTheory.maxEPower_eq_zero_of_mem_effectiveSet`: for a null of measures of mass at
  most `1`, no e-variable for `S` has a positive expected logarithm under a probability measure of
  the effective null of `S`: the largest e-power is `0`.
* `ProbabilityTheory.maxEPower_eq_zero_iff_mem_effectiveSet`: conversely, under a probability
  measure outside the effective null, some e-variable has a positive expected logarithm.

## Implementation notes

The direction of `maxEPower_eq_zero_iff_mem_effectiveSet` from the vanishing to the membership is
stated, in its contrapositive form and with another proof, in
`EValuesResearch/Results/PartitionRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`; the proof here goes through the reverse information projection.

`ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_measure_le_liminf` is adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/SaturationLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

`ProbabilityTheory.comp_mem_effectiveSet_image` is adapted from
`Grunwald2024Safe/ForLMLExplore/EValues/EffectiveSet/BayesMixture.lean` in the paper project
`RemyDegenne/Grunwald2024Safe` at commit `f7623a6`.

The statements on point masses are adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/EffectiveSet/Dirac.lean` in the paper project
`RemyDegenne/Larsson2025Numeraire` at commit `d4a60a9`, which assumes the point masses in `S`
rather than in its effective null.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810, Definition 3.1, Example 4.4 and
  Lemma 4.5.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 45
  (`results/45-admissible-evariables-extended-numeraires.md`), of the paper project
  github.com/RemyDegenne/evalues_research, 2026.
* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, Fact 3.6, §6.3.1 and Theorem 6.10.
-/

public section

open MeasureTheory Filter Set

open scoped ENNReal Pointwise Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : Set (Measure Ω)} {μ ν Q : Measure Ω}

/-- The effective null is monotone in the null. -/
@[gcongr]
theorem effectiveSet_mono (hST : S ⊆ T) : effectiveSet S ⊆ effectiveSet T := by
  rw [effectiveSet_eq_polarNull, effectiveSet_eq_polarNull]
  exact polarNull_anti fun _ hX ↦ hX.anti_set hST

/-- The measure `0` is in the effective null of every null. -/
@[simp]
theorem zero_mem_effectiveSet (S : Set (Measure Ω)) : (0 : Measure Ω) ∈ effectiveSet S :=
  mem_effectiveSet_iff.2 fun X _ ↦ by simp

/-- The effective null contains every mixture `κ ∘ₘ π` over a measure `π` of mass at most `1` of
a kernel `κ` whose values are `π`-almost surely in the effective null. With
Statlib's `subset_effectiveSet`, this contains every mixture over a probability measure of a kernel
with values in the null [LRR25, Definition 3.1]. -/
theorem comp_mem_effectiveSet {Θ : Type*} {mΘ : MeasurableSpace Θ} {π : Measure Θ}
    {κ : Kernel Θ Ω} (hπ : π univ ≤ 1) (hκ : ∀ᵐ θ ∂π, κ θ ∈ effectiveSet S) :
    κ ∘ₘ π ∈ effectiveSet S := by
  rw [effectiveSet_eq_polarNull] at hκ ⊢
  exact comp_mem_polarNull hπ hκ

/-- A Bayes mixture `κ ∘ₘ W` of the null `κ '' Θ₀`, over a measure `W` of mass at most `1` that
vanishes off `Θ₀`, belongs to the effective null of `κ '' Θ₀`. -/
theorem comp_mem_effectiveSet_image {Θ : Type*} {mΘ : MeasurableSpace Θ} {κ : Kernel Θ Ω}
    {Θ₀ : Set Θ} {W : Measure Θ} (hW : W univ ≤ 1) (hWΘ₀ : W Θ₀ᶜ = 0) :
    κ ∘ₘ W ∈ effectiveSet (κ '' Θ₀) := by
  refine comp_mem_effectiveSet hW ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hWΘ₀] with θ hθ
  exact subset_effectiveSet (mem_image_of_mem κ (not_notMem.mp hθ))

/-- The effective null is convex, as every polar is. -/
theorem convex_effectiveSet : Convex ℝ≥0∞ (effectiveSet S) := by
  rw [effectiveSet_eq_polarNull]
  exact convex_polarNull _

/-- The effective null is σ-convex, as every polar is: it contains the countable mixtures of its
members. -/
theorem isSigmaConvex_effectiveSet : IsSigmaConvex (effectiveSet S) := by
  rw [effectiveSet_eq_polarNull]
  exact isSigmaConvex_polarNull _

/-- The effective null contains the convex hull of the null. -/
theorem convexHull_subset_effectiveSet : convexHull ℝ≥0∞ S ⊆ effectiveSet S :=
  convexHull_min subset_effectiveSet convex_effectiveSet

/-- A set `T` of measures between a null `S` and its effective null has the same effective null as
`S`, hence the same e-variables. -/
theorem effectiveSet_eq_of_subset_of_subset_effectiveSet (hST : S ⊆ T) (hT : T ⊆ effectiveSet S) :
    effectiveSet T = effectiveSet S :=
  ((effectiveSet_mono hT).trans_eq effectiveSet_effectiveSet).antisymm (effectiveSet_mono hST)

/-- A null and its convex hull have the same effective null. -/
@[simp]
theorem effectiveSet_convexHull : effectiveSet (convexHull ℝ≥0∞ S) = effectiveSet S :=
  effectiveSet_eq_of_subset_of_subset_effectiveSet (subset_convexHull _ _)
    convexHull_subset_effectiveSet

/-- The effective null is solid, as every polar is: a measure below a member of the effective
null is a member. -/
theorem isLowerSet_effectiveSet : IsLowerSet (effectiveSet S) := by
  rw [effectiveSet_eq_polarNull]
  exact isLowerSet_polarNull _

/-- A measure below a member of the effective null is a member of the effective null. -/
theorem mem_effectiveSet_of_le (hν : ν ∈ effectiveSet S) (hμν : μ ≤ ν) : μ ∈ effectiveSet S :=
  isLowerSet_effectiveSet hμν hν

/-- For every `c`, the effective null of the set `c • S` of the multiples `c • P` of the members of
a null `S` contains the multiples `c • μ` of the members of the effective null of `S`. -/
theorem smul_mem_effectiveSet_smul (c : ℝ≥0∞) (hμ : μ ∈ effectiveSet S) :
    c • μ ∈ effectiveSet (c • S) := by
  intro X hX
  have h := hμ (fun ω ↦ c * X ω) ⟨hX.measurable.const_mul c, fun P hP ↦ by
    rw [lintegral_const_mul c hX.measurable, ← smul_eq_mul, ← lintegral_smul_measure]
    exact hX.lintegral_le_one (Set.smul_mem_smul_set hP)⟩
  rwa [lintegral_const_mul c hX.measurable, ← smul_eq_mul, ← lintegral_smul_measure] at h

/-- If `μs i` is eventually in the effective null along a filter, and `μ s` is at most the limit
inferior of `μs i s` for every measurable set `s`, then `μ` is in the effective null. -/
theorem mem_effectiveSet_of_measure_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure Ω} (hμs : ∀ᶠ i in l, μs i ∈ effectiveSet S)
    (h : ∀ s, MeasurableSet s → μ s ≤ liminf (fun i ↦ μs i s) l) :
    μ ∈ effectiveSet S := by
  rw [effectiveSet_eq_polarNull] at hμs ⊢
  exact mem_polarNull_of_measure_le_liminf hμs h

/-- **A measure below a limit content of the effective null is in the effective null.** If `μs i` is
eventually in the effective null along an ultrafilter, and `μ s` is at most the limit of `μs i s`
along it for every measurable set `s`, then `μ` is in the effective null. -/
theorem mem_effectiveSet_of_le_ultrafilterContent {ι : Type*} {𝒰 : Ultrafilter ι}
    {μs : ι → Measure Ω} (hμs : ∀ᶠ i in 𝒰, μs i ∈ effectiveSet S)
    (h : ∀ s, MeasurableSet s → μ s ≤ ultrafilterContent 𝒰 μs s) : μ ∈ effectiveSet S :=
  mem_effectiveSet_of_measure_le_liminf hμs fun s hs ↦
    (h s hs).trans_eq (tendsto_ultrafilterContent 𝒰 μs s).liminf_eq.symm

/-- **Fatou's lemma for the effective null.** If `P i` is eventually in the effective null along
a countably generated filter, a measure with density `f` with respect to `μ` is in the effective
null when `f` is `μ`-almost everywhere at most the limit inferior of the densities `dP i/dμ`. No
domination or finiteness is needed. -/
theorem withDensity_mem_effectiveSet_of_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {P : ι → Measure Ω} (hP : ∀ᶠ i in l, P i ∈ effectiveSet S)
    {f : Ω → ℝ≥0∞} (hf : f ≤ᵐ[μ] fun ω ↦ liminf (fun i ↦ (P i).rnDeriv μ ω) l) :
    μ.withDensity f ∈ effectiveSet S := by
  refine mem_effectiveSet_of_measure_le_liminf hP fun s hs ↦ ?_
  rw [withDensity_apply _ hs]
  calc ∫⁻ ω in s, f ω ∂μ
  _ ≤ ∫⁻ ω in s, liminf (fun i ↦ (P i).rnDeriv μ ω) l ∂μ :=
    lintegral_mono_ae (ae_restrict_of_ae hf)
  _ ≤ liminf (fun i ↦ ∫⁻ ω in s, (P i).rnDeriv μ ω ∂μ) l :=
    lintegral_liminf_le fun i ↦ Measure.measurable_rnDeriv _ _
  _ ≤ liminf (fun i ↦ P i s) l :=
    liminf_le_liminf (Eventually.of_forall fun i ↦ Measure.setLIntegral_rnDeriv_le s)

/-- The effective null is closed under setwise convergence, as every polar is: if `μs i s` tends
to `μ s` along a filter for every measurable set `s`, and `μs i` is eventually in the effective
null, then so is `μ`. The filter is arbitrary, so that the effective null is closed for the
topology of setwise convergence and not only sequentially closed. -/
theorem mem_effectiveSet_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → Measure Ω}
    (hμs : ∀ᶠ i in l, μs i ∈ effectiveSet S)
    (h : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) :
    μ ∈ effectiveSet S := by
  rw [effectiveSet_eq_polarNull] at hμs ⊢
  exact mem_polarNull_of_tendsto hμs h

/-- **Products of a lower setwise limit are in the effective null of a sample.** Let `P i` be
eventually in a null `S` of σ-finite measures along a countably generated filter, and let `R` be a
σ-finite measure with `R s ≤ liminf (P i s)` for every measurable set `s`. Then the `n`-fold product
of `R` is in the effective null of the `n`-sample null `sampleNull S n`, for every `n`. -/
theorem pi_mem_effectiveSet_sampleNull_of_measure_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {R : Measure Ω} [SigmaFinite R] {P : ι → Measure Ω}
    (hS : ∀ P ∈ S, SigmaFinite P) (hP : ∀ᶠ i in l, P i ∈ S)
    (h : ∀ s, MeasurableSet s → R s ≤ liminf (fun i ↦ P i s) l) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ R) ∈ effectiveSet (sampleNull S n) := by
  -- replace the measures outside the null by a member of the null
  obtain ⟨P', hP'S, hP'P⟩ : ∃ P' : ι → Measure Ω, (∀ i, P' i ∈ S) ∧ P' =ᶠ[l] P := by
    classical
    obtain ⟨i₀, hi₀⟩ := hP.exists
    refine ⟨fun i ↦ if P i ∈ S then P i else P i₀, fun i ↦ ?_, hP.mono fun i hi ↦ ite_eq_left hi⟩
    dsimp only
    split_ifs with hi
    exacts [hi, hi₀]
  have (i : ι) : SigmaFinite (P' i) := hS _ (hP'S i)
  have hRP' (s : Set Ω) (hs : MeasurableSet s) : R s ≤ liminf (fun i ↦ P' i s) l :=
    (h s hs).trans_eq (liminf_congr (hP'P.symm.mono fun i hi ↦ by rw [hi]))
  exact mem_effectiveSet_of_measure_le_liminf (l := l) (μs := fun i ↦ Measure.pi fun _ ↦ P' i)
    (.of_forall fun i ↦ subset_effectiveSet (pi_mem_sampleNull (hP'S i)))
    fun s hs ↦ measure_pi_le_liminf_measure_pi (fun _ ↦ hRP') hs

/-- A measurable set that is null for every member of `S` is null for every member of the
effective null of `S`. -/
theorem measure_eq_zero_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) {s : Set Ω}
    (hs : MeasurableSet s) (hS : ∀ P ∈ S, P s = 0) : μ s = 0 := by
  classical
  have h : ∞ * μ s ≤ 1 := by
    rw [← lintegral_indicator_const hs]
    refine (lintegral_mono fun ω ↦ ?_).trans (hμ _ (isEVar_zero.piecewise_top hs hS))
    by_cases hω : ω ∈ s <;> simp [hω]
  by_contra h_ne
  simp [ENNReal.top_mul h_ne] at h

/-- The effective null of the empty null contains only the measure `0`: every measurable function,
`∞` included, is an e-variable for the empty null. -/
@[simp]
theorem effectiveSet_empty : effectiveSet (∅ : Set (Measure Ω)) = {0} :=
  Subset.antisymm (fun _ hμ ↦ Measure.measure_univ_eq_zero.1
      (measure_eq_zero_of_mem_effectiveSet hμ .univ (by simp)))
    (singleton_subset_iff.2 (zero_mem_effectiveSet ∅))

/-- Every member of the effective null of `S` is absolutely continuous with respect to `S`. -/
theorem absolutelyContinuousSet_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) :
    μ.AbsolutelyContinuousSet S :=
  Measure.absolutelyContinuousSet_iff.mpr fun _ hs h ↦ measure_eq_zero_of_mem_effectiveSet hμ hs h

/-- If every member of `S` is absolutely continuous with respect to a measure `ν`, so is every
member of the effective null of `S`. -/
theorem absolutelyContinuous_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S)
    (hS : ∀ P ∈ S, P ≪ ν) : μ ≪ ν :=
  (absolutelyContinuousSet_of_mem_effectiveSet hμ).absolutelyContinuous hS

/-- **Bounds on the null hold on the effective null.** If every member of `S` gives an integral
at most `c` to a measurable function `φ`, so does every member of the effective null of `S`. -/
theorem lintegral_le_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) {φ : Ω → ℝ≥0∞}
    (hφ : Measurable φ) {c : ℝ≥0∞} (h : ∀ P ∈ S, ∫⁻ ω, φ ω ∂P ≤ c) : ∫⁻ ω, φ ω ∂μ ≤ c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hc ↦ ?_
  -- `φ / (c + ε)` is an e-variable for `S`
  have hd0 : c + ε ≠ 0 := by simpa using fun _ ↦ hε.ne'
  have hd_top : c + ε ≠ ∞ := ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩
  have hY : IsEVar (fun ω ↦ φ ω / (c + ε)) S := ⟨hφ.div_const _, fun P hP ↦ by
    rw [lintegral_div_const _ hd0, ENNReal.div_le_iff hd0 hd_top, one_mul]
    exact (h P hP).trans le_self_add⟩
  have h_le := hμ _ hY
  rwa [lintegral_div_const _ hd0, ENNReal.div_le_iff hd0 hd_top, one_mul] at h_le

/-- **The upper expectation of a measurable function is the same under a null and under its
effective null** [EVR26, Note 45]. -/
@[simp]
theorem upperExp_effectiveSet {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    upperExp (effectiveSet S) X = upperExp S X :=
  le_antisymm (upperExp_le_iff.2 fun _ hμ ↦
      lintegral_le_of_mem_effectiveSet hμ hX fun _ hP ↦ lintegral_le_upperExp hP)
    (upperExp_mono_set subset_effectiveSet)

/-- For a density `c ≤ a` with respect to a member `μ` of the effective null, every e-variable has
mean at most `a` under `μ.withDensity c`. -/
theorem lintegral_withDensity_le_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) {X : Ω → ℝ≥0∞}
    (hX : IsEVar X S) {c : Ω → ℝ≥0∞} {a : ℝ≥0∞} (hca : ∀ᵐ ω ∂μ, c ω ≤ a) :
    ∫⁻ ω, X ω ∂μ.withDensity c ≤ a :=
  calc ∫⁻ ω, X ω ∂μ.withDensity c
      ≤ ∫⁻ ω, X ω ∂a • μ :=
        lintegral_mono' ((withDensity_mono hca).trans_eq (withDensity_const a)) le_rfl
    _ = a * ∫⁻ ω, X ω ∂μ := lintegral_smul_measure _ _
    _ ≤ a := mul_le_of_le_one_right' (hμ X hX)

/-- **Events under the effective null** (one inequality of [RR26, Lemma 3.8]). Every member of the
effective null of `S` gives a measurable set at most the supremum of its measures under the
members of `S`. -/
theorem measure_le_iSup_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) {s : Set Ω}
    (hs : MeasurableSet s) : μ s ≤ ⨆ P ∈ S, P s := by
  -- the bound on the null is a bound on the integral of the indicator of `s`
  have h := lintegral_le_of_mem_effectiveSet hμ (measurable_one.indicator hs)
    (c := ⨆ P ∈ S, P s) fun P hP ↦
      (lintegral_indicator_one hs).trans_le (le_iSup₂ (f := fun P (_ : P ∈ S) ↦ P s) P hP)
  rwa [lintegral_indicator_one hs] at h

/-- If every member of `S` is setwise at most a measure `ν`, so is every member of the effective
null of `S`. -/
theorem le_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) (hS : ∀ P ∈ S, P ≤ ν) : μ ≤ ν :=
  Measure.le_iff.2 fun s hs ↦ (measure_le_iSup_of_mem_effectiveSet hμ hs).trans
    (iSup₂_le fun P hP ↦ Measure.le_iff'.1 (hS P hP) s)

/-! ### Nulls whose effective null contains the point masses -/

/-- An e-variable for `S` is at most `1` at every point whose point mass is in the effective null
of `S`, in particular at every point whose point mass is in `S`. -/
theorem IsEVar.le_one_of_dirac_mem_effectiveSet {X : Ω → ℝ≥0∞} (hX : IsEVar X S) {ω : Ω}
    (hω : Measure.dirac ω ∈ effectiveSet S) : X ω ≤ 1 := by
  simpa [lintegral_dirac' ω hX.measurable] using mem_effectiveSet_iff.1 hω X hX

/-- If the effective null of `S` contains every point mass (for instance if `S` does), it contains
every measure of mass at most one. -/
theorem mem_effectiveSet_of_measure_univ_le_one
    (hdirac : ∀ ω, Measure.dirac ω ∈ effectiveSet S) (hμ : μ univ ≤ 1) : μ ∈ effectiveSet S := by
  -- `μ` is the mixture `Kernel.id ∘ₘ μ` of the point masses.
  rw [← Measure.id_comp (μ := μ)]
  exact comp_mem_effectiveSet hμ (ae_of_all _ fun ω ↦ by rw [Kernel.id_apply]; exact hdirac ω)

/-- **The e-variables of a null that contains the point masses** (the general form of [LRR25,
Example 4.4]). If the effective null of a null `S` of measures of mass at most one contains every
point mass (for instance if `S` does), the e-variables for `S` are the measurable functions at most
`1` everywhere. -/
theorem isEVar_iff_of_forall_dirac_mem_effectiveSet (hS : ∀ P ∈ S, P univ ≤ 1)
    (hdirac : ∀ ω, Measure.dirac ω ∈ effectiveSet S) {X : Ω → ℝ≥0∞} :
    IsEVar X S ↔ Measurable X ∧ ∀ ω, X ω ≤ 1 :=
  ⟨fun hX ↦ ⟨hX.measurable, fun ω ↦ hX.le_one_of_dirac_mem_effectiveSet (hdirac ω)⟩,
    fun h ↦ (isEVar_one hS).mono h.1 h.2⟩

/-- **The effective null of a null that contains the point masses** (the general form of [LRR25,
Example 4.4]). If the effective null of a null `S` of measures of mass at most one contains every
point mass (for instance if `S` does), it is the set of all measures of mass at most one. -/
theorem effectiveSet_eq_setOf_measure_univ_le_one (hS : ∀ P ∈ S, P univ ≤ 1)
    (hdirac : ∀ ω, Measure.dirac ω ∈ effectiveSet S) :
    effectiveSet S = {μ | μ univ ≤ 1} :=
  Set.ext fun _ ↦
    ⟨measure_univ_le_one_of_mem_effectiveSet hS, mem_effectiveSet_of_measure_univ_le_one hdirac⟩

/-- A measure `Q` outside the effective null of a null `S` is detected by a
bounded e-variable: some e-variable for `S` bounded by an integer `N ≥ 2` has expectation larger
than `1` under `Q`. -/
theorem exists_isEVar_le_lt_lintegral_of_notMem_effectiveSet (hQ : Q ∉ effectiveSet S) :
    ∃ Y : Ω → ℝ≥0∞, ∃ N : ℕ, 2 ≤ N ∧ IsEVar Y S ∧ (∀ ω, Y ω ≤ N) ∧ 1 < ∫⁻ ω, Y ω ∂Q := by
  obtain ⟨X, hX, hXQ⟩ : ∃ X, IsEVar X S ∧ 1 < ∫⁻ ω, X ω ∂Q := by
    simpa [mem_effectiveSet_iff] using hQ
  -- Some truncation already has expectation above one. Raising its level to at least two
  -- preserves this strict inequality.
  rw [lintegral_eq_iSup_lintegral_min_natCast, lt_iSup_iff] at hXQ
  obtain ⟨N, hN⟩ := hXQ
  refine ⟨_, max N 2, le_max_right _ _, hX.min_const (max N 2 : ℕ),
    fun _ ↦ min_le_right _ _, hN.trans_le (lintegral_mono fun ω ↦ ?_)⟩
  exact min_le_min_left _ (Nat.cast_le.mpr (le_max_left N 2))

/-- A measure is in the effective null of `S` exactly when every e-variable for `S` bounded by an
integer has expectation at most `1` under it. -/
theorem mem_effectiveSet_iff_forall_le_natCast :
    μ ∈ effectiveSet S ↔
      ∀ (X : Ω → ℝ≥0∞) (N : ℕ), IsEVar X S → (∀ ω, X ω ≤ N) → ∫⁻ ω, X ω ∂μ ≤ 1 := by
  refine ⟨fun hμ X _ hX _ ↦ mem_effectiveSet_iff.1 hμ X hX, fun h ↦ ?_⟩
  by_contra hμ
  obtain ⟨X, N, -, hX, hXN, hlt⟩ := exists_isEVar_le_lt_lintegral_of_notMem_effectiveSet hμ
  exact hlt.not_ge (h X N hX hXN)

/-- The tests of level `α` for the effective null of `S` are the tests of level `α` for `S`: a
test for `S` keeps its level under every member of the effective null. This is the form for tests
of Statlib's `isEVar_effectiveSet_iff`, through [RW, Fact 3.6]. -/
@[simp]
theorem isTest_effectiveSet_iff {φ : Ω → ℝ≥0∞} {α : ℝ≥0∞} :
    IsTest φ (effectiveSet S) α ↔ IsTest φ S α := by
  simp_rw [isTest_iff_measurable_isEVar_div, isEVar_effectiveSet_iff]

/-- A measure `Q` is outside the effective null of a null `S` exactly when, for some level
`α ∈ (0, 1)`, some test `φ` of level `α` for `S` has expectation larger than `α` under `Q`
[RW, Theorem 6.10, for a null of probability measures]. -/
theorem exists_powered_test_iff (Q : Measure Ω) :
    (∃ α : ℝ≥0∞, 0 < α ∧ α < 1 ∧ ∃ φ : Ω → ℝ≥0∞, IsTest φ S α ∧ α < ∫⁻ ω, φ ω ∂Q) ↔
      Q ∉ effectiveSet S := by
  constructor
  · -- A test of level `α` for `S` has level `α` under every member of the effective null.
    rintro ⟨α, -, -, φ, hφ, hφQ⟩ hQ
    exact ((isTest_effectiveSet_iff.2 hφ).lintegral_le Q hQ).not_gt hφQ
  · -- A bounded e-variable with expectation larger than `1` under `Q`, divided by its bound `N`,
    -- is a level-`N⁻¹` test with power larger than `N⁻¹` under `Q` [RW, Fact 3.6].
    intro hQ
    obtain ⟨Y, N, hN2, hY, hYN, hYQ⟩ := exists_isEVar_le_lt_lintegral_of_notMem_effectiveSet hQ
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
    have hNinv : (N : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hNtop
    have hNinv' : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hN0
    -- `Y / N` divided by the level `N⁻¹` is the e-variable `Y`.
    have hφ : IsTest (fun ω ↦ Y ω / N) S (N : ℝ≥0∞)⁻¹ := by
      refine (isTest_iff_isEVar_div hNinv hNinv').2 ⟨fun ω ↦ ?_, ?_⟩
      · exact ENNReal.div_le_of_le_mul (by simpa using hYN ω)
      · simpa [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop] using hY
    refine ⟨(N : ℝ≥0∞)⁻¹, pos_iff_ne_zero.2 hNinv, ENNReal.inv_lt_one.2
      (by exact_mod_cast (by omega : 1 < N)), _, hφ, ?_⟩
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hY.measurable]
    simpa [mul_comm] using ENNReal.mul_lt_mul_right hNinv hNinv' hYQ

/-- For a null of measures of mass at most `1`, under a probability measure `P` of its effective
null, no e-variable for `S` has a positive expected logarithm: the largest e-power is `0`. This
extends Statlib's `maxUtility_eq_zero_of_mem` from the members of `S` to its effective null, which
has the same e-variables (`maxEPower_effectiveSet`). -/
theorem maxEPower_eq_zero_of_mem_effectiveSet {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hP : P ∈ effectiveSet S) : maxEPower P S = 0 := by
  rw [← maxEPower_effectiveSet, maxEPower_def]
  exact maxUtility_eq_zero_of_mem (fun _ hμ ↦ measure_univ_le_one_of_mem_effectiveSet hS hμ) hP

/-- For a null of measures of mass at most `1`, the largest e-power under a probability measure
`Q` vanishes exactly when `Q` is in the effective null of `S`: if `Q` is outside the effective
null, some e-variable for `S` has a positive expected logarithm under `Q`. -/
theorem maxEPower_eq_zero_iff_mem_effectiveSet [IsProbabilityMeasure Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) : maxEPower Q S = 0 ↔ Q ∈ effectiveSet S := by
  refine ⟨fun h ↦ ?_, maxEPower_eq_zero_of_mem_effectiveSet hS⟩
  -- The largest e-power is the divergence `klIntegral Q (ripr Q S)` to the reverse information
  -- projection, which has mass at most that of `Q`: if it vanishes, `Q` is that projection.
  rw [maxEPower_def, maxUtility_eq_klIntegral_ripr hS] at h
  rw [eq_of_klIntegral_eq_zero (ripr_univ_le_measure_univ Q) h]
  exact ripr_mem_effectiveSet Q hS

end ProbabilityTheory
