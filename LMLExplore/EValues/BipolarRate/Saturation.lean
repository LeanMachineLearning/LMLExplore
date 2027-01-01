/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.BipolarRate.Design.Saturation.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.EffectiveSet.ConvexSample
import LMLExplore.EValues.EffectiveSet.CountableSample
import LMLExplore.EValues.EffectiveSet.GeometricMixture
import LMLExplore.EValues.EffectiveSet.Map
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Independence.Pairwise
import Mathlib.Data.EReal.BigOperators

/-!
# The i.i.d. saturation of a null

Let `S₁` be a null hypothesis on `𝓧`, a set of measures. A function of `n` observations is an
e-variable for the `n`-sample null `sampleNull S₁ n` exactly when it is one for the effective null
`effectiveSet (sampleNull S₁ n)`, the measures under which every such e-variable has expectation
at most `1`. The **i.i.d. saturation** `iidSaturation S₁` is the set of the finite measures `R` on
`𝓧` whose `n`-fold products `R ^ n` are in the effective null of the `n`-sample null for every
`n ≥ 1` [EVR26, Note 43]: under the `n`-fold product of a member, no level-`α` test for the
`n`-sample null has an expectation larger than `α` (`exists_powered_test_iff`), for any `n`.

The saturation contains `S₁` when the members of `S₁` are finite measures, is solid, and its members
have mass at most one when those of `S₁` have. It is contained in the effective null
`effectiveSet S₁` of one observation, and equal to it when `S₁` is a convex set of measures of mass
at most one [EVR26, Note 72, Theorem 2]. It is closed under geometric mixtures: if finitely many
measures `ρ.withDensity (s i)` are in it, with `ρ` σ-finite and `s i` almost everywhere measurable
for `ρ`, and the weights `w i ≥ 0` sum to one, then so is `ρ.withDensity (∏ i, s i ^ w i)`. On `n`
observations its density is the geometric mixture of the densities of the `n`-fold products, and
Hölder's inequality bounds the expectation of an `n`-sample e-variable under it by the weighted
geometric mean of its expectations under the products. Along geometric mixtures the divergence
`klIntegral Q` is affine, since the log-likelihood ratios are (`llr_withDensity_ae_eq`).

The i.i.d. saturation is the design saturation `ProbabilityTheory.designSaturation` of
`LMLExplore.EValues.BipolarRate.Design.Saturation.Basic` for one source
(`ProbabilityTheory.mem_designSaturation_iff_of_unique`). Its properties that hold for several
sources, such as the solidity and the case of the empty null, are deduced from the general case.

For a null of probability measures, the `n`-sample nulls of `S₁` and of the probability measures
of its saturation have the same e-variables, for every `n`. For a probability measure `Q₁` and a
null of measures of mass at most one, the bipolar rate `d = bipolarRate Q₁ S₁` is at most
`klIntegral Q₁ R` for every member `R` of the saturation, since `R ^ n` is in the effective null
of the `n`-sample null and the growth of the simple null `{R}` is `n * klIntegral Q₁ R`
(`maxLogGrowth_singleton`). The rate is zero exactly when `Q₁` is in the saturation, since the
largest e-power under a probability measure vanishes exactly on the effective null
(`maxEPower_eq_zero_iff_mem_effectiveSet`): this is the equivalence of conditions (2) and (4) of
[RR26, Theorem 3.14], written with the saturation.

For σ-finite members `P i` of the null and a countably generated filter, a finite measure `R` with
`R s ≤ liminf (P i s)` for every measurable set `s` is in the saturation, since these bounds pass to
the finite products (`MeasureTheory.measure_pi_le_liminf_measure_pi`). This has two cases. On a
countable space, the members of the pointwise closure of a null are pointwise limits of sequences,
and Fatou's lemma gives the bounds. A probability measure `Q` is in the saturation of its
conditional laws `Q[|F i]` given pairwise independent events `F i`, for `i` in an infinite type,
whose probabilities are bounded away from `0`, as in the proof of [Ram26, Example 4.21]: these laws
converge setwise to `Q` (`ProbabilityTheory.tendsto_cond_apply_of_pairwise`).

## Main definitions

* `ProbabilityTheory.iidSaturation S₁`: the i.i.d. saturation of the null `S₁`.

## Main statements

* `ProbabilityTheory.subset_iidSaturation`, `ProbabilityTheory.isLowerSet_iidSaturation`,
  `ProbabilityTheory.measure_univ_le_one_of_mem_iidSaturation`: the saturation contains a null of
  finite measures, is solid, and has members of mass at most one when the null has.
* `ProbabilityTheory.subset_sep_iidSaturation`: a null of probability measures is contained in the
  set of the probability measures of its saturation.
* `ProbabilityTheory.iidSaturation_subset_effectiveSet`: the saturation is contained in the
  effective null of one observation.
* `ProbabilityTheory.measure_pi_le_iSup_of_mem_iidSaturation`: for a nonempty null, no measurable
  event of finitely many observations separates a member of the saturation from the null: its
  measure is at most the supremum over the null.
* `ProbabilityTheory.iidSaturation_eq_effectiveSet_of_convex`: **the saturation of a convex null**
  of measures of mass at most one, on any measurable space, is its effective null.
* `ProbabilityTheory.pointwiseClosure_subset_iidSaturation`: on a countable space with measurable
  singletons, the saturation of a null of measures of mass at most one contains its pointwise
  closure [DS26, Theorem 4.14].
* `ProbabilityTheory.mem_iidSaturation_of_measure_le_liminf`: the saturation of a null of σ-finite
  measures contains the finite measures `R` with `R s ≤ liminf (P i s)` for every measurable set
  `s`, for `P i` eventually in the null along a countably generated filter.
* `ProbabilityTheory.mem_iidSaturation_range_cond`: a probability measure is in the saturation of
  its conditional laws given pairwise independent events of probabilities bounded away from `0`
  (generalizing the proof of [Ram26, Example 4.21]).
* `ProbabilityTheory.withDensity_prod_rpow_mem_iidSaturation`: the saturation is closed under
  geometric mixtures.
* `ProbabilityTheory.klIntegral_withDensity_prod_rpow`: `klIntegral Q` is affine along geometric
  mixtures.
* `ProbabilityTheory.isEVar_sampleNull_iidSaturation_iff`: the `n`-sample nulls of a null of
  probability measures and of the probability measures of its saturation have the same
  e-variables.
* `ProbabilityTheory.lintegral_infinitePi_le_of_mem_iidSaturation`: a bound on the integral of a
  function of finitely many observations, under the i.i.d. laws of a null of probability measures,
  holds under the i.i.d. laws of the probability measures of the saturation.
* `ProbabilityTheory.bipolarRate_le_klIntegral_of_mem_iidSaturation`,
  `ProbabilityTheory.bipolarRate_le_klInf_iidSaturation`: the bipolar rate is at most the
  divergence to every member of the saturation.
* `ProbabilityTheory.bipolarRate_eq_zero_iff_mem_iidSaturation`: the bipolar rate is zero exactly
  when the alternative is in the saturation (part of [RR26, Theorem 3.14]).
* `ProbabilityTheory.mem_designSaturation_iff_of_unique`: with one source, a family is in the design
  saturation of a set of instances exactly when its measure is in the i.i.d. saturation of the laws
  of the source.
* `ProbabilityTheory.iidSaturation_empty`: the i.i.d. saturation of `∅` is `{0}`.

## Implementation notes

As in [EVR26, Note 43], the saturation is a set of finite measures, not of probability measures,
and `n = 0` is excluded from its definition. The divergence is Statlib's `klIntegral`, with no
correction for the mass: Mathlib's `klDiv Q₁ R` is smaller by the missing mass `1 - R univ`, and
the bipolar rate can exceed it on a member of mass below one [EVR26, Note 43, Example 3].
`ProbabilityTheory.mem_designSaturation_iff_of_unique` is adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/Saturation.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the instances are σ-finite.
The statements and proofs are adapted from `EValuesResearch/Results/PartitionRate.lean`,
`EValuesResearch/Results/Saturation.lean`, `EValuesResearch/Results/SaturationAux.lean` and
`EValuesResearch/Results/CountableAlphabetRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, which formalize [EVR26, Note 43, Proposition 1], rewritten on the
API of LMLExplore. `ProbabilityTheory.mem_iidSaturation_range_cond` is adapted from the proof of
`bipolarRate_lawQ_eq_zero` in `Ramdas2026Complete/Ram2026/Example4_21.lean` at commit `9770e47` of
`RemyDegenne/Ramdas2026Complete` (Apache 2.0), stated there for the laws of [Ram26, Example 4.21]
only. `ProbabilityTheory.iidSaturation_eq_effectiveSet_of_convex` is adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Convex.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`.

`ProbabilityTheory.lintegral_infinitePi_le_of_mem_iidSaturation` is adapted from
`lintegral_pi_le_of_bipolarRate_eq_zero` in
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/ZeroRate.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, stated there for functions on `Fin n → 𝓧`.

`ProbabilityTheory.mem_iidSaturation_of_measure_le_liminf` is adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/SaturationLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the null consists of probability measures.
It fails along a general filter, unlike `ProbabilityTheory.mem_effectiveSet_of_measure_le_liminf`
for one observation. In the example of the implementation notes of
`LMLExplore.MeasureTheory.Measure.Setwise.Convergence`, the uniform measure `μ` on the circle is a
setwise limit of members of the null of the probability measures carried by a coset of `H`, and
`∞ * 𝟙{x 0 - x 1 ∉ H}` is an e-variable for two observations with an infinite expectation under the
product of two copies of `μ`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*, Proposition 1,
  and Note 72, *The dual formula for `KL_inf` with infinitely many constraints*, Theorem 2.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P R R' : Measure 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### The saturation -/

/-- The i.i.d. saturation of a null `S₁`: the finite measures `R` on `𝓧` whose `n`-fold products
`Measure.pi fun _ : Fin n ↦ R` are in the effective null of the `n`-sample null
`sampleNull S₁ n`, for every `n ≥ 1` [DS26, Definition 4.13]: every `n`-sample e-variable for `S₁`
has expectation at most one under `Measure.pi fun _ : Fin n ↦ R`. -/
noncomputable def iidSaturation (S₁ : Set (Measure 𝓧)) : Set (Measure 𝓧) :=
  {R | IsFiniteMeasure R ∧
    ∀ n ≠ 0, (Measure.pi fun _ : Fin n ↦ R) ∈ effectiveSet (sampleNull S₁ n)}

/-- A measure is in the i.i.d. saturation of `S₁` exactly when it is finite and its `n`-fold
products are in the effective nulls of the `n`-sample nulls, for every `n ≥ 1`. -/
theorem mem_iidSaturation_iff : R ∈ iidSaturation S₁ ↔ IsFiniteMeasure R ∧
    ∀ n ≠ 0, (Measure.pi fun _ : Fin n ↦ R) ∈ effectiveSet (sampleNull S₁ n) :=
  Iff.rfl

/-- A null of finite measures is contained in its i.i.d. saturation [EVR26, Note 43,
Proposition 1]. -/
theorem subset_iidSaturation (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) : S₁ ⊆ iidSaturation S₁ :=
  fun P hP ↦ ⟨hS₁ P hP, fun _ _ ↦ subset_effectiveSet (pi_mem_sampleNull hP)⟩

/-- A null of probability measures is contained in the set of the probability measures of its i.i.d.
saturation. -/
theorem subset_sep_iidSaturation (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    S₁ ⊆ {R ∈ iidSaturation S₁ | IsProbabilityMeasure R} := fun P hP ↦
  ⟨subset_iidSaturation (fun P hP ↦ have := hS₁ P hP; inferInstance) hP, hS₁ P hP⟩

/-- **One source.** With one source, a family is in the design saturation of a set `Λ` of instances
exactly when the measure of the source is in the i.i.d. saturation of the laws of the source in
`Λ`. -/
theorem mem_designSaturation_iff_of_unique {α : Type*} [Unique α] [Fintype α]
    {Λ : Set (α → Measure 𝓧)} {S : α → Measure 𝓧} :
    S ∈ designSaturation Λ ↔ S default ∈ iidSaturation ((fun ν ↦ ν default) '' Λ) := by
  -- the tables of a design are, up to relabelling, the samples of its observations of the source
  have key (n : α → ℕ) : designLaw S n ∈ effectiveSet ((fun ν ↦ designLaw ν n) '' Λ) ↔
      (Measure.pi fun _ : Fin (n default) ↦ S default) ∈
        effectiveSet (sampleNull ((fun ν ↦ ν default) '' Λ) (n default)) := by
    rw [← mapNull_designLaw_unique, ← (measurePreserving_designLaw_unique S n).map_eq,
      MeasurableEquiv.map_mem_effectiveSet_mapNull_iff]
  rw [mem_designSaturation_iff, mem_iidSaturation_iff, Unique.forall_iff]
  refine and_congr_right fun _ ↦ ⟨fun h n hn ↦ (key fun _ ↦ n).1 (h _ fun h0 ↦ hn ?_),
    fun h n hn ↦ (key n).2 (h _ fun h0 ↦ hn ?_)⟩
  · simpa using congrFun h0 default
  · exact funext (Unique.forall_iff.2 h0)

/-- The i.i.d. saturation of a null `S₁` is the design saturation for one source, whose laws are the
members of `S₁`. -/
theorem const_mem_designSaturation_iff {α : Type*} [Unique α] [Fintype α] :
    (fun _ : α ↦ R) ∈ designSaturation ((fun P _ ↦ P) '' S₁) ↔ R ∈ iidSaturation S₁ := by
  simp [mem_designSaturation_iff_of_unique, image_image]

/-- The measure `0` is in the i.i.d. saturation of every null. -/
@[simp]
theorem zero_mem_iidSaturation (S₁ : Set (Measure 𝓧)) : (0 : Measure 𝓧) ∈ iidSaturation S₁ :=
  const_mem_designSaturation_iff.1 (zero_mem_designSaturation ((fun P (_ : Unit) ↦ P) '' S₁))

/-- The i.i.d. saturation of the empty null contains only the measure `0`. -/
@[simp]
theorem iidSaturation_empty : iidSaturation (∅ : Set (Measure 𝓧)) = {0} := by
  ext R
  simp [← const_mem_designSaturation_iff (α := Unit), funext_iff]

/-- **The i.i.d. saturation is solid** [EVR26, Note 43, Proposition 1]: a measure below a member
is a member, as the effective nulls are solid and the product of finite measures is monotone. -/
theorem isLowerSet_iidSaturation : IsLowerSet (iidSaturation S₁) := by
  intro R R' hR'R hR
  rw [← const_mem_designSaturation_iff (α := Unit)] at hR ⊢
  exact isLowerSet_designSaturation (fun _ ↦ hR'R) hR

/-- A measure below a member of the i.i.d. saturation is a member. -/
theorem mem_iidSaturation_of_le (hR : R ∈ iidSaturation S₁) (hR' : R' ≤ R) :
    R' ∈ iidSaturation S₁ :=
  isLowerSet_iidSaturation hR' hR

/-- The i.i.d. saturation of any null is contained in its effective null, the measures under which
every e-variable of one observation has expectation at most one. -/
theorem iidSaturation_subset_effectiveSet : iidSaturation S₁ ⊆ effectiveSet S₁ := by
  intro R hR
  refine mem_effectiveSet_iff.2 fun E hE ↦ ?_
  -- an e-variable for one observation, read on the samples of size one
  rw [← lintegral_pi_unique (ι := Fin 1) R fun x ↦ E (x 0)]
  refine mem_effectiveSet_iff.1 ((mem_iidSaturation_iff.1 hR).2 1 one_ne_zero) _
    ⟨hE.measurable.comp (measurable_pi_apply 0), forall_mem_sampleNull.2 fun P hP ↦ ?_⟩
  rw [lintegral_pi_unique]
  exact hE.lintegral_le_one hP

/-- **No event separates a member of the i.i.d. saturation from the null.** For a nonempty null `S₁`
and a member `R` of its i.i.d. saturation, the measure under `R ^ n` of a measurable event of `n`
observations is at most the supremum of its measures under the `P ^ n`, `P ∈ S₁`. -/
theorem measure_pi_le_iSup_of_mem_iidSaturation (hS₁ : S₁.Nonempty) (hR : R ∈ iidSaturation S₁)
    {n : ℕ} {B : Set (Fin n → 𝓧)} (hB : MeasurableSet B) :
    Measure.pi (fun _ : Fin n ↦ R) B ≤ ⨆ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) B := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- all the laws of an empty sample are equal
    obtain ⟨P, hP⟩ := hS₁
    refine le_iSup₂_of_le P hP (le_of_eq ?_)
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  · refine (measure_le_iSup_of_mem_effectiveSet ((mem_iidSaturation_iff.1 hR).2 n hn)
      hB).trans_eq ?_
    rw [sampleNull_def, iSup_image]

/-- **Bounds on the null hold on the i.i.d. saturation, for functions of finitely many
observations.** Let `S₁` be a null of probability measures, and let `R` be a probability measure in
its i.i.d. saturation. If a function of the first `n` observations, with values in `[0, ∞]`, has
integral at most `c` under the i.i.d. law of every `P ∈ S₁`, then it has integral at most `c` under
the i.i.d. law of `R`. -/
theorem lintegral_infinitePi_le_of_mem_iidSaturation (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    [IsProbabilityMeasure R] (hR : R ∈ iidSaturation S₁) {n : ℕ} {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) {c : ℝ≥0∞}
    (h : ∀ P ∈ S₁, ∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ c) :
    ∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : ℕ ↦ R) ≤ c := by
  -- `f` is a function `g` of the first `n + 1` observations
  obtain ⟨g, hg, rfl⟩ :=
    (hf.mono (Filtration.piLT.mono n.le_succ) le_rfl).exists_eq_comp_initSeg_of_piLT
  have key (P : Measure 𝓧) [IsProbabilityMeasure P] :
      ∫⁻ ω, (g ∘ initSeg (n + 1)) ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
        ∫⁻ x, g x ∂Measure.pi (fun _ : Fin (n + 1) ↦ P) :=
    (measurePreserving_initSeg (fun _ ↦ P) (n + 1)).lintegral_comp hg
  rw [key]
  refine lintegral_le_of_mem_effectiveSet ((mem_iidSaturation_iff.1 hR).2 _ n.succ_ne_zero) hg
    (forall_mem_sampleNull.2 fun P hP ↦ ?_)
  have := hS₁ P hP
  exact (key P).symm.trans_le (h P hP)

/-- **The i.i.d. saturation of a convex null is its effective null** [EVR26, Note 72, Theorem 2]:
on any measurable space, for a convex null `S₁` of measures of mass at most one, the measures whose
`n`-fold products are in the effective null of the `n`-sample null, for every `n ≥ 1`, are those
for which `n = 1` is enough. -/
theorem iidSaturation_eq_effectiveSet_of_convex (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hconv : Convex ℝ≥0∞ S₁) : iidSaturation S₁ = effectiveSet S₁ :=
  iidSaturation_subset_effectiveSet.antisymm fun _ hR ↦
    mem_iidSaturation_iff.2 ⟨isFiniteMeasure_of_mem_effectiveSet hS₁ hR,
      fun _ hn ↦ pi_mem_effectiveSet_sampleNull_of_convex hS₁ hconv hR (.inl hn)⟩

/-- The members of the i.i.d. saturation of a null of measures of mass at most one have mass at
most one. -/
theorem measure_univ_le_one_of_mem_iidSaturation (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hR : R ∈ iidSaturation S₁) : R univ ≤ 1 :=
  measure_univ_le_one_of_mem_effectiveSet hS₁ (iidSaturation_subset_effectiveSet hR)

/-- **Lower setwise limits are in the i.i.d. saturation.** Let `P i` be eventually in a null `S₁` of
σ-finite measures along a countably generated filter. A finite measure `R` with
`R s ≤ liminf (P i s)` for every measurable set `s` is in the i.i.d. saturation of `S₁`. -/
theorem mem_iidSaturation_of_measure_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] [IsFiniteMeasure R] {P : ι → Measure 𝓧}
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hP : ∀ᶠ i in l, P i ∈ S₁)
    (h : ∀ s, MeasurableSet s → R s ≤ liminf (fun i ↦ P i s) l) : R ∈ iidSaturation S₁ :=
  mem_iidSaturation_iff.2 ⟨inferInstance, fun n _ ↦
    pi_mem_effectiveSet_sampleNull_of_measure_le_liminf hS₁ hP h n⟩

/-- **The pointwise closure lies in the i.i.d. saturation** [DS26, Theorem 4.14]. On a
countable space with measurable singletons, for a null `S₁` of measures of mass at most one, the
`n`-fold products of a member `R` of the pointwise closure of `S₁` are in the effective null of the
`n`-sample null, for every `n`. -/
theorem pointwiseClosure_subset_iidSaturation [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) : pointwiseClosure S₁ ⊆ iidSaturation S₁ :=
  fun _ hR ↦ mem_iidSaturation_iff.2 ⟨isFiniteMeasure_of_mem_pointwiseClosure hS₁
    ENNReal.one_ne_top hR, fun _ _ ↦ pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure hS₁ hR⟩

/-- **Conditioning on pairwise independent events leaves the law in the i.i.d. saturation**.
Let `Q` be a probability measure and `F i`, for `i` in an infinite type, measurable events that
are pairwise independent under `Q`, with `Q (F i) ≥ c` for some `c ≠ 0` and all but finitely many
`i`. Then `Q` is in the i.i.d. saturation of the conditional laws `Q[|F i]`. This generalizes the
setwise limit in the proof of [Ram26, Example 4.21]. -/
theorem mem_iidSaturation_range_cond {ι : Type*} [Infinite ι] (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {F : ι → Set 𝓧} (hF : ∀ i, MeasurableSet (F i))
    (hindep : Pairwise fun i j ↦ IndepSet (F i) (F j) Q) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hcF : ∀ᶠ i in cofinite, c ≤ Q (F i)) :
    Q ∈ iidSaturation (range fun i ↦ Q[|F i]) := by
  -- the conditional laws given a sequence of the events converge setwise to `Q`
  have e : ℕ ↪ ι := Infinite.natEmbedding ι
  have hlim (s : Set 𝓧) (hs : MeasurableSet s) :
      Tendsto (fun k ↦ Q[|F (e k)] s) atTop (𝓝 (Q s)) := by
    rw [← Nat.cofinite_eq_atTop]
    exact tendsto_cond_apply_of_pairwise (fun k ↦ hF (e k)) (hindep.comp_of_injective e.injective)
      hs hc (e.injective.tendsto_cofinite.eventually hcF)
  exact mem_iidSaturation_of_measure_le_liminf (forall_mem_range.2 fun i ↦ inferInstance)
    (.of_forall fun k ↦ mem_range_self (e k)) (measure_le_liminf_of_tendsto_measure hlim)

/-! ### Geometric mixtures -/

section GeometricMixture

variable {ι : Type*} {ρ : Measure 𝓧} {s : ι → 𝓧 → ℝ≥0∞} {t : Finset ι} {w : ι → ℝ}

/-- **The i.i.d. saturation is closed under geometric mixtures** [EVR26, Note 43,
Proposition 1]. Let `ρ` be σ-finite and let `s i`, `i ∈ t`, be densities that are almost everywhere
measurable for `ρ`. If the measures `ρ.withDensity (s i)` are in the saturation, and the weights
`w i ≥ 0` sum to one, then the measure `ρ.withDensity (∏ i ∈ t, s i ^ w i)` is in the
saturation. -/
theorem withDensity_prod_rpow_mem_iidSaturation [SigmaFinite ρ]
    (hs : ∀ i ∈ t, AEMeasurable (s i) ρ)
    (hsS : ∀ i ∈ t, ρ.withDensity (s i) ∈ iidSaturation S₁) (hw : ∑ i ∈ t, w i = 1)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) :
    ρ.withDensity (fun x ↦ ∏ i ∈ t, s i x ^ w i) ∈ iidSaturation S₁ :=
  ⟨isFiniteMeasure_withDensity_prod_rpow t hs hw hw0 fun i hi ↦ (hsS i hi).1, fun n hn ↦
    pi_withDensity_prod_rpow_mem_effectiveSet (fun i hi _ ↦ hs i hi) (fun i hi _ ↦ (hsS i hi).1)
      (fun i hi ↦ (hsS i hi).2 n hn) hw hw0⟩

/-- **The divergence is affine along geometric mixtures** [EVR26, Note 43, Proposition 1]. For a
finite measure `Q`, finite measures `ρ.withDensity (s i)`, `i ∈ t`, with `ρ` σ-finite, and weights
`w i ≥ 0` summing to one, the divergence from `Q` to the geometric mixture
`ρ.withDensity (∏ i ∈ t, s i ^ w i)` is the mixture
`∑ i ∈ t, w i * klIntegral Q (ρ.withDensity (s i))` of the divergences, with `s ^ 0 = 1` and
`0 * ⊤ = 0`. Both sides are `⊤` when `Q` is not absolutely continuous with respect to a factor of
positive weight; otherwise the log-likelihood ratio against the mixture is the mixture of the
log-likelihood ratios, `Q`-almost everywhere. -/
theorem klIntegral_withDensity_prod_rpow (Q : Measure 𝓧) [IsFiniteMeasure Q] [SigmaFinite ρ]
    (hs : ∀ i ∈ t, AEMeasurable (s i) ρ)
    (hfin : ∀ i ∈ t, IsFiniteMeasure (ρ.withDensity (s i)))
    (hw : ∑ i ∈ t, w i = 1) (hw0 : ∀ i ∈ t, 0 ≤ w i) :
    klIntegral Q (ρ.withDensity fun x ↦ ∏ i ∈ t, s i x ^ w i) =
      ∑ i ∈ t, (w i : EReal) * klIntegral Q (ρ.withDensity (s i)) := by
  classical
  set g : 𝓧 → ℝ≥0∞ := fun x ↦ ∏ i ∈ t, s i x ^ w i with hg_def
  have hgm : AEMeasurable g ρ := Finset.aemeasurable_fun_prod _ fun i hi ↦ (hs i hi).pow_const _
  have hG : IsFiniteMeasure (ρ.withDensity g) :=
    isFiniteMeasure_withDensity_prod_rpow t hs hw hw0 hfin
  -- the terms of the mixture of the divergences are not `⊥`
  have hlow (i : ι) (hi : i ∈ t) : (w i : EReal) * klIntegral Q (ρ.withDensity (s i)) ≠ ⊥ :=
    (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (klIntegral_ne_bot _ _),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (hw0 i hi))⟩
  have hs_ne (i : ι) (hi : i ∈ t) : ∀ᵐ x ∂ρ.withDensity (s i), s i x ≠ 0 :=
    (ae_withDensity_iff' (hs i hi)).2 (ae_of_all _ fun _ h ↦ h)
  have hac := absolutelyContinuous_withDensity_prod_rpow_iff t hs hw hw0 (ν := Q)
  by_cases hQG : Q ≪ ρ.withDensity g
  swap
  · -- some factor of positive weight does not dominate `Q`: both sides are `⊤`
    obtain ⟨k, hk, hwk, hQk⟩ : ∃ k ∈ t, 0 < w k ∧ ¬ Q ≪ ρ.withDensity (s k) := by
      by_contra! h
      exact hQG (hac.2 h)
    rw [klIntegral_of_not_ac hQG, ← Finset.add_sum_erase t _ hk, klIntegral_of_not_ac hQk,
      EReal.coe_mul_top_of_pos hwk]
    exact (EReal.top_add_of_ne_bot
      (EReal.sum_ne_bot.2 fun i hi ↦ hlow i (Finset.mem_of_mem_erase hi))).symm
  -- the main case: all the divergences are integrals of log-likelihood ratios
  have hQT : ∀ i ∈ t, 0 < w i → Q ≪ ρ.withDensity (s i) := hac.1 hQG
  have hQρ : Q ≪ ρ := hQG.trans (withDensity_absolutelyContinuous _ _)
  -- the factors of positive weight are positive and finite, `Q`-almost everywhere
  have hpos : ∀ᵐ x ∂Q, ∀ i ∈ t, 0 < w i → s i x ≠ 0 ∧ s i x ≠ ∞ ∧
      llr Q (ρ.withDensity (s i)) x = llr Q ρ x - Real.log (s i x).toReal := by
    rw [eventually_all_finset]
    intro i hi
    by_cases hwi : 0 < w i
    · have := hfin i hi
      have htop : ∀ᵐ x ∂ρ, s i x < ∞ := ae_lt_top' (hs i hi) (by
        rw [← withDensity_apply_univ]
        exact measure_ne_top _ _)
      filter_upwards [(hQT i hi hwi).ae_le (hs_ne i hi), hQρ.ae_le htop,
        llr_withDensity_ae_eq (hs i hi) (hQT i hi hwi)] with x h1 h2 h3 _ using ⟨h1, h2.ne, h3⟩
    · exact ae_of_all _ fun _ h' ↦ absurd h' hwi
  -- the log-likelihood ratio against the mixture is the mixture of the log-likelihood ratios
  have hsum : ∀ᵐ x ∂Q,
      llr Q (ρ.withDensity g) x = ∑ i ∈ t, w i * llr Q (ρ.withDensity (s i)) x := by
    filter_upwards [llr_withDensity_ae_eq hgm hQG, hpos] with x hGx hp
    have hfac (i : ι) (hi : i ∈ t) :
        Real.log ((s i x ^ w i).toReal) = w i * Real.log (s i x).toReal := by
      rcases (hw0 i hi).eq_or_lt with h | h
      · rw [← h, ENNReal.rpow_zero, ENNReal.toReal_one, Real.log_one, zero_mul]
      · rw [← ENNReal.toReal_rpow,
          Real.log_rpow (ENNReal.toReal_pos (hp i hi h).1 (hp i hi h).2.1)]
    have hlog : Real.log (g x).toReal = ∑ i ∈ t, w i * Real.log (s i x).toReal := by
      rw [hg_def, ENNReal.toReal_prod, Real.log_prod fun i hi ↦ ?_]
      · exact Finset.sum_congr rfl hfac
      rcases (hw0 i hi).eq_or_lt with h | h
      · simp [← h]
      · rw [← ENNReal.toReal_rpow]
        exact (Real.rpow_pos_of_pos
          (ENNReal.toReal_pos (hp i hi h).1 (hp i hi h).2.1) _).ne'
    have hterm (i : ι) (hi : i ∈ t) : w i * llr Q (ρ.withDensity (s i)) x =
        w i * (llr Q ρ x - Real.log (s i x).toReal) := by
      rcases (hw0 i hi).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [(hp i hi h).2.2]
    rw [hGx, hlog, Finset.sum_congr rfl hterm]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  -- integrate
  have hint (i : ι) (hi : i ∈ t) : ∫ᵉ x, ((w i * llr Q (ρ.withDensity (s i)) x : ℝ) : EReal) ∂Q =
      (w i : EReal) * klIntegral Q (ρ.withDensity (s i)) := by
    simp_rw [EReal.coe_mul]
    rw [eintegral_real_const_mul_of_nonneg (hw0 i hi)]
    rcases (hw0 i hi).eq_or_lt with h | h
    · rw [← h, EReal.coe_zero, zero_mul, zero_mul]
    · have := hfin i hi
      rw [klIntegral_eq_eintegral_llr (hQT i hi h)]
  rw [klIntegral_eq_eintegral_llr hQG, eintegral_congr_ae (hsum.mono fun x hx ↦ by rw [hx]),
    eintegral_congr fun x ↦ EReal.coe_finsetSum _ _,
    eintegral_finsetSum (f := fun i x ↦ ((w i * llr Q (ρ.withDensity (s i)) x : ℝ) : EReal)) t
      (fun i _ ↦ (measurable_coe_real_ereal.comp
        (measurable_const.mul (measurable_llr _ _))).aemeasurable)
      fun i hi ↦ by rw [hint i hi]; exact hlow i hi]
  exact Finset.sum_congr rfl hint

end GeometricMixture

/-! ### The e-variables and the bipolar rate -/

/-- **The saturation has the e-variables of the null** [EVR26, Note 43, Proposition 1]. For a null
`S₁` of probability measures and every `n`, a function of `n` observations is an e-variable for
the `n`-sample null of the probability measures of the i.i.d. saturation of `S₁` exactly when it
is one for the `n`-sample null of `S₁`. -/
theorem isEVar_sampleNull_iidSaturation_iff (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ℕ}
    {X : (Fin n → 𝓧) → ℝ≥0∞} :
    IsEVar X (sampleNull {R ∈ iidSaturation S₁ | IsProbabilityMeasure R} n) ↔
      IsEVar X (sampleNull S₁ n) := by
  refine ⟨fun hX ↦ hX.anti_set (sampleNull_mono (subset_sep_iidSaturation hS₁) n),
    fun hX ↦ ⟨hX.measurable, ?_⟩⟩
  intro μ hμ
  obtain ⟨R, ⟨hR, hRp⟩, rfl⟩ := mem_sampleNull.1 hμ
  rcases eq_or_ne n 0 with rfl | hn
  · -- with no observation, every product is the same Dirac mass
    obtain ⟨P, hP⟩ : S₁.Nonempty := by
      -- the saturation of the empty null has no member of positive mass
      refine ne_empty_iff_nonempty.1 fun h ↦ IsProbabilityMeasure.ne_zero R ?_
      simpa [h] using hR
    rw [Measure.pi_of_empty, ← Measure.pi_of_empty fun _ : Fin 0 ↦ P]
    exact hX.lintegral_le_one (pi_mem_sampleNull hP)
  · exact mem_effectiveSet_iff.1 (hR.2 n hn) X hX

/-- **The bipolar rate is at most the divergence to every member of the saturation** [EVR26,
Note 43, Proposition 1]. For a probability measure `Q₁` and a null `S₁` of measures of mass at
most one, `bipolarRate Q₁ S₁ ≤ klIntegral Q₁ R` for every member `R` of the i.i.d. saturation:
`R ^ n` is in the effective null of the `n`-sample null, so the growth of `n` observations is at
most that of the simple null `{R}`, which is `n * klIntegral Q₁ R`. -/
theorem bipolarRate_le_klIntegral_of_mem_iidSaturation (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hR : R ∈ iidSaturation S₁) :
    bipolarRate Q₁ S₁ ≤ klIntegral Q₁ R := by
  refine bipolarRate_le_iff.2 fun n hn ↦ ?_
  rw [← maxLogGrowth_singleton Q₁ (measure_univ_le_one_of_mem_iidSaturation hS₁ hR) n,
    maxLogGrowth_def, maxLogGrowth_def, sampleNull_singleton, ← maxEPower_effectiveSet]
  exact maxEPower_anti (singleton_subset_iff.2 (hR.2 n hn))

/-- The bipolar rate is at most the smallest divergence `klInf Q₁ (iidSaturation S₁)` to the
i.i.d. saturation [EVR26, Note 43, Proposition 1]. -/
theorem bipolarRate_le_klInf_iidSaturation (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) : bipolarRate Q₁ S₁ ≤ klInf Q₁ (iidSaturation S₁) :=
  le_klInf_iff.2 fun _ hR ↦ bipolarRate_le_klIntegral_of_mem_iidSaturation Q₁ hS₁ hR

/-- **The bipolar rate is zero exactly on the saturation** (part of [RR26, Theorem 3.14]),
[EVR26, Note 43, Proposition 1]. For a probability measure `Q₁` and a null `S₁` of measures of
mass at most one, `bipolarRate Q₁ S₁ = 0` exactly when `Q₁` is in the i.i.d. saturation of `S₁`,
that is, when no e-variable of any number `n ≥ 1` of observations has expectation larger than one
under the `n`-fold product of `Q₁`. The largest e-power vanishes exactly on the effective null
(`maxEPower_eq_zero_iff_mem_effectiveSet`), and the bipolar rate vanishes exactly when the
largest e-power of every `n`-sample null does. -/
theorem bipolarRate_eq_zero_iff_mem_iidSaturation (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) :
    bipolarRate Q₁ S₁ = 0 ↔ Q₁ ∈ iidSaturation S₁ := by
  have h := maxLogGrowth_eq_zero_iff_pi_mem_effectiveSet_sampleNull Q₁ hS₁
  rw [mem_iidSaturation_iff]
  constructor
  · intro hd
    refine ⟨inferInstance, fun n hn ↦ (h n).1 (le_antisymm ?_ (maxLogGrowth_nonneg Q₁ hS₁ n))⟩
    simpa [hd] using maxLogGrowth_le_mul_bipolarRate Q₁ S₁ hn
  · rintro ⟨-, hQ⟩
    refine le_antisymm (bipolarRate_le_iff.2 fun n hn ↦ ?_) (bipolarRate_nonneg Q₁ hS₁)
    rw [(h n).2 (hQ n hn), mul_zero]

end ProbabilityTheory
