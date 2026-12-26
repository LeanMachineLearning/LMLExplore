/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LMLExplore.InformationTheory.KullbackLeibler.Mixture
import LMLExplore.MeasureTheory.Measure.SetwiseConvergence
import LMLExplore.Probability.Process.EmpiricalMeasure
import LMLExplore.Probability.Process.SmoothEmpiricalMeasure
import LeanMachineLearning.ForMathlib.Probability.HasLaw

/-!
# No sequence of partitions of blocks gives the bipolar rate for every null

The bipolar rate `bipolarRate Q S` of a probability measure `Q` against the i.i.d. null of a set `S`
of probability measures is the supremum, over the block lengths `n ≥ 1` and the finite measurable
partitions `f` of the blocks of `n` observations, of the rates

  `(1 / n) * ⨅ P ∈ S, klDiv ((Q ^ n).map f) ((P ^ n).map f)`

(`ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map`). A partition `f` is a measurable map to a
finite type, whose fibres are the cells, and its rate is `0` exactly when the infimum is `0`. The
partitions that approach the supremum depend on the null `S`, and this file shows that they have
to. For countably many finite partitions of blocks, chosen in advance and of any lengths, there is a
countable null `S` such that all these partitions have the rate `0`, while a partition of the
observations in two cells has an infinite rate, and so the bipolar rate is infinite. In particular
no sequence of partitions gives the bipolar rate for all the nulls, even if `Q` is known.

* The null may be made of empirical measures, for every probability measure `Q` that is not carried
  by a countable set, on any measurable space. A probability measure without atoms is an example.
* The null may be made of laws with smooth densities. If `Q` has a density with respect to a Haar
  measure on a finite-dimensional real normed space of positive dimension and `U` is an open set
  with `Q Uᶜ = 0`, there is such a null of laws with `C^∞` densities whose supports are compact and
  included in `U`. For the uniform law on `[0, 1]`, the densities have their supports in `(0, 1)`.

## Main statements

* `ProbabilityTheory.exists_countable_null_forall_iInf_klDiv_map_eq_zero`: the null of empirical
  measures, for `Q` not carried by a countable set.
* `ProbabilityTheory.exists_contDiff_null_forall_iInf_klDiv_map_eq_zero`: the null of laws with
  smooth densities, for `Q` absolutely continuous with respect to a Haar measure.
* `ProbabilityTheory.exists_contDiff_null_unitInterval_forall_iInf_klDiv_map_eq_zero`: the case of
  the uniform law on `[0, 1]`.

## Implementation notes

In both cases the null is the range of a sequence of laws `P N` such that, for every one of the
given partitions `f`, the probabilities of the cells under `P N ^ n` tend to those under `Q ^ n`. As
there are finitely many cells, for every `c < 1` the law of the cells under `P N ^ n` is eventually
at least `c` times that under `Q ^ n`, and the relative entropy between them is at most
`log (1 / c)`. On the other hand all the laws `P N` are carried by one measurable set `A` with
`Q A < 1`, and the relative entropy between the laws of the cells of the partition `{A, Aᶜ}` is
infinite.

On a space with measurable singletons, the hypothesis that `Q` is not carried by a countable set is
needed. If `Q` is carried by the points `x j`, `j ∈ ℕ`, and if for every `m` the partition of one
observation in the cells `{x 0}, …, {x m}` and the rest has the rate `0`, then the null contains
laws that converge to `Q` in total variation, and the bipolar rate is `0`.

The empirical measures are those of the first terms of a sample of law `Q`, and almost every sample
has the required property. The convergence is the strong law of large numbers for V-statistics
(`TauCeti.Probability.ae_tendsto_measureReal_pi_empiricalMeasure`), and the laws with smooth
densities are those of `ProbabilityTheory.exists_seq_contDiff_tendsto_measure_pi_withDensity`.

The statements are adapted from `EValuesResearch/Results/ExplicitEProcesses/Blocks.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the null of the empirical measures is for
a law without atoms on a space with measurable singletons, and the null of laws with smooth
densities is for the uniform law on `[0, 1]`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open Filter InformationTheory MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section General

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧}

/-- If the probabilities of the unions of cells of a finite partition `f` of the blocks of `n`
observations under `P N ^ n` tend to those under `Q ^ n`, then the smallest relative entropy from
the law of the cells under `Q ^ n` to the laws of the cells under the `P N ^ n` is `0`. -/
private lemma iInf_klDiv_map_eq_zero [IsProbabilityMeasure Q] {P : ℕ → Measure 𝓧}
    [∀ N, IsProbabilityMeasure (P N)] {n : ℕ} {ι : Type*} [Finite ι] [MeasurableSpace ι]
    {f : (Fin n → 𝓧) → ι} (hf : Measurable f)
    (h : ∀ s, MeasurableSet s → Tendsto (fun N ↦ Measure.pi (fun _ ↦ P N) (f ⁻¹' s)) atTop
      (𝓝 (Measure.pi (fun _ ↦ Q) (f ⁻¹' s)))) :
    ⨅ N, (klDiv ((Measure.pi fun _ ↦ Q).map f) ((Measure.pi fun _ ↦ P N).map f) : EReal) = 0 := by
  have hlim : Tendsto (fun N ↦ klDiv ((Measure.pi fun _ ↦ Q).map f)
      ((Measure.pi fun _ ↦ P N).map f)) atTop (𝓝 0) := by
    refine tendsto_klDiv_nhds_zero_of_eventually_smul_le
      (.of_forall fun N ↦ by simp [Measure.map_apply hf .univ]) fun c hc ↦ ?_
    refine eventually_smul_le_of_measure_le_liminf (c := c) (toFinite _) (fun s hs ↦ ?_)
      (by exact_mod_cast hc)
    simpa only [Measure.map_apply hf hs] using (h s hs).liminf_eq.ge
  refine le_antisymm (ge_of_tendsto' (x := atTop) ?_ fun N ↦ iInf_le _ N)
    (le_iInf fun _ ↦ EReal.coe_ennreal_nonneg _)
  simpa [Function.comp_def] using (continuous_coe_ennreal_ereal.tendsto _).comp hlim

/-- If all the members of a null are carried by a measurable set `A` with `Q A < 1`, then the
partition of the observations in `A` and its complement has an infinite rate, and the bipolar rate
is infinite. -/
private lemma klDiv_map_mem_eq_top_and_bipolarRate_eq_top [IsProbabilityMeasure Q]
    {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, IsProbabilityMeasure P) {A : Set 𝓧}
    (hA : MeasurableSet A) (hQA : Q A < 1) (hSA : ∀ P ∈ S, P Aᶜ = 0) :
    (∀ P ∈ S, klDiv (Q.map (· ∈ A)) (P.map (· ∈ A)) = ⊤) ∧ bipolarRate Q S = ⊤ := by
  have hQA' : Q Aᶜ ≠ 0 := (prob_compl_eq_zero_iff hA).not.2 hQA.ne
  have hf : Measurable (· ∈ A) := measurableSet_setOfPred.1 hA
  have hpre : (· ∈ A) ⁻¹' {False} = Aᶜ := by
    ext
    simp
  refine ⟨fun P hP ↦ klDiv_of_not_ac fun hac ↦ hQA' ?_, ?_⟩
  · rw [← hpre, ← Measure.map_apply hf (measurableSet_singleton _)]
    refine hac ?_
    rw [Measure.map_apply hf (measurableSet_singleton _), hpre, hSA P hP]
  · by_contra hd
    exact hQA' (Measure.absolutelyContinuousSet_iff.1
      (absolutelyContinuousSet_of_bipolarRate_ne_top (fun P hP ↦ (hS P hP).measure_univ.le) hd)
      hA.compl hSA)

/-- **No sequence of partitions of blocks gives the bipolar rate for every null**
[EVR26, Note 71, Proposition 4]. Let `Q` be a probability measure that is not carried by a countable
set, for instance without atoms, on any measurable space, and let `f i` be countably many finite
measurable partitions of blocks of `n i` observations. There is a countable null `S` of empirical
measures of finite sequences of points such that
* for every `i`, the smallest relative entropy between the laws of the cells of `f i` under
  `Q ^ n i` and under the powers `P ^ n i` of the members `P` of the null is `0`;
* for a measurable set `A`, the relative entropy between the laws of the cells of the partition
  `{A, Aᶜ}` of the observations under `Q` and under each member of the null is infinite;
* the bipolar rate is infinite. -/
theorem exists_countable_null_forall_iInf_klDiv_map_eq_zero [IsProbabilityMeasure Q]
    (hQ : ∀ s : Set 𝓧, s.Countable → Q s < 1) {κ : Type*} [Countable κ] {n : κ → ℕ}
    {ι : κ → Type*} [∀ i, Finite (ι i)] [∀ i, MeasurableSpace (ι i)]
    {f : (i : κ) → (Fin (n i) → 𝓧) → ι i} (hf : ∀ i, Measurable (f i)) :
    ∃ S : Set (Measure 𝓧), S.Countable ∧
      (∀ P ∈ S, ∃ (x : ℕ → 𝓧) (N : ℕ), P = (empiricalMeasure x N : Measure 𝓧)) ∧
      (∀ i, ⨅ P ∈ S, (klDiv ((Measure.pi fun _ ↦ Q).map (f i))
        ((Measure.pi fun _ ↦ P).map (f i)) : EReal) = 0) ∧
      (∃ A, MeasurableSet A ∧ ∀ P ∈ S, klDiv (Q.map (· ∈ A)) (P.map (· ∈ A)) = ⊤) ∧
      bipolarRate Q S = ⊤ := by
  -- the partitions converge along almost every sample of independent observations of law `Q`
  have h : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ i (s : {s : Set (ι i) // MeasurableSet s}),
      Tendsto (fun N ↦ (Measure.pi fun _ ↦ (empiricalMeasure x N : Measure 𝓧)).real (f i ⁻¹' s))
        atTop (𝓝 ((Measure.pi fun _ ↦ Q).real (f i ⁻¹' s))) :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun s ↦ ae_tendsto_measureReal_pi_empiricalMeasure
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
      (hasLaw_eval_infinitePi fun _ ↦ Q) (hf i s.property)
  obtain ⟨x, hx⟩ := h.exists
  -- a measurable set that contains the terms of the sample, with the outer measure of their set
  have hA : MeasurableSet (toMeasurable Q (range x)) := measurableSet_toMeasurable _ _
  have hS := klDiv_map_mem_eq_top_and_bipolarRate_eq_top (Q := Q)
    (S := range fun N ↦ (empiricalMeasure x N : Measure 𝓧))
    (forall_mem_range.2 fun N ↦ inferInstance) hA
    ((measure_toMeasurable _).trans_lt (hQ _ (countable_range x))) <| forall_mem_range.2 fun N ↦ by
      rw [empiricalMeasure_apply hA.compl]
      simp [subset_toMeasurable Q (range x) (mem_range_self _)]
  refine ⟨_, countable_range _, forall_mem_range.2 fun N ↦ ⟨x, N, rfl⟩, fun i ↦ ?_,
    ⟨_, hA, hS.1⟩, hS.2⟩
  rw [iInf_range]
  exact iInf_klDiv_map_eq_zero (hf i) fun s hs ↦
    (ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)).1 (hx i ⟨s, hs⟩)

end General

/-! ### Laws with smooth densities -/

section Smooth

open scoped ContDiff

/-- **No sequence of partitions of blocks gives the bipolar rate for every null of laws with smooth
densities.** On a finite-dimensional real normed space of positive dimension, let `Q` be a
probability measure absolutely continuous with respect to a Haar measure `μ`, `U` an open set with
`Q Uᶜ = 0`, and `f i` countably many finite measurable partitions of blocks of `n i` observations.
There is a countable null `S` of probability measures with densities with respect to `μ` that are
`C^∞`, with compact supports included in `U`, such that
* for every `i`, the smallest relative entropy between the laws of the cells of `f i` under
  `Q ^ n i` and under the powers `P ^ n i` of the members `P` of the null is `0`;
* for an open set `O`, the relative entropy between the laws of the cells of the partition
  `{O, Oᶜ}` of the observations under `Q` and under each member of the null is infinite;
* the bipolar rate is infinite. -/
theorem exists_contDiff_null_forall_iInf_klDiv_map_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Q : Measure E} [IsProbabilityMeasure Q] (hQμ : Q ≪ μ)
    {U : Set E} (hU : IsOpen U) (hQU : Q Uᶜ = 0) {κ : Type*} [Countable κ] {n : κ → ℕ}
    {ι : κ → Type*} [∀ i, Finite (ι i)] [∀ i, MeasurableSpace (ι i)]
    {f : (i : κ) → (Fin (n i) → E) → ι i} (hf : ∀ i, Measurable (f i)) :
    ∃ S : Set (Measure E), S.Countable ∧
      (∀ P ∈ S, IsProbabilityMeasure P ∧ ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
        tsupport p ⊆ U ∧ 0 ≤ p ∧ P = μ.withDensity fun x ↦ ENNReal.ofReal (p x)) ∧
      (∀ i, ⨅ P ∈ S, (klDiv ((Measure.pi fun _ ↦ Q).map (f i))
        ((Measure.pi fun _ ↦ P).map (f i)) : EReal) = 0) ∧
      (∃ O, IsOpen O ∧ ∀ P ∈ S, klDiv (Q.map (· ∈ O)) (P.map (· ∈ O)) = ⊤) ∧
      bipolarRate Q S = ⊤ := by
  obtain ⟨p, hp, ⟨O, hOU, hO, hQO, hpO⟩, hlim⟩ :=
    exists_seq_contDiff_tendsto_measure_pi_withDensity μ hQμ hU hQU
      (A := fun q : Σ i, {s : Set (ι i) // MeasurableSet s} ↦ f q.1 ⁻¹' q.2)
      (fun q ↦ hf q.1 q.2.property) one_ne_zero
  have hprob (N : ℕ) := (hp N).2.2.2
  have hS := klDiv_map_mem_eq_top_and_bipolarRate_eq_top (Q := Q)
    (S := range fun N ↦ μ.withDensity fun x ↦ ENNReal.ofReal (p N x))
    (forall_mem_range.2 hprob) hO.measurableSet hQO <| forall_mem_range.2 fun N ↦ by
      rw [withDensity_apply _ hO.measurableSet.compl]
      refine setLIntegral_eq_zero hO.measurableSet.compl fun x hx ↦ ?_
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hpO N h)]
  refine ⟨_, countable_range _, forall_mem_range.2 fun N ↦ ⟨hprob N, p N, (hp N).1, (hp N).2.1,
    (hpO N).trans hOU, (hp N).2.2.1, rfl⟩, fun i ↦ ?_, ⟨O, hO, hS.1⟩, hS.2⟩
  rw [iInf_range]
  exact iInf_klDiv_map_eq_zero (hf i) fun s hs ↦ hlim ⟨i, s, hs⟩

/-- **No sequence of partitions of blocks gives the bipolar rate for every null of laws with smooth
densities on `[0, 1]`** [EVR26, Note 71, Proposition 4]. For countably many finite measurable
partitions `f i` of blocks of `n i` real observations, there is a countable null `S` of probability
measures with `C^∞` densities whose supports are included in `(0, 1)` such that, for the uniform law
on `[0, 1]`,
* for every `i`, the smallest relative entropy between the laws of the cells of `f i` under the
  `n i`-th power of the uniform law and under the `n i`-th powers of the members of the null is `0`;
* for an open set `O`, the relative entropy between the laws of the cells of the partition
  `{O, Oᶜ}` of the observations under the uniform law and under each member of the null is infinite;
* the bipolar rate is infinite. -/
theorem exists_contDiff_null_unitInterval_forall_iInf_klDiv_map_eq_zero {κ : Type*} [Countable κ]
    {n : κ → ℕ} {ι : κ → Type*} [∀ i, Finite (ι i)] [∀ i, MeasurableSpace (ι i)]
    {f : (i : κ) → (Fin (n i) → ℝ) → ι i} (hf : ∀ i, Measurable (f i)) :
    ∃ S : Set (Measure ℝ), S.Countable ∧
      (∀ P ∈ S, IsProbabilityMeasure P ∧ ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ tsupport p ⊆ Ioo 0 1 ∧
        0 ≤ p ∧ P = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∧
      (∀ i, ⨅ P ∈ S, (klDiv ((Measure.pi fun _ ↦ volume.restrict (Icc 0 1)).map (f i))
        ((Measure.pi fun _ ↦ P).map (f i)) : EReal) = 0) ∧
      (∃ O, IsOpen O ∧ ∀ P ∈ S,
        klDiv ((volume.restrict (Icc 0 1)).map (· ∈ O)) (P.map (· ∈ O)) = ⊤) ∧
      bipolarRate (volume.restrict (Icc 0 1)) S = ⊤ := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨S, hS, hSp, h⟩ := exists_contDiff_null_forall_iInf_klDiv_map_eq_zero volume
    (Q := volume.restrict (Icc (0 : ℝ) 1)) Measure.restrict_le_self.absolutelyContinuous
    isOpen_Ioo (U := Ioo 0 1) (by rw [← restrict_Ioo_eq_restrict_Icc]; simp [measurableSet_Ioo]) hf
  refine ⟨S, hS, fun P hP ↦ ?_, h⟩
  obtain ⟨hP, p, hp, -, hpU, hp0, hPp⟩ := hSp P hP
  exact ⟨hP, p, hp, hpU, hp0, hPp⟩

end Smooth

end ProbabilityTheory
