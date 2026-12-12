/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.CompositeVille
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.Distributions.Cauchy
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.StrongLaw
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# The truncated Cauchy example: the inverse capital outer measure is not the supremum

For a null `S` of laws of a sequence and a set `A` of sequences, the inverse capital outer measure
`ProbabilityTheory.inverseCapital Filtration.piLT S A` is at least the supremum `⨆ P ∈ S, P A`
of the members of the null, with equality on the events of the filtration. This file shows that
the inequality can be strict in the extreme way of [RLKR23, Example 2.5, Proposition 2.6]: a set
that no member of the null charges, which no sequential test can detect at a level below `1`.

Let `μ` be a probability measure on `ℝ`, and let `clampNull μ` be the laws of `max (-a) (min a X)`
for `X` of law `μ`, over `a ≥ 0`, the clampings of `X` to `[-a, a]`. Under the i.i.d. law of such
a clamped law the observations are bounded, so their sample means converge almost surely: the set
`A` of the sequences whose sample means do not converge has probability `0` under every member of
`iidNull (clampNull μ)`, and its complement has probability `1`. Still, when `μ` is not integrable,
both `A` and its complement have inverse capital outer measure `1`. On the events of time `n` of
the filtration, the i.i.d. law of `μ` itself is approached by those of its clampings, which agree
with it as long as the first `n` observations lie in `[-a, a]`, so the inverse capital outer
measure dominates the i.i.d. law of `μ`
(`ProbabilityTheory.measure_le_inverseCapital_of_le_iSup`). Under that law the sample means
diverge almost surely, by the converse of the strong law of large numbers
(`ProbabilityTheory.ae_not_tendsto_average_of_not_integrable`). For the standard Cauchy law,
`clampNull` gives the truncated Cauchy laws of [RLKR23, Example 2.5]. By the composite Ville theorem
(`ProbabilityTheory.inverseCapital_eq_zero_iff`), no e-process for the null tends to infinity on
`A`, while the composite strong law (`ProbabilityTheory.inverseCapital_not_tendsto_mean_eq_zero`)
gives one when the centred first absolute moments of the marginals are bounded.

## Main definitions

* `ProbabilityTheory.clampNull μ`: the laws of the clampings to `[-a, a]` of a random variable of
  law `μ`, over `a ≥ 0`.

## Main statements

* `ProbabilityTheory.measure_not_tendsto_mean_eq_zero_of_mem_iidNull_clampNull`: no member of
  `iidNull (clampNull μ)` charges the set of the sequences whose sample means do not converge.
* `ProbabilityTheory.inverseCapital_not_tendsto_mean_clampNull_eq_one`: for a probability measure
  `μ` that is not integrable, that set has inverse capital outer measure `1`.
* `ProbabilityTheory.inverseCapital_tendsto_mean_clampNull_eq_one`: for a probability measure `μ`,
  its complement has inverse capital outer measure `1`.
* `ProbabilityTheory.inverseCapital_not_tendsto_mean_clampNull_cauchyMeasure_eq_one`: **the
  truncated Cauchy example** of [RLKR23, Example 2.5]: the case of the standard Cauchy law. With
  the two statements before, it gives [RLKR23, Proposition 2.6].

## Implementation notes

[RLKR23] clamps at `a ∈ (0, ∞)`; the clamping at `a = 0`, the point mass at `0`, is included here
and changes nothing. The non-integrability of the Cauchy law is Tau Ceti's
`TauCeti.Probability.not_integrable_id_cauchyMeasure`.

## References

* [RLKR23] J. Ruf, M. Larsson, W. M. Koolen and A. Ramdas, *A composite generalization of Ville's
  martingale theorem using e-processes*, Electron. J. Probab. 28 (2023), arXiv:2203.04485v3,
  Example 2.5 and Proposition 2.6 (Example 5 and Proposition 6 of the arXiv version).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {μ : Measure ℝ}

/-- The laws of the clampings `max (-a) (min a X)` to `[-a, a]` of a random variable `X` of law
`μ`, over `a ≥ 0`. For the standard Cauchy law, these are the truncated Cauchy laws of
[RLKR23, Example 2.5]. -/
noncomputable def clampNull (μ : Measure ℝ) : Set (Measure ℝ) :=
  range fun a : ℝ≥0 ↦ μ.map fun x ↦ max (-(a : ℝ)) (min (a : ℝ) x)

@[simp]
theorem mem_clampNull {ν : Measure ℝ} :
    ν ∈ clampNull μ ↔ ∃ a : ℝ≥0, μ.map (fun x ↦ max (-(a : ℝ)) (min (a : ℝ) x)) = ν :=
  Iff.rfl

/-- The clamping to `[-a, a]` is measurable. -/
private theorem measurable_clamp (a : ℝ) : Measurable fun x : ℝ ↦ max (-a) (min a x) := by
  fun_prop

/-- The members of `iidNull (clampNull μ)` have mass at most `1`. -/
private theorem measure_univ_le_one_of_mem_iidNull_clampNull [IsProbabilityMeasure μ]
    {P : Measure (ℕ → ℝ)} (hP : P ∈ iidNull (clampNull μ)) : P univ ≤ 1 := by
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := mem_iidNull.1 hP
  exact prob_le_one

/-- **The members of the null do not charge the divergence of the sample means.** Under the i.i.d.
law of a clamping of a random variable of law `μ`, the sample means converge almost surely. -/
theorem measure_not_tendsto_mean_eq_zero_of_mem_iidNull_clampNull {P : Measure (ℕ → ℝ)}
    (hP : P ∈ iidNull (clampNull μ)) :
    P {ω | ¬ ∃ l : ℝ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) / n) atTop (𝓝 l)} = 0 := by
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := mem_iidNull.1 hP
  dsimp only
  set ν := μ.map fun x ↦ max (-(a : ℝ)) (min (a : ℝ) x)
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rw [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ ν) (i := 0) hν]
    simp
  have := Measure.isProbabilityMeasure_of_map (measurable_clamp a).aemeasurable (μ := μ)
  -- the clamped observations are bounded by `a`, hence integrable
  have hint : Integrable id ν := by
    refine (integrable_map_measure aestronglyMeasurable_id
      (measurable_clamp a).aemeasurable).2 ?_
    refine Integrable.of_bound (measurable_clamp a).aestronglyMeasurable a
      (ae_of_all _ fun x ↦ ?_)
    rw [Function.comp_apply, id_eq, Real.norm_eq_abs]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith [NNReal.coe_nonneg a]) (min_le_left _ _)⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi ν hint] with ω hω
  simp only [not_not]
  exact ⟨_, by simpa only [id, smul_eq_mul, div_eq_inv_mul] using hω⟩

/-- On every event of time `n` of `Filtration.piLT`, the i.i.d. law of `μ` is at most the
supremum of the members of `iidNull (clampNull μ)`: the clamping at `k` does not change the first
`n` observations when they lie in `[-k, k]`, which they do for some `k`. -/
private theorem infinitePi_le_iSup_iidNull_clampNull [IsProbabilityMeasure μ] (n : ℕ)
    (s : Set (ℕ → ℝ)) (hs : MeasurableSet[Filtration.piLT n] s) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) s ≤ ⨆ P ∈ iidNull (clampNull μ), P s := by
  -- `G k`: the first `n` observations lie in `[-k, k]`
  set G : ℕ → Set (ℕ → ℝ) := fun k ↦ {ω | ∀ j < n, |ω j| ≤ k}
  have hGU : ⋃ k, s ∩ G k = s := by
    refine (iUnion_subset fun _ ↦ inter_subset_left).antisymm fun ω hω ↦ mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (∑ j ∈ Finset.range n, |ω j|)
    exact ⟨k, hω, fun j hj ↦ (Finset.single_le_sum (fun i _ ↦ abs_nonneg (ω i))
      (Finset.mem_range.2 hj)).trans hk⟩
  have hG : Monotone G := fun k l hkl ω (hω : ∀ j < n, |ω j| ≤ k) j hj ↦
    (hω j hj).trans (by exact_mod_cast hkl)
  conv_lhs =>
    rw [← hGU, Monotone.measure_iUnion fun k l hkl ↦ inter_subset_inter_right _ (hG hkl)]
  refine iSup_le fun k ↦ le_iSup₂_of_le _ (infinitePi_mem_iidNull ⟨(k : ℝ≥0), rfl⟩) ?_
  simp only [NNReal.coe_natCast]
  rw [← Measure.infinitePi_map_pi (fun _ ↦ μ) fun _ ↦ measurable_clamp k,
    Measure.map_apply (by fun_prop) ((Filtration.piLT (X := fun _ : ℕ ↦ ℝ)).le n _ hs)]
  refine measure_mono fun ω hω ↦ (hs.dependsOn_of_piLT fun j hj ↦ ?_).1 hω.1
  have hωj := abs_le.1 (hω.2 j hj)
  dsimp only
  rw [min_eq_right hωj.2, max_eq_right hωj.1]

/-- **The divergence of the sample means cannot be detected.** For a probability measure `μ` on
`ℝ` that is not integrable, the set of the sequences whose sample means do not converge has inverse
capital outer measure `1` for the null `iidNull (clampNull μ)` and the filtration
`Filtration.piLT`, although no member of the null charges it. -/
theorem inverseCapital_not_tendsto_mean_clampNull_eq_one [IsProbabilityMeasure μ]
    (hμ : ¬ Integrable id μ) :
    inverseCapital Filtration.piLT (iidNull (clampNull μ))
      {ω | ¬ ∃ l : ℝ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) / n) atTop (𝓝 l)} = 1 := by
  refine le_antisymm (inverseCapital_le_one
    (fun _ hP ↦ measure_univ_le_one_of_mem_iidNull_clampNull hP) _) ?_
  -- under the i.i.d. law of `μ`, which the inverse capital outer measure dominates, the sample
  -- means diverge almost surely
  have h := ae_not_tendsto_average_of_not_integrable (X := fun i (ω : ℕ → ℝ) ↦ ω i)
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun i ↦ μ.identDistrib_eval_infinitePi i 0) fun h0 ↦ hμ
      (((measurePreserving_eval_infinitePi _ 0).integrable_comp aestronglyMeasurable_id).1 h0)
  refine le_of_eq_of_le ?_ (measure_le_inverseCapital_of_le_iSup
    infinitePi_le_iSup_iidNull_clampNull _)
  rw [measure_congr (eventuallyEqSet_univ.2 ?_), measure_univ]
  filter_upwards [h] with ω hω
  simpa only [mem_ofPred_eq, div_eq_inv_mul] using hω

/-- For a probability measure `μ` on `ℝ`, the set of the sequences whose sample means converge has
inverse capital outer measure `1` for the null `iidNull (clampNull μ)` and the filtration
`Filtration.piLT`. -/
theorem inverseCapital_tendsto_mean_clampNull_eq_one [IsProbabilityMeasure μ] :
    inverseCapital Filtration.piLT (iidNull (clampNull μ))
      {ω | ∃ l : ℝ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) / n) atTop (𝓝 l)} = 1 := by
  -- the i.i.d. law of the clamping at `0`
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦
    μ.map fun x ↦ max (-((0 : ℝ≥0) : ℝ)) (min ((0 : ℝ≥0) : ℝ) x)
  have hP : P ∈ iidNull (clampNull μ) := infinitePi_mem_iidNull ⟨0, rfl⟩
  refine le_antisymm (inverseCapital_le_one
    (fun _ hP ↦ measure_univ_le_one_of_mem_iidNull_clampNull hP) _) ?_
  refine le_trans ?_ (measure_le_inverseCapital hP _)
  -- the complement is not charged
  calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
    _ ≤ P {ω : ℕ → ℝ | ¬ ∃ l : ℝ,
          Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) / n) atTop (𝓝 l)} +
        P {ω : ℕ → ℝ | ¬ ∃ l : ℝ,
          Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) / n) atTop (𝓝 l)}ᶜ :=
      measure_univ_le_add_compl _
    _ = _ := by
      rw [measure_not_tendsto_mean_eq_zero_of_mem_iidNull_clampNull hP, zero_add, compl_ofPred]
      simp only [not_not]

/-- **The truncated Cauchy example** of [RLKR23, Example 2.5], the main claim of
[RLKR23, Proposition 2.6]. For the i.i.d. laws of the clampings to `[-a, a]` of the standard Cauchy
law, the set of the sequences whose sample means do not converge has inverse capital outer measure
`1` for the filtration `Filtration.piLT`. The other two claims of that proposition, that no member
of the null charges the set and that its complement has inverse capital outer measure `1`, hold
with any probability measure on `ℝ` in place of the Cauchy law. -/
theorem inverseCapital_not_tendsto_mean_clampNull_cauchyMeasure_eq_one :
    inverseCapital Filtration.piLT (iidNull (clampNull (cauchyMeasure 0 1)))
      {ω | ¬ ∃ l : ℝ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) / n) atTop (𝓝 l)} = 1 :=
  inverseCapital_not_tendsto_mean_clampNull_eq_one
    (TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero)

end ProbabilityTheory
