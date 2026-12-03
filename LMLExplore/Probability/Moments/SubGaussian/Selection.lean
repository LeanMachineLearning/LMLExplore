/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.Moments.SubGaussian.Bounded

/-!
# Hoeffding's inequality for the samples that carry a label

Let `(A i, Y i)`, `i ∈ ι`, be independent pairs of a label `A i` and a real sample `Y i`, with a
finite index type `ι`, such that the conditional law of `Y i` given `A i` is `κ (A i)`. The number
of samples with label `a` is random, but conditionally on the labels the samples with label `a`
are independent with law `κ a`. For `κ a` concentrated on `[l, u]`, Hoeffding's inequality
therefore applies to them with their random number `N` in place of a fixed sample size: for every
`L`, the probability that `|∑_{A i = a} (Y i - ∫ y ∂(κ a))| > √(N (u - l)² L / 2)` is at most
`2 exp (-L)`, with no union bound over the possible values of `N`.

This is the deviation bound of the empirical mean of an arm in a dataset of independent
(action, reward) pairs, as used by offline bandit algorithms.

## Main statements

* `LMLExplore.measureReal_sqrt_lt_abs_sum_filter_sub_integral_le`: for independent pairs with
  conditional law `κ`, and `κ a` concentrated on `[l, u]`,
  `P(√(N (u - l)² L / 2) < |∑_{A i = a} (Y i - ∫ y ∂(κ a))|) ≤ 2 exp (-L)`, where
  `N = #{i | A i = a}`.

## Implementation notes

The proof conditions on each of the events `E_S = {∀ i, A i = a ↔ i ∈ S}`, for `S` a set of
indices: on `E_S`, Mathlib's `ProbabilityTheory.iIndepFun.cond` keeps the samples independent, and
`ProbabilityTheory.HasCondDistrib.map_cond_preimage_singleton` gives them the law `κ a` for
`i ∈ S`. The events `E_S` partition the sample space.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open Real (exp)

namespace LMLExplore

variable {Ω ι 𝓐 : Type*} {mΩ : MeasurableSpace Ω} {m𝓐 : MeasurableSpace 𝓐} {μ : Measure Ω}
  [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐] {A : ι → Ω → 𝓐} {Y : ι → Ω → ℝ}
  {κ : Kernel 𝓐 ℝ} {a : 𝓐}

omit [DecidableEq 𝓐] in
/-- The set of labels `x` with `x = a ↔ i ∈ S` is measurable. -/
private lemma measurableSet_setOf_eq_iff_mem (S : Finset ι) (i : ι) :
    MeasurableSet {x : 𝓐 | x = a ↔ i ∈ S} := by
  by_cases hi : i ∈ S
  · convert measurableSet_singleton a using 1
    ext
    simp [hi]
  · convert (measurableSet_singleton a).compl using 1
    ext
    simp [hi]

omit [DecidableEq 𝓐] in
/-- Conditionally on the indices of label `a` being exactly those of `S`, the samples are
independent, and those of `S` have law `κ a`. -/
private lemma iIndepFun_cond_and_map_cond_eq [Finite ι] (hA : ∀ i, Measurable (A i))
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, Y i ω)) μ) (hY : ∀ i, HasCondDistrib (Y i) (A i) κ μ)
    {S : Finset ι} (hS : μ (⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}) ≠ 0) :
    iIndepFun Y μ[|⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}] ∧
      ∀ i ∈ S, (μ[|⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}]).map (Y i) = κ a := by
  have := h_indep.isProbabilityMeasure
  have h_indep' : iIndepFun (fun i ω ↦ (Y i ω, A i ω)) μ :=
    h_indep.comp (fun _ p ↦ p.swap) fun _ ↦ measurable_swap
  have ht := measurableSet_setOf_eq_iff_mem (a := a) S
  -- every event of the intersection has positive mass
  have hy i : μ (A i ⁻¹' {x | x = a ↔ i ∈ S}) ≠ 0 :=
    fun h ↦ hS (measure_mono_null (Set.iInter_subset _ i) h)
  refine ⟨h_indep'.cond hA hy ht, fun i hi ↦ ?_⟩
  have := (hY i).isSFiniteKernel
  have hYm : AEMeasurable (Y i) μ[|⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}] :=
    (hY i).aemeasurable_snd.mono_ac cond_absolutelyContinuous
  have hyi : μ (A i ⁻¹' {a}) ≠ 0 := by simpa [hi] using hy i
  rw [← (hY i).map_cond_preimage_singleton hyi (measure_ne_top _ _)]
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hYm hB, Measure.map_apply_of_aemeasurable
    ((hY i).aemeasurable_snd.mono_ac cond_absolutelyContinuous) hB]
  -- the conditional probability of an event of `Y i` factors through the event of `A i`
  have h := cond_iInter (s := {i}) (f := fun _ ↦ Y i ⁻¹' B) hA h_indep'
    (by simpa using ⟨B, hB, rfl⟩) (fun j _ ↦ hy j) ht
  have hti : {x : 𝓐 | x = a ↔ i ∈ S} = {a} := by
    ext
    simp [hi]
  simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton, hti]
    using h

omit [DecidableEq 𝓐] in
/-- Conditionally on the indices of label `a` being exactly those of a nonempty `S`, Hoeffding's
inequality bounds the deviation of the samples of `S` from their mean `∫ y ∂(κ a)`. -/
private lemma measureReal_inter_sqrt_lt_abs_sum_sub_integral_le [Finite ι]
    (hA : ∀ i, Measurable (A i))
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, Y i ω)) μ) (hY : ∀ i, HasCondDistrib (Y i) (A i) κ μ)
    {l u : ℝ} (hκ : ∀ᵐ y ∂(κ a), y ∈ Set.Icc l u) {L : ℝ} (hL : 0 ≤ L) (S : Finset ι) :
    μ.real ((⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}) ∩
        {ω | √(#S * (u - l) ^ 2 * L / 2) < |∑ i ∈ S, (Y i ω - ∫ y, y ∂(κ a))|}) ≤
      μ.real (⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}) * (2 * exp (-L)) := by
  have := h_indep.isProbabilityMeasure
  set E := ⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}
  have hE : MeasurableSet E :=
    .iInter fun i ↦ hA i (measurableSet_setOf_eq_iff_mem S i)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine le_of_eq_of_le ?_ (by positivity)
    simp
  by_cases hE0 : μ E = 0
  · rw [measureReal_def, measure_mono_null Set.inter_subset_left hE0, ENNReal.toReal_zero]
    positivity
  have := cond_isProbabilityMeasure (s := E) hE0
  obtain ⟨h_indepY, h_law⟩ := iIndepFun_cond_and_map_cond_eq hA h_indep hY hE0
  have hYm i : AEMeasurable (Y i) μ[|E] := (hY i).aemeasurable_snd.mono_ac cond_absolutelyContinuous
  -- under `μ[|E]`, the samples of `S` lie in `[l, u]` and have mean `∫ y ∂(κ a)`
  have hX i (hi : i ∈ S) : ∀ᵐ ω ∂μ[|E], Y i ω ∈ Set.Icc l u :=
    ae_of_ae_map (hYm i) (by rwa [h_law i hi])
  have hmean i (hi : i ∈ S) : μ[|E][Y i] = ∫ y, y ∂(κ a) := by
    rw [← h_law i hi]
    exact (integral_map (hYm i) aestronglyMeasurable_id).symm
  have h' : μ[|E].real {ω | √(#S * (u - l) ^ 2 * L / 2) <
      |∑ i ∈ S, (Y i ω - ∫ y, y ∂(κ a))|} ≤ 2 * exp (-L) := by
    rcases eq_or_ne l u with rfl | hlu
    · -- for `l = u` the samples of `S` equal their mean `l` almost surely, so the event is null
      obtain ⟨j, hj⟩ := hS
      have hc : ∫ y, y ∂(κ a) = l := by
        rw [← hmean j hj, integral_congr_ae ((hX j hj).mono fun ω hω ↦ le_antisymm hω.2 hω.1)]
        simp
      have h0 : ∀ᵐ ω ∂μ[|E], ∑ i ∈ S, (Y i ω - ∫ y, y ∂(κ a)) = 0 := by
        filter_upwards [(Filter.eventually_all_finset S).2 hX] with ω hω
        exact sum_eq_zero fun i hi ↦ by rw [hc, le_antisymm (hω i hi).2 (hω i hi).1, sub_self]
      refine le_of_eq_of_le ((measureReal_eq_zero_iff).2
        (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h0))) (by positivity)
      rw [Set.mem_ofPred_eq] at hω ⊢
      intro h
      rw [h, abs_zero] at hω
      exact (Real.sqrt_nonneg _).not_gt hω
    -- Hoeffding's inequality under `μ[|E]`, at the deviation `√(#S (u - l)² L / 2)`
    have h := measureReal_le_abs_sum_sub_integral_le h_indepY (fun i _ ↦ hYm i)
      (l := fun _ ↦ l) (u := fun _ ↦ u) hX (Real.sqrt_nonneg (#S * (u - l) ^ 2 * L / 2))
    have hS' : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
    have hlu' : u - l ≠ 0 := sub_ne_zero.2 hlu.symm
    rw [Real.sq_sqrt (by positivity), sum_const, nsmul_eq_mul,
      show 2 * (#S * (u - l) ^ 2 * L / 2) / (#S * (u - l) ^ 2) = L by field_simp] at h
    refine (measureReal_mono fun ω hω ↦ ?_).trans h
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_congr rfl fun i hi ↦ by rw [hmean i hi]]
    exact hω.le
  -- `μ (E ∩ H) = μ E * μ[H | E]`
  rw [measureReal_def, ← cond_mul_eq_inter hE, ENNReal.toReal_mul, mul_comm, ← measureReal_def,
    ← measureReal_def]
  gcongr

/-- **Hoeffding's inequality for the samples that carry a label**: let `(A i, Y i)` be
independent pairs of a label and a real sample, indexed by a finite type, such that `κ` is the
conditional law of `Y i` given `A i`, and `κ a` is concentrated on `[l, u]`. Then for every `L`,
with `N = #{i | A i = a}` the random number of samples of label `a`,
`P(√(N (u - l)² L / 2) < |∑_{A i = a} (Y i - ∫ y ∂(κ a))|) ≤ 2 exp (-L)`. -/
theorem measureReal_sqrt_lt_abs_sum_filter_sub_integral_le [Fintype ι]
    (hA : ∀ i, Measurable (A i))
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, Y i ω)) μ) (hY : ∀ i, HasCondDistrib (Y i) (A i) κ μ)
    {l u : ℝ} (hκ : ∀ᵐ y ∂(κ a), y ∈ Set.Icc l u) (L : ℝ) :
    μ.real {ω | √(#{i | A i ω = a} * (u - l) ^ 2 * L / 2) <
        |∑ i with A i ω = a, (Y i ω - ∫ y, y ∂(κ a))|} ≤
      2 * exp (-L) := by
  have := h_indep.isProbabilityMeasure
  rcases lt_or_ge L 0 with hL | hL
  · -- for `L < 0` the bound exceeds `1`
    refine measureReal_le_one.trans (by linarith [Real.add_one_le_exp (-L)])
  set E : Finset ι → Set Ω := fun S ↦ ⋂ i, A i ⁻¹' {x | x = a ↔ i ∈ S}
  have hE S : MeasurableSet (E S) :=
    .iInter fun i ↦ hA i (measurableSet_setOf_eq_iff_mem S i)
  -- the event is covered by the events `E S ∩ H S`, where `S` is the set of indices of label `a`
  have h_sub : {ω | √(#{i | A i ω = a} * (u - l) ^ 2 * L / 2) <
      |∑ i with A i ω = a, (Y i ω - ∫ y, y ∂(κ a))|} ⊆
      ⋃ S ∈ (univ : Finset (Finset ι)), E S ∩
        {ω | √(#S * (u - l) ^ 2 * L / 2) < |∑ i ∈ S, (Y i ω - ∫ y, y ∂(κ a))|} := by
    intro ω hω
    refine Set.mem_biUnion (mem_coe.2 (mem_univ ({i | A i ω = a} : Finset ι))) ⟨?_, hω⟩
    simp [E]
  -- the events `E S` are disjoint, so their probabilities sum to at most `1`
  have h_disj : Set.PairwiseDisjoint (univ : Finset (Finset ι) ) E := by
    intro S _ T _ hST
    refine Set.disjoint_left.2 fun ω hωS hωT ↦ hST ?_
    simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at hωS hωT
    ext i
    rw [← hωS i, hωT i]
  have h_sum : ∑ S, μ.real (E S) ≤ 1 := by
    rw [← measureReal_biUnion_finset h_disj fun S _ ↦ hE S]
    exact measureReal_le_one
  calc _ ≤ ∑ S, μ.real (E S ∩
        {ω | √(#S * (u - l) ^ 2 * L / 2) < |∑ i ∈ S, (Y i ω - ∫ y, y ∂(κ a))|}) :=
        (measureReal_mono h_sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ S, μ.real (E S) * (2 * exp (-L)) := sum_le_sum fun S _ ↦
        measureReal_inter_sqrt_lt_abs_sum_sub_integral_le hA h_indep hY hκ hL S
    _ ≤ 2 * exp (-L) := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) h_sum

end LMLExplore
