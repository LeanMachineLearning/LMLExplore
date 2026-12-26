/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.MarkovChain.Classification

import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.Kernel.Matrix
import LMLExplore.Probability.Kernel.Operator
import LMLExplore.Probability.MarkovChain.MarkovProperty
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.Kernel.ClosedClass.Invariance

/-!
# The class in which the path of a Markov chain ends

Let `κ` be a Markov kernel on a countable space with measurable singletons. The chain can have
several closed communicating classes, transient states, and any period.

**Invariant laws.** A positive recurrent state `z` has a closed communicating class, which carries
exactly one invariant probability measure. This measure is
`(κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z`, and it gives the mass `(κ.meanReturnTime y)⁻¹` to
every state `y` of the class.

**Paths.** For every initial measure, almost surely, if the path visits a recurrent state `z`, then
the states that it visits infinitely often are those of the communicating class of `z`. On a finite
space the path almost surely visits a recurrent state, so that the states visited infinitely often
form one closed communicating class, and the expected number of its visits to the states that are
not recurrent is finite. On an infinite space this can fail: a path may visit no state infinitely
often.

**Harmonic functions.** On a finite space, a function `h` with `κ h = h` is determined by its
integrals for the invariant probability measures. The Poisson equation `f - h = u - κ u` has a
solution `u` if and only if `f` and `h` have the same integrals for these measures.

## Main statements

In the namespace `ProbabilityTheory.Kernel`:

* `Invariant.apply_singleton_eq_inv_meanReturnTime_of_mem`: Kac's formula on a communicating class.
* `IsPositiveRecurrent.existsUnique_invariant_communicatingClass`: the class of a positive recurrent
  state carries exactly one invariant probability measure.
* `ae_forall_isRecurrent_setOf_infinite_eq`: almost surely, the states visited infinitely often are
  those of the class of any recurrent state of the path.
* `ae_exists_isClosedSet_setOf_infinite_eq`: on a finite space, almost surely, the states visited
  infinitely often form one closed communicating class.
* `tsum_measure_not_isRecurrent_ne_top`, `integrable_ncard_setOf_not_isRecurrent`: on a finite
  space, for a finite initial measure, the expected number of visits to the states that are not
  recurrent is finite.
* `eq_of_forall_invariant_integral_eq`: on a finite space, two harmonic functions with the same
  integral for every invariant probability measure are equal.
* `exists_eq_add_sub_iff_forall_invariant`: on a finite space, the solvability of the Poisson
  equation.

## Implementation notes

The statement on finite spaces is adapted from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/RecurrentClass.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [J. R. Norris, *Markov Chains*, 1997][Nor97], Sections 1.5 and 1.7
-/

public section

open MeasureTheory Filter TauCeti.Probability
open scoped ENNReal

/-! ### The invariant law of a recurrent class -/

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {π : Measure α} {y z : α}

/-- The cycle occupation measure at a recurrent state is carried by the communicating class of this
state. -/
theorem IsRecurrent.cycleOccupation_compl_communicatingClass_eq_zero [Countable α]
    (hz : κ.IsRecurrent z) : κ.cycleOccupation z (κ.communicatingClass z)ᶜ = 0 := by
  refine (measure_null_iff_singleton (Set.to_countable _)).2 fun y hy ↦ ?_
  rw [cycleOccupation_apply_singleton, tsum_eq_zero_iff]
  -- a state reached from `z` would belong to the class
  refine fun n ↦ measure_mono_null (t := {w | w n = y}) (fun w hw ↦ hw.1) ?_
  rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ n).measurable]
  by_contra hpos
  have hzy : κ.Reaches z y := (reaches_def z y).2 ⟨n, pos_iff_ne_zero.2 hpos⟩
  exact hy ((mem_communicatingClass_iff z y).2
    ((communicates_def z y).2 ⟨hzy, hz.reaches_of_reaches hzy⟩))

/-- If a finite invariant measure charges a communicating class, the states of this class are
positive recurrent. -/
theorem Invariant.isPositiveRecurrent_of_apply_communicatingClass_ne_zero [Countable α]
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (hz : π (κ.communicatingClass z) ≠ 0) :
    κ.IsPositiveRecurrent z := by
  obtain ⟨y, hy, hπy⟩ : ∃ y ∈ κ.communicatingClass z, π {y} ≠ 0 := by
    simpa only [not_forall, exists_prop] using
      (measure_null_iff_singleton (Set.to_countable _)).not.1 hz
  exact ((mem_communicatingClass_iff z y).1 hy).isPositiveRecurrent_iff.2
    (hπ.isPositiveRecurrent_of_apply_singleton_pos (pos_iff_ne_zero.2 hπy))

/-- **Kac's formula on a communicating class.** An invariant probability measure that is carried by
the communicating class of `z` gives to each state `y` of this class the inverse of the mean return
time to `y`. The chain can have other classes. -/
theorem Invariant.apply_singleton_eq_inv_meanReturnTime_of_mem [Countable α]
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hz : π (κ.communicatingClass z)ᶜ = 0)
    (hy : y ∈ κ.communicatingClass z) : π {y} = (κ.meanReturnTime y)⁻¹ := by
  have hm : MeasurableSet (κ.communicatingClass z) := κ.measurableSet_communicatingClass z
  have hz1 : π (κ.communicatingClass z) = 1 := (prob_compl_eq_zero_iff hm).1 hz
  have hcl : κ.IsClosedSet (κ.communicatingClass z) :=
    (hπ.isPositiveRecurrent_of_apply_communicatingClass_ne_zero
      (hz1 ▸ one_ne_zero)).isRecurrent.isClosedSet_communicatingClass
  -- the restriction of the chain to the class is irreducible, with invariant law `π`
  have : IsMarkovKernel (κ.subtype hm) := (isMarkovKernel_subtype_iff_isClosedSet hm).2 hcl
  have : IsIrreducible Measure.count (κ.subtype hm) := isIrreducible_subtype_communicatingClass z
  have : IsProbabilityMeasure (π.comap ((↑) : κ.communicatingClass z → α)) :=
    (MeasurableEmbedding.subtypeVal hm).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using ae_iff.2 hz)
  have h := ((κ.invariant_comap_subtype_iff hm hcl π hz).2 hπ).apply_singleton_eq_inv_meanReturnTime
    ⟨y, hy⟩
  rwa [(MeasurableEmbedding.subtypeVal hm).comap_apply, Set.image_singleton,
    meanReturnTime_subtype] at h

/-- **The invariant law of a positive recurrent class.** The communicating class of a positive
recurrent state `z` carries exactly one invariant probability measure. It is
`(κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z`. -/
theorem IsPositiveRecurrent.existsUnique_invariant_communicatingClass [Countable α]
    (hz : κ.IsPositiveRecurrent z) :
    ∃! π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π ∧ π (κ.communicatingClass z)ᶜ = 0 := by
  have hprob := hz.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
  have hinv := hz.invariant_inv_meanReturnTime_smul_cycleOccupation
  have hcarr : ((κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z) (κ.communicatingClass z)ᶜ = 0 := by
    simp [hz.isRecurrent.cycleOccupation_compl_communicatingClass_eq_zero]
  refine ⟨_, ⟨hprob, hinv, hcarr⟩, fun π ⟨_, hπ, hπz⟩ ↦ Measure.ext_of_singleton fun y ↦ ?_⟩
  by_cases hy : y ∈ κ.communicatingClass z
  · rw [hπ.apply_singleton_eq_inv_meanReturnTime_of_mem hπz hy,
      hinv.apply_singleton_eq_inv_meanReturnTime_of_mem hcarr hy]
  · have hyc : {y} ⊆ (κ.communicatingClass z)ᶜ := Set.singleton_subset_iff.2 hy
    rw [measure_mono_null hyc hπz, measure_mono_null hyc hcarr]

/-! ### The states visited infinitely often -/

/-- Started at a recurrent state `z`, a Markov chain on a countable space almost surely visits
infinitely often the states of the communicating class of `z`, and no other state. -/
theorem IsRecurrent.ae_setOf_infinite_eq_communicatingClass [Countable α] (hz : κ.IsRecurrent z) :
    ∀ᵐ x ∂markovChainLaw (Measure.dirac z) κ,
      {y | {k | x k = y}.Infinite} = κ.communicatingClass z := by
  have hvisit : ∀ᵐ x ∂markovChainLaw (Measure.dirac z) κ, ∀ y, κ.Reaches z y →
      {k | x k = y}.Infinite := by
    refine ae_all_iff.2 fun y ↦ ?_
    by_cases hzy : κ.Reaches z y
    · filter_upwards [hz.ae_hittingAfter_ne_top hzy,
        Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top (Measure.dirac z) κ
          (isRecurrent_iff.1 (hz.of_reaches hzy))] with x hx hinf _ using hinf hx
    · exact ae_of_all _ fun x h ↦ absurd h hzy
  filter_upwards [hvisit, κ.ae_forall_reaches (Measure.dirac z),
    markovChainLaw_dirac_ae_apply_zero κ z] with x hx hreach h0
  ext y
  rw [Set.mem_ofPred_eq, mem_communicatingClass_iff, communicates_def]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hx y hy.1⟩
  obtain ⟨k, hk⟩ := hy.nonempty
  rw [Set.mem_ofPred_eq] at hk
  have hzy : κ.Reaches z y := h0 ▸ hk ▸ hreach 0 k k.zero_le
  exact ⟨hzy, hz.reaches_of_reaches hzy⟩

variable (κ) (ν : Measure α)

/-- **The states that a Markov chain visits infinitely often.** For every initial measure on a
countable space, almost surely, if the path visits a recurrent state, then the states visited
infinitely often are exactly those of the communicating class of this state. -/
theorem ae_forall_isRecurrent_setOf_infinite_eq [Countable α] :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ n, κ.IsRecurrent (x n) →
      {y | {k | x k = y}.Infinite} = κ.communicatingClass (x n) := by
  have h : ∀ᵐ x ∂markovChainLaw ν κ, ∀ z, κ.IsRecurrent z → ∀ n, x n = z →
      {y | {k | (shift α)^[n] x k = y}.Infinite} = κ.communicatingClass z := by
    refine ae_all_iff.2 fun z ↦ ?_
    by_cases hz : κ.IsRecurrent z
    · filter_upwards [Measure.ae_forall_eq_imp_shift_iterate ν
        hz.ae_setOf_infinite_eq_communicatingClass] with x hx _ using hx
    · exact ae_of_all _ fun x h ↦ absurd h hz
  filter_upwards [h] with x hx n hn
  rw [← hx (x n) hn n rfl]
  ext y
  -- the visits of the shifted path are those of the path from the time `n` on
  simp only [Set.mem_ofPred_eq, shift_iterate_apply, ← Nat.frequently_atTop_iff_infinite]
  rw [← frequently_map (m := (· + n)) (P := fun k ↦ x k = y), map_add_atTop_eq_nat]

/-- **The class in which the path of a finite chain ends.** For a Markov chain on a finite space,
with any initial measure and any communicating classes, almost surely, the states visited infinitely
often form one closed communicating class. -/
theorem ae_exists_isClosedSet_setOf_infinite_eq [Finite α] :
    ∀ᵐ x ∂markovChainLaw ν κ, ∃ z, κ.IsClosedSet (κ.communicatingClass z) ∧
      {y | {k | x k = y}.Infinite} = κ.communicatingClass z := by
  filter_upwards [κ.ae_exists_forall_mem_isClosedSet_communicatingClass ν,
    κ.ae_forall_isRecurrent_setOf_infinite_eq ν] with x ⟨n, hcl, _⟩ hx
  exact ⟨x n, hcl, hx n
    (isPositiveRecurrent_of_finite_communicatingClass (Set.toFinite _) hcl).isRecurrent⟩

/-- On a finite space, a Markov chain with a finite initial measure visits the states that are not
recurrent a finite expected number of times: the probabilities that `x n` is not recurrent have a
finite sum over `n`. -/
theorem tsum_measure_not_isRecurrent_ne_top [Finite α] [IsFiniteMeasure ν] :
    ∑' n : ℕ, markovChainLaw ν κ {x | ¬ κ.IsRecurrent (x n)} ≠ ∞ := by
  classical
  have := Fintype.ofFinite α
  have hle (n : ℕ) : markovChainLaw ν κ {x | ¬ κ.IsRecurrent (x n)} ≤
      ∑ y with ¬ κ.IsRecurrent y, ((κ ^ n) ∘ₘ ν) {y} := by
    calc markovChainLaw ν κ {x | ¬ κ.IsRecurrent (x n)}
    _ ≤ markovChainLaw ν κ (⋃ y ∈ Finset.univ.filter fun y ↦ ¬ κ.IsRecurrent y, {x | x n = y}) :=
      measure_mono fun x hx ↦ by simpa using hx
    _ ≤ _ := (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun y _ ↦ (Measure.markovChainLaw_setOf_apply_eq_comp _ _ n y).le)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine ENNReal.sum_ne_top.2 fun y hy ↦ ?_
  rw [tsum_pow_comp_apply_singleton]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) fun htop ↦
    (Finset.mem_filter.1 hy).2 (isRecurrent_iff_tsum_eq_top.2 htop)

/-- On a finite space, the number of visits of a Markov chain with a finite initial measure to the
states that are not recurrent is integrable. -/
theorem integrable_ncard_setOf_not_isRecurrent [Finite α] [IsFiniteMeasure ν] :
    Integrable (fun x : ℕ → α ↦ ({n | ¬ κ.IsRecurrent (x n)}.ncard : ℝ)) (markovChainLaw ν κ) := by
  have hm (n : ℕ) : MeasurableSet {x : ℕ → α | ¬ κ.IsRecurrent (x n)} :=
    measurable_pi_apply (X := fun _ : ℕ ↦ α) n (Set.toFinite {y | ¬ κ.IsRecurrent y}).measurableSet
  have hmeas : Measurable fun x : ℕ → α ↦ ({n | ¬ κ.IsRecurrent (x n)}.encard : ℝ≥0∞) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp
      (measurable_encard.comp (Measurable.of_mem fun n ↦ (hm n).mem))
  have hint := lintegral_encard_setOf_eq_tsum (markovChainLaw ν κ) hm
  refine (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable
    (hint.trans_ne (κ.tsum_measure_not_isRecurrent_ne_top ν))).congr (.of_forall fun x ↦ ?_)
  simp only [Set.ncard_def]
  exact ENat.toReal_toENNReal _

/-! ### Harmonic functions and invariant laws -/

variable {κ} [Finite α] {g h : α → ℝ}

/-- **Comparison of harmonic functions**: on a finite space, if the integral of a harmonic function
`g`, `κ g = g`, is at most that of a harmonic function `h` for every invariant probability measure,
then `g x ≤ h x` for every `x`. -/
theorem le_of_forall_invariant_integral_le (hg : ∀ x, ∫ y, g y ∂κ x = g x)
    (hh : ∀ x, ∫ y, h y ∂κ x = h x)
    (hgh : ∀ (π : Measure α) [IsProbabilityMeasure π], κ.Invariant π →
      ∫ x, g x ∂π ≤ ∫ x, h x ∂π) (x : α) : g x ≤ h x := by
  have : Nonempty α := ⟨x⟩
  have hd (x : α) : ∫ y, (g y - h y) ∂κ x = g x - h x := by
    rw [integral_sub .of_finite .of_finite, hg, hh]
  -- the maximum of `g - h` is attained at a state `y` of a closed class, where `g - h` is constant
  obtain ⟨z, hz⟩ := Finite.exists_max fun x ↦ g x - h x
  obtain ⟨y, hzy, hy⟩ := κ.exists_reaches_isClosedSet_communicatingClass z
  have hyz : g y - h y = g z - h z :=
    eq_of_reaches_of_isMaxOn hd (s := Set.univ) (by simp [isClosedSet_def]) (Set.mem_univ z)
      (fun w _ ↦ hz w) hzy
  -- the integral of `g - h` for the invariant law of this class is this maximum
  obtain ⟨π, ⟨_, hπ, hπy⟩, -⟩ := (isPositiveRecurrent_of_finite_communicatingClass
    (Set.toFinite _) hy).existsUnique_invariant_communicatingClass
  have hae : (fun x ↦ g x - h x) =ᵐ[π] fun _ ↦ g y - h y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hπy] with w hw
    exact eq_of_integral_eq_of_mem_communicatingClass hd hy (Set.notMem_compl_iff.1 hw)
  have hint : ∫ x, (g x - h x) ∂π = g y - h y := by simp [integral_congr_ae hae]
  rw [integral_sub .of_finite .of_finite] at hint
  linarith [hz x, hgh π hπ]

/-- **A harmonic function is determined by the invariant laws**: on a finite space, two harmonic
functions `g` and `h`, `κ g = g` and `κ h = h`, with the same integral for every invariant
probability measure are equal. -/
theorem eq_of_forall_invariant_integral_eq (hg : ∀ x, ∫ y, g y ∂κ x = g x)
    (hh : ∀ x, ∫ y, h y ∂κ x = h x)
    (hgh : ∀ (π : Measure α) [IsProbabilityMeasure π], κ.Invariant π →
      ∫ x, g x ∂π = ∫ x, h x ∂π) : g = h :=
  funext fun x ↦ le_antisymm
    (le_of_forall_invariant_integral_le hg hh (fun π _ hπ ↦ (hgh π hπ).le) x)
    (le_of_forall_invariant_integral_le hh hg (fun π _ hπ ↦ (hgh π hπ).ge) x)

/-- **Solvability of the Poisson equation on a finite space**: for a harmonic function `h`,
`κ h = h`, the equation `f - h = u - κ u` has a solution `u` if and only if `f` and `h` have the
same integral for every invariant probability measure. -/
theorem exists_eq_add_sub_iff_forall_invariant {f : α → ℝ} (hh : ∀ x, ∫ y, h y ∂κ x = h x) :
    (∃ u : α → ℝ, ∀ x, f x = h x + (u x - ∫ y, u y ∂κ x)) ↔
      ∀ (π : Measure α) [IsProbabilityMeasure π], κ.Invariant π →
        ∫ x, f x ∂π = ∫ x, h x ∂π := by
  refine ⟨fun ⟨u, hu⟩ π _ hπ ↦ hπ.integral_eq_of_eq_add_sub .of_finite .of_finite hu, fun hf ↦ ?_⟩
  -- the harmonic function of the decomposition of `f` has the integrals of `f`, thus is `h`
  obtain ⟨g, u, hg, hu⟩ := κ.exists_eq_harmonic_add_sub f
  have hgh : g = h := eq_of_forall_invariant_integral_eq hg hh fun π _ hπ ↦
    (hπ.integral_eq_of_eq_add_sub .of_finite .of_finite hu).symm.trans (hf π hπ)
  exact ⟨u, hgh ▸ hu⟩

end ProbabilityTheory.Kernel
