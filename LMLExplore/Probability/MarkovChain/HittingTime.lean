/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.Occupation
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.Invariant

import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Topology.Instances.ENNReal.Lemmas
import TauCeti.Probability.MarkovChain.Filtered.StrongMarkov

/-!
# Mean hitting times of a Markov chain, and occupation before a stopping time

Let `κ` be a Markov kernel on a measurable space `α`. The mean hitting time `m A y` of a measurable
set `A` of states from the state `y` is the mean, for the chain started at `y`, of the first time
`n ≥ 0` at which the chain is in `A`. It is `0` for `y ∈ A`, and it satisfies the first-step
equation `m A y = 1 + ∫ m A dκ y` for `y ∉ A`. For a state `x`, with `r x` the mean return time to
`x` (Tau Ceti's `ProbabilityTheory.Kernel.meanReturnTime`), the two cases are one equation,
`m {x} y + 𝟙{y = x} r x = 1 + ∫ m {x} dκ y`. If the chain is irreducible with an invariant
probability measure `π`, then `r x = 1 / π {x}` by Kac's formula: `m {x}` solves a Poisson equation.
On a finite space, the mean hitting times of an irreducible chain are finite.

Let `X` be a Markov chain with kernel `κ` for a filtration `ℱ`
(`TauCeti.Probability.IsMarkovChain ℱ X κ μ`), with any initial law, and let `τ` be a stopping time
of `ℱ`. The mean number of visits of `X` to `x` before `τ` is the mass of `{x}` for the occupation
measure `μ.occupation X τ`. It satisfies
`(mean number of visits to x before τ) * r x + E[m {x} (X 0)] = E[τ] + E[m {x} (X τ)]`, an identity
in `[0, ∞]` with no condition on the chain or on `τ`, which may be infinite. For an irreducible
chain on a finite space with invariant probability measure `π`, the mean number of visits is
therefore `π {x} (E[τ] + E[m {x} (X τ)] - E[m {x} (X 0)])`. If `μ` is a probability measure, then
for an irreducible chain with invariant probability measure `π`, on a finite space or not, the mean
number of visits is at most `π {x} (E[τ] + sup_y m {x} y)`. On a countable space, the occupation
measure is therefore at most `(E[τ] + H) π`, for `H` the largest mean hitting time of a state from a
state. The results about a state `x` assume that singletons are measurable.

The chain with initial law `ν` on the space of sequences, with law `markovChainLaw ν κ` and the
filtration `Filtration.piLE` of the coordinates, is a Markov chain in this sense
(`TauCeti.Probability.isMarkovChain_markovChainLaw`).

## Main definitions

* `ProbabilityTheory.Kernel.meanHittingTime`: `κ.meanHittingTime A y`, the mean hitting time of the
  set `A` from the state `y`.
* `ProbabilityTheory.Kernel.maxMeanHittingTime`: `κ.maxMeanHittingTime`, the largest mean hitting
  time of a state from a state.

## Main statements

* `ProbabilityTheory.Kernel.meanHittingTime_of_mem`,
  `ProbabilityTheory.Kernel.meanHittingTime_of_notMem`: the first-step equation, for a measurable
  set.
* `ProbabilityTheory.Kernel.meanReturnTime_eq_one_add_lintegral`: the mean return time to `x` is
  `1 + ∫ m {x} dκ x`.
* `ProbabilityTheory.Kernel.meanHittingTime_singleton_add_indicator`: the equation of `m {x}` at
  every state, with the mean return time.
* `ProbabilityTheory.Kernel.Invariant.meanHittingTime_singleton_add_indicator`: the equation
  `m {x} y + 𝟙{y = x} / π {x} = 1 + ∫ m {x} dκ y` for an irreducible chain with invariant
  probability measure `π`.
* `ProbabilityTheory.Kernel.IsPositiveRecurrent.meanHittingTime_ne_top`: the mean hitting time of a
  positive recurrent state is finite from every state that it reaches.
* `ProbabilityTheory.Kernel.meanHittingTime_ne_top_of_finite`: the mean hitting times of an
  irreducible chain on a finite space are finite.
* `ProbabilityTheory.Kernel.maxMeanHittingTime_ne_top_of_finite`: the largest one is then finite.
* `ProbabilityTheory.Kernel.cycleOccupation_eq_occupation`: Tau Ceti's cycle occupation measure is
  the occupation measure before the first return time.
* `TauCeti.Probability.IsMarkovChain.lintegral_meanHittingTime_add_setLIntegral_occupation`: the
  identity at a stopping time, for a measurable set of states.
* `TauCeti.Probability.IsMarkovChain.occupation_singleton_mul_meanReturnTime_add`: the identity for
  the mean number of visits to a state before a stopping time.
* `TauCeti.Probability.IsMarkovChain.occupation_singleton_add_mul_lintegral`,
  `TauCeti.Probability.IsMarkovChain.occupation_singleton_eq_mul_sub`,
  `TauCeti.Probability.IsMarkovChain.occupation_singleton_le_mul`: its forms for an irreducible
  chain with an invariant probability measure: the identity without subtraction, the formula on a
  finite space and the upper bound.
* `TauCeti.Probability.IsMarkovChain.occupation_le_smul`: on a countable space, the occupation
  measure of an irreducible chain before `τ` is at most `(E[τ] + H) • π`, for `H` the largest mean
  hitting time and `π` the invariant probability measure.

## Implementation notes

The hitting time `H n` after `n` of `A` satisfies `H (n + 1) = H n` when `X n ∉ A`. When `X n ∈ A`,
it is `n`, and `H (n + 1) - n` is the first time `k ≥ 1` at which the path seen from time `n` is in
`A`. Hence `H τ` is `H 0` plus the sum of these times over the `n < τ` with `X n ∈ A`, for every
path. The identity is the mean of this equality, by the Markov property at the times `n` and the
strong Markov property at `τ`. No integrability is needed, all the terms being nonnegative.

Adapted from `EValuesResearch/ForLMLExplore/Probability/MarkovChain/HittingTime.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which proves the equations of the mean hitting
times and the upper bound on a finite space. The largest mean hitting time is adapted from
`EValuesResearch/Results/DependentNulls/Markov.lean` in the same project, at the same commit.

## References

* [Nor97] J. R. Norris, *Markov Chains*, Cambridge University Press (1997), Sections 1.3 and 1.7.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-! ### Mean hitting times -/

/-- The **mean hitting time** of the set `A` for the chain with kernel `κ` started at `y`: the mean
of the first time `n ≥ 0` at which the chain is in `A`, with value `∞` where the chain is never in
`A`. -/
noncomputable def meanHittingTime (κ : Kernel α α) [IsMarkovKernel κ] (A : Set α) (y : α) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 ω) ∂markovChainLaw (Measure.dirac y) κ

variable (κ : Kernel α α) [IsMarkovKernel κ] {A : Set α} {x y : α}

/-- The mean hitting time as an integral over the path space. -/
lemma meanHittingTime_def (A : Set α) (y : α) :
    κ.meanHittingTime A y = ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 ω)
      ∂markovChainLaw (Measure.dirac y) κ :=
  (rfl)

/-- The mean hitting time of a larger set is at most that of a smaller one. -/
lemma meanHittingTime_anti (y : α) : Antitone (κ.meanHittingTime · y) :=
  fun _ _ hAB ↦ lintegral_mono fun ω ↦
    ENat.toENNReal_mono (hittingAfter_apply_anti (fun n ω ↦ ω n) 0 ω hAB)

/-- The first time after `n` at which a sequence is in a measurable set is a measurable function of
the sequence. -/
private lemma measurable_toENNReal_hittingAfter (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun ω : ℕ → α ↦ ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A n ω) :=
  Measurable.of_discrete.comp (measurable_hittingAfter measurable_pi_apply hA)

/-- The mean hitting time of a measurable set is a measurable function of the initial state. -/
@[fun_prop]
lemma measurable_meanHittingTime (hA : MeasurableSet A) : Measurable (κ.meanHittingTime A) := by
  simpa only [funext (κ.meanHittingTime_def A), markovChainKernel_apply] using
    (measurable_toENNReal_hittingAfter hA 0).lintegral_kernel (κ := κ.markovChainKernel)

/-- For the chain with initial law `ν`, the mean of the first time `n ≥ 0` in a measurable set is
the integral over `ν` of the mean hitting times. -/
theorem lintegral_hittingAfter_markovChainLaw (ν : Measure α) (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 ω) ∂markovChainLaw ν κ =
      ∫⁻ y, κ.meanHittingTime A y ∂ν := by
  simp only [meanHittingTime_def, Measure.lintegral_markovChainLaw ν κ
    (measurable_toENNReal_hittingAfter hA 0).aemeasurable]

omit [MeasurableSpace α] in
/-- The first time `n ≥ 1` at which a sequence is in `A` is one plus the first time `n ≥ 0` at which
the shifted sequence is in `A`. -/
private lemma toENNReal_hittingAfter_one (A : Set α) (ω : ℕ → α) :
    ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 1 ω) =
      1 + ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 (shift α ω)) := by
  have h : hittingAfter (fun k (ω : ℕ → α) ↦ ω (k + 1)) A 0 ω =
      hittingAfter (fun n ω ↦ ω n) A 0 (shift α ω) :=
    hittingAfter_apply_congr fun i _ ↦ by rw [shift_apply]
  rw [← zero_add 1, hittingAfter_add_apply, h, Nat.cast_one, add_comm]
  simp only [ENat.toENNReal_withTop_add, ENat.toENNReal_withTop_one]

/-- For the chain with initial law `ν`, the mean of the first time `n ≥ 1` in a measurable set `A`
is the integral over `ν` of `1 + ∫ m A dκ y`, for `m A` the mean hitting times of `A`. -/
theorem lintegral_hittingAfter_one_markovChainLaw (ν : Measure α) (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 1 ω) ∂markovChainLaw ν κ =
      ∫⁻ y, (1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y) ∂ν := by
  have hm := measurable_toENNReal_hittingAfter hA 0
  rw [Measure.lintegral_markovChainLaw ν κ (measurable_toENNReal_hittingAfter hA 1).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hs : (markovChainLaw (Measure.dirac y) κ).map (shift α) = markovChainLaw (κ y) κ := by
    simpa [Measure.dirac_bind κ.measurable] using
      Measure.markovChainLaw_map_shift_iterate (Measure.dirac y) κ 1
  simp_rw [toENNReal_hittingAfter_one]
  rw [lintegral_add_left measurable_const, ← MeasureTheory.lintegral_map hm measurable_shift, hs,
    lintegral_hittingAfter_markovChainLaw κ _ hA]
  simp

/-- The chain started at a point of a measurable set is almost surely in this set at time `0`. -/
private lemma ae_apply_zero_mem (hA : MeasurableSet A) (hy : y ∈ A) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) κ, ω 0 ∈ A := by
  refine ae_of_ae_map (measurable_pi_apply 0).aemeasurable ?_
  rw [markovChainLaw_map_eval_zero]
  exact (ae_dirac_iff hA).2 hy

/-- The mean hitting time of a measurable set from one of its states is `0`. -/
@[simp]
lemma meanHittingTime_of_mem (hA : MeasurableSet A) (hy : y ∈ A) : κ.meanHittingTime A y = 0 := by
  rw [meanHittingTime_def, lintegral_eq_zero_iff (measurable_toENNReal_hittingAfter hA 0)]
  filter_upwards [ae_apply_zero_mem κ hA hy] with ω hω
  exact ENat.toENNReal_eq_zero.2 (hittingAfter_apply_of_mem hω)

/-- **The first-step equation of the mean hitting times**, one part of [Nor97, Theorem 1.3.5]: the
mean hitting time `m A` of a measurable set `A` satisfies `m A y = 1 + ∫ m A dκ y` at every state
`y ∉ A`. -/
theorem meanHittingTime_of_notMem (hA : MeasurableSet A) (hy : y ∉ A) :
    κ.meanHittingTime A y = 1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y := by
  have h := lintegral_hittingAfter_one_markovChainLaw κ (Measure.dirac y) hA
  rw [lintegral_dirac' _ (by fun_prop (disch := assumption))] at h
  rw [meanHittingTime_def, ← h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_apply_zero_mem κ hA.compl hy] with ω hω
  rw [← zero_add 1, hittingAfter_add_one_apply_of_notMem (u := fun n (ω : ℕ → α) ↦ ω n) hω]

/-- Tau Ceti's cycle occupation measure at `x` is the occupation measure of the chain started at `x`
before its first return time to `x`. -/
lemma cycleOccupation_eq_occupation (x : α) :
    κ.cycleOccupation x = (markovChainLaw (Measure.dirac x) κ).occupation (fun n ω ↦ ω n)
      (hittingAfter (fun n ω ↦ ω n) {x} 1) :=
  (κ.cycleOccupation_def x).trans (Measure.occupation_def ..).symm

variable [MeasurableSingletonClass α]

/-- The mean return time to `x` is `1 + ∫ m {x} dκ x`, for `m {x}` the mean hitting times of `x`. -/
theorem meanReturnTime_eq_one_add_lintegral (x : α) :
    κ.meanReturnTime x = 1 + ∫⁻ z, κ.meanHittingTime {x} z ∂κ x := by
  simp [meanReturnTime_def,
    lintegral_hittingAfter_one_markovChainLaw κ (Measure.dirac x) (measurableSet_singleton x)]

/-- **The equation of the mean hitting times of a state.** The mean hitting times `m {x}` of `x`
satisfy `m {x} y + 𝟙{y = x} r = 1 + ∫ m {x} dκ y` at every state `y`, for `r` the mean return time
to `x`. The chain need not be irreducible, and the terms may be infinite. -/
theorem meanHittingTime_singleton_add_indicator (x y : α) :
    κ.meanHittingTime {x} y + ({x} : Set α).indicator (fun _ ↦ κ.meanReturnTime x) y =
      1 + ∫⁻ z, κ.meanHittingTime {x} z ∂κ y := by
  by_cases hy : y = x
  · simp [hy, meanReturnTime_eq_one_add_lintegral]
  · simp [hy, meanHittingTime_of_notMem]

variable {κ}

/-- The mean hitting time of a positive recurrent state `x` is finite from every state that `x`
reaches. -/
theorem IsPositiveRecurrent.meanHittingTime_ne_top (hx : κ.IsPositiveRecurrent x)
    (hxy : κ.Reaches x y) : κ.meanHittingTime {x} y ≠ ∞ := by
  have hm := measurable_meanHittingTime κ (measurableSet_singleton x)
  have hms : MeasurableSet {z | κ.meanHittingTime {x} z ≠ ∞} :=
    (hm (measurableSet_singleton ∞)).compl
  -- from a state with a finite mean hitting time, the chain moves almost surely to such a state
  have hclosed : κ.IsClosedSet {z | κ.meanHittingTime {x} z ≠ ∞} := by
    refine (isClosedSet_def _ _).2 fun z hz ↦ ?_
    have h : 1 + ∫⁻ w, κ.meanHittingTime {x} w ∂κ z ≠ ∞ := by
      rw [← meanHittingTime_singleton_add_indicator]
      exact ENNReal.add_ne_top.2
        ⟨hz, ne_top_of_le_ne_top hx.meanReturnTime_ne_top (Set.indicator_le_self _ _ _)⟩
    exact ae_iff.1 ((ae_lt_top hm (ENNReal.add_ne_top.1 h).2).mono fun _ hw ↦ hw.ne)
  refine hclosed.mem_of_reaches hms ?_ hxy
  simp

/-- **The mean hitting times of an irreducible chain on a finite space are finite**, for every
nonempty set of states and from every state. -/
theorem meanHittingTime_ne_top_of_finite [Finite α] (κ : Kernel α α) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (hA : A.Nonempty) (y : α) : κ.meanHittingTime A y ≠ ∞ := by
  obtain ⟨x, hx⟩ := hA
  exact ne_top_of_le_ne_top ((isPositiveRecurrent_of_finite κ x).meanHittingTime_ne_top
    (isIrreducible_count_iff_forall_reaches.1 ‹_› x y))
    (κ.meanHittingTime_anti y (Set.singleton_subset_iff.2 hx))

/-- The **largest mean hitting time** of the chain with kernel `κ`: the supremum over the states `x`
and `y` of the mean hitting time of `x` from `y`. -/
noncomputable def maxMeanHittingTime (κ : Kernel α α) [IsMarkovKernel κ] : ℝ≥0∞ :=
  ⨆ x, ⨆ y, κ.meanHittingTime {x} y

omit [MeasurableSingletonClass α] in
/-- The defining formula of the largest mean hitting time. -/
lemma maxMeanHittingTime_def (κ : Kernel α α) [IsMarkovKernel κ] :
    κ.maxMeanHittingTime = ⨆ x, ⨆ y, κ.meanHittingTime {x} y := (rfl)

omit [MeasurableSingletonClass α] in
/-- The mean hitting time of a state from a state is at most the largest one. -/
lemma meanHittingTime_singleton_le_maxMeanHittingTime (x y : α) :
    κ.meanHittingTime {x} y ≤ κ.maxMeanHittingTime :=
  le_iSup₂ (f := fun x y ↦ κ.meanHittingTime {x} y) x y

/-- The largest mean hitting time of an irreducible chain on a finite space is finite. -/
lemma maxMeanHittingTime_ne_top_of_finite [Finite α] (κ : Kernel α α) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] : κ.maxMeanHittingTime ≠ ∞ :=
  iSup_ne_top fun x ↦ iSup_ne_top fun y ↦
    meanHittingTime_ne_top_of_finite κ (Set.singleton_nonempty x) y

/-- **The Poisson equation of the mean hitting times.** For an irreducible chain with invariant
probability measure `π`, the mean hitting times `m {x}` of a state `x` satisfy
`m {x} y + 𝟙{y = x} / π {x} = 1 + ∫ m {x} dκ y` at every state `y`. -/
theorem Invariant.meanHittingTime_singleton_add_indicator [IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (x y : α) :
    κ.meanHittingTime {x} y + ({x} : Set α).indicator (fun _ ↦ (π {x})⁻¹) y =
      1 + ∫⁻ z, κ.meanHittingTime {x} z ∂κ y := by
  rw [← Kernel.meanHittingTime_singleton_add_indicator, hπ.apply_singleton_eq_inv_meanReturnTime x,
    inv_inv]

end ProbabilityTheory.Kernel

/-! ### Occupation before a stopping time -/

namespace TauCeti.Probability.IsMarkovChain

open ProbabilityTheory Kernel

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure Ω} {τ : Ω → WithTop ℕ}
  {A : Set α}

omit mΩ [MeasurableSpace α] in
/-- The equation of the hitting times of `A` for one path: with `F n` and `G n` the first times
`k ≥ 0` and `k ≥ 1` at which the path seen from time `n` is in `A`,
`F n + 𝟙{X n ∈ A} G n = 1 + F (n + 1)`. -/
private lemma toENNReal_hittingAfter_processShift_add (X : ℕ → Ω → α) (A : Set α) (n : ℕ) (ω : Ω) :
    ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 (processShift X n ω)) +
        A.indicator (fun _ ↦
          ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 1 (processShift X n ω))) (X n ω) =
      1 + ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 (processShift X (n + 1) ω)) := by
  have hs : shift α (processShift X n ω) = processShift X (n + 1) ω := by
    ext k
    simp [shift_apply, add_assoc, add_comm 1 k]
  rw [← hs, ← toENNReal_hittingAfter_one]
  by_cases h : X n ω ∈ A
  · have h0 : hittingAfter (fun n (ω : ℕ → α) ↦ ω n) A 0 (processShift X n ω) = 0 :=
      hittingAfter_apply_of_mem (by simpa using h)
    simp [h0, h]
  · rw [Set.indicator_of_notMem h, add_zero, ← zero_add 1, hittingAfter_add_one_apply_of_notMem]
    simpa using h

/-- If, under `μ`, the random path `Θ` has the law of the chain with the law of `Y` as initial law,
then the mean of the first time at which `Θ` is in `A` is the mean of the mean hitting time of `A`
from `Y`. -/
private lemma lintegral_hittingAfter_of_map_eq {Θ : Ω → ℕ → α} {Y : Ω → α} (hΘ : Measurable Θ)
    (hY : Measurable Y) (h : μ.map Θ = markovChainLaw (μ.map Y) κ) (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 (Θ ω)) ∂μ =
      ∫⁻ ω, κ.meanHittingTime A (Y ω) ∂μ := by
  rw [← MeasureTheory.lintegral_map (measurable_toENNReal_hittingAfter hA 0) hΘ, h,
    lintegral_hittingAfter_markovChainLaw κ _ hA,
    MeasureTheory.lintegral_map (measurable_meanHittingTime κ hA) hY]

/-- The strong Markov property at `τ`, for the first time `k ≥ 0` at which the path seen from time
`τ` is in `A`. The term `E[τ]` on both sides covers the case where `τ` is infinite with positive
probability. -/
private lemma lintegral_add_lintegral_hittingAfter_stoppedValue (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ∫⁻ ω, ENat.toENNReal
        (hittingAfter (fun n ω ↦ ω n) A 0 (stoppedValue (processShift X) τ ω)) ∂μ =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ∫⁻ ω, κ.meanHittingTime A (stoppedValue X τ ω) ∂μ := by
  by_cases htop : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∞
  · simp [htop]
  have hfin := ae_ne_top_of_lintegral_toENNReal_ne_top hτ.measurable'.aemeasurable htop
  have hXm (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hlaw := h.map_stoppedValue_processShift_restrict_of_ae_ne_top hτ hfin MeasurableSet.univ
  rw [Measure.restrict_univ] at hlaw
  rw [lintegral_hittingAfter_of_map_eq (measurable_stoppedValue_of_countable
    (fun n ↦ measurable_processShift fun _ ↦ hXm _) hτ.measurable')
    (measurable_stoppedValue_of_countable hXm hτ.measurable') hlaw hA]

/-- The Markov property at time `n`, on an event `D` of the past, for the first time `k ≥ 1` at
which the path seen from time `n` is in `A`, on the event `X n ∈ A`. -/
private lemma setLIntegral_indicator_hittingAfter_one (h : IsMarkovChain ℱ X κ μ)
    (hA : MeasurableSet A) {n : ℕ} {D : Set Ω} (hD : MeasurableSet[ℱ n] D) :
    ∫⁻ ω in D, A.indicator (fun _ ↦
        ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 1 (processShift X n ω))) (X n ω) ∂μ =
      ∫⁻ ω in D, A.indicator (fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y) (X n ω) ∂μ := by
  have hXm (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hr : Measurable fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y := by
    fun_prop (disch := assumption)
  have hlaw := h.map_processShift_restrict n ((h.adapted n hA).inter hD)
  -- the integral over `D` of a function that vanishes off `X n ⁻¹' A` is over `X n ⁻¹' A ∩ D`
  have hind (f : Ω → ℝ≥0∞) : ∫⁻ ω in D, (X n ⁻¹' A).indicator f ω ∂μ =
      ∫⁻ ω in X n ⁻¹' A ∩ D, f ω ∂μ := setLIntegral_indicator (hXm n hA) f
  refine (hind _).trans (.trans ?_ (hind _).symm)
  rw [← MeasureTheory.lintegral_map (measurable_toENNReal_hittingAfter hA 1)
    (measurable_processShift fun _ ↦ hXm _), hlaw,
    lintegral_hittingAfter_one_markovChainLaw κ _ hA, MeasureTheory.lintegral_map hr (hXm n)]

/-- For a measurable set `A` with mean hitting times `m A`, the integral over `A` of
`1 + ∫ m A dκ y` for the occupation measure before `τ` is the mean of the sum, over the `n < τ` with
`X n ∈ A`, of the first times `k ≥ 1` at which the path seen from time `n` is in `A`. -/
private lemma setLIntegral_occupation_eq_lintegral_tsum (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hA : MeasurableSet A) :
    ∫⁻ y in A, (1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y) ∂μ.occupation X τ =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < τ ω}.indicator (fun ω ↦ A.indicator (fun _ ↦
        ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 1 (processShift X n ω))) (X n ω)) ω ∂μ := by
  have hXm (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hD (n : ℕ) : MeasurableSet {ω | (n : WithTop ℕ) < τ ω} :=
    ℱ.le _ _ (hτ.measurableSet_natCast_lt n)
  have hr : Measurable (A.indicator fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y) :=
    .indicator (by fun_prop (disch := assumption)) hA
  have hrX (n : ℕ) : Measurable fun ω ↦
      A.indicator (fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y) (X n ω) := hr.comp (hXm n)
  have hG (n : ℕ) : Measurable fun ω ↦ A.indicator (fun _ ↦
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 1 (processShift X n ω))) (X n ω) :=
    ((measurable_toENNReal_hittingAfter hA 1).comp
      (measurable_processShift fun _ ↦ hXm _)).indicator (hXm n hA)
  rw [← lintegral_indicator hA, Measure.lintegral_occupation (fun n ↦ (hXm n).aemeasurable)
      hτ.measurable'.aemeasurable hr,
    lintegral_tsum fun n ↦ ((hrX n).indicator (hD n)).aemeasurable,
    lintegral_tsum fun n ↦ ((hG n).indicator (hD n)).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator (hD n), lintegral_indicator (hD n),
    setLIntegral_indicator_hittingAfter_one h hA (hτ.measurableSet_natCast_lt n)]

/-- **Mean hitting times at a stopping time.** Let `X` be a Markov chain with kernel `κ` for the
filtration `ℱ`, with any initial law, `τ` a stopping time of `ℱ` and `A` a measurable set of states
with mean hitting times `m A`. Then
`E[m A (X 0)] + E[∑ n < τ, 𝟙{X n ∈ A} r (X n)] = E[τ] + E[m A (X τ)]`, where `r y = 1 + ∫ m A dκ y`
is the mean of the first time `n ≥ 1` in `A` for the chain started at `y`. The mean of the sum over
the `n < τ` is an integral for the occupation measure of `X` before `τ`. The stopping time may be
infinite: both sides are then infinite if that has positive probability. -/
theorem lintegral_meanHittingTime_add_setLIntegral_occupation (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hA : MeasurableSet A) :
    ∫⁻ ω, κ.meanHittingTime A (X 0 ω) ∂μ +
        ∫⁻ y in A, (1 + ∫⁻ z, κ.meanHittingTime A z ∂κ y) ∂μ.occupation X τ =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ∫⁻ ω, κ.meanHittingTime A (stoppedValue X τ ω) ∂μ := by
  have hθ : Measurable (processShift X 0) := measurable_processShift fun _ ↦ h.adapted.measurable
  have hτm : Measurable fun ω ↦ ENat.toENNReal (τ ω) :=
    Measurable.of_discrete.comp hτ.measurable'
  have hF : Measurable fun ω ↦
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 (processShift X 0 ω)) :=
    (measurable_toENNReal_hittingAfter hA 0).comp hθ
  have hlaw := h.map_processShift_restrict 0 MeasurableSet.univ
  rw [Measure.restrict_univ] at hlaw
  rw [← lintegral_hittingAfter_of_map_eq hθ h.adapted.measurable hlaw hA,
    setLIntegral_occupation_eq_lintegral_tsum h hτ hA,
    ← lintegral_add_lintegral_hittingAfter_stoppedValue h hτ hA]
  rw [← lintegral_add_left hF, ← lintegral_add_left hτm]
  -- the equality of the integrands is the telescoping sum of the equation for one path
  refine lintegral_congr fun ω ↦ ?_
  have hsum := ENNReal.mul_toENNReal_add_eq_add_tsum_indicator one_ne_zero
    (toENNReal_hittingAfter_processShift_add X A · ω) (τ ω)
  rw [one_mul] at hsum
  -- the value at `τ ω` is the stopped value, by definition
  exact hsum.symm

variable [MeasurableSingletonClass α]

/-- **The mean number of visits to a state before a stopping time.** Let `X` be a Markov chain with
kernel `κ` for the filtration `ℱ`, with any initial law, `τ` a stopping time of `ℱ` and `x` a state
with mean hitting times `m {x}` and mean return time `r`. Then the mean number `N` of the times
`n < τ` with `X n = x` satisfies `N r + E[m {x} (X 0)] = E[τ] + E[m {x} (X τ)]`, in `[0, ∞]`. The
chain need not be irreducible, nor `τ` finite. -/
theorem occupation_singleton_mul_meanReturnTime_add (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (x : α) :
    μ.occupation X τ {x} * κ.meanReturnTime x + ∫⁻ ω, κ.meanHittingTime {x} (X 0 ω) ∂μ =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ∫⁻ ω, κ.meanHittingTime {x} (stoppedValue X τ ω) ∂μ := by
  rw [← h.lintegral_meanHittingTime_add_setLIntegral_occupation hτ (measurableSet_singleton x),
    lintegral_singleton, ← meanReturnTime_eq_one_add_lintegral]
  ring

variable [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]

/-- For an irreducible Markov chain `X` with invariant probability measure `π`, any initial law and
a stopping time `τ`, the mean number `N` of the times `n < τ` with `X n = x` satisfies
`N + π {x} E[m {x} (X 0)] = π {x} (E[τ] + E[m {x} (X τ)])`, in `[0, ∞]`, for `m {x}` the mean
hitting times of `x`. -/
theorem occupation_singleton_add_mul_lintegral (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) (x : α) :
    μ.occupation X τ {x} + π {x} * ∫⁻ ω, κ.meanHittingTime {x} (X 0 ω) ∂μ =
      π {x} * (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ +
        ∫⁻ ω, κ.meanHittingTime {x} (stoppedValue X τ ω) ∂μ) := by
  have hr : π {x} * κ.meanReturnTime x = 1 := by
    rw [hπ.apply_singleton_eq_inv_meanReturnTime x]
    exact ENNReal.inv_mul_cancel (κ.meanReturnTime_ne_zero x)
      (hπ.isPositiveRecurrent x).meanReturnTime_ne_top
  rw [← h.occupation_singleton_mul_meanReturnTime_add hτ x, mul_add, mul_left_comm, hr]
  simp

/-- **The mean number of visits to a state before a stopping time, on a finite space.** For an
irreducible Markov chain `X` on a finite space with invariant probability measure `π`, any initial
law and a stopping time `τ`, the mean number of the times `n < τ` with `X n = x` is
`π {x} (E[τ] + E[m {x} (X τ)] - E[m {x} (X 0)])`, for `m {x}` the mean hitting times of `x`. The
subtraction of `ℝ≥0∞` is not truncated here: `E[m {x} (X 0)]` is finite and at most
`E[τ] + E[m {x} (X τ)]`, by
`TauCeti.Probability.IsMarkovChain.occupation_singleton_mul_meanReturnTime_add`. -/
theorem occupation_singleton_eq_mul_sub [Finite α] (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) (x : α) :
    μ.occupation X τ {x} =
      π {x} * (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ∫⁻ ω, κ.meanHittingTime {x} (stoppedValue X τ ω) ∂μ -
        ∫⁻ ω, κ.meanHittingTime {x} (X 0 ω) ∂μ) := by
  have := h.isFiniteMeasure
  have h0 : ∫⁻ ω, κ.meanHittingTime {x} (X 0 ω) ∂μ ≠ ∞ := by
    have := Fintype.ofFinite α
    rw [← MeasureTheory.lintegral_map (measurable_meanHittingTime κ (measurableSet_singleton x))
      h.adapted.measurable, lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun y _ ↦ ENNReal.mul_ne_top
      (meanHittingTime_ne_top_of_finite κ (Set.singleton_nonempty x) y) (measure_ne_top _ _)
  rw [ENNReal.mul_sub fun _ _ ↦ measure_ne_top π {x}]
  exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top (measure_ne_top π {x}) h0)
    (h.occupation_singleton_add_mul_lintegral hτ hπ x)

/-- **An upper bound on the mean number of visits.** For an irreducible Markov chain `X` under a
probability measure, with invariant probability measure `π`, any initial law and a stopping time
`τ`, the mean number of the times `n < τ` with `X n = x` is at most `π {x} (E[τ] + sup_y m {x} y)`,
for `m {x}` the mean hitting times of `x`. -/
theorem occupation_singleton_le_mul [IsProbabilityMeasure μ] (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) (x : α) :
    μ.occupation X τ {x} ≤
      π {x} * (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ⨆ y, κ.meanHittingTime {x} y) := by
  refine (le_self_add.trans (h.occupation_singleton_add_mul_lintegral hτ hπ x).le).trans ?_
  gcongr
  calc ∫⁻ ω, κ.meanHittingTime {x} (stoppedValue X τ ω) ∂μ
  _ ≤ ∫⁻ _, ⨆ y, κ.meanHittingTime {x} y ∂μ := lintegral_mono fun ω ↦ le_iSup _ (stoppedValue X τ ω)
  _ = _ := by simp

/-- **An upper bound on the occupation measure.** For an irreducible Markov chain `X` on a countable
space under a probability measure, with invariant probability measure `π`, any initial law and a
stopping time `τ`, the occupation measure before `τ` is at most `(E[τ] + H) • π`, for `H` the
largest mean hitting time of the chain. -/
theorem occupation_le_smul [Countable α] [IsProbabilityMeasure μ] (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) :
    μ.occupation X τ ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + κ.maxMeanHittingTime) • π := by
  refine Measure.le_iff_singleton.2 fun x ↦ (h.occupation_singleton_le_mul hτ hπ x).trans ?_
  rw [smul_apply, smul_eq_mul, mul_comm]
  gcongr
  exact iSup_le (meanHittingTime_singleton_le_maxMeanHittingTime x)

end TauCeti.Probability.IsMarkovChain
