/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
public import TauCeti.Probability.Process.Occupation.Measure

import LMLExplore.Data.ENat.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.MarkovChain.Filtered.StrongMarkov
import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Mean hitting times of a Markov chain, and occupation before a stopping time

Let `κ` be a Markov kernel on a measurable space `α`. The mean hitting time `m A y` of a measurable
set `A` of states from the state `y` is the mean, for the chain started at `y`, of the first time
`n ≥ 0` at which the chain is in `A`. It is Tau Ceti's `κ.meanHittingTime (.dirac y) A`, for its
`ProbabilityTheory.Kernel.meanHittingTime`. It is `0` for `y ∈ A`, and it satisfies the first-step
equation `m A y = 1 + ∫ m A dκ y` for `y ∉ A`
(`ProbabilityTheory.Kernel.meanHittingTime_dirac_of_notMem`). For a state `x`, with `r x` the mean
return time to `x` (Tau Ceti's `ProbabilityTheory.Kernel.meanReturnTime`), the two cases are one
equation, `m {x} y + 𝟙{y = x} r x = 1 + ∫ m {x} dκ y`. If the chain is irreducible with an invariant
probability measure `π`, then `r x = 1 / π {x}` by Kac's formula: `m {x}` solves a Poisson equation.
On a finite space, the mean hitting times of an irreducible chain are finite.

The mean hitting times bound the variations of the functions with bounded drift: if a bounded
measurable `v` is at least `K` on `A` and satisfies `∫ v dκ y ≤ v y + c` for `y ∉ A`, with `c ≥ 0`,
then `K - v x ≤ c * m A x` at every state `x` with `m A x < ∞`. In `[0, ∞]`, this is a comparison
principle: if a bounded `f` vanishes on `A` and satisfies `f y ≤ c + ∫ f dκ y` for `y ∉ A`, then
`f x ≤ c * m A x` at every state `x` with `m A x < ∞`. The finiteness of `m A x` cannot be dropped:
for `c = 0`, the function `f` may be positive at the states from which `A` is never reached.

Let `X` be a Markov chain with kernel `κ` for a filtration `ℱ`
(`TauCeti.Probability.IsMarkovChain ℱ X κ μ`), with any initial law, and let `τ` be a stopping time
of `ℱ`. The mean number of visits of `X` to `x` before `τ` is the mass of `{x}` for the occupation
measure `μ.occupationMeasure X τ`. It satisfies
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

* `ProbabilityTheory.Kernel.maxMeanHittingTime`: `κ.maxMeanHittingTime`, the largest mean hitting
  time of a state from a state.

## Main statements

* `ProbabilityTheory.Kernel.exists_pow_apply_pos_of_meanHittingTime_ne_top`: if the mean hitting
  time of `A` from `x` is finite, the chain started at `x` is in `A` at some time with positive
  probability.
* `ProbabilityTheory.Kernel.le_mul_meanHittingTime_of_le_add_lintegral`: the comparison principle
  `f x ≤ c * m A x`, at the states `x` with `m A x < ∞`, for the bounded functions `f` that vanish
  on `A` and satisfy `f y ≤ c + ∫ f dκ y` for `y ∉ A`.
* `ProbabilityTheory.Kernel.sub_le_mul_toReal_meanHittingTime`: the bound `K - v x ≤ c * m A x`, at
  the states `x` with `m A x < ∞`, for a bounded measurable function `v` with bounded drift.
* `ProbabilityTheory.Kernel.meanHittingTime_singleton_add_indicator`: the equation of `m {x}` at
  every state, with the mean return time.
* `ProbabilityTheory.Kernel.Invariant.meanHittingTime_singleton_add_indicator`: the equation
  `m {x} y + 𝟙{y = x} / π {x} = 1 + ∫ m {x} dκ y` for an irreducible chain with invariant
  probability measure `π`.
* `ProbabilityTheory.Kernel.IsPositiveRecurrent.meanHittingTime_ne_top`: the mean hitting time of a
  positive recurrent state is finite from every state that it reaches.
* `ProbabilityTheory.Kernel.maxMeanHittingTime_ne_top_of_finite`: the largest mean hitting time of
  an irreducible chain on a finite space is finite.
* `TauCeti.Probability.IsMarkovChain.lintegral_meanHittingTime_add_setLIntegral_occupationMeasure`:
  the identity at a stopping time, for a measurable set of states.
* `TauCeti.Probability.IsMarkovChain.occupationMeasure_singleton_mul_meanReturnTime_add`: the
  identity for the mean number of visits to a state before a stopping time.
* `TauCeti.Probability.IsMarkovChain.occupationMeasure_singleton_add_mul_lintegral`,
  `TauCeti.Probability.IsMarkovChain.occupationMeasure_singleton_eq_mul_sub`,
  `TauCeti.Probability.IsMarkovChain.occupationMeasure_singleton_le_mul`: its forms for an
  irreducible chain with an invariant probability measure: the identity without subtraction, the
  formula on a finite space and the upper bound.
* `TauCeti.Probability.IsMarkovChain.occupationMeasure_le_smul`: on a countable space, the
  occupation measure of an irreducible chain before `τ` is at most `(E[τ] + H) • π`, for `H` the
  largest mean hitting time and `π` the invariant probability measure.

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

open Filter MeasureTheory TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-! ### Mean hitting times -/

variable (κ : Kernel α α) [IsMarkovKernel κ] {A : Set α} {x y : α}

/-- The mean hitting time of a larger set is at most that of a smaller one. -/
lemma meanHittingTime_anti (ν : Measure α) : Antitone (κ.meanHittingTime ν) := fun _ _ hAB ↦ by
  simp only [meanHittingTime_def]
  gcongr with ω
  exact ENat.toENNReal_le.2 (Function.hittingAfter_set_antitone ω 0 hAB)

/-- The first time after `n` at which a sequence is in a measurable set is a measurable function of
the sequence. -/
private lemma measurable_toENNReal_hittingAfter (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun ω : ℕ → α ↦ ENat.toENNReal (Function.hittingAfter ω A n) :=
  Measurable.of_discrete.comp (measurable_hittingAfter_coord hA n)

omit [MeasurableSpace α] in
/-- The first time `n ≥ 1` at which a sequence is in `A` is one plus the first time `n ≥ 0` at which
the shifted sequence is in `A`. -/
private lemma toENNReal_hittingAfter_one (A : Set α) (ω : ℕ → α) :
    ENat.toENNReal (Function.hittingAfter ω A 1) =
      1 + ENat.toENNReal (Function.hittingAfter (shift α ω) A 0) := by
  have h : Function.hittingAfter (fun k ↦ ω (k + 1)) A 0 =
      Function.hittingAfter (shift α ω) A 0 :=
    Function.hittingAfter_congr fun i _ ↦ by rw [shift_apply]
  rw [← zero_add 1, Function.hittingAfter_add, h, Nat.cast_one, add_comm]
  simp only [ENat.toENNReal_withTop_add, ENat.toENNReal_withTop_one]

/-- For the chain with initial law `ν`, the mean of the first time `n ≥ 1` in a measurable set `A`
is the integral over `ν` of `1 + ∫ m A dκ y`, for `m A` the mean hitting times of `A`. -/
theorem lintegral_hittingAfter_one_markovChainLaw (ν : Measure α) (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 1) ∂markovChainLaw ν κ =
      ∫⁻ y, (1 + ∫⁻ z, κ.meanHittingTime (.dirac z) A ∂κ y) ∂ν := by
  have hm := measurable_toENNReal_hittingAfter hA 0
  rw [Measure.markovChainLaw_eq_comp, Measure.lintegral_bind κ.markovChainKernel.aemeasurable
    (measurable_toENNReal_hittingAfter hA 1).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [markovChainKernel_apply]
  have hs : (markovChainLaw (Measure.dirac y) κ).map (shift α) = markovChainLaw (κ y) κ := by
    simpa [Measure.dirac_bind κ.measurable] using
      Measure.markovChainLaw_map_shift_iterate (Measure.dirac y) κ 1
  simp_rw [toENNReal_hittingAfter_one]
  rw [lintegral_add_left measurable_const, ← MeasureTheory.lintegral_map hm measurable_shift, hs,
    ← meanHittingTime_def, meanHittingTime_eq_lintegral hA]
  simp

/-! ### Reachability, and comparison with bounded functions -/

section Comparison

variable {κ}

/-- If the mean hitting time of a measurable set `A` from `x` is finite, then the chain started at
`x` is in `A` at some time with positive probability. On a finite space with measurable singletons,
there is a converse: if `A` is reached in this sense from every state, then its mean hitting times
are finite (`ProbabilityTheory.Kernel.meanHittingTime_dirac_ne_top`). -/
theorem exists_pow_apply_pos_of_meanHittingTime_ne_top (hA : MeasurableSet A)
    (hx : κ.meanHittingTime (.dirac x) A ≠ ∞) : ∃ n : ℕ, 0 < (κ ^ n) x A := by
  contrapose! hx
  refine meanHittingTime_eq_top_of_measure_ne_zero hA fun h0 ↦ ?_
  have hae : ∀ᵐ ω ∂markovChainLaw (.dirac x) κ, Function.hittingAfter ω A 0 = ⊤ := by
    simp only [Function.hittingAfter_eq_top_iff, zero_le, true_imp_iff]
    refine ae_all_iff.2 fun n ↦ ?_
    have h : (κ ^ n) x A = 0 := nonpos_iff_eq_zero.1 (hx n)
    rw [← Measure.dirac_bind (Kernel.measurable _) x, ← Measure.markovChainLaw_map_eval,
      Measure.map_apply (measurable_pi_apply n) hA] at h
    exact measure_eq_zero_iff_ae_notMem.1 h
  have : ∀ᵐ ω ∂markovChainLaw (.dirac x) κ, False := by
    filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2 using h2 h1
  simp [NeZero.ne] at this

/-- **Bounded subsolutions are below the mean hitting times.** If a bounded function `f` vanishes on
the measurable set `A` and satisfies `f y ≤ c + ∫ f dκ y` for every `y ∉ A`, then `f x ≤ c * m A x`
at every state `x` from which the mean hitting time `m A x` of `A` is finite. For the comparison of
the mean hitting times with supersolutions, see
`ProbabilityTheory.Kernel.meanHittingTime_dirac_le`. -/
theorem le_mul_meanHittingTime_of_le_add_lintegral (hA : MeasurableSet A) {f : α → ℝ≥0∞}
    {B c : ℝ≥0∞} (hB : B ≠ ∞) (hfB : ∀ y, f y ≤ B) (hfA : ∀ y ∈ A, f y = 0)
    (hf : ∀ y ∉ A, f y ≤ c + ∫⁻ z, f z ∂κ y) (hx : κ.meanHittingTime (.dirac x) A ≠ ∞) :
    f x ≤ c * κ.meanHittingTime (.dirac x) A := by
  set m : α → ℝ≥0∞ := fun y ↦ κ.meanHittingTime (.dirac y) A with hm
  have hmeas : Measurable m := measurable_meanHittingTime_dirac hA
  -- Step 1: for `ρ + δ = 1`, `f` is a subsolution with the constant `c + δ * B` and the kernel
  -- `ρ • κ`, whose iterates contract at the rate `ρ`.
  have hstep {ρ δ : ℝ≥0} (hρδ : ρ + δ = 1) (n : ℕ) (y : α) :
      f y ≤ (c + δ * B) * m y + (ρ : ℝ≥0∞) ^ n * B := by
    induction n generalizing y with
    | zero => simpa using (hfB y).trans le_add_self
    | succ n ih =>
      by_cases hy : y ∈ A
      · simp [hfA y hy]
      have hI : ∫⁻ z, f z ∂κ y ≤ (c + δ * B) * ∫⁻ z, m z ∂κ y + (ρ : ℝ≥0∞) ^ n * B := by
        refine (lintegral_mono ih).trans_eq ?_
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas]
        simp
      have hIB : ∫⁻ z, f z ∂κ y ≤ B := (lintegral_mono hfB).trans_eq (by simp)
      have hρ : (ρ : ℝ≥0∞) ≤ 1 := mod_cast hρδ ▸ le_self_add
      calc f y ≤ c + ((ρ : ℝ≥0∞) + δ) * ∫⁻ z, f z ∂κ y := by
            rw [← ENNReal.coe_add, hρδ, ENNReal.coe_one, one_mul]
            exact hf y hy
        _ ≤ c + (ρ * ((c + δ * B) * ∫⁻ z, m z ∂κ y + (ρ : ℝ≥0∞) ^ n * B) + δ * B) := by
            rw [add_mul]
            gcongr
        _ = c + δ * B + ρ * ((c + δ * B) * ∫⁻ z, m z ∂κ y) + (ρ : ℝ≥0∞) ^ (n + 1) * B := by ring
        _ ≤ c + δ * B + 1 * ((c + δ * B) * ∫⁻ z, m z ∂κ y) + (ρ : ℝ≥0∞) ^ (n + 1) * B := by
            gcongr
        _ = (c + δ * B) * m y + (ρ : ℝ≥0∞) ^ (n + 1) * B := by
            simp only [hm, meanHittingTime_dirac_of_notMem hA hy]
            ring
  -- Step 2: let `n → ∞`, then `δ → 0`.
  have hlim {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ : δ ≤ 1) : f x ≤ (c + δ * B) * m x := by
    have hpow : Tendsto (fun n : ℕ ↦ ((1 - δ : ℝ≥0) : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (mod_cast tsub_lt_self zero_lt_one hδ0)
    have := (ENNReal.Tendsto.mul_const hpow (.inr hB)).const_add ((c + δ * B) * m x)
    rw [zero_mul, add_zero] at this
    exact ge_of_tendsto' this fun n ↦ hstep (tsub_add_cancel_of_le hδ) n x
  have hδ : Tendsto (fun δ : ℝ≥0 ↦ (c + δ * B) * m x) (𝓝[>] 0) (𝓝 (c * m x)) := by
    have h0 : Tendsto (fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
      (ENNReal.continuous_coe.tendsto' 0 0 ENNReal.coe_zero).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const
      ((ENNReal.Tendsto.mul_const h0 (.inr hB)).const_add c) (.inr hx)
  refine ge_of_tendsto hδ ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ≥0)] with δ hδ using hlim hδ.1 hδ.2

/-- **A function with bounded drift, before the chain hits a set.** Let `v` be a bounded measurable
function with `v ≥ K` on the measurable set `A` and `∫ v dκ y ≤ v y + c` for every `y ∉ A`, where
`c ≥ 0`. Then `K - v x ≤ c * m A x` at every state `x` from which the mean hitting time `m A x` of
`A` is finite. -/
theorem sub_le_mul_toReal_meanHittingTime (hA : MeasurableSet A) {v : α → ℝ} {B c K : ℝ}
    (hv : Measurable v) (hvB : ∀ y, |v y| ≤ B) (hc : 0 ≤ c) (hK : ∀ y ∈ A, K ≤ v y)
    (hstep : ∀ y ∉ A, ∫ z, v z ∂κ y ≤ v y + c) (hx : κ.meanHittingTime (.dirac x) A ≠ ∞) :
    K - v x ≤ c * (κ.meanHittingTime (.dirac x) A).toReal := by
  have hle := le_mul_meanHittingTime_of_le_add_lintegral (f := fun y ↦ ENNReal.ofReal (K - v y))
    (B := ENNReal.ofReal (K + B)) (c := ENNReal.ofReal c) hA ENNReal.ofReal_ne_top
    (fun y ↦ ENNReal.ofReal_le_ofReal (by linarith [neg_le_of_abs_le (hvB y)]))
    (fun y hy ↦ ENNReal.ofReal_of_nonpos (sub_nonpos.2 (hK y hy))) (fun y hy ↦ ?_) hx
  · refine ((ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)).1 hle).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  · have hsub : ∫ z, (K - v z) ∂κ y = K - ∫ z, v z ∂κ y := by
      simp [integral_sub (integrable_const K) (LMLExplore.integrable_of_abs_le hv hvB (κ y))]
    calc ENNReal.ofReal (K - v y) ≤ ENNReal.ofReal (c + ∫ z, (K - v z) ∂κ y) :=
          ENNReal.ofReal_le_ofReal (by linarith [hstep y hy])
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal (∫ z, (K - v z) ∂κ y) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal c + ∫⁻ z, ENNReal.ofReal (K - v z) ∂κ y := by
          gcongr
          exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal

end Comparison

variable [MeasurableSingletonClass α]

/-- **The equation of the mean hitting times of a state.** The mean hitting times `m {x}` of `x`
satisfy `m {x} y + 𝟙{y = x} r = 1 + ∫ m {x} dκ y` at every state `y`, for `r` the mean return time
to `x`. The chain need not be irreducible, and the terms may be infinite. -/
theorem meanHittingTime_singleton_add_indicator (x y : α) :
    κ.meanHittingTime (.dirac y) {x} + ({x} : Set α).indicator (fun _ ↦ κ.meanReturnTime x) y =
      1 + ∫⁻ z, κ.meanHittingTime (.dirac z) {x} ∂κ y := by
  by_cases hy : y = x
  · simp [hy, meanReturnTime_eq_one_add_lintegral_meanHittingTime]
  · simp [hy, meanHittingTime_dirac_of_notMem]

variable {κ}

/-- The mean hitting time of a positive recurrent state `x` is finite from every state that `x`
reaches. -/
theorem IsPositiveRecurrent.meanHittingTime_ne_top (hx : κ.IsPositiveRecurrent x)
    (hxy : κ.Reaches x y) : κ.meanHittingTime (.dirac y) {x} ≠ ∞ := by
  have hm := measurable_meanHittingTime_dirac (κ := κ) (measurableSet_singleton x)
  have hms : MeasurableSet {z | κ.meanHittingTime (.dirac z) {x} ≠ ∞} :=
    (hm (measurableSet_singleton ∞)).compl
  -- from a state with a finite mean hitting time, the chain moves almost surely to such a state
  have hclosed : κ.IsClosedSet {z | κ.meanHittingTime (.dirac z) {x} ≠ ∞} := by
    refine (isClosedSet_def _ _).2 fun z hz ↦ ?_
    have h : 1 + ∫⁻ w, κ.meanHittingTime (.dirac w) {x} ∂κ z ≠ ∞ := by
      rw [← meanHittingTime_singleton_add_indicator]
      exact ENNReal.add_ne_top.2
        ⟨hz, ne_top_of_le_ne_top hx.meanReturnTime_ne_top (Set.indicator_le_self _ _ _)⟩
    exact ae_iff.1 ((ae_lt_top hm (ENNReal.add_ne_top.1 h).2).mono fun _ hw ↦ hw.ne)
  refine hclosed.mem_of_reaches hms ?_ hxy
  simp

/-- The **largest mean hitting time** of the chain with kernel `κ`: the supremum over the states `x`
and `y` of the mean hitting time of `x` from `y`. -/
noncomputable def maxMeanHittingTime (κ : Kernel α α) [IsMarkovKernel κ] : ℝ≥0∞ :=
  ⨆ x, ⨆ y, κ.meanHittingTime (.dirac y) {x}

omit [MeasurableSingletonClass α] in
/-- The defining formula of the largest mean hitting time. -/
lemma maxMeanHittingTime_def (κ : Kernel α α) [IsMarkovKernel κ] :
    κ.maxMeanHittingTime = ⨆ x, ⨆ y, κ.meanHittingTime (.dirac y) {x} := (rfl)

omit [MeasurableSingletonClass α] in
/-- The mean hitting time of a state from a state is at most the largest one. -/
lemma meanHittingTime_singleton_le_maxMeanHittingTime (x y : α) :
    κ.meanHittingTime (.dirac y) {x} ≤ κ.maxMeanHittingTime :=
  le_iSup₂ (f := fun x y ↦ κ.meanHittingTime (.dirac y) {x}) x y

/-- The largest mean hitting time of an irreducible chain on a finite space is finite. -/
lemma maxMeanHittingTime_ne_top_of_finite [Finite α] (κ : Kernel α α) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] : κ.maxMeanHittingTime ≠ ∞ :=
  iSup_ne_top fun x ↦ iSup_ne_top <| meanHittingTime_dirac_ne_top fun z ↦
    (reaches_def z x).1 (isIrreducible_count_iff_forall_reaches.1 ‹_› z x)

/-- **The Poisson equation of the mean hitting times.** For an irreducible chain with invariant
probability measure `π`, the mean hitting times `m {x}` of a state `x` satisfy
`m {x} y + 𝟙{y = x} / π {x} = 1 + ∫ m {x} dκ y` at every state `y`. -/
theorem Invariant.meanHittingTime_singleton_add_indicator [IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (x y : α) :
    κ.meanHittingTime (.dirac y) {x} + ({x} : Set α).indicator (fun _ ↦ (π {x})⁻¹) y =
      1 + ∫⁻ z, κ.meanHittingTime (.dirac z) {x} ∂κ y := by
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
    ENat.toENNReal (Function.hittingAfter (processShift X n ω) A 0) +
        A.indicator (fun _ ↦
          ENat.toENNReal (Function.hittingAfter (processShift X n ω) A 1)) (X n ω) =
      1 + ENat.toENNReal (Function.hittingAfter (processShift X (n + 1) ω) A 0) := by
  have hs : shift α (processShift X n ω) = processShift X (n + 1) ω := by
    ext k
    simp [shift_apply, add_assoc, add_comm 1 k]
  rw [← hs, ← toENNReal_hittingAfter_one]
  by_cases h : X n ω ∈ A
  · have h0 : Function.hittingAfter (processShift X n ω) A 0 = 0 :=
      Function.hittingAfter_eq_start (by simpa using h)
    simp [h0, h]
  · rw [Set.indicator_of_notMem h, add_zero, ← zero_add 1,
      hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → α) ↦ ω n)]
    simpa using h

/-- If, under `μ`, the random path `Θ` has the law of the chain with the law of `Y` as initial law,
then the mean of the first time at which `Θ` is in `A` is the mean of the mean hitting time of `A`
from `Y`. -/
private lemma lintegral_hittingAfter_of_map_eq {Θ : Ω → ℕ → α} {Y : Ω → α} (hΘ : Measurable Θ)
    (hY : Measurable Y) (h : μ.map Θ = markovChainLaw (μ.map Y) κ) (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (Θ ω) A 0) ∂μ =
      ∫⁻ ω, κ.meanHittingTime (.dirac (Y ω)) A ∂μ := by
  rw [← MeasureTheory.lintegral_map (measurable_toENNReal_hittingAfter hA 0) hΘ, h,
    ← meanHittingTime_def, meanHittingTime_eq_lintegral hA,
    MeasureTheory.lintegral_map (measurable_meanHittingTime_dirac hA) hY]

/-- The strong Markov property at `τ`, for the first time `k ≥ 0` at which the path seen from time
`τ` is in `A`. The term `E[τ]` on both sides covers the case where `τ` is infinite with positive
probability. -/
private lemma lintegral_add_lintegral_hittingAfter_stoppedValue (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ∫⁻ ω, ENat.toENNReal
        (Function.hittingAfter (stoppedValue (processShift X) τ ω) A 0) ∂μ =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ +
        ∫⁻ ω, κ.meanHittingTime (.dirac (stoppedValue X τ ω)) A ∂μ := by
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
        ENat.toENNReal (Function.hittingAfter (processShift X n ω) A 1)) (X n ω) ∂μ =
      ∫⁻ ω in D, A.indicator (fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime (.dirac z) A ∂κ y)
        (X n ω) ∂μ := by
  have hXm (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hr : Measurable fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime (.dirac z) A ∂κ y := by
    exact (measurable_meanHittingTime_dirac hA).lintegral_kernel.const_add 1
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
private lemma setLIntegral_occupationMeasure_eq_lintegral_tsum (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hA : MeasurableSet A) :
    ∫⁻ y in A, (1 + ∫⁻ z, κ.meanHittingTime (.dirac z) A ∂κ y) ∂μ.occupationMeasure X τ =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < τ ω}.indicator (fun ω ↦ A.indicator (fun _ ↦
        ENat.toENNReal (Function.hittingAfter (processShift X n ω) A 1)) (X n ω)) ω ∂μ := by
  have hXm (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hD (n : ℕ) : MeasurableSet {ω | (n : WithTop ℕ) < τ ω} :=
    ℱ.le _ _ (hτ.measurableSet_gt n)
  have hr : Measurable (A.indicator fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime (.dirac z) A ∂κ y) :=
    .indicator ((measurable_meanHittingTime_dirac hA).lintegral_kernel.const_add 1) hA
  have hrX (n : ℕ) : Measurable fun ω ↦
      A.indicator (fun y ↦ 1 + ∫⁻ z, κ.meanHittingTime (.dirac z) A ∂κ y) (X n ω) := hr.comp (hXm n)
  have hG (n : ℕ) : Measurable fun ω ↦ A.indicator (fun _ ↦
      ENat.toENNReal (Function.hittingAfter (processShift X n ω) A 1)) (X n ω) :=
    ((measurable_toENNReal_hittingAfter hA 1).comp
      (measurable_processShift fun _ ↦ hXm _)).indicator (hXm n hA)
  rw [← lintegral_indicator hA, Measure.lintegral_occupationMeasure_eq_lintegral_tsum
      (fun n ↦ (hXm n).aemeasurable) (fun n ↦ (hD n).nullMeasurableSet) hr.aemeasurable,
    lintegral_tsum fun n ↦ ((hrX n).indicator (hD n)).aemeasurable,
    lintegral_tsum fun n ↦ ((hG n).indicator (hD n)).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator (hD n), lintegral_indicator (hD n)]
  exact (setLIntegral_indicator_hittingAfter_one h hA (hτ.measurableSet_gt n)).symm

/-- **Mean hitting times at a stopping time.** Let `X` be a Markov chain with kernel `κ` for the
filtration `ℱ`, with any initial law, `τ` a stopping time of `ℱ` and `A` a measurable set of states
with mean hitting times `m A`. Then
`E[m A (X 0)] + E[∑ n < τ, 𝟙{X n ∈ A} r (X n)] = E[τ] + E[m A (X τ)]`, where `r y = 1 + ∫ m A dκ y`
is the mean of the first time `n ≥ 1` in `A` for the chain started at `y`. The mean of the sum over
the `n < τ` is an integral for the occupation measure of `X` before `τ`. The stopping time may be
infinite: both sides are then infinite if that has positive probability. -/
theorem lintegral_meanHittingTime_add_setLIntegral_occupationMeasure (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hA : MeasurableSet A) :
    ∫⁻ ω, κ.meanHittingTime (.dirac (X 0 ω)) A ∂μ +
        ∫⁻ y in A, (1 + ∫⁻ z, κ.meanHittingTime (.dirac z) A ∂κ y) ∂μ.occupationMeasure X τ =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ +
        ∫⁻ ω, κ.meanHittingTime (.dirac (stoppedValue X τ ω)) A ∂μ := by
  have hθ : Measurable (processShift X 0) := measurable_processShift fun _ ↦ h.adapted.measurable
  have hτm : Measurable fun ω ↦ ENat.toENNReal (τ ω) :=
    Measurable.of_discrete.comp hτ.measurable'
  have hF : Measurable fun ω ↦
      ENat.toENNReal (Function.hittingAfter (processShift X 0 ω) A 0) :=
    (measurable_toENNReal_hittingAfter hA 0).comp hθ
  have hlaw := h.map_processShift_restrict 0 MeasurableSet.univ
  rw [Measure.restrict_univ] at hlaw
  rw [← lintegral_hittingAfter_of_map_eq hθ h.adapted.measurable hlaw hA,
    setLIntegral_occupationMeasure_eq_lintegral_tsum h hτ hA,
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
theorem occupationMeasure_singleton_mul_meanReturnTime_add (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (x : α) :
    μ.occupationMeasure X τ {x} * κ.meanReturnTime x +
        ∫⁻ ω, κ.meanHittingTime (.dirac (X 0 ω)) {x} ∂μ =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ +
        ∫⁻ ω, κ.meanHittingTime (.dirac (stoppedValue X τ ω)) {x} ∂μ := by
  rw [← h.lintegral_meanHittingTime_add_setLIntegral_occupationMeasure hτ
      (measurableSet_singleton x),
    lintegral_singleton, ← meanReturnTime_eq_one_add_lintegral_meanHittingTime]
  ring

variable [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]

/-- For an irreducible Markov chain `X` with invariant probability measure `π`, any initial law and
a stopping time `τ`, the mean number `N` of the times `n < τ` with `X n = x` satisfies
`N + π {x} E[m {x} (X 0)] = π {x} (E[τ] + E[m {x} (X τ)])`, in `[0, ∞]`, for `m {x}` the mean
hitting times of `x`. -/
theorem occupationMeasure_singleton_add_mul_lintegral (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) (x : α) :
    μ.occupationMeasure X τ {x} + π {x} * ∫⁻ ω, κ.meanHittingTime (.dirac (X 0 ω)) {x} ∂μ =
      π {x} * (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ +
        ∫⁻ ω, κ.meanHittingTime (.dirac (stoppedValue X τ ω)) {x} ∂μ) := by
  have hr : π {x} * κ.meanReturnTime x = 1 := by
    rw [hπ.apply_singleton_eq_inv_meanReturnTime x]
    exact ENNReal.inv_mul_cancel (κ.meanReturnTime_ne_zero x)
      (hπ.isPositiveRecurrent x).meanReturnTime_ne_top
  rw [← h.occupationMeasure_singleton_mul_meanReturnTime_add hτ x, mul_add, mul_left_comm, hr]
  simp

/-- **The mean number of visits to a state before a stopping time, on a finite space.** For an
irreducible Markov chain `X` on a finite space with invariant probability measure `π`, any initial
law and a stopping time `τ`, the mean number of the times `n < τ` with `X n = x` is
`π {x} (E[τ] + E[m {x} (X τ)] - E[m {x} (X 0)])`, for `m {x}` the mean hitting times of `x`. The
subtraction of `ℝ≥0∞` is not truncated here: `E[m {x} (X 0)]` is finite and at most
`E[τ] + E[m {x} (X τ)]`, by
`TauCeti.Probability.IsMarkovChain.occupationMeasure_singleton_mul_meanReturnTime_add`. -/
theorem occupationMeasure_singleton_eq_mul_sub [Finite α] (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) (x : α) :
    μ.occupationMeasure X τ {x} =
      π {x} * (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ +
        ∫⁻ ω, κ.meanHittingTime (.dirac (stoppedValue X τ ω)) {x} ∂μ -
        ∫⁻ ω, κ.meanHittingTime (.dirac (X 0 ω)) {x} ∂μ) := by
  have := h.isFiniteMeasure
  have h0 : ∫⁻ ω, κ.meanHittingTime (.dirac (X 0 ω)) {x} ∂μ ≠ ∞ := by
    have := Fintype.ofFinite α
    rw [← MeasureTheory.lintegral_map
      (measurable_meanHittingTime_dirac (κ := κ) (measurableSet_singleton x))
      h.adapted.measurable, lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun y _ ↦ ENNReal.mul_ne_top
      (ne_top_of_le_ne_top κ.maxMeanHittingTime_ne_top_of_finite
        (meanHittingTime_singleton_le_maxMeanHittingTime x y)) (measure_ne_top _ _)
  rw [ENNReal.mul_sub fun _ _ ↦ measure_ne_top π {x}]
  exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top (measure_ne_top π {x}) h0)
    (h.occupationMeasure_singleton_add_mul_lintegral hτ hπ x)

/-- **An upper bound on the mean number of visits.** For an irreducible Markov chain `X` under a
probability measure, with invariant probability measure `π`, any initial law and a stopping time
`τ`, the mean number of the times `n < τ` with `X n = x` is at most `π {x} (E[τ] + sup_y m {x} y)`,
for `m {x}` the mean hitting times of `x`. -/
theorem occupationMeasure_singleton_le_mul [IsProbabilityMeasure μ] (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) (x : α) :
    μ.occupationMeasure X τ {x} ≤
      π {x} * (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + ⨆ y, κ.meanHittingTime (.dirac y) {x}) := by
  refine (le_self_add.trans (h.occupationMeasure_singleton_add_mul_lintegral hτ hπ x).le).trans ?_
  gcongr
  calc ∫⁻ ω, κ.meanHittingTime (.dirac (stoppedValue X τ ω)) {x} ∂μ
  _ ≤ ∫⁻ _, ⨆ y, κ.meanHittingTime (.dirac y) {x} ∂μ :=
    lintegral_mono fun ω ↦ le_iSup (fun y ↦ κ.meanHittingTime (.dirac y) {x}) (stoppedValue X τ ω)
  _ = _ := by simp

/-- **An upper bound on the occupation measure.** For an irreducible Markov chain `X` on a countable
space under a probability measure, with invariant probability measure `π`, any initial law and a
stopping time `τ`, the occupation measure before `τ` is at most `(E[τ] + H) • π`, for `H` the
largest mean hitting time of the chain. -/
theorem occupationMeasure_le_smul [Countable α] [IsProbabilityMeasure μ] (h : IsMarkovChain ℱ X κ μ)
    (hτ : IsStoppingTime ℱ τ) (hπ : κ.Invariant π) :
    μ.occupationMeasure X τ ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ + κ.maxMeanHittingTime) • π := by
  refine Measure.le_iff_singleton.2 fun x ↦ (h.occupationMeasure_singleton_le_mul hτ hπ x).trans ?_
  rw [smul_apply, smul_eq_mul, mul_comm]
  gcongr
  exact iSup_le (meanHittingTime_singleton_le_maxMeanHittingTime x)

end TauCeti.Probability.IsMarkovChain
