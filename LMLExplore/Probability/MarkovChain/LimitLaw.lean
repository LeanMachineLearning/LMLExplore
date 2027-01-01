/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Classification
public import TauCeti.Probability.MarkovChain.Occupation
import LMLExplore.Combinatorics.Enumerative.SuccessorArray
import LMLExplore.Data.Fintype.Lattice
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli
import LMLExplore.Probability.Kernel.Composition.IntegralCompProd
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.Probability.Kernel.Matrix
import LMLExplore.Probability.Kernel.Reachability
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.MarkovChain.Poisson
import LMLExplore.Probability.MarkovChain.RecurrentClass
import LMLExplore.Probability.MarkovChain.TransitionFrequency
import LMLExplore.Probability.Process.Visits

/-!
# The invariant law of the class in which the path of a Markov chain ends

Let `κ` be a Markov kernel on a countable space, and `x : ℕ → α` a sequence of states. The measure
`κ.limitLaw x` gives the mass `(κ.meanReturnTime y)⁻¹` to every state `y` that `x` visits infinitely
often, and the mass `0` to the others. If these states form one communicating class that carries an
invariant probability measure `π`, then `κ.limitLaw x = π`, by Kac's formula.

On a finite space this happens for almost every path of a chain with transition kernel `κ`, for any
initial measure, any communicating classes and any period. So `κ.limitLaw x` is then an invariant
probability measure, and the limit of the frequencies of the states of the path. It is random when
the chain has several closed classes. For a chain on a finite space, this file proves that
* the frequencies of the states `x t` and of the transitions `(x t, x (t + 1))`, `t < n`, converge
  almost surely to their masses under `κ.limitLaw x` and `κ.limitLaw x ⊗ₘ κ`;
* for every `ε > 0`, the probabilities that the frequency of one of the transitions is at a distance
  at least `ε` from its limit have a finite sum over `n`, for an initial probability measure. The
  limit is that of the path, and the time before the path enters its last class is not removed.

## Main definitions

* `ProbabilityTheory.Kernel.limitLaw`: the measure above, a measurable function of the path.

## Main statements

In the namespace `ProbabilityTheory.Kernel`:

* `Invariant.limitLaw_eq`: the invariant probability measure of the class in which a path ends.
* `Invariant.ae_limitLaw_eq`: for an irreducible kernel with an invariant probability measure `π`,
  `κ.limitLaw x = π` for almost every path.
* `Invariant.exists_integral_abs_visitCount_transition_sub_le`: for an irreducible kernel on a
  finite space, the numbers of the transitions among the first `n` are in mean at a distance at most
  `C * √n` from `n` times their masses under `π ⊗ₘ κ`, for a `C` that does not depend on the initial
  law. `Invariant.exists_integrable_and_integral_sum_abs_visitCount_transition_sub_le`: the sum of
  these distances over the transitions is integrable, with a mean of the same order.
* `ae_isProbabilityMeasure_limitLaw`, `ae_invariant_limitLaw`: on a finite space, `κ.limitLaw x` is
  almost surely an invariant probability measure.
* `ae_tendsto_visitCount_div_limitLaw`: the frequencies of the states of a finite chain.
* `ae_tendsto_visitCount_transition_div_limitLaw`,
  `tsum_measure_exists_le_abs_visitCount_div_sub_ne_top`: the frequencies of the transitions of a
  finite chain, and their deviations.
* `exists_ne_zero_forall_le_limitLaw_compProd_singleton`,
  `ae_forall_isRecurrent_limitLaw_compProd_singleton_ne_zero`: on a finite space, the positive
  limits of these frequencies have a positive lower bound that does not depend on the path, and
  almost surely the limit is positive for every transition of the path after a recurrent state.

## Implementation notes

The deviations are those of an additive functional from the sum of a harmonic function
(`TauCeti.Probability.IsMarkovChain.tsum_measure_le_abs_average_sub_harmonic_ne_top`), which is
constant after the first visit to a recurrent state. The results on finite spaces are adapted from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/TransitionFrequency.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measure is chosen as the invariant law
of a closed class, and the two results on the positive masses of the transitions from
`EValuesResearch/Results/DependentNulls/MarkovLikelihood.lean` in the same repository, at the same
commit.

## References

* [J. R. Norris, *Markov Chains*, 1997][Nor97], Sections 1.5, 1.7 and 1.10
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.Probability
open Finset (range)
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsMarkovKernel κ]
  {π : Measure α} {x : ℕ → α} {y z : α}

/-- **The invariant law of the class in which a path ends.** It gives the mass
`(κ.meanReturnTime y)⁻¹` to each state `y` that the sequence `x` visits infinitely often, and the
mass `0` to the other states. For almost every path of a chain with transition kernel `κ` on a
finite space, it is the invariant probability measure of the closed class in which the path ends
(`ProbabilityTheory.Kernel.Invariant.limitLaw_eq`). -/
noncomputable def limitLaw (κ : Kernel α α) [IsMarkovKernel κ] (x : ℕ → α) : Measure α :=
  Measure.sum fun y ↦
    {y | {k | x k = y}.Infinite}.indicator (fun y ↦ (κ.meanReturnTime y)⁻¹) y • Measure.dirac y

/-- Unfolding lemma for `limitLaw`. -/
lemma limitLaw_def (κ : Kernel α α) [IsMarkovKernel κ] (x : ℕ → α) :
    κ.limitLaw x = Measure.sum fun y ↦
      {y | {k | x k = y}.Infinite}.indicator (fun y ↦ (κ.meanReturnTime y)⁻¹) y •
        Measure.dirac y := (rfl)

variable [MeasurableSingletonClass α]

/-- The mass of a state is the inverse of its mean return time if the sequence visits it infinitely
often, and `0` otherwise. -/
@[simp]
lemma limitLaw_apply_singleton (κ : Kernel α α) [IsMarkovKernel κ] (x : ℕ → α) (y : α) :
    κ.limitLaw x {y} =
      {y | {k | x k = y}.Infinite}.indicator (fun y ↦ (κ.meanReturnTime y)⁻¹) y := by
  classical
  rw [limitLaw_def, Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
  · simp
  · intro z hz
    simp [Measure.dirac_apply' z (measurableSet_singleton y), hz]

/-- `κ.limitLaw x` is carried by the set of the states that `x` visits infinitely often. -/
lemma limitLaw_compl_setOf_infinite [Countable α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x : ℕ → α) : κ.limitLaw x {y | {k | x k = y}.Infinite}ᶜ = 0 := by
  refine (measure_null_iff_singleton (Set.to_countable _)).2 fun y hy ↦ ?_
  rw [limitLaw_apply_singleton, Set.indicator_of_notMem hy]

/-- `κ.limitLaw x` is a measurable function of the sequence `x`, on a countable space. -/
@[fun_prop]
lemma measurable_limitLaw [Countable α] (κ : Kernel α α) [IsMarkovKernel κ] :
    Measurable κ.limitLaw := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [limitLaw_def, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  refine Measurable.tsum fun y ↦ Measurable.mul_const ?_ _
  exact Measurable.ite (measurableSet_setOf_infinite_setOf_eq (X := fun k (x : ℕ → α) ↦ x k)
    measurable_pi_apply (measurableSet_singleton y)) measurable_const measurable_const

/-- **The invariant law of the class in which a path ends.** If the states that the sequence `x`
visits infinitely often form a communicating class, which carries an invariant probability measure
`π`, then `κ.limitLaw x = π`. -/
theorem Invariant.limitLaw_eq [Countable α] [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hx : {y | {k | x k = y}.Infinite} = κ.communicatingClass z)
    (hπx : π {y | {k | x k = y}.Infinite}ᶜ = 0) : κ.limitLaw x = π := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [limitLaw_apply_singleton]
  by_cases hy : y ∈ {y | {k | x k = y}.Infinite}
  · rw [Set.indicator_of_mem hy,
      hπ.apply_singleton_eq_inv_meanReturnTime_of_mem (hx ▸ hπx) (hx ▸ hy)]
  · rw [Set.indicator_of_notMem hy, measure_mono_null (Set.singleton_subset_iff.2 hy) hπx]

/-! ### Irreducible chains -/

section Irreducible

variable [IsIrreducible Measure.count κ] [IsProbabilityMeasure π]

/-- **The limit law of an irreducible chain.** If every state reaches every other state and `π` is
an invariant probability measure, then `κ.limitLaw x = π` for almost every path `x` of a chain with
transition kernel `κ`, from any initial measure. The space is then countable. -/
theorem Invariant.ae_limitLaw_eq (hπ : κ.Invariant π) (ν : Measure α) :
    ∀ᵐ x ∂markovChainLaw ν κ, κ.limitLaw x = π := by
  have := countable_of_isIrreducible_count (κ := κ)
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure π
  filter_upwards [(hπ.isPositiveRecurrent z).isRecurrent.ae_forall_infinite_setOf_eq ν] with x hx
  exact hπ.limitLaw_eq (z := z) (by simp [hx]) (by simp [hx])

/-- **Mean deviations of the numbers of the transitions of an irreducible finite chain.** On a
finite space, if every state reaches every other state and `π` is an invariant probability measure,
there is a constant `C ≥ 0` such that, from any initial probability measure and for every transition
`p` and every `n`, the number of the transitions `p` among the first `n` is in mean at a distance at
most `C * √n` from `n * (π ⊗ₘ κ).real {p}`. -/
theorem Invariant.exists_integral_abs_visitCount_transition_sub_le [Finite α]
    (hπ : κ.Invariant π) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure α) [IsProbabilityMeasure ν] (p : α × α)
      (n : ℕ), ∫ x, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) - n * (π ⊗ₘ κ).real {p}|
        ∂markovChainLaw ν κ ≤ C * √n := by
  classical
  have h (p : α × α) : ∃ C : ℝ, ∀ (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ),
      ∫ x, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) - n * (π ⊗ₘ κ).real {p}|
        ∂markovChainLaw ν κ ≤ C * √n := by
    obtain ⟨h, C, hh, hFh, -, hle⟩ := exists_harmonic_integral_abs_sum_sub_le κ
      fun y z ↦ ({p} : Set (α × α)).indicator 1 (y, z)
    refine ⟨C, fun ν _ n ↦ (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_le
      (hle (isMarkovChain_markovChainLaw ν κ) n)⟩
    -- the harmonic function is constant, equal to its mean under `π`
    have hconst (y : α) : h y = (π ⊗ₘ κ).real {p} := by
      have hy (z : α) : h z = h y := κ.eq_of_integral_eq_of_mem_communicatingClass hh
        (by simp [isClosedSet_iff_forall_reaches_mem]) (by simp)
      rw [← Measure.integral_integral_indicator_one (measurableSet_singleton p), hFh π hπ]
      simp [hy]
    simp [hconst, cast_visitCount_eq_sum_indicator]
  choose C hC using h
  obtain ⟨B, hB⟩ := Finite.exists_le C
  refine ⟨max B 0, le_max_right _ _, fun ν _ p n ↦ (hC p ν n).trans ?_⟩
  gcongr
  exact (hB p).trans (le_max_left _ _)

/-- **Mean total deviation of the numbers of the transitions of an irreducible finite chain.** On a
finite space, if every state reaches every other state and `π` is an invariant probability measure,
there is a constant `C ≥ 0` such that, from any initial probability measure and for every `n`, the
sum over the transitions `p` of the distances from the number of the transitions `p` among the first
`n` to `n * (π ⊗ₘ κ).real {p}` is integrable, with mean at most `C * √n`. -/
theorem Invariant.exists_integrable_and_integral_sum_abs_visitCount_transition_sub_le [Fintype α]
    (hπ : κ.Invariant π) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ),
      Integrable (fun x ↦ ∑ p : α × α, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
        n * (π ⊗ₘ κ).real {p}|) (markovChainLaw ν κ) ∧
      ∫ x, ∑ p : α × α, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
        n * (π ⊗ₘ κ).real {p}| ∂markovChainLaw ν κ ≤ C * √n := by
  obtain ⟨C, hC0, hC⟩ := hπ.exists_integral_abs_visitCount_transition_sub_le
  refine ⟨Fintype.card (α × α) * C, by positivity, fun ν _ n ↦ ?_⟩
  have hint (p : α × α) : Integrable (fun x ↦ |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
      n * (π ⊗ₘ κ).real {p}|) (markovChainLaw ν κ) := by
    have hX (k : ℕ) : Measurable fun x : ℕ → α ↦ (x k, x (k + 1)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    have h := integrable_visitCount (μ := markovChainLaw ν κ) (n := n) (measurableSet_singleton p)
      fun k _ ↦ hX k
    exact (h.sub (integrable_const _)).abs
  refine ⟨integrable_finsetSum _ fun p _ ↦ hint p, ?_⟩
  rw [integral_finsetSum _ fun p _ ↦ hint p]
  refine (Finset.sum_le_sum fun p _ ↦ hC ν p n).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Irreducible

/-! ### Finite spaces -/

section Finite

variable [Finite α] (κ) (ν : Measure α)

/-- The states that the path of a finite chain visits infinitely often form a class that carries an
invariant probability measure, which is `κ.limitLaw x`. -/
private lemma ae_isProbabilityMeasure_and_invariant_limitLaw :
    ∀ᵐ x ∂markovChainLaw ν κ, IsProbabilityMeasure (κ.limitLaw x) ∧
      κ.Invariant (κ.limitLaw x) := by
  filter_upwards [κ.ae_exists_isClosedSet_setOf_infinite_eq ν] with x ⟨z, hz, hxz⟩
  obtain ⟨π, ⟨hprob, hπ, hπz⟩, -⟩ :=
    hz.existsUnique_invariant_probability_of_finite_communicatingClass (Set.toFinite _)
  rw [hπ.limitLaw_eq hxz (hxz ▸ hπz)]
  exact ⟨hprob, hπ⟩

/-- For almost every path of a chain on a finite space, with any initial measure, `κ.limitLaw x` is
a probability measure. -/
theorem ae_isProbabilityMeasure_limitLaw :
    ∀ᵐ x ∂markovChainLaw ν κ, IsProbabilityMeasure (κ.limitLaw x) :=
  (κ.ae_isProbabilityMeasure_and_invariant_limitLaw ν).mono fun _ h ↦ h.1

/-- For almost every path of a chain with transition kernel `κ` on a finite space, with any initial
measure, `κ.limitLaw x` is invariant for `κ`. -/
theorem ae_invariant_limitLaw : ∀ᵐ x ∂markovChainLaw ν κ, κ.Invariant (κ.limitLaw x) :=
  (κ.ae_isProbabilityMeasure_and_invariant_limitLaw ν).mono fun _ h ↦ h.2

/-- **Frequencies of the states of a finite Markov chain**, with any initial measure and any
communicating classes: almost surely, the frequency of every state `b` among the first `n` states of
the path `x` converges to its mass under `κ.limitLaw x`. -/
theorem ae_tendsto_visitCount_div_limitLaw :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ b,
      Tendsto (fun n : ℕ ↦ (visitCount x b n : ℝ) / n) atTop (𝓝 ((κ.limitLaw x).real {b})) := by
  filter_upwards [κ.ae_forall_invariant_tendsto_visitCount_div ν,
    κ.ae_isProbabilityMeasure_limitLaw ν, κ.ae_invariant_limitLaw ν] with x hx _ hπ
  exact hx _ hπ (κ.limitLaw_compl_setOf_infinite x)

/-- **Frequencies of the transitions of a finite Markov chain**, with any finite initial measure and
any communicating classes: almost surely, the frequency of every transition `p` among the first `n`
transitions of the path `x` converges to its mass under `κ.limitLaw x ⊗ₘ κ`. -/
theorem ae_tendsto_visitCount_transition_div_limitLaw [IsFiniteMeasure ν] :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ p : α × α,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n) atTop
        (𝓝 ((κ.limitLaw x ⊗ₘ κ).real {p})) := by
  filter_upwards [κ.ae_forall_invariant_tendsto_visitCount_transition_div ν,
    κ.ae_isProbabilityMeasure_limitLaw ν, κ.ae_invariant_limitLaw ν] with x hx _ hπ
  exact hx _ hπ (κ.limitLaw_compl_setOf_infinite x)

/-- On a finite space, the positive masses of the transitions under the measures
`κ.limitLaw x ⊗ₘ κ` are bounded from below, uniformly in the sequence `x`. -/
lemma exists_ne_zero_forall_le_limitLaw_compProd_singleton :
    ∃ q : ℝ≥0∞, q ≠ 0 ∧ ∀ (x : ℕ → α) (p : α × α), (κ.limitLaw x ⊗ₘ κ) {p} ≠ 0 →
      q ≤ (κ.limitLaw x ⊗ₘ κ) {p} := by
  obtain ⟨q, hq0, hq⟩ := Finite.exists_ne_forall_ne_le
    (fun p : α × α ↦ (κ.meanReturnTime p.1)⁻¹ * κ p.1 {p.2}) 0
  refine ⟨q, hq0, fun x p hp ↦ ?_⟩
  rw [Measure.compProd_apply_singleton, limitLaw_apply_singleton] at hp ⊢
  have hmem := Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hp)
  rw [Set.indicator_of_mem hmem] at hp ⊢
  exact hq p hp

/-- For almost every path `x` of a chain on a finite space, every transition of `x` after a
recurrent state has a positive mass under `κ.limitLaw x ⊗ₘ κ`. -/
theorem ae_forall_isRecurrent_limitLaw_compProd_singleton_ne_zero :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ n, κ.IsRecurrent (x n) → ∀ m ≥ n,
      (κ.limitLaw x ⊗ₘ κ) {(x m, x (m + 1))} ≠ 0 := by
  filter_upwards [κ.ae_forall_isRecurrent_setOf_infinite_eq ν, κ.ae_forall_reaches ν,
    Measure.ae_forall_singleton_ne_zero_markovChainLaw ν κ] with x hx hreach hstep n hn m hm
  have hmem : x m ∈ κ.communicatingClass (x n) :=
    isClosedSet_iff_forall_reaches_mem.1 hn.isClosedSet_communicatingClass _
      ((mem_communicatingClass_iff _ _).2 (.refl _)) _ (hreach n m hm)
  have hpos := ((mem_communicatingClass_iff _ _).1 hmem).isPositiveRecurrent_iff.1
    (hn.isPositiveRecurrent_of_finite_communicatingClass (Set.toFinite _))
  rw [Measure.compProd_apply_singleton, limitLaw_apply_singleton,
    Set.indicator_of_mem (by rwa [hx n hn])]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 ((isPositiveRecurrent_iff _ _).1 hpos).ne) (hstep m)

/-- For almost every path `x` of a chain on a finite space, the integral of a harmonic function `h`,
`κ h = h`, with respect to `κ.limitLaw x` is its value at every recurrent state of the path. The
null set does not depend on `h`. -/
theorem ae_forall_isRecurrent_integral_limitLaw_eq :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ h : α → ℝ, (∀ y, ∫ z, h z ∂κ y = h y) →
      ∀ n, κ.IsRecurrent (x n) → ∫ y, h y ∂κ.limitLaw x = h (x n) := by
  filter_upwards [κ.ae_forall_isRecurrent_setOf_infinite_eq ν, κ.ae_isProbabilityMeasure_limitLaw ν]
    with x hx _ h hh n hn
  have hae : ∀ᵐ y ∂κ.limitLaw x, h y = h (x n) := by
    have h0 : ∀ᵐ y ∂κ.limitLaw x, y ∈ {y | {k | x k = y}.Infinite} :=
      κ.limitLaw_compl_setOf_infinite x
    filter_upwards [h0] with y hy
    exact κ.eq_of_integral_eq_of_mem_communicatingClass hh hn.isClosedSet_communicatingClass
      (hx n hn ▸ hy)
  simp [integral_congr_ae hae]

omit [MeasurableSingletonClass α] [Finite α] in
/-- For a function `h` with the value `f` at the recurrent states of the sequence `x`, the sum of
`h (x t) - f` over `t < n` is bounded by the number of visits to the other states. -/
private lemma abs_sum_range_sub_le {h : α → ℝ} {f C : ℝ} (hC : ∀ y, |h y - f| ≤ C)
    (hf : ∀ t, κ.IsRecurrent (x t) → h (x t) = f) (hx : {t | ¬ κ.IsRecurrent (x t)}.Finite)
    (n : ℕ) :
    |∑ t ∈ range n, (h (x t) - f)| ≤ C * ({t | ¬ κ.IsRecurrent (x t)}.ncard : ℝ) := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (x 0))
  have hcard : ((range n).filter fun t ↦ ¬ κ.IsRecurrent (x t)).card ≤
      {t | ¬ κ.IsRecurrent (x t)}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun t ht ↦ (Finset.mem_filter.1 ht).2) hx
  rw [← Finset.sum_filter_of_ne (p := fun t ↦ ¬ κ.IsRecurrent (x t))
    fun t _ ht hrec ↦ ht (sub_eq_zero.2 (hf t hrec))]
  calc |∑ t ∈ range n with ¬ κ.IsRecurrent (x t), (h (x t) - f)|
  _ ≤ ∑ t ∈ range n with ¬ κ.IsRecurrent (x t), C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hC (x t))
  _ ≤ C * ({t | ¬ κ.IsRecurrent (x t)}.ncard : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr

/-- For every constant `C ≥ 0`, the probabilities that `n` is smaller than `C * N + 1`, for `N` the
number of visits to the states that are not recurrent, have a finite sum over `n`. -/
private lemma tsum_measure_lt_mul_ncard_add_one_ne_top [IsProbabilityMeasure ν] {C : ℝ}
    (hC : 0 ≤ C) :
    ∑' n : ℕ, markovChainLaw ν κ
      {x | (n : ℝ) < C * ({t | ¬ κ.IsRecurrent (x t)}.ncard : ℝ) + 1} ≠ ∞ := by
  have hprob : IsProbabilityMeasure (markovChainLaw ν κ) := inferInstance
  -- Mathlib states the summability of the tails for the measure of a `MeasureSpace`
  let _ : MeasureSpace (ℕ → α) := ⟨markovChainLaw ν κ⟩
  exact (tsum_prob_mem_Ioi_lt_top
    (((κ.integrable_ncard_setOf_not_isRecurrent ν).const_mul C).add (integrable_const 1))
      fun x ↦ by simp only [Pi.zero_apply, Pi.add_apply]; positivity).ne

/-- The deviations of the frequency of one transition. -/
private lemma tsum_measure_le_abs_visitCount_div_sub_ne_top [IsProbabilityMeasure ν] (p : α × α)
    {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ, markovChainLaw ν κ {x | ε ≤ |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n -
      (κ.limitLaw x ⊗ₘ κ).real {p}|} ≠ ∞ := by
  classical
  -- Step 1: the number of the transitions `p` is an additive functional, whose deviations from the
  -- sum of a harmonic function `h` are summable
  set F : α → α → ℝ := fun y z ↦ ({p} : Set (α × α)).indicator 1 (y, z) with hF
  obtain ⟨h, -, -, hh, hFh, -⟩ :=
    exists_harmonic_measureReal_exists_le_abs_sum_sub_le.{_, 0} κ F
  have h1 := (isMarkovChain_markovChainLaw ν κ).tsum_measure_le_abs_average_sub_harmonic_ne_top
    hh (fun π _ hπ ↦ hFh π hπ) (half_pos hε)
  obtain ⟨B, hB0, hB⟩ := (Set.finite_range fun y ↦ |h y|).bddAbove.exists_ge 0
  -- Step 2: `h` differs from the limit only at the states that are not recurrent, whose number of
  -- visits is integrable
  have h2 := κ.tsum_measure_lt_mul_ncard_add_one_ne_top ν (C := (B + 1) / (ε / 2)) (by positivity)
  refine ne_top_of_le_ne_top (tsum_measure_union_ne_top h1 h2)
    (tsum_le_tsum fun n ↦ measure_mono_ae ?_)
  filter_upwards [κ.ae_forall_isRecurrent_integral_limitLaw_eq ν,
    κ.ae_isProbabilityMeasure_limitLaw ν, κ.ae_invariant_limitLaw ν,
    ae_finite_setOfPred_mem (κ.tsum_measure_not_isRecurrent_ne_top ν)]
    with x hx _ hπ hfin (hn : ε ≤ _)
  set f := (κ.limitLaw x ⊗ₘ κ).real {p} with hf
  have hhf (t : ℕ) (ht : κ.IsRecurrent (x t)) : h (x t) = f := by
    rw [← hx h hh t ht, ← hFh _ hπ, hf,
      Measure.integral_integral_indicator_one (measurableSet_singleton p)]
  have hC (y : α) : |h y - f| ≤ B + 1 := by
    have hf1 : |f| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    exact (abs_sub _ _).trans (add_le_add (hB _ ⟨y, rfl⟩) hf1)
  have hsum := κ.abs_sum_range_sub_le hC hhf hfin n
  -- Step 3: one of the two parts of the deviation is at least `ε / 2`
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hcon
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hcon.2
  have hdecomp : (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n - f =
      (n : ℝ)⁻¹ * ∑ t ∈ range n, (F (x t) (x (t + 1)) - h (x t)) +
        (n : ℝ)⁻¹ * ∑ t ∈ range n, (h (x t) - f) := by
    have hcount : (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) =
        ∑ t ∈ range n, F (x t) (x (t + 1)) := by
      simp only [hF, cast_visitCount_eq_sum_indicator]
    rw [hcount, ← mul_add, ← Finset.sum_add_distrib]
    simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  have h4 : |(n : ℝ)⁻¹ * ∑ t ∈ range n, (h (x t) - f)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hn0]
    have h5 := le_sub_iff_add_le.2 hcon.2
    rw [div_mul_eq_mul_div, div_le_iff₀ (half_pos hε)] at h5
    linarith
  rw [hdecomp] at hn
  linarith [abs_add_le ((n : ℝ)⁻¹ * ∑ t ∈ range n, (F (x t) (x (t + 1)) - h (x t)))
    ((n : ℝ)⁻¹ * ∑ t ∈ range n, (h (x t) - f)), hcon.1]

/-- **Summable deviations of the frequencies of the transitions of a finite Markov chain**, with any
initial probability measure and any communicating classes. For every `ε > 0`, the probabilities that
the frequency of some transition among the first `n` transitions of the path `x` is at a distance at
least `ε` from its limit, the mass of the transition under `κ.limitLaw x ⊗ₘ κ`, have a finite sum
over `n`. -/
theorem tsum_measure_exists_le_abs_visitCount_div_sub_ne_top [IsProbabilityMeasure ν] {ε : ℝ}
    (hε : 0 < ε) :
    ∑' n : ℕ, markovChainLaw ν κ {x | ∃ p : α × α, ε ≤
      |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n - (κ.limitLaw x ⊗ₘ κ).real {p}|} ≠
        ∞ := by
  have := Fintype.ofFinite α
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun p (_ : p ∈ Finset.univ) ↦
    κ.tsum_measure_le_abs_visitCount_div_sub_ne_top ν p hε) ?_
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_le_tsum fun n ↦ ?_
  rw [Set.ofPred_exists]
  exact measure_iUnion_fintype_le _ _

end Finite

end ProbabilityTheory.Kernel
