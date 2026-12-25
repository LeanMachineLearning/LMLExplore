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
import LMLExplore.Probability.Kernel.Matrix
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.MarkovChain.Poisson
import LMLExplore.Probability.MarkovChain.RecurrentClass
import LMLExplore.Probability.MarkovChain.TransitionFrequency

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
* the frequencies of the transitions `(x t, x (t + 1))`, `t < n`, converge almost surely to their
  masses under `κ.limitLaw x ⊗ₘ κ`;
* for every `ε > 0`, the probabilities that one of these frequencies is at a distance at least `ε`
  from its limit have a finite sum over `n`, for an initial probability measure. The limit is that
  of the path, and the time before the path enters its last class is not removed.

## Main definitions

* `ProbabilityTheory.Kernel.limitLaw`: the measure above, a measurable function of the path.

## Main statements

In the namespace `ProbabilityTheory.Kernel`:

* `Invariant.limitLaw_eq`: the invariant probability measure of the class in which a path ends.
* `ae_isProbabilityMeasure_limitLaw`, `ae_invariant_limitLaw`: on a finite space, `κ.limitLaw x` is
  almost surely an invariant probability measure.
* `tsum_measure_not_isRecurrent_ne_top`: on a finite space, the expected number of visits to the
  states that are not recurrent is finite.
* `ae_tendsto_visitCount_transition_div_limitLaw`,
  `tsum_measure_exists_le_abs_visitCount_div_sub_ne_top`: the frequencies of the transitions of a
  finite chain, and their deviations.

## Implementation notes

The deviations are those of an additive functional from the sum of a harmonic function
(`TauCeti.Probability.IsMarkovChain.tsum_measure_le_abs_average_sub_harmonic_ne_top`), which is
constant after the first visit to a recurrent state. The results on finite spaces are adapted from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/TransitionFrequency.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measure is chosen as the invariant law
of a closed class.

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
  have hinf (y : α) : MeasurableSet {x : ℕ → α | {k | x k = y}.Infinite} := by
    have h := MeasurableSet.measurableSet_limsup fun k ↦
      measurable_pi_apply (X := fun _ : ℕ ↦ α) k (measurableSet_singleton y)
    convert h using 1
    ext x
    rw [mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq, ← Nat.frequently_atTop_iff_infinite]
    simp
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [limitLaw_def, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  refine Measurable.tsum fun y ↦ Measurable.mul_const ?_ _
  exact Measurable.ite (hinf y) measurable_const measurable_const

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

/-! ### Finite spaces -/

section Finite

variable [Finite α] (κ) (ν : Measure α)

/-- The states that the path of a finite chain visits infinitely often form a class that carries an
invariant probability measure, which is `κ.limitLaw x`. -/
private lemma ae_isProbabilityMeasure_and_invariant_limitLaw :
    ∀ᵐ x ∂markovChainLaw ν κ, IsProbabilityMeasure (κ.limitLaw x) ∧
      κ.Invariant (κ.limitLaw x) := by
  filter_upwards [κ.ae_exists_isClosedSet_setOf_infinite_eq ν] with x ⟨z, hz, hxz⟩
  obtain ⟨π, ⟨hprob, hπ, hπz⟩, -⟩ := (isPositiveRecurrent_of_finite_communicatingClass
    (Set.toFinite _) hz).existsUnique_invariant_communicatingClass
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

/-- On a finite space, a Markov chain with a finite initial measure visits the states that are not
recurrent a finite expected number of times: the probabilities that `x n` is not recurrent have a
finite sum over `n`. -/
theorem tsum_measure_not_isRecurrent_ne_top [IsFiniteMeasure ν] :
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

/-- The deviations of the frequency of one transition. -/
private lemma tsum_measure_le_abs_visitCount_div_sub_ne_top [IsProbabilityMeasure ν] (p : α × α)
    {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ, markovChainLaw ν κ {x | ε ≤ |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n -
      (κ.limitLaw x ⊗ₘ κ).real {p}|} ≠ ∞ := by
  classical
  have := Fintype.ofFinite α
  set F : α → α → ℝ := fun y z ↦ if (y, z) = p then 1 else 0 with hF
  obtain ⟨h, -, -, hh, hFh, -⟩ :=
    exists_harmonic_measureReal_exists_le_abs_sum_sub_le.{_, 0} κ F
  have h1 := (isMarkovChain_markovChainLaw ν κ).tsum_measure_le_abs_average_sub_harmonic_ne_top
    hh (fun π _ hπ ↦ hFh π hπ) (half_pos hε)
  -- the number of visits to the states that are not recurrent has a finite mean
  set T : (ℕ → α) → ℝ≥0∞ := fun x ↦ ∑' t, {x : ℕ → α | ¬ κ.IsRecurrent (x t)}.indicator 1 x
  have hTm (t : ℕ) : MeasurableSet {x : ℕ → α | ¬ κ.IsRecurrent (x t)} :=
    measurable_pi_apply (X := fun _ : ℕ ↦ α) t (Set.toFinite {y | ¬ κ.IsRecurrent y}).measurableSet
  have hTmeas : Measurable T := Measurable.tsum fun t ↦ measurable_one.indicator (hTm t)
  have hT : ∫⁻ x, T x ∂markovChainLaw ν κ ≠ ∞ := by
    rw [lintegral_tsum fun t ↦ (measurable_one.indicator (hTm t)).aemeasurable]
    simpa only [lintegral_indicator_one (hTm _)] using κ.tsum_measure_not_isRecurrent_ne_top ν
  -- a bound on `h` and on the frequencies
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, |h y| ≤ B := (Set.finite_range fun y ↦ |h y|).bddAbove.imp
    fun B hB y ↦ hB ⟨y, rfl⟩
  have hB0 : 0 ≤ B := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure ν
    exact (abs_nonneg _).trans (hB y)
  have h2 : ∑' n : ℕ, markovChainLaw ν κ
      {x | (B + 1) * (T x).toReal / (ε / 2) + 1 ∈ Set.Ioi (n : ℝ)} ≠ ∞ := by
    have hint : Integrable (fun x ↦ (B + 1) * (T x).toReal / (ε / 2) + 1) (markovChainLaw ν κ) :=
      (((integrable_toReal_of_lintegral_ne_top hTmeas.aemeasurable hT).const_mul _).div_const _).add
        (integrable_const 1)
    have hprob : IsProbabilityMeasure (markovChainLaw ν κ) := inferInstance
    let _ : MeasureSpace (ℕ → α) := ⟨markovChainLaw ν κ⟩
    exact (tsum_prob_mem_Ioi_lt_top hint fun x ↦ by simp only [Pi.zero_apply]; positivity).ne
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun n ↦ (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [κ.ae_forall_isRecurrent_integral_limitLaw_eq ν,
    κ.ae_isProbabilityMeasure_limitLaw ν, κ.ae_invariant_limitLaw ν, ae_lt_top hTmeas hT]
    with x hx _ hπ hTx (hn : ε ≤ _)
  set f := (κ.limitLaw x ⊗ₘ κ).real {p} with hf
  -- `h` has the value `f` at the recurrent states of the path
  have hhf (t : ℕ) (ht : κ.IsRecurrent (x t)) : h (x t) = f := by
    have h3 := Measure.integral_compProd (μ := κ.limitLaw x) (κ := κ)
      (f := fun q : α × α ↦ F q.1 q.2) .of_finite
    rw [← hx h hh t ht, ← hFh _ hπ, ← h3]
    calc ∫ q, F q.1 q.2 ∂κ.limitLaw x ⊗ₘ κ
    _ = ∫ q, ({p} : Set (α × α)).indicator 1 q ∂κ.limitLaw x ⊗ₘ κ := by
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      by_cases hq : q = p <;> simp [hF, hq]
    _ = f := integral_indicator_one (measurableSet_singleton p)
  have hsum : |∑ t ∈ range n, (h (x t) - f)| ≤ (B + 1) * (T x).toReal := by
    have h3 : ∑ t ∈ range n, {x : ℕ → α | ¬ κ.IsRecurrent (x t)}.indicator (1 : (ℕ → α) → ℝ) x ≤
        (T x).toReal := by
      refine (ENNReal.ofReal_le_iff_le_toReal hTx.ne).1 (le_trans (le_of_eq ?_)
        (sum_le_tsum (range n)))
      rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦
        Set.indicator_nonneg (fun _ _ ↦ by simp) _]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : κ.IsRecurrent (x t) <;> simp [ht]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun t _ ↦ ?_)
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    by_cases ht : κ.IsRecurrent (x t)
    · simp [hhf t ht, ht]
    · have hf0 : 0 ≤ f := measureReal_nonneg
      have hf1 : f ≤ 1 := measureReal_le_one
      have h4 := abs_sub (h (x t)) f
      simp only [Set.mem_ofPred_eq, ht, not_false_eq_true, Set.indicator_of_mem, Pi.one_apply,
        mul_one]
      rw [abs_of_nonneg hf0] at h4
      linarith [hB (x t)]
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioi, not_or, not_le, not_lt] at hcon
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hcon.2
  have hcount : (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) =
      ∑ t ∈ range n, F (x t) (x (t + 1)) := by
    rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
    push_cast
    rfl
  have hdecomp : (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n - f =
      (n : ℝ)⁻¹ * ∑ t ∈ range n, (F (x t) (x (t + 1)) - h (x t)) +
        (n : ℝ)⁻¹ * ∑ t ∈ range n, (h (x t) - f) := by
    rw [hcount, ← mul_add, ← Finset.sum_add_distrib]
    simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  have h4 : |(n : ℝ)⁻¹ * ∑ t ∈ range n, (h (x t) - f)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hn0]
    have h5 := (div_le_iff₀ (half_pos hε)).1 (le_sub_iff_add_le.2 hcon.2)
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
