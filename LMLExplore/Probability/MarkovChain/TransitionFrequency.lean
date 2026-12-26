/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Occupation
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.MarkovChain.RecurrentClass
import LMLExplore.Probability.StochasticApproximation.RobbinsMonro

/-!
# Frequencies of the states and of the transitions of a Markov chain

Let `X` be the coordinate process on path space `ℕ → α` under the law `markovChainLaw ν κ` of the
Markov chain with initial law `ν` and transition kernel `κ` on a countable space `α`. The chain can
have several closed communicating classes, transient states, and any period.

From any initial law, almost surely, if the set of the states visited infinitely often carries an
invariant probability measure `π`, then the frequency of a state `b` among `X 0, …, X (n - 1)`
converges to `π {b}`, and the frequency of a transition `(b, a)` among the pairs
`(X 0, X 1), …, (X (n - 1), X n)` converges to `π {b} * κ b {a}`, its mass under the law `π ⊗ₘ κ` of
two consecutive states of the stationary chain. There are two main cases.
* On a finite space, such a measure `π` almost surely exists. It depends on the path: the states
  visited infinitely often form a closed communicating class, and `π` is its invariant law.
* If every state reaches every other state and `κ` has an invariant probability measure `π`, all
  the states are almost surely visited infinitely often, and the limits do not depend on the path.

## Main statements

In the namespace `ProbabilityTheory.Kernel`:

* `ae_forall_invariant_tendsto_visitCount_div`: the frequencies of the states.
* `ae_forall_invariant_tendsto_visitCount_transition_div`: the frequencies of the transitions.
* `ae_exists_invariant_tendsto_visitCount_transition_div`: the frequencies of the transitions of a
  chain on a finite space.
* `Invariant.ae_tendsto_visitCount_div`, `Invariant.ae_tendsto_visitCount_transition_div`: the
  frequencies when every state reaches every other state.

## Implementation notes

The first statement is Tau Ceti's `MeasureTheory.Measure.ae_tendsto_visitCount_div_markovChainLaw`,
which does not mention the invariant law, with Kac's formula. For the second one, given the past,
the indicator of the transition `(b, a)` at time `k` has the mean `𝟙{X k = b} * κ b {a}`
(`TauCeti.Probability.IsMarkovChain.condExp_pair_succ`), and the averages of the differences
converge to `0` by the strong law of large numbers for martingale differences.

The statement on finite spaces, with a different proof, is adapted from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/TransitionFrequency.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.Probability
open Finset (range)
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ]

/-- **Frequencies of the states of a Markov chain on a countable space.** For every initial measure,
almost surely, if an invariant probability measure `π` is carried by the set of the states that the
path visits infinitely often, then the frequency of every state `b` among the first `n` states
converges to `π {b}`. -/
theorem ae_forall_invariant_tendsto_visitCount_div [Countable α] (κ : Kernel α α)
    [IsMarkovKernel κ] (ν : Measure α) :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ (π : Measure α) [IsProbabilityMeasure π], κ.Invariant π →
      π {y | {k | x k = y}.Infinite}ᶜ = 0 → ∀ b,
        Tendsto (fun n : ℕ ↦ (visitCount x b n : ℝ) / n) atTop (𝓝 (π.real {b})) := by
  filter_upwards [ae_all_iff.2 (Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ),
    κ.ae_forall_isRecurrent_setOf_infinite_eq ν] with x hx hrec π _ hπ hπx b
  -- `π` charges a state `y` visited infinitely often, and the states visited infinitely often are
  -- those of the class of `y`
  obtain ⟨y, hy, hπy⟩ : ∃ y ∈ {y | {k | x k = y}.Infinite}, π {y} ≠ 0 := by
    have h1 := (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).1 hπx
    simpa only [not_forall, exists_prop] using
      (measure_null_iff_singleton (Set.to_countable _)).not.1 (h1 ▸ one_ne_zero)
  have hyrec := (hπ.isPositiveRecurrent_of_apply_singleton_pos (pos_iff_ne_zero.2 hπy)).isRecurrent
  obtain ⟨m, rfl⟩ := hy.nonempty
  have hclass := hrec m hyrec
  rw [hclass] at hπx
  have hhit : hittingAfter (fun n (x : ℕ → α) ↦ x n) {b} 0 x ≠ ⊤ ↔ ∃ n, x n = b := by
    simp [hittingAfter_eq_top_iff]
  -- the limit given by Tau Ceti's theorem is `π {b}`
  have hlim : (if hittingAfter (fun n (x : ℕ → α) ↦ x n) {b} 0 x ≠ ⊤ then
      (κ.meanReturnTime b)⁻¹.toReal else 0) = π.real {b} := by
    by_cases hb : b ∈ κ.communicatingClass (x m)
    · have hbinf : {k | x k = b}.Infinite := by rwa [← hclass] at hb
      rw [ite_eq_left (hhit.2 hbinf.nonempty), measureReal_def,
        hπ.apply_singleton_eq_inv_meanReturnTime_of_mem hπx hb]
    · have hb0 : π {b} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hb) hπx
      rw [measureReal_def, hb0, ENNReal.toReal_zero, ite_eq_right_iff, hhit]
      rintro ⟨n, rfl⟩
      -- a recurrent state of the path is visited infinitely often
      have htrans : κ.IsTransient (x n) := isTransient_iff.2 fun hn ↦ hb <| by
        rw [← hclass, hrec n hn]
        simp
      simp [htrans.meanReturnTime_eq_top]
  exact (tendsto_visitCount_shift_iterate_div_iff x b 1 _).1 (hlim ▸ hx b)

section MartingaleDifference

variable [DecidableEq α]

omit [MeasurableSingletonClass α] in
private lemma norm_ite_mul_ite_sub_le_one (b a y z : α) :
    ‖(if y = b then (1 : ℝ) else 0) * ((if z = a then 1 else 0) - (κ b).real {a})‖ ≤ 1 := by
  have h1 := measureReal_le_one (μ := κ b) (s := {a})
  have h0 := measureReal_nonneg (μ := κ b) (s := {a})
  rw [Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

private lemma measurable_eval_ite (n : ℕ) (b : α) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) n]
      fun x : ℕ → α ↦ if x n = b then (1 : ℝ) else 0 :=
  (Measurable.ite (measurableSet_singleton b) measurable_const measurable_const).comp
    (Filtration.adapted_piLE n)

omit [IsMarkovKernel κ] in
private lemma measurable_transition_sub (n : ℕ) (b a : α) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) (n + 1)] fun x : ℕ → α ↦
      (if x n = b then (1 : ℝ) else 0) * ((if x (n + 1) = a then 1 else 0) - (κ b).real {a}) :=
  ((measurable_eval_ite n b).mono (Filtration.piLE.mono n.le_succ) le_rfl).mul
    ((measurable_eval_ite (n + 1) a).sub_const _)

/-- The random variables `𝟙{X n = b} (𝟙{X (n + 1) = a} - κ b {a})` of a Markov chain are martingale
differences: given the past, the indicator of `X (n + 1) = a` has mean `κ (X n) {a}`. -/
private lemma condExp_transition_sub (ν : Measure α) [IsFiniteMeasure ν] (n : ℕ) (b a : α) :
    (markovChainLaw ν κ)[fun x : ℕ → α ↦ (if x n = b then (1 : ℝ) else 0) *
      ((if x (n + 1) = a then 1 else 0) - (κ b).real {a}) | Filtration.piLE n]
      =ᵐ[markovChainLaw ν κ] 0 := by
  have hF : Measurable (Function.uncurry fun y z : α ↦ (if y = b then (1 : ℝ) else 0) *
      ((if z = a then 1 else 0) - (κ b).real {a})) :=
    (Measurable.ite (measurable_fst (measurableSet_singleton b)) measurable_const
      measurable_const).mul ((Measurable.ite (measurable_snd (measurableSet_singleton a))
        measurable_const measurable_const).sub_const _)
  filter_upwards [(isMarkovChain_markovChainLaw ν κ).condExp_pair_succ n hF
    ⟨1, norm_ite_mul_ite_sub_le_one b a⟩] with x hx
  have ha : (fun z ↦ if z = a then (1 : ℝ) else 0) = ({a} : Set α).indicator fun _ ↦ 1 := by
    ext z
    simp [Set.indicator_apply]
  have hint : Integrable (fun z ↦ if z = a then (1 : ℝ) else 0) (κ (x n)) := by
    rw [ha]
    exact (integrable_const 1).indicator (measurableSet_singleton a)
  rw [hx, integral_const_mul, integral_sub hint (integrable_const _), ha,
    integral_indicator_const _ (measurableSet_singleton a)]
  by_cases hb : x n = b <;> simp [hb]

/-- The averages of the martingale differences `𝟙{X k = b} (𝟙{X (k + 1) = a} - κ b {a})` of the
transitions of a Markov chain from `b` to `a` converge almost surely to `0`. -/
private lemma ae_tendsto_average_transition_sub {ν : Measure α} [IsFiniteMeasure ν] (b a : α) :
    ∀ᵐ x ∂markovChainLaw ν κ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n,
      (if x k = b then (1 : ℝ) else 0) * ((if x (k + 1) = a then 1 else 0) - (κ b).real {a}))
      atTop (𝓝 0) := by
  -- the strong law of large numbers for the bounded martingale differences `Y (n + 1)`
  refine LMLExplore.strong_law_ae_of_condExp_eq (ℱ := Filtration.piLE) (A := 1)
    (Y := fun n x ↦ (if x (n - 1) = b then (1 : ℝ) else 0) *
      ((if x n = a then 1 else 0) - (κ b).real {a}))
    (fun n ↦ measurable_transition_sub n b a) (fun n ↦ condExp_transition_sub ν n b a) fun n ↦ ?_
  refine (condLExp_mono (ae_of_all _ fun x ↦ ?_)).trans
    (condLExp_const (Filtration.piLE.le n) _ 1).le.eventuallyLE
  rw [sub_zero, add_tsub_cancel_right]
  refine pow_le_one₀ zero_le ((eNorm_le_iff_norm_le.2 ?_).trans_eq (eNorm_one (G := ℝ)))
  rw [norm_one]
  exact norm_ite_mul_ite_sub_le_one ..

end MartingaleDifference

/-- **Frequencies of the transitions of a Markov chain on a countable space.** For every finite
initial measure, almost surely, if an invariant probability measure `π` is carried by the set of the
states that the path visits infinitely often, then the frequency of every transition `p = (b, a)`
among the first `n` transitions converges to its mass `π {b} * κ b {a}` under `π ⊗ₘ κ`. -/
theorem ae_forall_invariant_tendsto_visitCount_transition_div [Countable α] (κ : Kernel α α)
    [IsMarkovKernel κ] (ν : Measure α) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ (π : Measure α) [IsProbabilityMeasure π], κ.Invariant π →
      π {y | {k | x k = y}.Infinite}ᶜ = 0 → ∀ p : α × α,
        Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n) atTop
          (𝓝 ((π ⊗ₘ κ).real {p})) := by
  classical
  -- the averages of the martingale differences `𝟙{X k = b} (𝟙{X (k + 1) = a} - κ b {a})` vanish
  filter_upwards [κ.ae_forall_invariant_tendsto_visitCount_div ν,
    ae_all_iff.2 fun b ↦ ae_all_iff.2 (ae_tendsto_average_transition_sub b)]
    with x hx hY π _ hπ hπx ⟨b, a⟩
  have h := (hY b a).add ((hx π hπ hπx b).mul_const ((κ b).real {a}))
  rw [zero_add] at h
  have hlim : (π ⊗ₘ κ).real {(b, a)} = π.real {b} * (κ b).real {a} := by
    rw [← Set.singleton_prod_singleton, measureReal_def,
      Measure.compProd_apply_prod (measurableSet_singleton b) (measurableSet_singleton a),
      lintegral_singleton, ENNReal.toReal_mul, mul_comm, measureReal_def, measureReal_def]
  rw [hlim]
  refine h.congr fun n ↦ ?_
  have hpair (k : ℕ) : (if (x k, x (k + 1)) = (b, a) then (1 : ℝ) else 0) =
      (if x k = b then 1 else 0) * if x (k + 1) = a then 1 else 0 := by
    by_cases h1 : x k = b <;> by_cases h2 : x (k + 1) = a <;> simp [h1, h2]
  simp_rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
  push_cast
  simp_rw [hpair, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, smul_eq_mul]
  ring

/-- **Frequencies of the transitions of a finite Markov chain**, with any communicating classes. For
a chain on a finite space and any finite initial measure, almost surely, the set of the states that
the path visits infinitely often carries an invariant probability measure `π` such that the
frequency of every transition `(b, a)` among the first `n` transitions converges to its mass
`π {b} * κ b {a}` under `π ⊗ₘ κ`. This set is almost surely a closed communicating class
(`ProbabilityTheory.Kernel.ae_exists_isClosedSet_setOf_infinite_eq`), which carries no other
invariant probability measure
(`ProbabilityTheory.Kernel.IsPositiveRecurrent.existsUnique_invariant_communicatingClass`). -/
theorem ae_exists_invariant_tendsto_visitCount_transition_div [Finite α] (κ : Kernel α α)
    [IsMarkovKernel κ] (ν : Measure α) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂markovChainLaw ν κ, ∃ π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π ∧
      π {y | {k | x k = y}.Infinite}ᶜ = 0 ∧ ∀ p : α × α,
        Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n) atTop
          (𝓝 ((π ⊗ₘ κ).real {p})) := by
  filter_upwards [κ.ae_forall_invariant_tendsto_visitCount_transition_div ν,
    κ.ae_exists_isClosedSet_setOf_infinite_eq ν] with x hx ⟨z, hz, hxz⟩
  obtain ⟨π, ⟨hprob, hπ, hπz⟩, -⟩ := (isPositiveRecurrent_of_finite_communicatingClass
    (Set.toFinite _) hz).existsUnique_invariant_communicatingClass
  rw [← hxz] at hπz
  exact ⟨π, hprob, hπ, hπz, hx π hπ hπz⟩

section Irreducible

variable [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]

/-- An invariant probability measure of an irreducible chain is carried by the set of the states
visited infinitely often: almost surely, these are all the states. -/
private lemma Invariant.ae_compl_setOf_infinite_eq_zero (hπ : κ.Invariant π) (ν : Measure α) :
    ∀ᵐ x ∂markovChainLaw ν κ, π {y | {k | x k = y}.Infinite}ᶜ = 0 := by
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure π
  filter_upwards [(hπ.isPositiveRecurrent z).isRecurrent.ae_forall_infinite_setOf_eq ν] with x hx
  simp [hx]

/-- **Frequencies of the states of an irreducible Markov chain.** If every state reaches every other
state and `π` is an invariant probability measure, then, from any initial measure, the frequency of
a state `b` among the first `n` states converges almost surely to `π {b}`. -/
theorem Invariant.ae_tendsto_visitCount_div (hπ : κ.Invariant π) (ν : Measure α) (b : α) :
    ∀ᵐ x ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount x b n : ℝ) / n) atTop (𝓝 (π.real {b})) := by
  have := countable_of_isIrreducible_count (κ := κ)
  filter_upwards [κ.ae_forall_invariant_tendsto_visitCount_div ν,
    hπ.ae_compl_setOf_infinite_eq_zero ν] with x hx hπx using hx π hπ hπx b

/-- **Frequencies of the transitions of an irreducible Markov chain.** If every state reaches every
other state and `π` is an invariant probability measure, then, from any finite initial measure, the
frequency of a transition `p = (b, a)` among the first `n` transitions converges almost surely to
its mass `π {b} * κ b {a}` under `π ⊗ₘ κ`. -/
theorem Invariant.ae_tendsto_visitCount_transition_div (hπ : κ.Invariant π) (ν : Measure α)
    [IsFiniteMeasure ν] (p : α × α) :
    ∀ᵐ x ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n) atTop
        (𝓝 ((π ⊗ₘ κ).real {p})) := by
  have := countable_of_isIrreducible_count (κ := κ)
  filter_upwards [κ.ae_forall_invariant_tendsto_visitCount_transition_div ν,
    hπ.ae_compl_setOf_infinite_eq_zero ν] with x hx hπx using hx π hπ hπx p

end Irreducible

end ProbabilityTheory.Kernel
