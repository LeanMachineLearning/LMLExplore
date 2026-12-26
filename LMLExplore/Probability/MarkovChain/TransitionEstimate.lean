/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Kernel.Dobrushin
public import LMLExplore.Probability.Process.Filtration
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
public import TauCeti.Probability.Process.MarkovChain
import LMLExplore.Combinatorics.Enumerative.SuccessorArray
import LMLExplore.Probability.MarkovChain.BlockAverage
import TauCeti.Probability.Process.SuccessorArray

/-!
# Estimating the transition probabilities of a Markov chain

Under a uniformly ergodic Markov chain with transition kernel `κ` and invariant law `π`, the
frequency of the transition `(a, b)` among the first `n` transitions of the chain converges almost
surely to `π {a} * κ a {b}`, from any initial law. On a finite space, Laplace's rule of succession
estimates `κ a {b}` from the first `n` transitions by
`(N (a, b) + 1) / ∑ c, (N (a, c) + 1)`, where `N (a, c)` counts the transitions from `a` to `c`. The
estimates are positive and sum to one over `b`, and they are strongly consistent when `π` charges
every state.

## Main definitions

* `ProbabilityTheory.laplaceTransition n x a b`: Laplace's estimate of the probability of the
  transition from `a` to `b`, from the first `n` transitions of the sequence `x`.

## Main statements

* `ProbabilityTheory.Kernel.IsUniformlyErgodic.ae_tendsto_visitCount_transition_div`: the
  frequencies of the transitions.
* `ProbabilityTheory.ae_tendsto_laplaceTransition`: the strong consistency of Laplace's estimates.
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.Probability
open Finset (range)

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Frequencies of the transitions of a uniformly ergodic Markov chain.** From any initial law,
the frequency of the transition `(a, b)` among the first `n` transitions converges almost surely to
`π {a} * κ a {b}`, where `π` is the invariant law. -/
theorem Kernel.IsUniformlyErgodic.ae_tendsto_visitCount_transition_div {κ : Kernel α α}
    [IsMarkovKernel κ] (hκ : κ.IsUniformlyErgodic) {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (ν : Measure α) [IsProbabilityMeasure ν] (a b : α) :
    ∀ᵐ x ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ (x k, x (k + 1))) (a, b) n : ℝ) / n) atTop
        (𝓝 (π.real {a} * (κ a).real {b})) := by
  classical
  have hs : MeasurableSet ({![a, b]} : Set (Fin 2 → α)) := measurableSet_singleton _
  have h := (isMarkovChain_markovChainLaw ν κ).ae_tendsto_average_block hκ hπ 0 one_ne_zero
    (F := ({![a, b]} : Set (Fin 2 → α)).indicator 1) (measurable_one.indicator hs)
    ⟨1, fun w ↦ by by_cases hw : w ∈ ({![a, b]} : Set (Fin 2 → α)) <;> simp [hw]⟩
  have hlim : ∫ w, ({![a, b]} : Set (Fin 2 → α)).indicator (1 : (Fin 2 → α) → ℝ) (fun i ↦ w i)
      ∂markovChainLaw π κ = π.real {a} * (κ a).real {b} := by
    have hm := markovChainLaw_map_prefix_apply_singleton π κ 1 ![a, b]
    rw [← integral_map (φ := fun (w : ℕ → α) (i : Fin 2) ↦ w i)
      (Measurable.of_eval fun i ↦ measurable_pi_apply _).aemeasurable
      (measurable_one.indicator hs).aestronglyMeasurable, integral_indicator_one hs,
      measureReal_def, hm]
    simp [measureReal_def]
  rw [hlim] at h
  filter_upwards [h] with x hx
  refine hx.congr fun n ↦ ?_
  have hiff (k : ℕ) : (fun i : Fin 2 ↦ x (0 + 1 * k + i)) ∈ ({![a, b]} : Set (Fin 2 → α)) ↔
      (x k, x (k + 1)) = (a, b) := by
    simp [funext_iff, Fin.forall_fin_two]
  simp_rw [visitCount_eq_sum, Set.indicator_apply, hiff, Pi.one_apply]
  push_cast
  ring

variable [Fintype α]

/-- **Laplace's estimate of a transition probability**: with `N (a, c)` the number of transitions
from `a` to `c` among the first `n` transitions `(x k, x (k + 1))`, `k < n`, of a sequence, the
estimate `(N (a, b) + 1) / ∑ c, (N (a, c) + 1)` of the probability of the transition from `a` to
`b`. -/
noncomputable def laplaceTransition (n : ℕ) (x : ℕ → α) (a b : α) : ℝ :=
  (visitCount (fun k ↦ (x k, x (k + 1))) (a, b) n + 1) /
    ∑ c, ((visitCount (fun k ↦ (x k, x (k + 1))) (a, c) n : ℝ) + 1)

section Basic

omit [MeasurableSpace α] [MeasurableSingletonClass α]

lemma laplaceTransition_def (n : ℕ) (x : ℕ → α) (a b : α) :
    laplaceTransition n x a b = (visitCount (fun k ↦ (x k, x (k + 1))) (a, b) n + 1) /
      ∑ c, ((visitCount (fun k ↦ (x k, x (k + 1))) (a, c) n : ℝ) + 1) := (rfl)

/-- With no transition seen, Laplace's estimates are uniform. -/
@[simp]
lemma laplaceTransition_zero (x : ℕ → α) (a b : α) :
    laplaceTransition 0 x a b = (Fintype.card α : ℝ)⁻¹ := by
  simp [laplaceTransition_def]

private lemma sum_visitCount_add_one_pos (n : ℕ) (x : ℕ → α) (a : α) :
    0 < ∑ c, ((visitCount (fun k ↦ (x k, x (k + 1))) (a, c) n : ℝ) + 1) :=
  Finset.sum_pos (fun _ _ ↦ by positivity) ⟨a, Finset.mem_univ a⟩

/-- Laplace's estimates are positive. -/
lemma laplaceTransition_pos (n : ℕ) (x : ℕ → α) (a b : α) : 0 < laplaceTransition n x a b :=
  div_pos (by positivity) (sum_visitCount_add_one_pos n x a)

/-- Laplace's estimates of the probabilities of the transitions from `a` sum to one. -/
lemma sum_laplaceTransition (n : ℕ) (x : ℕ → α) (a : α) : ∑ b, laplaceTransition n x a b = 1 := by
  simp_rw [laplaceTransition_def, ← Finset.sum_div]
  exact div_self (sum_visitCount_add_one_pos n x a).ne'

end Basic

/-- Laplace's estimates from the first `n` transitions are known once the first `n + 1` terms of
the sequence are. -/
lemma measurable_laplaceTransition (n : ℕ) (a b : α) :
    Measurable[Filtration.piLT (X := fun _ : ℕ ↦ α) (n + 1)] fun x ↦ laplaceTransition n x a b := by
  refine Filtration.measurable_piLT_of_dependsOn_of_countable fun x y hxy ↦ ?_
  have h (c : α) : visitCount (fun k ↦ (x k, x (k + 1))) (a, c) n =
      visitCount (fun k ↦ (y k, y (k + 1))) (a, c) n :=
    visitCount_congr fun k hk ↦ by
      rw [hxy k (Set.mem_Iio.2 (by lia)), hxy (k + 1) (Set.mem_Iio.2 (by lia))]
  simp only [laplaceTransition_def, h]

/-- **Laplace's estimates are strongly consistent.** For a uniformly ergodic Markov chain on a
finite space whose invariant law `π` charges every state, from any initial law, they converge almost
surely to the transition probabilities. -/
theorem ae_tendsto_laplaceTransition {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ : κ.IsUniformlyErgodic) {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hπ0 : ∀ a, π {a} ≠ 0) (ν : Measure α) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ a b,
      Tendsto (fun n ↦ laplaceTransition n x a b) atTop (𝓝 ((κ a).real {b})) := by
  filter_upwards [ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦
    hκ.ae_tendsto_visitCount_transition_div hπ ν a b] with x hx a b
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ha : π.real {a} ≠ 0 := by simp [measureReal_def, ENNReal.toReal_eq_zero_iff, hπ0 a]
  -- divide the numerator and the denominator by `n`
  have h2 := ((hx a b).add h1).div (tendsto_finsetSum Finset.univ fun c _ ↦ (hx a c).add h1)
    (by simp [← Finset.mul_sum, ha])
  have hsum : ∑ c, (π.real {a} * (κ a).real {c} + 0) = π.real {a} := by simp [← Finset.mul_sum]
  rw [hsum, add_zero, mul_div_cancel_left₀ _ ha] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [laplaceTransition_def, Pi.div_apply]
  simp_rw [← add_div, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 hn) _ _

end ProbabilityTheory
