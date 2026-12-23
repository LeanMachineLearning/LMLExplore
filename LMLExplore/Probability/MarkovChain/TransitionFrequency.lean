/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Occupation
import LMLExplore.Probability.StochasticApproximation.RobbinsMonro
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.Invariant

/-!
# Frequencies of the states and of the transitions of a Markov chain

Let `X` be the coordinate process on path space `ℕ → α` under the law `markovChainLaw ν κ` of the
Markov chain with initial law `ν` and transition kernel `κ` on a countable space `α`. If every state
reaches every other state and `κ` has an invariant probability measure `π`, then, from any
initial law, the frequency of a state `b` among `X 0, …, X (n - 1)` converges almost surely to
`π {b}`, and the frequency of a transition `(b, a)` among the pairs
`(X 0, X 1), …, (X (n - 1), X n)` converges almost surely to `π {b} * κ b {a}`, its mass under the
law `π ⊗ₘ κ` of two consecutive states of the stationary chain. The chain may be periodic.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_visitCount_div`: the frequencies of the states.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_visitCount_transition_div`: the frequencies of the
  transitions.

## Implementation notes

The first statement is Tau Ceti's `MeasureTheory.Measure.ae_tendsto_visitCount_div_markovChainLaw`,
which counts the visits at the times `1, …, n` and does not mention the invariant law, with Kac's
formula. For the second one, given the past, the indicator of the transition `(b, a)` at time `k`
has the mean `𝟙{X k = b} * κ b {a}`, and the averages of the differences converge to `0` by the
strong law of large numbers for martingale differences.
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.Probability
open Finset (range)
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {κ : Kernel α α} [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {π : Measure α}
  [IsProbabilityMeasure π]

/-- **Frequencies of the states of a Markov chain.** If every state reaches every other state and
`π` is an invariant probability measure, then, from any initial measure, the frequency of a state
`b` among the first `n` states converges almost surely to `π {b}`. -/
theorem Invariant.ae_tendsto_visitCount_div (hπ : κ.Invariant π) (ν : Measure α) (b : α) :
    ∀ᵐ x ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount x b n : ℝ) / n) atTop (𝓝 (π.real {b})) := by
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ b,
    (hπ.isPositiveRecurrent b).isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible ν b]
    with x hx hb
  rw [ite_eq_left hb, ← hπ.apply_singleton_eq_inv_meanReturnTime b, ← measureReal_def] at hx
  -- the visits at the times `0, …, n` are those at the times `1, …, n` and possibly one more
  have h := ((tendsto_const_nhds (x := (visitCount x b 1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add hx
  rw [zero_add] at h
  have h1 := h.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at h1
  refine (tendsto_add_atTop_iff_nat 1).1 (h1.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hcount := visitCount_add x b 1 n
  simp_rw [add_comm 1] at hcount
  rw [hcount]
  push_cast
  field_simp

omit [IsIrreducible Measure.count κ] [Countable α] in
/-- The averages of the martingale differences `𝟙{X k = b} (𝟙{X (k + 1) = a} - κ b {a})` of the
transitions of a Markov chain from `b` to `a` converge almost surely to `0`. -/
private lemma ae_tendsto_average_transition_sub [DecidableEq α] {ν : Measure α}
    [IsFiniteMeasure ν] (b a : α) :
    ∀ᵐ x ∂markovChainLaw ν κ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n,
      (if x k = b then (1 : ℝ) else 0) * ((if x (k + 1) = a then 1 else 0) - (κ b).real {a}))
      atTop (𝓝 0) := by
  have hind (c : α) : Measurable fun y : α ↦ if y = c then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  have hf : Measurable fun y : α ↦ (if y = a then (1 : ℝ) else 0) - (κ b).real {a} :=
    (hind a).sub_const _
  have hf1 (y : α) : ‖(if y = a then (1 : ℝ) else 0) - (κ b).real {a}‖ ≤ 1 := by
    have h1 := measureReal_le_one (μ := κ b) (s := {a})
    have h0 := measureReal_nonneg (μ := κ b) (s := {a})
    rw [Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith
  have hY1 (n : ℕ) (x : ℕ → α) : ‖(if x n = b then (1 : ℝ) else 0) *
      ((if x (n + 1) = a then 1 else 0) - (κ b).real {a})‖ ≤ 1 := by
    by_cases h : x n = b
    · rw [ite_eq_left h, one_mul]
      exact hf1 _
    · simp [h]
  have hgm (n : ℕ) : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) n]
      fun x : ℕ → α ↦ if x n = b then (1 : ℝ) else 0 :=
    (hind b).comp (Filtration.adapted_piLE _)
  have hfm (n : ℕ) : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) (n + 1)]
      fun x : ℕ → α ↦ (if x (n + 1) = a then (1 : ℝ) else 0) - (κ b).real {a} :=
    hf.comp (Filtration.adapted_piLE _)
  have hYm (n : ℕ) := ((hgm n).mono (Filtration.piLE.mono n.le_succ) le_rfl).mul (hfm n)
  refine LMLExplore.strong_law_ae_of_condExp_eq (ℱ := Filtration.piLE) (A := 1)
    (Y := fun n x ↦ (if x (n - 1) = b then (1 : ℝ) else 0) *
      ((if x n = a then 1 else 0) - (κ b).real {a})) hYm (fun n ↦ ?_) fun n ↦ ?_
  · -- given the past, the indicator of `X (n + 1) = a` has mean `κ (X n) {a}`
    have hint : Integrable (fun x : ℕ → α ↦ (if x (n + 1) = a then (1 : ℝ) else 0) -
        (κ b).real {a}) (markovChainLaw ν κ) :=
      .of_bound ((hfm n).mono (Filtration.piLE.le _) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ hf1 _)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hgm n).stronglyMeasurable
      (.of_bound ((hYm n).mono (Filtration.piLE.le _) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ (hY1 n))) hint,
      (isMarkovChain_markovChainLaw ν κ).condExp_eq n _ hf ⟨1, hf1⟩] with x h1 h2
    refine h1.trans ?_
    rw [Pi.mul_apply, h2]
    split_ifs with hx
    · have hite : (fun y : α ↦ if y = a then (1 : ℝ) else 0) = ({a} : Set α).indicator 1 := by
        ext y
        simp [Set.indicator_apply]
      rw [hx, one_mul, integral_sub (.of_bound (hind a).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by split_ifs <;> simp)) (integrable_const _), hite,
        integral_indicator_one (measurableSet_singleton a)]
      simp
    · simp
  · refine (condLExp_mono (ae_of_all _ fun x ↦ ?_)).trans
      (condLExp_const (Filtration.piLE.le n) _ 1).le.eventuallyLE
    rw [sub_zero, add_tsub_cancel_right]
    refine pow_le_one₀ zero_le ((eNorm_le_iff_norm_le.2 ?_).trans_eq (eNorm_one (G := ℝ)))
    rw [norm_one]
    exact hY1 n x

/-- **Frequencies of the transitions of a Markov chain.** If every state reaches every other state
and `π` is an invariant probability measure, then, from any finite initial measure, the frequency
of a transition `p = (b, a)` among the first `n` transitions converges almost surely to its mass
`π {b} * κ b {a}` under `π ⊗ₘ κ`. -/
theorem Invariant.ae_tendsto_visitCount_transition_div (hπ : κ.Invariant π) (ν : Measure α)
    [IsFiniteMeasure ν] (p : α × α) :
    ∀ᵐ x ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n) atTop
        (𝓝 ((π ⊗ₘ κ).real {p})) := by
  classical
  obtain ⟨b, a⟩ := p
  -- the averages of the martingale differences `𝟙{X k = b} (𝟙{X (k + 1) = a} - κ b {a})` vanish
  filter_upwards [hπ.ae_tendsto_visitCount_div ν b, ae_tendsto_average_transition_sub b a]
    with x hx hY
  have h := hY.add (hx.mul_const ((κ b).real {a}))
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

end ProbabilityTheory.Kernel
