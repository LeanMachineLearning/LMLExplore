/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.IndexAlgorithm
public import LMLExplore.Identification.Tracking

/-!
# Tracking the sums of targets

Let `w(s)` be target allocations computed from the data, `w(s)` from the history of the first `s`
rounds. The sampling rule of this file follows their cumulated sums: with `N_a(t)` the number of
pulls of arm `a` in the first `t` rounds, at round `t` it plays an arm maximizing
`∑_{s ≤ t} w_a(s) - N_a(t)`. After any number of rounds, the number of pulls of an arm differs from
the sum of its targets by at most `K - 1`, where `K` is the number of arms, whatever the targets
are [GK16, Lemma 15].

The C-tracking rules are the cases in which the targets are kept away from the boundary of the
simplex, to force the exploration of every arm: `cTracking` follows the mixtures of the targets with
the uniform allocation, and the rule of [GK16] their projections on the truncated simplex, both in
`Identification/CTracking.lean`. For such rules, the targets `w(s)` that are followed are close to
other allocations `v(s)`, and the statements about targets `v(s)` at distance at most `c(s)` of the
`w(s)` compare the numbers of pulls with the sums of the `v(s)`.

## Main definitions

* `LMLExplore.Identification.sumTrackingIndex w n h`: the index of the rule after `n` rounds with
  history `h`, for the target rule `w`.
* `LMLExplore.Identification.sumTracking w hw`: the sampling rule that follows the sums of the
  targets `w`, the deterministic algorithm that plays an arm of maximal `sumTrackingIndex`.

## Main statements

In the namespace `LMLExplore.Identification.SumTracking`, along every run of `sumTracking w hw`:

* `sum_sub_pullCount_le`: almost surely, the arm played at round `k` maximizes the cumulated
  targets minus the pull counts.
* `abs_pullCount_sub_sum_le`: if the targets are allocations, then almost surely, after `n` rounds,
  `|N_a(n) - ∑_{s < n} w_a(s)| ≤ K - 1`.
* `tendsto_pullCount_div_sub_inv_mul_sum`, `tendsto_pullCount_div`: almost surely, the
  proportions of pulls get close to the averages of the targets, and converge to the limit of the
  targets whenever the targets converge.
* `abs_pullCount_sub_sum_le_add_sum`, `tendsto_pullCount_div_sub_inv_mul_sum_of_abs_sub_le`,
  `tendsto_pullCount_div_of_abs_sub_le`: the same three statements for targets `v(s)` at distance
  at most `c(s)` of the targets `w(s)` that the rule follows, with the bound
  `K - 1 + ∑_{s < n} c(s)`, and with `c(s) → 0` for the two limits.
* `sum_sub_le_pullCount`, `tendsto_pullCount_atTop`: if `w_a(s) ≥ ε(s)` for every arm `a`, then
  almost surely every arm has at least `∑_{s < n} ε(s) - (K - 1)` pulls after `n` rounds, and it is
  pulled infinitely often if the sum of the `ε(s)` is infinite.

## Implementation notes

The rule is an index policy of LML (`Bandits.indexAlgorithm`), and the statements are those of the
deterministic lemmas of `Identification/Tracking.lean`, whose hypothesis holds almost surely along
every run.

The definition of the rule is adapted from
`EValuesResearch/ForLMLExplore/Identification/SumTracking.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Lemma 15.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Finset
open scoped Topology

namespace LMLExplore.Identification

variable {α 𝓞 𝓨 : Type*} [DecidableEq α] {m𝓞 : MeasurableSpace 𝓞} {m𝓨 : MeasurableSpace 𝓨}
  {w : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ} {n : ℕ}

/-! ### The index and the algorithm -/

/-- The index of the rule that follows the sums of the targets of the target rule `w`, after `n`
rounds with history `h`: the cumulated targets `∑_{s ≤ n} w_a(s)` (`cumulatedTargets w n h a`) minus
the pull count `N_a` of `h`, where `w(s)` is the target `w s` of the prefix of length `s` of `h`
(for `s = n`, of `h` itself). -/
noncomputable def sumTrackingIndex (w : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ) (n : ℕ)
    (h : Hist 𝓞 α 𝓨 n) (a : α) : ℝ :=
  cumulatedTargets w n h a - pullCount' n h a

/-- The index of the rule that follows the sums of the targets, unfolded. -/
lemma sumTrackingIndex_def (w : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ) (n : ℕ) (h : Hist 𝓞 α 𝓨 n)
    (a : α) : sumTrackingIndex w n h a = cumulatedTargets w n h a - pullCount' n h a :=
  (rfl)

/-- Along a sequence of rounds, the index at the history of the first `k` rounds is
`∑_{s ≤ k} w_a(s) - N_a(k)`, with `w(s)` the target of the history of the first `s` rounds. -/
lemma sumTrackingIndex_history {Ω : Type*} (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨)
    (k : ℕ) (ω : Ω) (a : α) :
    sumTrackingIndex w k (history O A Y k ω) a =
      ∑ s ∈ range (k + 1), w s (history O A Y s ω) a - pullCount A a k ω := by
  rw [sumTrackingIndex_def, ← pullCount_eq_pullCount', cumulatedTargets_history]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The index of the rule that follows the sums of the targets is a measurable function of the
history if the target rule is. -/
@[fun_prop]
lemma measurable_sumTrackingIndex (hw : ∀ n, Measurable (w n)) :
    Measurable (sumTrackingIndex w n) := by
  refine Measurable.of_eval fun a ↦ ?_
  simp_rw [sumTrackingIndex_def]
  exact ((measurable_pi_apply a).comp (measurable_cumulatedTargets hw)).sub
    (measurable_from_top.comp (measurable_pullCount' n a))

/-- The index of the rule that follows the sums of the targets, as an `EReal`-valued index of the
history and the observation, is measurable. -/
lemma measurable_coe_sumTrackingIndex (hw : ∀ n, Measurable (w n)) :
    Measurable fun (x : Hist 𝓞 α 𝓨 n × 𝓞) a ↦ (sumTrackingIndex w n x.1 a : EReal) :=
  Measurable.of_eval fun a ↦ measurable_coe_real_ereal.comp
    ((measurable_pi_apply a).comp ((measurable_sumTrackingIndex hw).comp measurable_fst))

variable [Fintype α] [Nonempty α]

/-- **Tracking the sums of the targets** of the target rule `w`: the deterministic algorithm that
plays, after `n` rounds with history `h`, an arm of maximal `sumTrackingIndex w n h` (ties broken by
LML's `argmax`), that is an arm maximizing `∑_{s ≤ n} w_a(s) - N_a`. -/
noncomputable def sumTracking (w : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ)
    (hw : ∀ n, Measurable (w n)) : Algorithm 𝓞 α 𝓨 :=
  Bandits.indexAlgorithm (fun n x a ↦ (sumTrackingIndex w n x.1 a : EReal))
    fun _ ↦ measurable_coe_sumTrackingIndex hw

variable {hw : ∀ n, Measurable (w n)}

/-- The rule that follows the sums of the targets is the index policy whose index is
`sumTrackingIndex`. -/
lemma sumTracking_eq_indexAlgorithm :
    sumTracking w hw = Bandits.indexAlgorithm (fun n x a ↦ (sumTrackingIndex w n x.1 a : EReal))
      (fun _ ↦ measurable_coe_sumTrackingIndex hw) :=
  (rfl)

instance : (sumTracking w hw).IsDeterministic := by
  rw [sumTracking_eq_indexAlgorithm]
  infer_instance

/-! ### Run lemmas -/

namespace SumTracking

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {env : Environment 𝓞 α 𝓨} {P : Measure Ω}
  [IsFiniteMeasure P] {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- **Tracking step.** Almost surely, the arm played at every round `k` maximizes
`∑_{s ≤ k} w_a(s) - N_a(k)`, with `w(s)` the target of the history of the first `s` rounds. -/
lemma sum_sub_pullCount_le (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ k a,
      ∑ s ∈ range (k + 1), w s (history O A Y s ω) a - pullCount A a k ω ≤
        ∑ s ∈ range (k + 1), w s (history O A Y s ω) (A k ω) - pullCount A (A k ω) k ω := by
  rw [sumTracking_eq_indexAlgorithm] at h
  filter_upwards [Bandits.IndexAlgorithm.index_le_index_action h] with ω hω k a
  rw [← sumTrackingIndex_history, ← sumTrackingIndex_history]
  exact EReal.coe_le_coe_iff.1 (hω k a)

variable (hw_mem : ∀ n h, w n h ∈ simplex α)
include hw_mem

/-- **Tracking of the sums of the targets** [GK16, Lemma 15]. If the targets are allocations, then
almost surely, after every number `n` of rounds, `|N_a(n) - ∑_{s < n} w_a(s)| ≤ K - 1` for every
arm `a`, with `w(s)` the target of the history of the first `s` rounds. -/
theorem abs_pullCount_sub_sum_le (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a,
      |(pullCount A a n ω : ℝ) - ∑ s ∈ range n, w s (history O A Y s ω) a| ≤
        Fintype.card α - 1 := by
  filter_upwards [sum_sub_pullCount_le h] with ω hω n a
  have hw' k := mem_simplex_iff.1 (hw_mem k (history O A Y k ω))
  exact Identification.abs_pullCount_sub_sum_le _ (fun k ↦ (hw' k).1) (fun k ↦ (hw' k).2) hω n a

/-- **Proportions of pulls when tracking the sums of the targets.** If the targets are allocations,
then almost surely, for every arm `a`, the difference between the proportion of pulls `N_a(n) / n`
and the average `n⁻¹ ∑_{s < n} w_a(s)` of the targets tends to `0`, with `w(s)` the target of the
history of the first `s` rounds. -/
theorem tendsto_pullCount_div_sub_inv_mul_sum (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a, Tendsto (fun n : ℕ ↦ (pullCount A a n ω : ℝ) / n -
      (n : ℝ)⁻¹ * ∑ s ∈ range n, w s (history O A Y s ω) a) atTop (𝓝 0) := by
  filter_upwards [abs_pullCount_sub_sum_le hw_mem h] with ω hω a
  exact tendsto_pullCount_div_sub_inv_mul_sum_of_abs_le (hω · a)
    (tendsto_const_div_atTop_nhds_zero_nat _)

/-- **Convergence of the proportions of pulls when tracking the sums of the targets.** If the
targets are allocations, then almost surely, for every `l : α → ℝ`, if the targets `w_a(k)` of the
histories of the run converge to `l a` for every arm `a`, then the proportions of pulls `N_a(n) / n`
converge to `l a`. -/
theorem tendsto_pullCount_div (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ l : α → ℝ, (∀ a, Tendsto (fun k ↦ w k (history O A Y k ω) a) atTop (𝓝 (l a))) →
      ∀ a, Tendsto (fun n ↦ (pullCount A a n ω : ℝ) / n) atTop (𝓝 (l a)) := by
  filter_upwards [abs_pullCount_sub_sum_le hw_mem h] with ω hω l hl a
  exact tendsto_pullCount_div_of_abs_sub_sum_le (hω · a)
    (tendsto_const_div_atTop_nhds_zero_nat _) (hl a)

section Close

variable {v : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ} {c : ℕ → ℝ}

/-- **Tracking the sums of nearby targets.** If the targets `w(s)` that the rule follows are
allocations with `|w_a(s) - v_a(s)| ≤ c s` for every arm `a`, then almost surely, after every number
`n` of rounds, `|N_a(n) - ∑_{s < n} v_a(s)| ≤ K - 1 + ∑_{s < n} c s` for every arm `a`, with `v(s)`
the value of `v` at the history of the first `s` rounds. -/
theorem abs_pullCount_sub_sum_le_add_sum (hwv : ∀ n h a, |w n h a - v n h a| ≤ c n)
    (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a,
      |(pullCount A a n ω : ℝ) - ∑ s ∈ range n, v s (history O A Y s ω) a| ≤
        Fintype.card α - 1 + ∑ s ∈ range n, c s := by
  filter_upwards [sum_sub_pullCount_le h] with ω hω n a
  have hw' k := mem_simplex_iff.1 (hw_mem k (history O A Y k ω))
  exact Identification.abs_pullCount_sub_sum_le_add_sum _ _ (fun k ↦ (hw' k).1) (fun k ↦ (hw' k).2)
    hω (fun k ↦ hwv k _) n a

/-- **Proportions of pulls when tracking the sums of nearby targets.** If the targets `w(s)` that
the rule follows are allocations with `|w_a(s) - v_a(s)| ≤ c s` for every arm `a`, and `c s → 0`,
then almost surely, for every arm `a`, the difference between the proportion of pulls `N_a(n) / n`
and the average `n⁻¹ ∑_{s < n} v_a(s)` tends to `0`, with `v(s)` the value of `v` at the history of
the first `s` rounds. -/
theorem tendsto_pullCount_div_sub_inv_mul_sum_of_abs_sub_le
    (hwv : ∀ n h a, |w n h a - v n h a| ≤ c n) (hc : Tendsto c atTop (𝓝 0))
    (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a, Tendsto (fun n : ℕ ↦ (pullCount A a n ω : ℝ) / n -
      (n : ℝ)⁻¹ * ∑ s ∈ range n, v s (history O A Y s ω) a) atTop (𝓝 0) := by
  filter_upwards [abs_pullCount_sub_sum_le_add_sum hw_mem hwv h] with ω hω a
  refine tendsto_pullCount_div_sub_inv_mul_sum_of_abs_le (hω · a) ?_
  simpa [add_div, inv_mul_eq_div] using (tendsto_const_div_atTop_nhds_zero_nat _).add hc.cesaro

/-- **Convergence of the proportions of pulls when tracking the sums of nearby targets.** If the
targets `w(s)` that the rule follows are allocations with `|w_a(s) - v_a(s)| ≤ c s` for every arm
`a`, and `c s → 0`, then almost surely, for every `l : α → ℝ`, if the values `v_a(k)` of `v` at the
histories of the run converge to `l a` for every arm `a`, then the proportions of pulls `N_a(n) / n`
converge to `l a`. -/
theorem tendsto_pullCount_div_of_abs_sub_le (hwv : ∀ n h a, |w n h a - v n h a| ≤ c n)
    (hc : Tendsto c atTop (𝓝 0)) (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ l : α → ℝ, (∀ a, Tendsto (fun k ↦ v k (history O A Y k ω) a) atTop (𝓝 (l a))) →
      ∀ a, Tendsto (fun n ↦ (pullCount A a n ω : ℝ) / n) atTop (𝓝 (l a)) := by
  filter_upwards [tendsto_pullCount_div hw_mem h] with ω hω l hl
  -- The targets `w(k)` have the same limits as the `v(k)`.
  refine hω l fun a ↦ ?_
  simpa using (squeeze_zero_norm (fun k ↦ hwv k (history O A Y k ω) a) hc).add (hl a)

end Close

/-- **Forced exploration when tracking the sums of the targets.** If the targets are allocations
with `ε s ≤ w_a(s)` for every arm `a`, then almost surely, after every number `n` of rounds,
`∑_{s < n} ε s - (K - 1) ≤ N_a(n)` for every arm `a`. -/
theorem sum_sub_le_pullCount {ε : ℕ → ℝ} (hε : ∀ n h a, ε n ≤ w n h a)
    (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a, ∑ s ∈ range n, ε s - (Fintype.card α - 1) ≤ pullCount A a n ω := by
  filter_upwards [sum_sub_pullCount_le h] with ω hω n a
  have hw' k := mem_simplex_iff.1 (hw_mem k (history O A Y k ω))
  exact Identification.sum_sub_le_pullCount _ (fun k ↦ (hw' k).1) (fun k ↦ (hw' k).2) hω
    (fun k ↦ hε k _) n a

/-- If the targets are allocations with `ε s ≤ w_a(s)` for every arm `a`, and the sums
`∑_{s < n} ε s` tend to infinity, then almost surely, the rule that follows the sums of the targets
pulls every arm infinitely often. -/
theorem tendsto_pullCount_atTop {ε : ℕ → ℝ} (hε : ∀ n h a, ε n ≤ w n h a)
    (hε_sum : Tendsto (fun n ↦ ∑ s ∈ range n, ε s) atTop atTop)
    (h : IsAlgEnvSeq O A Y (sumTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a, Tendsto (fun n ↦ pullCount A a n ω) atTop atTop := by
  filter_upwards [sum_sub_le_pullCount hw_mem hε h] with ω hω a
  exact tendsto_natCast_atTop_iff (R := ℝ).1
    (tendsto_atTop_mono (hω · a) (tendsto_atTop_add_const_right _ _ hε_sum))

end SumTracking

end LMLExplore.Identification
