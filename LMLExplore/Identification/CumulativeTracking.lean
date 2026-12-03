/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.IndexAlgorithm
public import LMLExplore.Identification.Tracking
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import LMLExplore.Data.Nat.Cast.Order.Ring

/-!
# The cumulative tracking sampling rule

In the pure exploration algorithms of Degenne, Koolen and Ménard (2019), an online learner plays
an allocation `w(t)` at each round `t`, computed from the data, and the *cumulative tracking* rule
turns these allocations into arms: with `N_a(t)` the number of pulls of arm `a` in the first `t`
rounds, at round `t` it plays an arm minimizing the ratio `N_a(t) / ∑_{s ≤ t} w_a(s)` of the pull
count to the cumulated allocations. Equivalently, it plays an arm maximizing the index
`∑_{s ≤ t} w_a(s) / N_a(t)`, with index `⊤` for the arms not pulled yet, so that the first `K`
rounds pull every arm once, as in [DKM19], where `K` is the number of arms.

This file defines the rule as a deterministic algorithm (an index policy of LML) for any measurable
target rule, and proves that, whenever the targets are nonnegative, the hypothesis of the
deterministic cumulative tracking lemmas of `Identification/Tracking.lean` holds almost surely
along every run. Consequently, along every run
whose targets are allocations [DKM19, Lemma 7]: after `n` rounds, every arm satisfies
`∑_{s < n} w_a(s) - (K - 1) ≤ N_a(n) ≤ ∑_{s < n} w_a(s) + 1`; the proportions of pulls get close
to the averages of the targets, and converge to the limit of the targets whenever the targets
converge. The sums over the rounds of the targets divided by the pull counts or their square roots,
which weigh the confidence widths of the arms by the targets played, grow like `√n`
[DKM19, Lemma 9] and `log n` [DKM19, Lemma 16].

Unlike C-tracking (`Identification/CTracking.lean`), cumulative tracking does not mix the targets
with the uniform allocation: it forces no exploration beyond the first `K` rounds, and the
deviation of the pull counts from the cumulated targets stays bounded by `K - 1` instead of growing
like `√n`.

## Main definitions

* `LMLExplore.Identification.cumulativeTrackingIndex w n h`: the index of the cumulative tracking
  rule after `n` rounds with history `h`, for the target rule `w`.
* `LMLExplore.Identification.cumulativeTracking w hw`: the cumulative tracking sampling rule with
  targets `w`, the deterministic algorithm that plays an arm of maximal `cumulativeTrackingIndex`.
* `LMLExplore.Identification.confidenceWidth u v z N`: the confidence width `u / N + v / √N` of an
  arm pulled `N ≠ 0` times, `z` for an arm that has not been pulled.
* `LMLExplore.Identification.trackingSlack K n u v z`: the bound on the sum over `n` rounds and `K`
  arms of the targets times the confidence widths of the arms.

## Main statements

* `LMLExplore.Identification.isLittleO_trackingSlack`: the bound `trackingSlack K n (u n) (v n) z`
  is `o(n)` when the widths `u n` and `v n` are `o(√n)`.

In the namespace `LMLExplore.Identification.CumulativeTracking`, along every run of
`cumulativeTracking w hw`:

* `pullCount_card_eq_one`, `pullCount_pos_of_card_le`: almost surely, the first `K` rounds pull
  every arm once, so that every arm has been pulled at the later rounds.
* `pullCount_mul_sum_le`: if the targets are nonnegative, then almost surely the arm played at
  round `k` minimizes `N_a(k) / ∑_{s ≤ k} w_a(s)`, in cross-multiplied form.
* `pullCount_le_sum_add_one`, `sum_sub_le_pullCount`, `abs_pullCount_sub_sum_le`: the guarantees
  of cumulative tracking [DKM19, Lemma 7].
* `tendsto_pullCount_div_sub_inv_mul_sum`, `tendsto_pullCount_div`: almost surely, the proportions
  of pulls get close to the averages of the targets, and converge to the limit of the targets
  whenever the targets converge.
* `sum_sum_div_sqrt_pullCount_succ_le`, `sum_sum_div_sqrt_pullCount_le`,
  `sum_sum_div_pullCount_le`: almost surely, the sums of the targets over the pull counts,
  `∑_a ∑_{s < n} w_a(s) / √(N_a(s + 1)) ≤ K (K - 1) + 2 √(K n)` and
  `∑_a ∑_{s < n} w_a(s) / √(N_a(s)) ≤ K (K - 1) + (√2 + 1) √(K n)` [DKM19, Lemma 9], and
  `∑_a ∑_{s < n} w_a(s) / N_a(s) ≤ K (K - 1) + 3 K log (n / K + 1)` [DKM19, Lemma 16].
* `sum_sum_mul_confidenceWidth_le`: almost surely, the sums of the targets times the confidence
  widths `confidenceWidth u v z (N_a(s))` are at most `trackingSlack K n u v z`, for nonnegative
  `u`, `v` and `z` [DKM19, Lemma 16].

## References

* [DKM19] R. Degenne, W. M. Koolen and P. Ménard, *Non-asymptotic pure exploration by solving
  games*, NeurIPS 2019, Algorithm 1 and Lemmas 7, 9 and 16 (in the numbering of
  arXiv:1906.10431).
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Finset
open scoped Topology

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [DecidableEq α] {m𝓨 : MeasurableSpace 𝓨}
  {w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ} {n : ℕ} {h : Hist Unit α 𝓨 n} {a : α}

/-! ### The index and the algorithm -/

/-- The index of the cumulative tracking rule with target rule `w`, after `n` rounds with history
`h`: `⊤` if the arm `a` has not been pulled, and otherwise the cumulated targets
`∑_{s ≤ n} w_a(s)` (`cumulatedTargets w n h a`) divided by the pull count `N_a` of `h`, where `w(s)`
is the target `w s` of the prefix of length `s` of `h` (for `s = n`, of `h` itself). -/
noncomputable def cumulativeTrackingIndex (w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ) (n : ℕ)
    (h : Hist Unit α 𝓨 n) (a : α) : EReal :=
  if pullCount' n h a = 0 then ⊤ else (cumulatedTargets w n h a / pullCount' n h a : ℝ)

/-- The index of cumulative tracking, unfolded. -/
lemma cumulativeTrackingIndex_def (w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ) (n : ℕ)
    (h : Hist Unit α 𝓨 n) (a : α) :
    cumulativeTrackingIndex w n h a = if pullCount' n h a = 0 then ⊤ else
      ((cumulatedTargets w n h a / pullCount' n h a : ℝ) : EReal) :=
  (rfl)

/-- An arm that has not been pulled has index `⊤`. -/
@[simp]
lemma cumulativeTrackingIndex_of_pullCount'_eq_zero (h0 : pullCount' n h a = 0) :
    cumulativeTrackingIndex w n h a = ⊤ := by
  simp [cumulativeTrackingIndex_def, h0]

/-- The index of an arm that has been pulled is the cumulated targets divided by its pull
count. -/
lemma cumulativeTrackingIndex_of_pullCount'_ne_zero (h0 : pullCount' n h a ≠ 0) :
    cumulativeTrackingIndex w n h a =
      ((cumulatedTargets w n h a / pullCount' n h a : ℝ) : EReal) := by
  simp [cumulativeTrackingIndex_def, h0]

/-- The index of an arm is `⊤` if and only if the arm has not been pulled yet. -/
lemma cumulativeTrackingIndex_eq_top_iff :
    cumulativeTrackingIndex w n h a = ⊤ ↔ pullCount' n h a = 0 := by
  by_cases h0 : pullCount' n h a = 0
  · simp [h0]
  · simp [cumulativeTrackingIndex_of_pullCount'_ne_zero h0, h0]

/-- Along a sequence of rounds, the index of cumulative tracking at the history of the first `k`
rounds is `⊤` if the arm has not been pulled before round `k`, and otherwise
`∑_{s ≤ k} w_a(s) / N_a(k)`, with `w(s)` the target of the history of the first `s` rounds. -/
lemma cumulativeTrackingIndex_history {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α)
    (Y : ℕ → Ω → 𝓨) (k : ℕ) (ω : Ω) (a : α) :
    cumulativeTrackingIndex w k (history O A Y k ω) a = if pullCount A a k ω = 0 then ⊤ else
      (((∑ s ∈ range (k + 1), w s (history O A Y s ω) a) / pullCount A a k ω : ℝ) : EReal) := by
  rw [cumulativeTrackingIndex_def, ← pullCount_eq_pullCount', cumulatedTargets_history]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The index of cumulative tracking is a measurable function of the history if the target rule
is. -/
@[fun_prop]
lemma measurable_cumulativeTrackingIndex (hw : ∀ n, Measurable (w n)) :
    Measurable (cumulativeTrackingIndex w n) := by
  refine Measurable.of_eval fun a ↦ ?_
  simp_rw [cumulativeTrackingIndex_def]
  refine Measurable.ite ((measurableSet_singleton 0).preimage (measurable_pullCount' n a))
    measurable_const (measurable_coe_real_ereal.comp (Measurable.div
      ((measurable_pi_apply a).comp (measurable_cumulatedTargets hw))
      (measurable_from_top.comp (measurable_pullCount' n a))))

variable [Fintype α] [Nonempty α]

/-- The **cumulative tracking** sampling rule with target rule `w` [DKM19, Algorithm 1]: the
deterministic algorithm that plays, after `n` rounds with history `h`, an arm of maximal
`cumulativeTrackingIndex w n h` (ties broken by LML's `argmax`), that is an arm not pulled yet if
there is one, and otherwise an arm minimizing `N_a / ∑_{s ≤ n} w_a(s)`. -/
noncomputable def cumulativeTracking (w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ)
    (hw : ∀ n, Measurable (w n)) : Algorithm Unit α 𝓨 :=
  Bandits.indexAlgorithm (fun n x ↦ cumulativeTrackingIndex w n x.1)
    fun _ ↦ (measurable_cumulativeTrackingIndex hw).comp measurable_fst

variable {hw : ∀ n, Measurable (w n)}

/-- Cumulative tracking is the index policy whose index is `cumulativeTrackingIndex`. -/
lemma cumulativeTracking_eq_indexAlgorithm :
    cumulativeTracking w hw = Bandits.indexAlgorithm (fun n x ↦ cumulativeTrackingIndex w n x.1)
      (fun _ ↦ (measurable_cumulativeTrackingIndex hw).comp measurable_fst) :=
  (rfl)

instance : (cumulativeTracking w hw).IsDeterministic := by
  rw [cumulativeTracking_eq_indexAlgorithm]
  infer_instance

/-! ### Confidence widths and their sums -/

/-- The confidence width `u / N + v / √N` of an arm pulled `N ≠ 0` times, and `z` for an arm that
has not been pulled. -/
noncomputable def confidenceWidth (u v z : ℝ) (N : ℕ) : ℝ :=
  u / N + v / √N + if N = 0 then z else 0

lemma confidenceWidth_def (u v z : ℝ) (N : ℕ) :
    confidenceWidth u v z N = u / N + v / √N + if N = 0 then z else 0 := (rfl)

@[simp]
lemma confidenceWidth_zero_right (u v z : ℝ) : confidenceWidth u v z 0 = z := by
  simp [confidenceWidth_def]

lemma confidenceWidth_of_ne_zero (u v z : ℝ) {N : ℕ} (hN : N ≠ 0) :
    confidenceWidth u v z N = u / N + v / √N := by
  simp [confidenceWidth_def, hN]

/-- An arm pulled `N` times, with no term in `1 / N` in its width, contributes
`N (v / √N) = v √N`. -/
lemma natCast_mul_confidenceWidth_zero_left (v z : ℝ) (N : ℕ) :
    N * confidenceWidth 0 v z N = v * √N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [confidenceWidth_of_ne_zero _ _ _ hN, zero_div, zero_add, mul_div_left_comm,
      Real.div_sqrt]

lemma confidenceWidth_nonneg {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (N : ℕ) :
    0 ≤ confidenceWidth u v z N := by
  rw [confidenceWidth_def]
  split_ifs <;> positivity

/-- The bound `u (K (K - 1) + 3 K log (n / K + 1)) + v (K (K - 1) + (√2 + 1) √(K n)) + z K` on the
sum over `n` rounds and `K` arms of the targets of cumulative tracking times the confidence widths
`confidenceWidth u v z` of the arms (`CumulativeTracking.sum_sum_mul_confidenceWidth_le`). -/
noncomputable def trackingSlack (K n : ℕ) (u v z : ℝ) : ℝ :=
  u * (K * (K - 1) + 3 * K * Real.log (n / K + 1)) +
    v * (K * (K - 1) + (√2 + 1) * √(K * n)) + z * K

lemma trackingSlack_def (K n : ℕ) (u v z : ℝ) : trackingSlack K n u v z =
    u * (K * (K - 1) + 3 * K * Real.log (n / K + 1)) +
      v * (K * (K - 1) + (√2 + 1) * √(K * n)) + z * K := (rfl)

/-- The bound `trackingSlack` is homogeneous in the widths. -/
lemma mul_trackingSlack (K n : ℕ) (c u v z : ℝ) :
    c * trackingSlack K n u v z = trackingSlack K n (c * u) (c * v) (c * z) := by
  rw [trackingSlack_def, trackingSlack_def]
  ring

/-- The bound `trackingSlack` is monotone in the widths. -/
@[gcongr]
lemma trackingSlack_mono (K n : ℕ) {u u' v v' z z' : ℝ} (hu : u ≤ u') (hv : v ≤ v')
    (hz : z ≤ z') : trackingSlack K n u v z ≤ trackingSlack K n u' v' z' := by
  have hK : (0 : ℝ) ≤ K * (K - 1) := K.cast_mul_cast_sub_one_nonneg
  have hlog : 0 ≤ Real.log ((n : ℝ) / K + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  rw [trackingSlack_def, trackingSlack_def]
  gcongr

/-- The bound `trackingSlack` is nonnegative for nonnegative widths. -/
lemma trackingSlack_nonneg (K n : ℕ) {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ trackingSlack K n u v z := by
  simpa [trackingSlack_def] using trackingSlack_mono K n hu hv hz

open Asymptotics in
/-- The bound `trackingSlack K n (u n) (v n) z` is `o(n)` when the widths `u n` and `v n` are
`o(√n)`. -/
theorem isLittleO_trackingSlack (K : ℕ) {u v : ℕ → ℝ} (hu : u =o[atTop] fun n : ℕ ↦ √(n : ℝ))
    (hv : v =o[atTop] fun n : ℕ ↦ √(n : ℝ)) (z : ℝ) :
    (fun n ↦ trackingSlack K n (u n) (v n) z) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  have hsq : (fun n : ℕ ↦ √(n : ℝ) * √(n : ℝ)) = fun n : ℕ ↦ (n : ℝ) := by
    ext n
    exact Real.mul_self_sqrt n.cast_nonneg
  have hconst (C : ℝ) := (Real.isLittleO_const_sqrt_natCast C).isBigO
  -- `log (n / K + 1) ≤ 2 √(n / K + 1) ≤ 2 √2 √n`
  have hlog : (fun n : ℕ ↦ Real.log (n / K + 1)) =O[atTop] fun n : ℕ ↦ √(n : ℝ) := by
    refine IsBigO.of_bound (2 * √2) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnK : (n : ℝ) / K ≤ n := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      · exact div_le_self n.cast_nonneg (by exact_mod_cast hK)
    have hx : (1 : ℝ) ≤ n / K + 1 := le_add_of_nonneg_left (by positivity)
    rw [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.log (n / K + 1) ≤ (n / K + 1) ^ (1 / 2 : ℝ) / (1 / 2) :=
          Real.log_le_rpow_div (by linarith) one_half_pos
      _ = 2 * √(n / K + 1) := by
          rw [← Real.sqrt_eq_rpow]
          ring
      _ ≤ 2 * √(2 * n) := by
          gcongr
          linarith
      _ = 2 * √2 * √(n : ℝ) := by
          rw [Real.sqrt_mul zero_le_two]
          ring
  have h1 : (fun n ↦ u n * (K * (K - 1) + 3 * K * Real.log (n / K + 1))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) := by
    rw [← hsq]
    exact hu.mul_isBigO ((hconst _).add (hlog.const_mul_left _))
  have h2 : (fun n ↦ v n * (K * (K - 1) + (√2 + 1) * √(K * n))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) := by
    rw [← hsq]
    refine hv.mul_isBigO ((hconst _).add ?_)
    simp_rw [Real.sqrt_mul K.cast_nonneg, ← mul_assoc]
    exact (isBigO_refl _ _).const_mul_left _
  have h3 : (fun _ : ℕ ↦ z * K) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
    (isLittleO_const_id_atTop _).comp_tendsto tendsto_natCast_atTop_atTop
  simpa only [trackingSlack_def] using (h1.add h2).add h3

/-! ### Run lemmas -/

namespace CumulativeTracking

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {env : Environment Unit α 𝓨} {P : Measure Ω}
  [IsFiniteMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- Cumulative tracking pulls every arm exactly once during the first `Fintype.card α` rounds. -/
lemma pullCount_card_eq_one (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a, pullCount A a (Fintype.card α) ω = 1 := by
  rw [cumulativeTracking_eq_indexAlgorithm] at h
  exact Bandits.IndexAlgorithm.pullCount_card_eq_one h fun _ _ _ ↦
    cumulativeTrackingIndex_eq_top_iff

/-- Along cumulative tracking, almost surely every arm has been pulled at every round from the
round `Fintype.card α` on. -/
lemma pullCount_pos_of_card_le (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ n, Fintype.card α ≤ n → ∀ a, 0 < pullCount A a n ω := by
  rw [cumulativeTracking_eq_indexAlgorithm] at h
  exact Bandits.IndexAlgorithm.pullCount_pos_of_card_le h fun _ _ _ ↦
    cumulativeTrackingIndex_eq_top_iff

/-- **Tracking step of cumulative tracking.** If the targets are nonnegative, then almost surely,
the arm played at every round `k` minimizes `N_a(k) / ∑_{s ≤ k} w_a(s)`, in the cross-multiplied
form `N_{A_k}(k) ∑_{s ≤ k} w_a(s) ≤ N_a(k) ∑_{s ≤ k} w_{A_k}(s)`, with `w(s)` the target of the
history of the first `s` rounds. -/
lemma pullCount_mul_sum_le (hw0 : ∀ n h a, 0 ≤ w n h a)
    (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ k a,
      (pullCount A (A k ω) k ω : ℝ) * ∑ s ∈ range (k + 1), w s (history O A Y s ω) a ≤
        pullCount A a k ω * ∑ s ∈ range (k + 1), w s (history O A Y s ω) (A k ω) := by
  rw [cumulativeTracking_eq_indexAlgorithm] at h
  filter_upwards [Bandits.IndexAlgorithm.index_le_index_action h] with ω hω k a
  have hle := hω k a
  rw [cumulativeTrackingIndex_history, cumulativeTrackingIndex_history] at hle
  by_cases hk : pullCount A (A k ω) k ω = 0
  · -- The played arm has not been pulled yet: the left-hand side vanishes.
    rw [hk, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun s _ ↦ hw0 _ _ _)
  · -- The played arm has a finite index, so `a` has been pulled and has a smaller index.
    have ha : pullCount A a k ω ≠ 0 := fun ha ↦ by simp [ha, hk] at hle
    simp only [ha, hk, ite_false, EReal.coe_le_coe_iff] at hle
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha))
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))] at hle
    linarith

variable (hw0 : ∀ n h a, 0 ≤ w n h a) (hw1 : ∀ n h, ∑ a, w n h a = 1)
include hw0 hw1

/-- **Cumulative tracking, upper bound** [DKM19, Lemma 7]. If the targets are allocations, then
almost surely, after every number `n` of rounds, `N_a(n) ≤ ∑_{s < n} w_a(s) + 1` for every arm
`a`, with `w(s)` the target of the history of the first `s` rounds. -/
theorem pullCount_le_sum_add_one (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a,
      (pullCount A a n ω : ℝ) ≤ ∑ s ∈ range n, w s (history O A Y s ω) a + 1 := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω n a
  exact pullCount_le_sum_add_one_of_cumulativeTracking _ (fun k ↦ hw0 k _) (fun k ↦ hw1 k _) hω n a

/-- **Cumulative tracking, lower bound** [DKM19, Lemma 7]. If the targets are allocations, then
almost surely, after every number `n` of rounds, `∑_{s < n} w_a(s) - (K - 1) ≤ N_a(n)` for every
arm `a`, with `w(s)` the target of the history of the first `s` rounds. -/
theorem sum_sub_le_pullCount (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a,
      ∑ s ∈ range n, w s (history O A Y s ω) a - (Fintype.card α - 1) ≤ pullCount A a n ω := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω n a
  exact sum_sub_le_pullCount_of_cumulativeTracking _ (fun k ↦ hw0 k _) (fun k ↦ hw1 k _) hω n a

/-- **Tracking of cumulative tracking** [DKM19, Lemma 7]. If the targets are allocations, then
almost surely, after every number `n` of rounds, `|N_a(n) - ∑_{s < n} w_a(s)| ≤ K - 1` for every
arm `a`, with `w(s)` the target of the history of the first `s` rounds. -/
theorem abs_pullCount_sub_sum_le (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a,
      |(pullCount A a n ω : ℝ) - ∑ s ∈ range n, w s (history O A Y s ω) a| ≤
        Fintype.card α - 1 := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω n a
  exact abs_pullCount_sub_sum_le_of_cumulativeTracking _ (fun k ↦ hw0 k _) (fun k ↦ hw1 k _) hω
    n a

/-- **Proportions of pulls of cumulative tracking.** If the targets are allocations, then almost
surely, for every arm `a`, the difference between the proportion of pulls `N_a(n) / n` and the
average `n⁻¹ ∑_{s < n} w_a(s)` of the targets tends to `0`, with `w(s)` the target of the history
of the first `s` rounds. -/
theorem tendsto_pullCount_div_sub_inv_mul_sum
    (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a, Tendsto (fun n : ℕ ↦ (pullCount A a n ω : ℝ) / n -
      (n : ℝ)⁻¹ * ∑ s ∈ range n, w s (history O A Y s ω) a) atTop (𝓝 0) := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω a
  exact tendsto_pullCount_div_sub_inv_mul_sum_of_cumulativeTracking _ (fun k ↦ hw0 k _)
    (fun k ↦ hw1 k _) hω a

/-- **Convergence of the proportions of pulls of cumulative tracking.** If the targets are
allocations, then almost surely, for every `l : α → ℝ`, if the targets `w_a(k)` of the histories
of the run converge to `l a` for every arm `a`, then the proportions of pulls `N_a(n) / n`
converge to `l a`. -/
theorem tendsto_pullCount_div (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ l : α → ℝ, (∀ a, Tendsto (fun k ↦ w k (history O A Y k ω) a) atTop (𝓝 (l a))) →
      ∀ a, Tendsto (fun n ↦ (pullCount A a n ω : ℝ) / n) atTop (𝓝 (l a)) := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω l hl a
  exact tendsto_pullCount_div_of_cumulativeTracking _ (fun k ↦ hw0 k _) (fun k ↦ hw1 k _) hω
    (hl a)

/-- **Sums over the pull counts of cumulative tracking** [DKM19, Lemma 9]. If the targets are
allocations, then almost surely, after every number `n` of rounds,
`∑_a ∑_{s < n} w_a(s) / √(N_a(s + 1)) ≤ K (K - 1) + 2 √(K n)`, with `w(s)` the target of the
history of the first `s` rounds. -/
theorem sum_sum_div_sqrt_pullCount_succ_le
    (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∑ a, ∑ s ∈ range n, w s (history O A Y s ω) a /
        √(pullCount A a (s + 1) ω) ≤
      Fintype.card α * (Fintype.card α - 1) + 2 * √(Fintype.card α * n) := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω n
  exact sum_sum_div_sqrt_pullCount_succ_le_of_cumulativeTracking _ (fun k ↦ hw0 k _)
    (fun k ↦ hw1 k _) hω n

/-- **Sums over the pull counts of cumulative tracking, before each round** [DKM19, Lemma 9]. If
the targets are allocations, then almost surely, after every number `n` of rounds,
`∑_a ∑_{s < n} w_a(s) / √(N_a(s)) ≤ K (K - 1) + (√2 + 1) √(K n)`, with `w(s)` the target of the
history of the first `s` rounds: the confidence widths `√(1 / N_a(s))` of the arms at the round
`s`, weighted by the target played, sum to `O(√n)`. -/
theorem sum_sum_div_sqrt_pullCount_le
    (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∑ a, ∑ s ∈ range n, w s (history O A Y s ω) a / √(pullCount A a s ω) ≤
      Fintype.card α * (Fintype.card α - 1) + (√2 + 1) * √(Fintype.card α * n) := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω n
  exact sum_sum_div_sqrt_pullCount_le_of_cumulativeTracking _ (fun k ↦ hw0 k _)
    (fun k ↦ hw1 k _) hω n

/-- **Sums of the inverse pull counts of cumulative tracking** [DKM19, Lemma 16]. If the
targets are allocations, then almost surely, after every number `n` of rounds,
`∑_a ∑_{s < n} w_a(s) / N_a(s) ≤ K (K - 1) + 3 K log (n / K + 1)`, with `w(s)` the target of the
history of the first `s` rounds: the confidence widths `1 / N_a(s)` of the arms at the round `s`,
weighted by the target played, sum to `O(log n)`. -/
theorem sum_sum_div_pullCount_le (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∑ a, ∑ s ∈ range n, w s (history O A Y s ω) a / pullCount A a s ω ≤
      Fintype.card α * (Fintype.card α - 1) +
        3 * Fintype.card α * Real.log (n / Fintype.card α + 1) := by
  filter_upwards [pullCount_mul_sum_le hw0 h] with ω hω n
  exact sum_sum_div_pullCount_le_of_cumulativeTracking _ (fun k ↦ hw0 k _)
    (fun k ↦ hw1 k _) hω n

/-- **Sums of the confidence widths along cumulative tracking** [DKM19, Lemma 16]. If the targets
are allocations, then almost surely, after every number `n` of rounds, for all real `u`, `v`, `z`
with `0 ≤ u`, `0 ≤ v` and `0 ≤ z`, the sum over the rounds `s < n` and the arms of the targets
`w_a(s)` times the confidence widths `confidenceWidth u v z (N_a(s))` is at most
`trackingSlack K n u v z`. -/
theorem sum_sum_mul_confidenceWidth_le
    (h : IsAlgEnvSeq O A Y (cumulativeTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (u v z : ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ z →
      ∑ s ∈ range n, ∑ a, w s (history O A Y s ω) a * confidenceWidth u v z (pullCount A a s ω) ≤
        trackingSlack (Fintype.card α) n u v z := by
  filter_upwards [sum_sum_div_sqrt_pullCount_le hw0 hw1 h, sum_sum_div_pullCount_le hw0 hw1 h,
    pullCount_pos_of_card_le h] with ω hV hW hpos n u v z hu hv hz
  have hZ : ∑ s ∈ range n, ∑ a, w s (history O A Y s ω) a *
      (if pullCount A a s ω = 0 then z else 0) ≤ z * Fintype.card α := by
    -- an arm is not pulled yet only at the first `K` rounds, whose targets sum to one
    calc ∑ s ∈ range n, ∑ a, w s (history O A Y s ω) a * (if pullCount A a s ω = 0 then z else 0)
        ≤ ∑ s ∈ range n, if s < Fintype.card α then z else 0 := by
          refine sum_le_sum fun s _ ↦ ?_
          split_ifs with hs
          · calc ∑ a, w s (history O A Y s ω) a * (if pullCount A a s ω = 0 then z else 0)
                ≤ ∑ a, w s (history O A Y s ω) a * z :=
                  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by split_ifs <;> simp [hz])
                    (hw0 _ _ _)
              _ = z := by rw [← sum_mul, hw1, one_mul]
          · simp [(hpos s (not_lt.1 hs) _).ne']
      _ = #{s ∈ range n | s < Fintype.card α} * z := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card α * z := by
          gcongr
          calc #{s ∈ range n | s < Fintype.card α} ≤ #(range (Fintype.card α)) :=
                card_le_card fun s hs ↦ mem_range.2 (mem_filter.1 hs).2
            _ = Fintype.card α := card_range _
      _ = z * Fintype.card α := mul_comm _ _
  have hV' := mul_le_mul_of_nonneg_left (hV n) hv
  have hW' := mul_le_mul_of_nonneg_left (hW n) hu
  rw [sum_comm, mul_sum] at hV' hW'
  rw [trackingSlack_def]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add hW' hV') hZ)
  simp_rw [mul_sum, ← sum_add_distrib, confidenceWidth_def]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by ring

end CumulativeTracking

end LMLExplore.Identification
