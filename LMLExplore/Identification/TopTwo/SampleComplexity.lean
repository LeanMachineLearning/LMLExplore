/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.TopTwo.Basic
public import LMLExplore.Identification.TopTwo.Basic
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The sample complexity of Top Two sampling rules

A Top Two sampling rule (`LMLExplore.Identification.TopTwoRule`) plays its leader with probability
`β` and its challenger otherwise. This file proves the generic part of its analysis
[QKR17, Theorem 3; JDBdHK22, Sections C.4 and C.5]: two properties, one of the leader and one of the
challenger, imply that the proportions of pulls converge to a target allocation `w` with `w a = β`,
and the generalized likelihood ratio test then stops after about `log (1 / δ) / D(θ, w, ¬i)` rounds.
When `w` is a `β`-optimal allocation, this is the `β`-characteristic time:
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*_β(θ)`.

**The two properties.** Let `a` be an arm, in applications the best arm of the model.
* *The leader is good* [JDBdHK22, Property 5]: the leader is `a` with probability close to `1`. Then
  the proportion of pulls of `a` converges to `β` [JDBdHK22, Lemma 11].
* *The challenger avoids the over-sampled arms* [JDBdHK22, Property 6]: when the proportion of pulls
  of `a` is close to `β`, an arm `i ≠ a` with `N_i(t) ≥ (w i + ε) t` is the challenger of `a` with
  probability close to `0`. Then the proportions of pulls of all the arms converge to `w`
  [JDBdHK22, Lemma 12]: an over-sampled arm is almost never played
  (`TopTwoRule.weights`, `topTwoWeights_le_of_ne`), which is the hypothesis of
  `Learning.IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_pullCount_div_mem`.

Everything is stated along a run of the rule, against any environment, and for every task and
estimator. The class of the arm laws enters only through the verification of the two properties and
the convergence of the estimator; `LMLExplore/Identification/TopTwo/BestArm.lean` does it for best
arm identification in an exponential family.

## Main statements

* `TopTwoRule.exists_tsum_measure_compl_ne_top_abs_pullCount_sub_mul_le`: if the leader is good, the
  proportion of pulls of `a` is close to `β`, on good events [JDBdHK22, Lemma 11].
* `TopTwoRule.exists_tsum_measure_compl_ne_top_pullCount_div_mem`: if moreover the challenger avoids
  the over-sampled arms, the proportions of pulls converge to `w` on good events
  [JDBdHK22, Lemma 12].
* `IdentTask.eventually_expectedStoppingTime_topTwo_le`: then `𝔼[τ_δ] ≤ c log (1 / δ)` for all
  small enough `δ`, for every `c > D(θ, w, ¬i)⁻¹`.
* `IdentTask.eventually_expectedStoppingTime_topTwo_le_of_betaCharTime_lt`: for a task whose answers
  are arms, at a model with single correct answer `a` and a `β`-optimal allocation `w`,
  `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > T*_β(θ)`
  [QKR17, Theorem 3; JDBdHK22, Theorem 2].

## Implementation notes

In [JDBdHK22], the properties hold from a random round `S` with `𝔼[S] < ∞` on, and the error
probabilities of the leader and of the challenger are `o(n^{-α})`. Here they hold on *good events*:
for every `ε > 0` there are events `G T` with `∑ T, P((G T)ᶜ) < ∞` on which, for all large `T`, the
error probabilities are at most `ε` at every round `t ∈ [ε T, T)`. The random rounds are the case
`G T = {S ≤ ε T}`, since `∑ T, P(S > ε T) < ∞` when `𝔼[S] < ∞`. The over-sampled arms are described
by the pull counts `N_i(t)` rather than by the cumulative probabilities `Ψ_i(t)` of
[JDBdHK22, Property 6]; the two are within `ε t` of each other on good events.

## References

* [JDBdHK22] M. Jourdan, R. Degenne, D. Baudry, R. de Heide and E. Kaufmann, *Top two algorithms
  revisited*, NeurIPS 2022. Properties, lemmas and theorems in the numbering of arXiv:2206.05979v2.
* [QKR17] C. Qin, D. Klabjan and D. Russo, *Improving the expected improvement algorithm*,
  NeurIPS 2017, Theorem 3.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real Filter

open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α 𝓨 Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [MeasurableSpace 𝓨] {R : TopTwoRule α 𝓨} {β : ℝ}
  {hβ : β ∈ Set.Icc 0 1} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨} {a : α}
  {w : α → ℝ}

/-! ### Convergence of the proportions of pulls -/

namespace TopTwoRule

/-- **The proportion of pulls of a good leader** [JDBdHK22, Lemma 11]. Along a run of a Top Two rule
with parameter `β` against any environment, suppose that for every `ε > 0` there are events `G T`
with `∑ T, P((G T)ᶜ) < ∞` on which, for all large `T`, the leader is the arm `a` with probability at
least `1 - ε` at every round `t ∈ [ε T, T)`. Then for every `ε > 0` there are events `E T` with
`∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, the number of pulls of `a` is within `ε t` of
`β t` at every round `t ∈ [ε T, T]`. -/
theorem exists_tsum_measure_compl_ne_top_abs_pullCount_sub_mul_le
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P)
    (h_leader : ∀ ε > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T,
      ∀ t < T, ε * T ≤ t → 1 - ε ≤ R.leader t (history O A Y t ω) a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T,
      ∀ t ≤ T, ε * T ≤ t → |(pullCount A a t ω : ℝ) - β * t| ≤ ε * t := by
  -- at the level `ε'`, the rounds before `ε' T` are a small proportion of the first `ε T` rounds
  set ε' := min (ε ^ 2 / 4) (ε / 4)
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  have h₁ : ε' ≤ ε ^ 2 / 4 := min_le_left _ _
  have h₂ : ε' ≤ ε / 4 := min_le_right _ _
  obtain ⟨G, hG_sum, hG⟩ := h_leader ε' hε'
  refine ⟨_, tsum_measure_compl_inter_ne_top hG_sum
    (h.tsum_measure_compl_forall_abs_pullCount_sub_sum_policy_le_ne_top hε'), ?_⟩
  filter_upwards [hG, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε')]
    with T hGT hTε ω ⟨hωG, hωD⟩ t htT ht
  rw [div_le_iff₀' hε'] at hTε
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hεT : ε' * T ≤ t := le_trans (by gcongr; linarith) ht
  -- the leader differs from `a` with probability at most `1` at every round, and at most `ε'` from
  -- round `⌈ε' T⌉` on
  have hℓ (k : ℕ) := simplex_subset_Icc (R.leader_mem_simplex k (history O A Y k ω))
  have h_sum : ∑ k ∈ range t, (1 - R.leader k (history O A Y k ω) a) ≤ ⌈ε' * T⌉₊ + ε' * t := by
    rw [← sum_range_add_sum_Ico _ (Nat.ceil_le.2 hεT)]
    gcongr
    · simpa using sum_le_card_nsmul (range ⌈ε' * T⌉₊) _ 1 fun k _ ↦ sub_le_self 1 ((hℓ k).1 a)
    · refine (sum_le_card_nsmul _ _ ε' fun k hk ↦ ?_).trans ?_
      · obtain ⟨hk₁, hk₂⟩ := mem_Ico.1 hk
        linarith [hGT ω hωG k (hk₂.trans_le htT) (Nat.ceil_le.1 hk₁)]
      · rw [Nat.card_Ico, nsmul_eq_mul, mul_comm]
        gcongr
        exact Nat.sub_le _ _
  have h_weights := (R.abs_sum_weights_sub_mul_le hβ (history O A Y · ω) a t).trans
    ((mul_le_of_le_one_left (sum_nonneg fun k _ ↦ sub_nonneg.2 ((hℓ k).2 a))
      (max_le hβ.2 (sub_le_self 1 hβ.1))).trans h_sum)
  have h_dev : |(pullCount A a t ω : ℝ) - ∑ k ∈ range t, R.weights β k (history O A Y k ω) a| ≤
      ε' * t := by
    simpa using hωD t htT hεT a
  have h_ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ ε' * T)
  have h_tri := abs_sub_le (pullCount A a t ω : ℝ)
    (∑ k ∈ range t, R.weights β k (history O A Y k ω) a) (β * t)
  rw [mul_comm (t : ℝ) β] at h_weights
  -- `2 ε' T ≤ ε² T / 2 ≤ ε t / 2` and `2 ε' t ≤ ε t / 2`
  have h₃ : 2 * (ε' * T) ≤ ε * t / 2 := by nlinarith [mul_le_mul_of_nonneg_left ht hε.le]
  have h₄ : ε' * t ≤ ε / 4 * t := by gcongr
  linarith

/-- **Convergence of a Top Two rule to its target allocation** [JDBdHK22, Lemma 12]. Let `w` be an
allocation with `w a = β`. Along a run of a Top Two rule with parameter `β` against any environment,
suppose that for every `ε > 0`, on events `G T` with `∑ T, P((G T)ᶜ) < ∞` and for all large `T`, at
every round `t ∈ [ε T, T)`:
* the leader is `a` with probability at least `1 - ε`;
* for some `κ > 0` that depends only on `ε`, if the number of pulls of `a` is within `κ t` of `β t`,
  every arm `i ≠ a` with at least `(w i + ε) t` pulls is the challenger of `a` with probability at
  most `ε`.

Then for every neighbourhood `V` of `w` there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which,
for all large `T`, the proportions of pulls `N(T) / T` are in `V`. -/
theorem exists_tsum_measure_compl_ne_top_pullCount_div_mem
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P) (hw : w ∈ simplex α) (hwa : w a = β)
    (h_leader : ∀ ε > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T,
      ∀ t < T, ε * T ≤ t → 1 - ε ≤ R.leader t (history O A Y t ω) a)
    (h_challenger : ∀ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t < T, ε * T ≤ t →
        |(pullCount A a t ω : ℝ) - β * t| ≤ κ * t → ∀ i ≠ a, (w i + ε) * t ≤ pullCount A i t ω →
          R.challenger t (history O A Y t ω) a i ≤ ε)
    {V : Set (α → ℝ)} (hV : V ∈ 𝓝 w) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, (fun c ↦ (pullCount A c T ω : ℝ) / T) ∈ V := by
  refine h.exists_tsum_measure_compl_ne_top_pullCount_div_mem hw (fun ε hε ↦ ?_) hV
  -- on the good events of the leader, of the challenger and of the proportion of pulls of `a`, an
  -- over-sampled arm is played with probability at most its target plus `ε`
  obtain ⟨G₁, hG₁_sum, hG₁⟩ := h_leader (ε / 2) (half_pos hε)
  obtain ⟨κ, hκ, G₂, hG₂_sum, hG₂⟩ := h_challenger (ε / 2) (half_pos hε)
  obtain ⟨G₃, hG₃_sum, hG₃⟩ :=
    exists_tsum_measure_compl_ne_top_abs_pullCount_sub_mul_le h h_leader
      (lt_min hκ (half_pos hε))
  refine ⟨_, tsum_measure_compl_inter_ne_top hG₁_sum
    (tsum_measure_compl_inter_ne_top hG₂_sum hG₃_sum), ?_⟩
  filter_upwards [hG₁, hG₂, hG₃] with T h₁ h₂ h₃ ω ⟨hω₁, hω₂, hω₃⟩ t htT ht c hc
  have htε : ε / 2 * T ≤ t := le_trans (by gcongr; linarith) ht
  have hκT : min κ (ε / 2) * T ≤ t := le_trans (by gcongr; exact min_le_right _ _) htε
  have hℓ := h₁ ω hω₁ t htT htε
  have hℓ1 : R.leader t (history O A Y t ω) a ≤ 1 :=
    (simplex_subset_Icc (R.leader_mem_simplex t _)).2 a
  have hC (b : α) := simplex_subset_Icc (R.challenger_mem_simplex t (history O A Y t ω) b)
  rw [measureReal_policy_toAlgorithm_singleton, weights_def]
  rcases eq_or_ne c a with rfl | hca
  · have hψ := (abs_le.1 (abs_topTwoWeights_sub_le hβ (R.leader_mem_simplex t (history O A Y t ω))
      (fun b ↦ ⟨(hC b).1 c, (hC b).2 c⟩) (R.challenger_self t (history O A Y t ω) c))).2
    have hmax : max β (1 - β) ≤ 1 := max_le hβ.2 (by linarith [hβ.1])
    have := mul_le_of_le_one_left (sub_nonneg.2 hℓ1) hmax
    linarith
  · have hψ := topTwoWeights_le_of_ne hβ (R.leader_mem_simplex t (history O A Y t ω))
      (fun b ↦ (hC b).2 c) hca
    have hle : (w c + ε / 2) * t ≤ pullCount A c t ω := le_trans (by gcongr; linarith) hc
    have hc_le := h₂ ω hω₂ t htT htε
      ((h₃ ω hω₃ t htT.le hκT).trans (by gcongr; exact min_le_left _ _)) c hca hle
    have hcoef : (1 - β) * R.leader t (history O A Y t ω) a ≤ 1 :=
      (mul_le_of_le_one_right (sub_nonneg.2 hβ.2) hℓ1).trans (by linarith [hβ.1])
    have := mul_le_of_le_one_left ((hC a).1 c) hcoef
    linarith [(mem_simplex_iff.1 hw).1 c]

end TopTwoRule

/-! ### Sample complexity -/

namespace IdentTask

section

variable {Θ ℐ : Type*} [TopologicalSpace Θ] {mℐ : MeasurableSpace ℐ} (task : IdentTask α Θ ℐ 𝓨)
  (est : (n : ℕ) → Hist Unit α 𝓨 n → Θ) {θ : Θ} {i : ℐ} {rec : Θ → ℐ}
  {hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h)}
  {thr : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | thr δ n h < task.glr (task.plugInCost est) n h (rec (est n h))}} {T₀ : ℕ} {f : ℕ → ℝ}

/-- **Sample complexity of the Top Two algorithm** [QKR17, Theorem 3; JDBdHK22, Theorem 2], for
every task, estimator and target allocation. Let `w` be an allocation with `w a = β` such that
`(θ', w') ↦ D(θ', w', ¬i)` is lower semicontinuous at `(θ, w)` on the allocations of the simplex,
and let the recommendation be `i` near `θ`. Suppose that along a run of the Top Two rule in `env`,
on good events, the estimates converge to `θ`, the leader is `a` with probability close to `1` and
the challenger of `a` avoids the over-sampled arms, as in
`TopTwoRule.exists_tsum_measure_compl_ne_top_pullCount_div_mem`. Then the Top Two algorithm with the
plug-in statistic of the estimator and thresholds `thr δ T h ≤ log (1 / δ) + f T`, for every history
`h`, `T ≥ T₀` and small `δ`, where `f T ≤ ε T` eventually for every `ε > 0`, satisfies
`𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > D(θ, w, ¬i)⁻¹`. -/
theorem eventually_expectedStoppingTime_topTwo_le
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P) (hw : w ∈ simplex α) (hwa : w a = β)
    (h_lsc : LowerSemicontinuousWithinAt (fun q : Θ × (α → ℝ) ↦ task.altCost q.1 q.2 i)
      (Set.univ ×ˢ simplex α) (θ, w))
    (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i)
    (h_est : ∀ U ∈ 𝓝 θ, ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧
      ∀ᶠ T in atTop, ∀ ω ∈ G T, est T (history O A Y T ω) ∈ U)
    (h_leader : ∀ ε > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T,
      ∀ t < T, ε * T ≤ t → 1 - ε ≤ R.leader t (history O A Y t ω) a)
    (h_challenger : ∀ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t < T, ε * T ≤ t →
        |(pullCount A a t ω : ℝ) - β * t| ≤ κ * t → ∀ i ≠ a, (w i + ε) * t ≤ pullCount A i t ω →
          R.challenger t (history O A Y t ω) a i ≤ ε)
    {c : ℝ≥0} (hc : (task.altCost θ w i)⁻¹ < c) (hf : ∀ ε > 0, ∀ᶠ T in atTop, f T ≤ ε * T)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ T ≥ T₀, ∀ h, thr δ T h ≤ ENNReal.ofReal (log (1 / δ) + f T)) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.topTwo (task.plugInCost est) R hβ (thr δ)
      (fun n h ↦ rec (est n h)) hrec (hstop δ)) env ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  simp only [topTwo_def]
  refine task.eventually_expectedStoppingTime_glrt_plugInCost_le est (R.toAlgorithm hβ) h
    (isCompact_singleton (x := w)) (fun v hv ↦ (Set.mem_singleton_iff.1 hv) ▸ h_lsc) hrec_eq ?_
    (by rwa [_root_.iInf_singleton]) (isAsymptoticallyTightOn_univ_of_le_log_add hf hthr)
  intro U hU V hV
  obtain ⟨G, hG_sum, hG⟩ := h_est U hU
  obtain ⟨E, hE_sum, hE⟩ := TopTwoRule.exists_tsum_measure_compl_ne_top_pullCount_div_mem h hw hwa
    h_leader h_challenger (nhdsSet_singleton (x := w) ▸ hV)
  refine ⟨_, tsum_measure_compl_inter_ne_top hG_sum hE_sum, ?_⟩
  filter_upwards [hG, hE] with T hGT hET ω hω
  exact ⟨hGT ω hω.1, hET ω hω.2, Set.mem_univ _⟩

end

variable {Θ : Type*} [TopologicalSpace Θ] (task : IdentTask α Θ α 𝓨)
  (est : (n : ℕ) → Hist Unit α 𝓨 n → Θ) {θ : Θ} {rec : Θ → α}
  {hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h)}
  {thr : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | thr δ n h < task.glr (task.plugInCost est) n h (rec (est n h))}} {T₀ : ℕ} {f : ℕ → ℝ}

/-- **Sample complexity of the Top Two algorithm at the `β`-characteristic time**
[QKR17, Theorem 3; JDBdHK22, Theorem 2], for a task whose answers are arms, at a model `θ` with
single correct answer `a`. Under the assumptions of
`IdentTask.eventually_expectedStoppingTime_topTwo_le` for a `β`-optimal allocation `w` of the answer
`a` with the arm `a`, the Top Two algorithm satisfies `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough
`δ`, for every `c > T*_β(θ)`: `limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*_β(θ)`. -/
theorem eventually_expectedStoppingTime_topTwo_le_of_betaCharTime_lt
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P) (hcorrect : task.correct θ = {a})
    (hw : w ∈ task.betaOptAlloc θ a a β)
    (h_lsc : LowerSemicontinuousWithinAt (fun q : Θ × (α → ℝ) ↦ task.altCost q.1 q.2 a)
      (Set.univ ×ˢ simplex α) (θ, w))
    (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = a)
    (h_est : ∀ U ∈ 𝓝 θ, ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧
      ∀ᶠ T in atTop, ∀ ω ∈ G T, est T (history O A Y T ω) ∈ U)
    (h_leader : ∀ ε > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T,
      ∀ t < T, ε * T ≤ t → 1 - ε ≤ R.leader t (history O A Y t ω) a)
    (h_challenger : ∀ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t < T, ε * T ≤ t →
        |(pullCount A a t ω : ℝ) - β * t| ≤ κ * t → ∀ i ≠ a, (w i + ε) * t ≤ pullCount A i t ω →
          R.challenger t (history O A Y t ω) a i ≤ ε)
    {c : ℝ≥0} (hc : task.betaCharTime θ β < c) (hf : ∀ ε > 0, ∀ᶠ T in atTop, f T ≤ ε * T)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ T ≥ T₀, ∀ h, thr δ T h ≤ ENNReal.ofReal (log (1 / δ) + f T)) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.topTwo (task.plugInCost est) R hβ (thr δ)
      (fun n h ↦ rec (est n h)) hrec (hstop δ)) env ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  obtain ⟨hws, hwa, hw_opt⟩ := task.mem_betaOptAlloc_iff.1 hw
  -- at a `β`-optimal allocation, `D(θ, w, ¬a)⁻¹ = D_β(θ, ¬a)⁻¹ = T*_β(θ)`
  rw [task.betaCharTime_eq_inv_betaAnswerValue hcorrect, ← hw_opt] at hc
  exact task.eventually_expectedStoppingTime_topTwo_le est h hws hwa h_lsc hrec_eq h_est h_leader
    h_challenger hc hf hthr

end IdentTask

end LMLExplore.Identification
