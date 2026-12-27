/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Recommendation
public import LMLExplore.Identification.Task.TopTwo.BestArm
public import LMLExplore.Identification.TopTwo.Exploration
public import LMLExplore.Identification.TopTwo.SampleComplexity
import LMLExplore.Identification.Task.BestArm.Gaussian.Basic
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli
import LMLExplore.Probability.Distributions.ExponentialFamily.Gaussian
import LMLExplore.Topology.Instances.Real.Lemmas
import LMLExplore.Topology.Order.OrderClosed

/-!
# Top Two sampling rules on best arm identification

The reduction of `LMLExplore/Identification/TopTwo/SampleComplexity.lean` bounds the expected
stopping time of a Top Two algorithm by the `β`-characteristic time, for a leader that is close to
the best arm and a challenger that avoids the over-sampled arms. This file verifies these two
properties on best arm identification, for the *consistent leaders*
(`LMLExplore/Identification/TopTwo/Leader.lean`), such as the *empirical best leader* `argmax μ̂`,
and the *transportation cost challengers* of [JDBdHK22, Figure 2]. For `β ∈ (0, 1)` and arms with
pairwise distinct means, these rules pull every arm linearly often on good events
(`LMLExplore/Identification/TopTwo/Exploration.lean`), and the bound on the expected stopping time
has no hypothesis on the runs of the algorithm.

The models are vectors of means `μ : α → ℝ` of arms in one exponential family `(ρ, T)` with
divergence `d`, the task `(baiTask ν id).restrict {μ | ∀ c, μ c ∈ ρ.expFamilyMeans T}`, and `μ` has
a unique best arm `a`. After `n` rounds, with empirical means `μ̂` and numbers of pulls `N`, the
*transportation cost* from the arm `b` to the arm `j` is
`W(b, j) = N_b d(μ̂_b, m) + N_j d(μ̂_j, m)`, where `m` is the mean of `μ̂_b` and `μ̂_j` weighted by
`N_b` and `N_j` (`MeasureTheory.Measure.expFamilyPairCost`). The challenger of the leader `b`
minimizes over the arms `j ≠ b` a cost between `W(b, j)` and `W(b, j) + g n`, with `g n ≤ ε n`
eventually for every `ε > 0`:
* `W(b, j)` itself, the challenger TC, with `g = 0`;
* `W(b, j) + log N_j`, the penalized challenger TCI, with `g n = log n`.

## Main statements

* `exists_costChallenger_ne_of_mem_betaOptAlloc`: when the empirical means are close to `μ` and the
  proportion of pulls of `a` is close to `β`, the transportation cost challengers of `a` are never
  over-sampled arms [JDBdHK22, Lemmas 20 and 22].
* `limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le_of_le_pullCount`: the Top Two
  algorithms with a consistent leader and a transportation cost challenger satisfy
  `limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)` at every `μ` with a unique best arm at which
  they explore enough.
* `limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le_of_isConsistentLeader`: they
  satisfy this bound for `β ∈ (0, 1)` at every `μ` with pairwise distinct means. The case of the
  empirical best leader, `limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le`, is the
  counterpart of [JDBdHK22, Corollary 1] for exponential families.
* `limsup_expectedStoppingTime_topTwo_baiTask_gaussianBandit_div_log_le_of_isConsistentLeader`: the
  bound for Gaussian arms with a common variance and pairwise distinct means. The case of the
  empirical best leader is `limsup_expectedStoppingTime_topTwo_baiTask_gaussianBandit_div_log_le`,
  and the case of the Thompson sampling leader is in
  `LMLExplore/Identification/TopTwo/ThompsonSampling.lean`.

## Implementation notes

An algorithm explores enough if for every `ε > 0`, on good events, every arm has at least `m T`
pulls at every round `t ∈ [ε T, T]`, where `m T` is large compared with `log T`. This is what the
convergence of the empirical means needs (`LMLExplore/Identification/ForcedExploration.lean`).

## References

* [JDBdHK22] M. Jourdan, R. Degenne, D. Baudry, R. de Heide and E. Kaufmann, *Top two algorithms
  revisited*, NeurIPS 2022. Properties, lemmas and theorems in the numbering of arXiv:2206.05979v2.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Real Filter Topology

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {ν : (α → ℝ) → Kernel α ℝ} [∀ μ, IsMarkovKernel (ν μ)]
  {ρ : Measure ℝ} {T : ℝ → ℝ} {μ : α → ℝ} {a : α} {β : ℝ}
  {L : (n : ℕ) → Kernel (Hist Unit α ℝ n) α} [∀ n, IsMarkovKernel (L n)]
  {cost : (n : ℕ) → Hist Unit α ℝ n → α → α → ℝ≥0∞} {g : ℕ → ℝ}

omit [MeasurableSingletonClass α] in
/-- **The transportation cost challengers avoid the over-sampled arms**
[JDBdHK22, Lemmas 20 and 22]. Let the arms be in one nondegenerate exponential family `(ρ, T)` with
divergence `d`, let `μ` be a vector of means of the family with unique best arm `a`, let `β > 0` and
let `w` be a `β`-optimal allocation. Let `g n ≤ ε n` eventually for every `ε > 0`. Then for every
`ε > 0` there are `κ > 0` and a neighbourhood `U` of `μ` such that, for all large `n` and every
history of `n` rounds, if the empirical means are in `U` and the number of pulls of `a` is within
`κ n` of `β n`, no arm `i ≠ a` with at least `(w i + ε) n` pulls is the challenger of `a` that
minimizes a cost, for every cost of the pairs `(a, j)` which is between the transportation cost
`W(a, j)` and `W(a, j) + g n` if the empirical means are means of the family that are largest at
`a`. -/
theorem exists_costChallenger_ne_of_mem_betaOptAlloc
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) {w : α → ℝ}
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ U ∈ 𝓝 μ, ∀ᶠ n : ℕ in atTop, ∀ h : Hist Unit α ℝ n, empMean' n h ∈ U →
      |(pullCount' n h a : ℝ) - β * n| ≤ κ * n → ∀ cost : α → α → ℝ≥0∞,
        ((∀ c, empMean' n h c ∈ ρ.expFamilyMeans T) → (∀ c, empMean' n h c ≤ empMean' n h a) →
          ∀ j ≠ a, cost a j ∈ Set.Icc
            (ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h j)
              (pullCount' n h a) (pullCount' n h j)))
            (ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h j)
              (pullCount' n h a) (pullCount' n h j) + g n))) →
        ∀ i ≠ a, (w i + ε) * n ≤ pullCount' n h i → TopTwoRule.costChallenger cost a ≠ i := by
  obtain ⟨κ, hκ, h_gap⟩ :=
    exists_forall_exists_pairCost_add_lt_of_mem_betaOptAlloc ν
      (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT)
      Measure.convex_expFamilyMeans.ordConnected hμ hν ha hβ hw hε
  have h_best : ∀ᶠ μ' : α → ℝ in 𝓝 μ, ∀ c, μ' c ≤ μ' a := by
    filter_upwards [eventually_forall_ne_lt_of_tendsto (fun c ↦ (continuous_apply c).tendsto μ) ha]
      with μ' h c
    rcases eq_or_ne c a with rfl | hc
    exacts [le_rfl, (h c hc).le]
  refine ⟨κ, hκ, _, (h_gap.and h_best).and
    (Measure.setOf_forall_mem_expFamilyMeans_mem_nhds (fun _ ↦ hT) hμ), ?_⟩
  filter_upwards [hg κ hκ, eventually_gt_atTop 0] with n hgn hn h hU hna cost hcost i hi hni hchal
  obtain ⟨⟨hU_gap, hU_best⟩, hU_mem⟩ := hU
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set p : α → ℝ := fun c ↦ (pullCount' n h c : ℝ) / n
  have hp (c : α) : n * p c = pullCount' n h c := mul_div_cancel₀ _ hn'.ne'
  -- some arm `j ≠ a` has a cost smaller than that of `i` by more than `κ n ≥ g n`
  obtain ⟨j, hja, hj⟩ := hU_gap p (pullCount'_div_mem_simplex h hn.ne') (by
      rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm (n : ℝ)]
      exact hna) i hi ((le_div_iff₀ hn').2 hni)
  rw [pairCost_expFamilyDiv hT (hU_mem a) (hU_mem j) (by positivity) (by positivity),
    pairCost_expFamilyDiv hT (hU_mem a) (hU_mem i) (by positivity) (by positivity)] at hj
  have h_cost (b : α) : ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h b) (pullCount' n h a)
      (pullCount' n h b) =
        n * ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h b) (p a) (p b) := by
    rw [← Measure.expFamilyPairCost_mul, hp, hp]
  -- so that `i` does not minimize the cost
  have h_min := hchal ▸ TopTwoRule.cost_costChallenger_le cost hja
  have h_le := (hcost hU_mem hU_best i hi).1.trans (h_min.trans (hcost hU_mem hU_best j hja).2)
  have h_pos : 0 < ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h i) (pullCount' n h a)
      (pullCount' n h i) := by
    rw [h_cost]
    have := Measure.expFamilyPairCost_nonneg (hU_mem a) (hU_mem j)
      (by positivity : 0 ≤ p a) (by positivity : 0 ≤ p j)
    exact mul_pos hn' (by linarith)
  rw [ENNReal.ofReal_le_ofReal_iff' , or_iff_left h_pos.not_ge, h_cost, h_cost] at h_le
  nlinarith

omit [Fintype α] [Nontrivial α] in
/-- **The leader is the best arm.** Let `a` be the unique best arm of `μ`. Suppose that on good
events, for all large `T`, every arm has at least `m T` pulls and the empirical means are close to
`μ` at the rounds `t ∈ [ε T, T]`, with `m T / log T → ∞`. Then on good events a consistent leader is
`a` with probability at least `1 - ε` at these rounds. -/
private lemma exists_tsum_measure_compl_ne_top_one_sub_le_leader [Finite α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (hL : TopTwoRule.IsConsistentLeader L) (ha : ∀ b ≠ a, μ b < μ a) {ε : ℝ} (hε : 0 < ε)
    (h_explore : ∃ m : ℕ → ℕ, Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop ∧
      ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t ≤ T, ε * T ≤ t →
        ∀ c, m T ≤ pullCount A c t ω)
    (h_mean : ∀ U ∈ 𝓝 μ, ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ T : ℕ, ∀ ω ∈ E T, ∀ t : ℕ,
      ε * T ≤ t → empMean' t (history O A Y t ω) ∈ U) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t < T, ε * T ≤ t →
      1 - ε ≤ (L t (history O A Y t ω)).real {a} := by
  obtain ⟨r, hr, h_gap⟩ := exists_pos_eventually_forall_ne_add_le_of_tendsto
    (fun c ↦ (continuous_apply c).tendsto μ) ha
  obtain ⟨m, hm, G, hG_sum, hG⟩ := h_explore
  obtain ⟨E, hE_sum, hE⟩ := h_mean _ h_gap
  refine ⟨_, tsum_measure_compl_inter_ne_top hG_sum hE_sum, ?_⟩
  filter_upwards [hG, hL.eventually_forall_one_sub_le_measureReal hm hr hε]
    with T hGT hLT ω hω t htT ht
  refine hLT t htT.le _ a (fun c ↦ ?_) (hE T ω hω.2 t ht)
  rw [← pullCount_eq_pullCount']
  exact hGT ω hω.1 t htT.le ht c

/-- **Sample complexity of the Top Two algorithms on best arm identification**
[JDBdHK22, Theorem 2], under sufficient exploration. Let the arms be in one nondegenerate
exponential family `(ρ, T)` with divergence `d`, in the sense that
`KL(ν_c(μ), ν_c(μ')) = d(μ c, μ' c)` for all vectors of means `μ`, `μ'` of the family, let `μ` be a
vector of means of the family with unique best arm `a`, whose arms have rewards dominated on
`Set.univ` by the members of the family of means `μ c`, and let `β ∈ (0, 1]`. Let the leader be
consistent and let the challenger of the leader `b` minimize a cost over the arms `j ≠ b`. For
every history and every arm `b` that is the leader with positive probability, let this cost be
between the transportation cost `W(b, j)` and `W(b, j) + g n` if the empirical means are means of
the family that are largest at `b`, with `g n ≤ ε n` eventually for every `ε > 0`. Suppose that
along a run of the rule, for every `ε > 0`, on events `G T` with `∑ T, P((G T)ᶜ) < ∞` and for all
large `T`, every arm has at least `m T` pulls at every round `t ∈ [ε T, T]`, with
`m T / log T → ∞`, and let the recommendation answer a best arm of every admissible model. Then for
thresholds `thr δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with `r n = O(n ^ p)`, the Top Two algorithm
with the empirical means as estimator satisfies
`limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)`. -/
theorem limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le_of_le_pullCount
    {hβ : β ∈ Set.Icc 0 1} {hcost : ∀ n b j, Measurable fun h ↦ cost n h b j}
    {rec : (α → ℝ) → α}
    {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
    {thr : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
    {hstop : ∀ δ n, MeasurableSet {h | thr δ n h <
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).glr
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).plugInCost empMean') n h
        (rec (empMean' n h))}}
    {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) → (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (ha : ∀ b ≠ a, μ b < μ a)
    (hνμ : ∀ c, MGFDominatedOn id (ν μ c) T (ρ.expFamily T (ρ.natParam T (μ c))) Set.univ)
    (hβ0 : 0 < β) (hL : TopTwoRule.IsConsistentLeader L)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h b, L n h {b} ≠ 0 → (∀ c, empMean' n h c ∈ ρ.expFamilyMeans T) →
      (∀ c, empMean' n h c ≤ empMean' n h b) → ∀ j ≠ b, ENNReal.ofReal (ρ.expFamilyPairCost T
        (empMean' n h b) (empMean' n h j) (pullCount' n h b) (pullCount' n h j)) ≤ cost n h b j)
    (hcost_le : ∀ n h b, L n h {b} ≠ 0 → (∀ c, empMean' n h c ∈ ρ.expFamilyMeans T) →
      (∀ c, empMean' n h c ≤ empMean' n h b) → ∀ j ≠ b, cost n h b j ≤
        ENNReal.ofReal (ρ.expFamilyPairCost T
          (empMean' n h b) (empMean' n h j) (pullCount' n h b) (pullCount' n h j) + g n))
    (h : IsAlgEnvSeq O A Y ((TopTwoRule.ofKernelCost L cost hcost).toAlgorithm hβ)
      (Environment.bandit (ν μ)) P)
    (h_explore : ∀ ε > (0 : ℝ), ∃ m : ℕ → ℕ, Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop ∧
      ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t ≤ T, ε * T ≤ t →
        ∀ c, m T ≤ pullCount A c t ω)
    (hrec_correct : ∀ μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).M,
      rec μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).correct μ')
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, thr δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).topTwo
          (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).plugInCost empMean')
          (TopTwoRule.ofKernelCost L cost hcost) hβ (thr δ)
          (fun n h ↦ rec (empMean' n h)) hrec (hstop δ)) (Environment.bandit (ν μ)) /
        ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaCharTime μ β := by
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}
  have hcorrect : task.correct μ = {a} := by
    rw [IdentTask.correct_restrict, correct_baiTask_eq_singleton_iff]
    exact ha
  obtain ⟨b, hba⟩ := exists_ne a
  obtain ⟨w, hw_eq⟩ := exists_betaOptAlloc_baiTask_restrict_eq_singleton ν
    (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT)
    Measure.convex_expFamilyMeans.ordConnected hμ (hν μ · hμ) ha hba ⟨hβ0, hβ.2⟩
  have hw : w ∈ task.betaOptAlloc μ a a β := hw_eq ▸ Set.mem_singleton w
  -- Step 1: on good events, the empirical means are close to `μ` from round `ε T` on.
  have h_mean {ε : ℝ} (hε : 0 < ε) {U : Set (α → ℝ)} (hU : U ∈ 𝓝 μ) :
      ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ T : ℕ, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
        empMean' t (history O A Y t ω) ∈ U := by
    obtain ⟨m, hm, G, hG_sum, hG⟩ := h_explore (min ε 1) (lt_min hε one_pos)
    exact exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem h measurable_id (fun _ ↦ hT)
      hμ hνμ (min_le_left _ _) (min_le_right _ _) hG_sum hG hm hU
  -- Step 2: the leader is `a` with probability close to `1`.
  have h_leader {ε : ℝ} (hε : 0 < ε) := exists_tsum_measure_compl_ne_top_one_sub_le_leader
    (O := O) (A := A) (Y := Y) hL ha hε (h_explore ε hε) fun U hU ↦ h_mean hε hU
  refine limsup_expectedStoppingTime_div_log_le fun c hc ↦ ?_
  refine task.eventually_expectedStoppingTime_topTwo_le_of_betaCharTime_lt empMean'
    (T₀ := n₀) h hcorrect hw (continuousWithinAt_altCost_baiTask_restrict ν
      (fun _ ↦ isDivergenceOn_expFamilyDiv hT) Measure.convex_expFamilyMeans.ordConnected hν hμ ha
      (task.mem_betaOptAlloc_iff.1 hw).1).lowerSemicontinuousWithinAt
    (eventually_eq_of_forall_mem_correct_baiTask_restrict ν continuous_apply
      (Measure.setOf_forall_mem_expFamilyMeans_mem_nhds (fun _ ↦ hT) hμ) hrec_correct ha)
    (fun U hU ↦ ?_) (fun ε hε ↦ by simpa using h_leader hε) (fun ε hε ↦ ?_) hc
    (fun ε hε ↦ eventually_log_le_mul_of_isBigO hr hε) ?_
  · -- Step 3: the estimates converge.
    obtain ⟨E, hE_sum, hE⟩ := h_mean one_pos hU
    exact ⟨E, hE_sum, .of_forall fun T ω hω ↦ hE T ω hω T (one_mul _).le⟩
  · -- Step 4: the challenger avoids the over-sampled arms.
    obtain ⟨κ, hκ, U, hU, hn⟩ := exists_costChallenger_ne_of_mem_betaOptAlloc hT hμ (hν μ · hμ) ha
      hβ0 hw hg hε
    obtain ⟨E, hE_sum, hE⟩ := h_mean hε hU
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hn
    -- on good events `a` is the leader with positive probability, so its costs are controlled
    obtain ⟨G, hG_sum, hG⟩ := h_leader (lt_min hε (half_pos one_pos) : 0 < min ε (1 / 2))
    refine ⟨κ, hκ, _, tsum_measure_compl_inter_ne_top hE_sum hG_sum, ?_⟩
    filter_upwards [hG, (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop
      (n₁ : ℝ)] with T hGT hTn ω hω t htT ht hNa i hi hNi
    rw [pullCount_eq_pullCount' (O := O) (R' := Y)] at hNa hNi
    have h_half := hGT ω hω.2 t htT (le_trans (by gcongr; exact min_le_left _ _) ht)
    have hLa : L t (history O A Y t ω) {a} ≠ 0 :=
      (measureReal_ne_zero_iff).1 (h_half.trans_lt' (by linarith [min_le_right ε (1 / 2)])).ne'
    have h_ne := hn₁ t (Nat.cast_le.1 (hTn.trans ht)) _ (hE T ω hω.1 t ht) hNa _
      (fun h_mem h_best j hj ↦
        ⟨hcost_ge t _ a hLa h_mem h_best j hj, hcost_le t _ a hLa h_mem h_best j hj⟩) i hi hNi
    rw [TopTwoRule.challenger_ofKernelCost, Pi.single_eq_of_ne h_ne.symm]
    exact hε.le
  · filter_upwards [hthr, Ioo_mem_nhdsGT one_pos] with δ hδthr hδ n hn h
    exact (hδthr n hn h).trans
      (ENNReal.ofReal_le_ofReal (log_div_le_log_one_div_add_log _ hδ.1 hδ.2.le))

/-- **Sample complexity of the Top Two algorithms with a consistent leader and a transportation cost
challenger**, on best arm identification: the counterpart of [JDBdHK22, Theorem 2] for these
challengers and exponential families. Let the arms be in one nondegenerate exponential family
`(ρ, T)` with divergence `d` and extended divergence `dbar`, in the sense that
`KL(ν_c(μ), ν_c(μ')) = d(μ c, μ' c)` for all vectors of means `μ`, `μ'` of the family. Let `μ` be a
vector of pairwise distinct means of the family with best arm `a`, whose arms have rewards dominated
on `Set.univ` by the members of the family of means `μ c`, and let `β ∈ (0, 1)`. Let the leader be
consistent and let the challenger of the leader `b` minimize a cost over the arms `j ≠ b`, with, for
every history and every arm `b` that is the leader with positive probability and whose empirical
mean is in the family:
* a cost of `j` between the transportation cost `W(b, j)` and `W(b, j) + g n` if the empirical mean
  of `j` is in the family and at most that of `b`;
* a cost of `j` at most `N_j dbar(μ̂_j, μ̂_b) + g n` in every case;

where `g n ≤ ε n` eventually for every `ε > 0`. Let the recommendation answer a best arm of every
admissible model. Then for thresholds `thr δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with
`r n = O(n ^ p)`, the Top Two algorithm with the empirical means as estimator satisfies
`limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)`. -/
theorem limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le_of_isConsistentLeader
    {hβ : β ∈ Set.Icc 0 1} {hcost : ∀ n b j, Measurable fun h ↦ cost n h b j}
    {rec : (α → ℝ) → α}
    {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
    {thr : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
    {hstop : ∀ δ n, MeasurableSet {h | thr δ n h <
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).glr
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).plugInCost empMean') n h
        (rec (empMean' n h))}}
    {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ}
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) → (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (hμ_inj : Function.Injective μ) (ha : ∀ b, μ b ≤ μ a)
    (hνμ : ∀ c, MGFDominatedOn id (ν μ c) T (ρ.expFamily T (ρ.natParam T (μ c))) Set.univ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : TopTwoRule.IsConsistentLeader L)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h b, L n h {b} ≠ 0 → empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b,
      empMean' n h j ≤ empMean' n h b → empMean' n h j ∈ ρ.expFamilyMeans T →
        ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h j)
          (pullCount' n h b) (pullCount' n h j)) ≤ cost n h b j)
    (hcost_le : ∀ n h b, L n h {b} ≠ 0 → empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b,
      empMean' n h j ≤ empMean' n h b → empMean' n h j ∈ ρ.expFamilyMeans T →
        cost n h b j ≤ ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h j)
          (pullCount' n h b) (pullCount' n h j) + g n))
    (hcost_le_rate : ∀ n h b, L n h {b} ≠ 0 → empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b,
      cost n h b j ≤ pullCount' n h j * ρ.expFamilyRate T (empMean' n h j) (empMean' n h b) +
        ENNReal.ofReal (g n))
    (hrec_correct : ∀ μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).M,
      rec μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).correct μ')
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, thr δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).topTwo
          (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).plugInCost empMean')
          (TopTwoRule.ofKernelCost L cost hcost) hβ (thr δ)
          (fun n h ↦ rec (empMean' n h)) hrec (hstop δ)) (Environment.bandit (ν μ)) /
        ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaCharTime μ β := by
  have h_run := IT.isAlgEnvSeq_trajMeasure
    ((TopTwoRule.ofKernelCost L cost hcost).toAlgorithm hβ) (Environment.bandit (ν μ))
  refine limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le_of_le_pullCount hT hν hμ
    (fun b hb ↦ (ha b).lt_of_ne (hμ_inj.ne hb)) hνμ hβ0 hL hg
    (fun n h b hLb hh hb j hj ↦ hcost_ge n h b hLb (hh b) j hj (hb j) (hh j))
    (fun n h b hLb hh hb j hj ↦ hcost_le n h b hLb (hh b) j hj (hb j) (hh j)) h_run (fun ε hε ↦ ?_)
    hrec_correct hr hthr
  -- the exploration is linear, hence faster than logarithmic
  obtain ⟨c, hc, E, hE_sum, hE⟩ :=
    TopTwoRule.exists_tsum_measure_compl_ne_top_mul_le_pullCount_ofKernelCost hT hμ hμ_inj hνμ hβ0
      hβ1 hL hg hcost_ge hcost_le_rate h_run hε
  exact ⟨fun T ↦ ⌈c * T⌉₊, tendsto_natCeil_mul_div_log hc, E, hE_sum,
    hE.mono fun T hT ω hω t htT ht c ↦ Nat.ceil_le.2 (hT ω hω t htT ht c)⟩

/-- **Sample complexity of the Top Two algorithms with the empirical best leader and a
transportation cost challenger**, on best arm identification: the counterpart of
[JDBdHK22, Corollary 1] for exponential families. Let the arms be in one nondegenerate exponential
family `(ρ, T)` with divergence `d` and extended divergence
`dbar`, in the sense that `KL(ν_c(μ), ν_c(μ')) = d(μ c, μ' c)` for all vectors of means `μ`, `μ'` of
the family. Let `μ` be a vector of pairwise distinct means of the family with best arm `a`, whose
arms have rewards dominated on `Set.univ` by the members of the family of means `μ c`, and let
`β ∈ (0, 1)`. Let the leader be the empirical best arm and let the challenger of the leader `b`
minimize a cost over the arms `j ≠ b`, with, for every history whose empirical means are largest at
`b` and in the family at `b`:
* a cost of `j` between the transportation cost `W(b, j)` and `W(b, j) + g n` if the empirical mean
  of `j` is in the family;
* a cost of `j` at most `N_j dbar(μ̂_j, μ̂_b) + g n` in every case;

where `g n ≤ ε n` eventually for every `ε > 0`. Let the recommendation answer a best arm of every
admissible model. Then for thresholds `thr δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with
`r n = O(n ^ p)`, the Top Two algorithm with the empirical means as estimator satisfies
`limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)`. -/
theorem limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le
    {hβ : β ∈ Set.Icc 0 1} {hidx : ∀ n b, Measurable fun h : Hist Unit α ℝ n ↦ empMean' n h b}
    {hcost : ∀ n b j, Measurable fun h ↦ cost n h b j} {rec : (α → ℝ) → α}
    {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
    {thr : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
    {hstop : ∀ δ n, MeasurableSet {h | thr δ n h <
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).glr
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).plugInCost empMean') n h
        (rec (empMean' n h))}}
    {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ}
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) → (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (hμ_inj : Function.Injective μ) (ha : ∀ b, μ b ≤ μ a)
    (hνμ : ∀ c, MGFDominatedOn id (ν μ c) T (ρ.expFamily T (ρ.natParam T (μ c))) Set.univ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) →
      empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b, empMean' n h j ∈ ρ.expFamilyMeans T →
        ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h j)
          (pullCount' n h b) (pullCount' n h j)) ≤ cost n h b j)
    (hcost_le : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) →
      empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b, empMean' n h j ∈ ρ.expFamilyMeans T →
        cost n h b j ≤ ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h j)
          (pullCount' n h b) (pullCount' n h j) + g n))
    (hcost_le_rate : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) →
      empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b, cost n h b j ≤
        pullCount' n h j * ρ.expFamilyRate T (empMean' n h j) (empMean' n h b) +
          ENNReal.ofReal (g n))
    (hrec_correct : ∀ μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).M,
      rec μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).correct μ')
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, thr δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).topTwo
          (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).plugInCost empMean')
          (TopTwoRule.ofIndexCost empMean' cost hidx hcost) hβ (thr δ)
          (fun n h ↦ rec (empMean' n h)) hrec (hstop δ)) (Environment.bandit (ν μ)) /
        ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaCharTime μ β := by
  simp only [TopTwoRule.ofIndexCost_def]
  exact limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le_of_isConsistentLeader hT hν
    hμ hμ_inj ha hνμ hβ0 hβ1 (TopTwoRule.isConsistentLeader_deterministic_argmax_empMean' _) hg
    (fun n h b hLb hbT j hj _ ↦ hcost_ge n h b
      (TopTwoRule.empMean'_le_of_deterministic_argmax_empMean'_ne_zero hLb) hbT j hj)
    (fun n h b hLb hbT j hj _ ↦ hcost_le n h b
      (TopTwoRule.empMean'_le_of_deterministic_argmax_empMean'_ne_zero hLb) hbT j hj)
    (fun n h b hLb ↦ hcost_le_rate n h b
      (TopTwoRule.empMean'_le_of_deterministic_argmax_empMean'_ne_zero hLb)) hrec_correct hr hthr

/-- **Asymptotic `β`-optimality of the Top Two algorithms with a consistent leader and a
transportation cost challenger, for Gaussian arms.** Let the arms be Gaussian with a common variance
`σ2 ≠ 0` and pairwise distinct means `μ`, with best arm `a`, and let `β ∈ (0, 1)`. Let the leader be
consistent and let the challenger of the leader `b` minimize a cost over the arms `j ≠ b`. With
`W(b, j) = N_b N_j (μ̂_b - μ̂_j)² / (2 σ2 (N_b + N_j))`, for every history and every arm `b` that is
the leader with positive probability, let the cost of `j` be at most `W(b, j) + g n`, and at least
`W(b, j)` if the empirical mean of `j` is at most that of `b`, with `g n ≤ ε n` eventually for every
`ε > 0`. Let the recommendation answer a best arm of every vector of means with a unique best arm.
Then for thresholds `thr δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with `r n = O(n ^ p)`, the Top Two
algorithm with the empirical means as estimator satisfies
`limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)`. -/
theorem limsup_expectedStoppingTime_topTwo_baiTask_gaussianBandit_div_log_le_of_isConsistentLeader
    {σ2 : ℝ≥0} {hβ : β ∈ Set.Icc 0 1} {hcost : ∀ n b j, Measurable fun h ↦ cost n h b j}
    {rec : (α → ℝ) → α}
    {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
    {thr : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
    {hstop : ∀ δ n, MeasurableSet {h | thr δ n h < (baiTask (Bandits.gaussianBandit · σ2) id).glr
      ((baiTask (Bandits.gaussianBandit · σ2) id).plugInCost empMean') n h (rec (empMean' n h))}}
    {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ} (hσ2 : σ2 ≠ 0) (hμ_inj : Function.Injective μ)
    (ha : ∀ b, μ b ≤ μ a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hL : TopTwoRule.IsConsistentLeader L)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h b, L n h {b} ≠ 0 → ∀ j ≠ b, empMean' n h j ≤ empMean' n h b →
      ENNReal.ofReal (pullCount' n h b * pullCount' n h j * (empMean' n h b - empMean' n h j) ^ 2 /
        (2 * σ2 * (pullCount' n h b + pullCount' n h j))) ≤ cost n h b j)
    (hcost_le : ∀ n h b, L n h {b} ≠ 0 → ∀ j ≠ b, cost n h b j ≤
      ENNReal.ofReal (pullCount' n h b * pullCount' n h j * (empMean' n h b - empMean' n h j) ^ 2 /
        (2 * σ2 * (pullCount' n h b + pullCount' n h j)) + g n))
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, thr δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        ((baiTask (Bandits.gaussianBandit · σ2) id).topTwo
          ((baiTask (Bandits.gaussianBandit · σ2) id).plugInCost empMean')
          (TopTwoRule.ofKernelCost L cost hcost) hβ (thr δ)
          (fun n h ↦ rec (empMean' n h)) hrec (hstop δ))
          (Environment.bandit (Bandits.gaussianBandit μ σ2)) /
        ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      (baiTask (Bandits.gaussianBandit · σ2) id).betaCharTime μ β := by
  have h_mem := mem_expFamilyMeans_gaussianReal 0 hσ2
  have h_task := restrict_baiTask_gaussianBandit (α := α) hσ2
  have h_cost (n : ℕ) (h : Hist Unit α ℝ n) (b j : α) := expFamilyPairCost_gaussianReal 0 hσ2
    (Nat.cast_nonneg (pullCount' n h b)) (Nat.cast_nonneg (pullCount' n h j))
    (empMean' n h b) (empMean' n h j)
  simp only [← h_cost] at hcost_ge hcost_le
  have h := limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le_of_isConsistentLeader
    (hβ := hβ) (hcost := hcost) (hrec := hrec) (thr := thr) (n₀ := n₀)
    (ν := (Bandits.gaussianBandit · σ2)) (hstop := by simpa only [h_task] using hstop)
    (not_ae_eq_const_gaussianReal 0 hσ2)
    (fun μ μ' _ _ ↦ Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2 μ μ')
    (fun c ↦ h_mem (μ c)) hμ_inj ha (Bandits.mgfDominatedOn_gaussianBandit hσ2 μ) hβ0 hβ1 hL hg
    (fun n h b hb _ j hj hjb _ ↦ hcost_ge n h b hb j hj hjb)
    (fun n h b hb _ j hj _ _ ↦ hcost_le n h b hb j hj) (fun n h b hb _ j hj ↦ ?_)
    (by simpa only [h_task] using hrec_correct) hr hthr
  · simpa only [h_task] using h
  · -- the transportation cost from `b` to `j` is at most the cost of moving the mean of `j` only
    refine (hcost_le n h b hb j hj).trans (ENNReal.ofReal_add_le.trans ?_)
    gcongr
    rw [Measure.expFamilyRate_eq_ofReal_expFamilyDiv (h_mem _) (h_mem _),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using Measure.expFamilyPairCost_le_of_mem_expFamilyMeans (h_mem (empMean' n h b))
      (h_mem (empMean' n h j)) (Nat.cast_nonneg (pullCount' n h b))
      (Nat.cast_nonneg (pullCount' n h j)) (h_mem (empMean' n h b))

/-- **Asymptotic `β`-optimality of the Top Two algorithms with the empirical best leader and a
transportation cost challenger, for Gaussian arms**, the counterpart of [JDBdHK22, Corollary 1]
for these arms. Let the arms be Gaussian with a common variance `σ2 ≠ 0` and pairwise distinct means
`μ`, with best arm `a`, and let `β ∈ (0, 1)`. Let the leader be the empirical best arm and let the
challenger of the leader `b` minimize over the arms `j ≠ b` a cost between
`W(b, j) = N_b N_j (μ̂_b - μ̂_j)² / (2 σ2 (N_b + N_j))` and `W(b, j) + g n`, with `g n ≤ ε n`
eventually for every `ε > 0`: the challenger TC is the case `g = 0` and the challenger TCI, of cost
`W(b, j) + log N_j`, is the case `g n = log n`. Let the recommendation answer a best arm of every
vector of means with a unique best arm. Then for thresholds `thr δ n h ≤ log (r n / δ)` (for
`n ≥ n₀`) with `r n = O(n ^ p)`, the Top Two algorithm with the empirical means as estimator
satisfies `limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)`. -/
theorem limsup_expectedStoppingTime_topTwo_baiTask_gaussianBandit_div_log_le {σ2 : ℝ≥0}
    {hβ : β ∈ Set.Icc 0 1} {hidx : ∀ n b, Measurable fun h : Hist Unit α ℝ n ↦ empMean' n h b}
    {hcost : ∀ n b j, Measurable fun h ↦ cost n h b j} {rec : (α → ℝ) → α}
    {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
    {thr : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
    {hstop : ∀ δ n, MeasurableSet {h | thr δ n h < (baiTask (Bandits.gaussianBandit · σ2) id).glr
      ((baiTask (Bandits.gaussianBandit · σ2) id).plugInCost empMean') n h (rec (empMean' n h))}}
    {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ} (hσ2 : σ2 ≠ 0) (hμ_inj : Function.Injective μ)
    (ha : ∀ b, μ b ≤ μ a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) → ∀ j ≠ b,
      ENNReal.ofReal (pullCount' n h b * pullCount' n h j * (empMean' n h b - empMean' n h j) ^ 2 /
        (2 * σ2 * (pullCount' n h b + pullCount' n h j))) ≤ cost n h b j)
    (hcost_le : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) → ∀ j ≠ b, cost n h b j ≤
      ENNReal.ofReal (pullCount' n h b * pullCount' n h j * (empMean' n h b - empMean' n h j) ^ 2 /
        (2 * σ2 * (pullCount' n h b + pullCount' n h j)) + g n))
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, thr δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        ((baiTask (Bandits.gaussianBandit · σ2) id).topTwo
          ((baiTask (Bandits.gaussianBandit · σ2) id).plugInCost empMean')
          (TopTwoRule.ofIndexCost empMean' cost hidx hcost) hβ (thr δ)
          (fun n h ↦ rec (empMean' n h)) hrec (hstop δ))
          (Environment.bandit (Bandits.gaussianBandit μ σ2)) /
        ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      (baiTask (Bandits.gaussianBandit · σ2) id).betaCharTime μ β := by
  simp only [TopTwoRule.ofIndexCost_def]
  exact limsup_expectedStoppingTime_topTwo_baiTask_gaussianBandit_div_log_le_of_isConsistentLeader
    hσ2 hμ_inj ha hβ0 hβ1 (TopTwoRule.isConsistentLeader_deterministic_argmax_empMean' _) hg
    (fun n h b hLb j hj _ ↦ hcost_ge n h b
      (TopTwoRule.empMean'_le_of_deterministic_argmax_empMean'_ne_zero hLb) j hj)
    (fun n h b hLb ↦ hcost_le n h b
      (TopTwoRule.empMean'_le_of_deterministic_argmax_empMean'_ne_zero hLb)) hrec_correct hr hthr

end LMLExplore.Identification
