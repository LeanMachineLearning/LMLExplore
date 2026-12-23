/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Recommendation
public import LMLExplore.Identification.Task.TopTwo.BestArm
public import LMLExplore.Identification.TopTwo.SampleComplexity

/-!
# Top Two sampling rules on best arm identification

The reduction of `LMLExplore/Identification/TopTwo/SampleComplexity.lean` bounds the expected
stopping time of a Top Two algorithm by the `β`-characteristic time, for a leader that is close to
the best arm and a challenger that avoids the over-sampled arms. This file verifies these two
properties on best arm identification, for the *empirical best leader* `argmax μ̂` and the
*transportation cost challengers* of [JDBdHK22, Figure 2]. It leaves one hypothesis on the runs of
the algorithm, that every arm is pulled often enough.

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
* `limsup_expectedStoppingTime_topTwo_baiTask_restrict_div_log_le`: the Top Two algorithms with the
  empirical best leader and a transportation cost challenger satisfy
  `limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)`, as soon as they explore enough
  [JDBdHK22, Theorem 2].

## Implementation notes

The hypothesis that every arm is pulled often enough is that of forced exploration
(`LMLExplore/Identification/ForcedExploration.lean`): on good events `G T`, every arm has at least
`m T` pulls after `t₀ T` rounds, where `t₀ T` is negligible compared with `T` and `m T` is large
compared with `log T`. In [JDBdHK22] it is a consequence of the choice of the leader and of the
challenger (Properties 2 and 3, Lemma 7), which this file does not prove.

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
  {cost : (n : ℕ) → Hist Unit α ℝ n → α → α → ℝ≥0∞} {g : ℕ → ℝ}

omit [MeasurableSingletonClass α] in
/-- **The transportation cost challengers avoid the over-sampled arms**
[JDBdHK22, Lemmas 20 and 22]. Let the arms be in one nondegenerate exponential family `(ρ, T)` with
divergence `d`, let `μ` be a vector of means of the family with unique best arm `a`, let `β > 0` and
let `w` be a `β`-optimal allocation. Let the cost of the pair `(a, j)` after `n` rounds be between
the transportation cost `W(a, j)` and `W(a, j) + g n`, for every history whose empirical means are
means of the family that are largest at `a`, with `g n ≤ ε n` eventually for every `ε > 0`. Then for
every `ε > 0` there are `κ > 0` and a neighbourhood `U` of `μ` such that, for all large `n`, if the
empirical means are in `U` and the number of pulls of `a` is within `κ n` of `β n`, no arm `i ≠ a`
with at least `(w i + ε) n` pulls is the challenger of `a` that minimizes the cost. -/
theorem exists_costChallenger_ne_of_mem_betaOptAlloc
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) {w : α → ℝ}
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h, (∀ c, empMean' n h c ∈ ρ.expFamilyMeans T) →
      (∀ c, empMean' n h c ≤ empMean' n h a) → ∀ j ≠ a, ENNReal.ofReal (ρ.expFamilyPairCost T
        (empMean' n h a) (empMean' n h j) (pullCount' n h a) (pullCount' n h j)) ≤ cost n h a j)
    (hcost_le : ∀ n h, (∀ c, empMean' n h c ∈ ρ.expFamilyMeans T) →
      (∀ c, empMean' n h c ≤ empMean' n h a) → ∀ j ≠ a, cost n h a j ≤
        ENNReal.ofReal (ρ.expFamilyPairCost T
          (empMean' n h a) (empMean' n h j) (pullCount' n h a) (pullCount' n h j) + g n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ U ∈ 𝓝 μ, ∀ᶠ n : ℕ in atTop, ∀ h : Hist Unit α ℝ n, empMean' n h ∈ U →
      |(pullCount' n h a : ℝ) - β * n| ≤ κ * n → ∀ i ≠ a, (w i + ε) * n ≤ pullCount' n h i →
        TopTwoRule.costChallenger (cost n h) a ≠ i := by
  obtain ⟨κ, hκ, h_gap⟩ :=
    exists_forall_exists_expFamilyPairCost_add_lt_of_mem_betaOptAlloc ν hT hμ hν ha hβ hw hε
  have h_best : ∀ᶠ μ' : α → ℝ in 𝓝 μ, ∀ c, μ' c ≤ μ' a := by
    refine eventually_all.2 fun c ↦ ?_
    rcases eq_or_ne c a with rfl | hc
    · exact Eventually.of_forall fun _ ↦ le_rfl
    · exact (((continuous_apply c).tendsto μ).eventually_lt ((continuous_apply a).tendsto μ)
        (ha c hc)).mono fun _ ↦ le_of_lt
  refine ⟨κ, hκ, _, (h_gap.and h_best).and
    (Measure.setOf_forall_mem_expFamilyMeans_mem_nhds (fun _ ↦ hT) hμ), ?_⟩
  filter_upwards [hg κ hκ, eventually_gt_atTop 0] with n hgn hn h hU hna i hi hni hchal
  obtain ⟨⟨hU_gap, hU_best⟩, hU_mem⟩ := hU
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set p : α → ℝ := fun c ↦ (pullCount' n h c : ℝ) / n
  have hp (c : α) : n * p c = pullCount' n h c := mul_div_cancel₀ _ hn'.ne'
  -- some arm `j ≠ a` has a cost smaller than that of `i` by more than `κ n ≥ g n`
  obtain ⟨j, hja, hj⟩ := hU_gap p (pullCount'_div_mem_simplex h hn.ne') (by
      rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm (n : ℝ)]
      exact hna) i hi ((le_div_iff₀ hn').2 hni)
  have h_cost (b : α) : ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h b) (pullCount' n h a)
      (pullCount' n h b) =
        n * ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h b) (p a) (p b) := by
    rw [← Measure.expFamilyPairCost_mul, hp, hp]
  -- so that `i` does not minimize the cost
  have h_min := hchal ▸ TopTwoRule.cost_costChallenger_le (cost n h) hja
  have h_le := (hcost_ge n h hU_mem hU_best i hi).trans
    (h_min.trans (hcost_le n h hU_mem hU_best j hja))
  have h_pos : 0 < ρ.expFamilyPairCost T (empMean' n h a) (empMean' n h i) (pullCount' n h a)
      (pullCount' n h i) := by
    rw [h_cost]
    have := Measure.expFamilyPairCost_nonneg (hU_mem a) (hU_mem j)
      (by positivity : 0 ≤ p a) (by positivity : 0 ≤ p j)
    exact mul_pos hn' (by linarith)
  rw [ENNReal.ofReal_le_ofReal_iff' , or_iff_left h_pos.not_ge, h_cost, h_cost] at h_le
  nlinarith

/-- **Sample complexity of the Top Two algorithms on best arm identification**
[JDBdHK22, Theorem 2], under sufficient exploration. Let the arms be in one
nondegenerate exponential family `(ρ, T)` with divergence `d`, in the sense that
`KL(ν_c(μ), ν_c(μ')) = d(μ c, μ' c)` for all vectors of means `μ`, `μ'` of the family, let `μ` be a
vector of means of the family with unique best arm `a`, whose arms have rewards dominated on
`Set.univ` by the members of the family of means `μ c`, and let `β ∈ (0, 1]`. Let the leader be the
empirical best arm and let the challenger of the leader `b` minimize over the arms `j ≠ b` a cost
between the transportation cost `W(b, j)` and `W(b, j) + g n`, for every history whose empirical
means are means of the family that are largest at `b`, with `g n ≤ ε n` eventually for every
`ε > 0`. Suppose that along a run of the rule, on events `G T` with `∑ T, P((G T)ᶜ) < ∞`, every arm
has at least `m T` pulls after `t₀ T` rounds, with `m T / log T → ∞` and `t₀ T ≤ ε T` eventually for
every `ε > 0`, and let the recommendation answer a best arm of every admissible model. Then for
thresholds `thr δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with `r n = O(n ^ p)`, the Top Two algorithm
with the empirical means as estimator satisfies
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
    {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    {G : ℕ → Set Ω} {t₀ m : ℕ → ℕ}
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) → (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (ha : ∀ b ≠ a, μ b < μ a)
    (hνμ : ∀ c, MGFDominatedOn id (ν μ c) T (ρ.expFamily T (ρ.natParam T (μ c))) Set.univ)
    (hβ0 : 0 < β) (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h b, (∀ c, empMean' n h c ∈ ρ.expFamilyMeans T) →
      (∀ c, empMean' n h c ≤ empMean' n h b) → ∀ j ≠ b, ENNReal.ofReal (ρ.expFamilyPairCost T
        (empMean' n h b) (empMean' n h j) (pullCount' n h b) (pullCount' n h j)) ≤ cost n h b j)
    (hcost_le : ∀ n h b, (∀ c, empMean' n h c ∈ ρ.expFamilyMeans T) →
      (∀ c, empMean' n h c ≤ empMean' n h b) → ∀ j ≠ b, cost n h b j ≤
        ENNReal.ofReal (ρ.expFamilyPairCost T
          (empMean' n h b) (empMean' n h j) (pullCount' n h b) (pullCount' n h j) + g n))
    (h : IsAlgEnvSeq O A Y ((TopTwoRule.ofIndexCost empMean' cost hidx hcost).toAlgorithm hβ)
      (Environment.bandit (ν μ)) P)
    (hG_sum : ∑' T, P (G T)ᶜ ≠ ∞) (hG : ∀ T, ∀ ω ∈ G T, ∀ c, m T ≤ pullCount A c (t₀ T) ω)
    (ht₀ : ∀ ε > (0 : ℝ), ∀ᶠ T : ℕ in atTop, (t₀ T : ℝ) ≤ ε * T)
    (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop)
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
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}
  have hcorrect : task.correct μ = {a} := by
    rw [IdentTask.correct_restrict, correct_baiTask_eq_singleton_iff]
    exact ha
  obtain ⟨b, hba⟩ := exists_ne a
  obtain ⟨w, hw_eq⟩ := exists_betaOptAlloc_baiTask_restrict_eq_singleton ν hT hμ (hν μ · hμ) ha hba
    ⟨hβ0, hβ.2⟩
  have hw : w ∈ task.betaOptAlloc μ a a β := hw_eq ▸ Set.mem_singleton w
  -- Step 1: on good events, the empirical means are close to `μ` from round `ε T` on.
  have h_mean {ε : ℝ} (hε : 0 < ε) {U : Set (α → ℝ)} (hU : U ∈ 𝓝 μ) :
      ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
        empMean' t (history O A Y t ω) ∈ U := by
    obtain ⟨E, hE_sum, hE⟩ :=
      exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem_of_le_pullCount h (fun _ ↦ hT) hμ hνμ
        hG_sum hG hm hU
    refine ⟨E, hE_sum, ?_⟩
    filter_upwards [ht₀ ε hε] with T hT₀ ω hω t ht
    exact hE T ω hω t (Nat.cast_le.1 (hT₀.trans ht))
  refine limsup_expectedStoppingTime_div_log_le fun c hc ↦ ?_
  refine task.eventually_expectedStoppingTime_topTwo_le_of_betaCharTime_lt empMean'
    (T₀ := n₀) h hcorrect hw (continuousWithinAt_altCost_baiTask_restrict ν hT hν hμ ha
      (task.mem_betaOptAlloc_iff.1 hw).1).lowerSemicontinuousWithinAt
    (eventually_eq_of_forall_mem_correct_baiTask_restrict ν continuous_apply
      (Measure.setOf_forall_mem_expFamilyMeans_mem_nhds (fun _ ↦ hT) hμ) hrec_correct ha)
    (fun U hU ↦ ?_) (fun ε hε ↦ ?_) (fun ε hε ↦ ?_) hc
    (fun ε hε ↦ eventually_log_le_mul_of_isBigO hr hε) ?_
  · -- Step 2: the estimates converge.
    obtain ⟨E, hE_sum, hE⟩ := h_mean one_pos hU
    exact ⟨E, hE_sum, hE.mono fun T hT ω hω ↦ hT ω hω T (one_mul _).le⟩
  · -- Step 3: the leader is `a`, the unique best arm of the empirical means near `μ`.
    obtain ⟨E, hE_sum, hE⟩ := h_mean hε (eventually_all.2 fun c ↦ eventually_imp_distrib_left.2
      fun hc : c ≠ a ↦ ((continuous_apply c).tendsto μ).eventually_lt
        ((continuous_apply a).tendsto μ) (ha c hc))
    refine ⟨E, hE_sum, hE.mono fun T hT ω hω t _ ht ↦ ?_⟩
    have h_argmax : argmax (empMean' t (history O A Y t ω)) = a := by
      by_contra hne
      exact (hT ω hω t ht _ hne).not_ge (isMaxOn_univ_iff.1 (isMaxOn_argmax _) a)
    rw [TopTwoRule.leader_ofIndexCost, h_argmax, Pi.single_eq_same]
    linarith
  · -- Step 4: the challenger avoids the over-sampled arms.
    obtain ⟨κ, hκ, U, hU, hn⟩ := exists_costChallenger_ne_of_mem_betaOptAlloc hT hμ (hν μ · hμ) ha
      hβ0 hw hg (hcost_ge · · a) (hcost_le · · a) hε
    obtain ⟨E, hE_sum, hE⟩ := h_mean hε hU
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hn
    refine ⟨κ, hκ, E, hE_sum, ?_⟩
    filter_upwards [hE, (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop
      (n₁ : ℝ)] with T hT hTn ω hω t _ ht hNa i hi hNi
    rw [pullCount_eq_pullCount' (O := O) (R' := Y)] at hNa hNi
    rw [TopTwoRule.challenger_ofIndexCost,
      Pi.single_eq_of_ne (hn₁ t (Nat.cast_le.1 (hTn.trans ht)) _ (hT ω hω t ht) hNa i hi hNi).symm]
    exact hε.le
  · filter_upwards [hthr, Ioo_mem_nhdsGT one_pos] with δ hδthr hδ n hn h
    exact (hδthr n hn h).trans
      (ENNReal.ofReal_le_ofReal (log_div_le_log_one_div_add_log _ hδ.1 hδ.2.le))

end LMLExplore.Identification
