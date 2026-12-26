/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ThompsonSampling.Gaussian
public import LMLExplore.Identification.TopTwo.BestArm

/-!
# The Top Two rule T3C for Gaussian arms

*T3C* (Top Two Transportation Cost) [SdHMKV20, Section 3] is the Top Two sampling rule with the
*Thompson sampling leader* and the *transportation cost challenger*. For Gaussian arms with a common
known variance `σ²` and an improper flat prior on the means, the posterior law of the mean of an
arm `b` pulled `N_b` times is `𝒩(μ̂_b, σ² / N_b)`. After `n` rounds:
* the leader is the best arm of a sample from the posterior, the arm that Gaussian Thompson sampling
  (`LMLExplore.Bandits.gaussianTS`) would play;
* the challenger of the leader `b` is the arm `j ≠ b` that minimizes the transportation cost
  `W(b, j) = (μ̂_b - μ̂_j)₊² / (2 σ² (1 / N_b + 1 / N_j))`.

The leader is random, so it can be any arm with positive probability, but it is a *consistent*
leader (`TopTwoRule.IsConsistentLeader`): an arm `b` whose empirical mean is below that of an arm
`j` by at least `r` has the largest sample with probability at most
`exp (-N_b r² / (8 σ²)) + exp (-N_j r² / (8 σ²))`
(`Bandits.measureReal_pi_gaussianTSLaw_argmax_eq_le`). The analysis of the Top Two rules with a
consistent leader and a transportation cost challenger
(`LMLExplore/Identification/TopTwo/BestArm.lean`) then bounds the expected stopping time of the Top
Two algorithm that samples with T3C.

## Main definitions

* `TopTwoRule.gaussianTSLeader σ2 n`: the law of the Thompson sampling leader after `n` rounds, as a
  Markov kernel from the histories.
* `TopTwoRule.gaussianTransportCost σ2 n h b j`: the empirical transportation cost `W(b, j)`.
* `TopTwoRule.gaussianT3C σ2`: the Top Two rule T3C.

## Main statements

* `TopTwoRule.isConsistentLeader_gaussianTSLeader`: the Thompson sampling leader is consistent.
* `limsup_expectedStoppingTime_topTwo_gaussianT3C_div_log_le`: on best arm identification with
  Gaussian arms of variance `σ² ≠ 0` and pairwise distinct means `μ`, the Top Two algorithm that
  samples with T3C satisfies `limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)` for `β ∈ (0, 1)` and
  thresholds at most `log (r n / δ)` with `r` of polynomial growth, the asymptotic `β`-optimality
  of T3C [SdHMKV20, Theorem 1].

## Implementation notes

In [SdHMKV20], every arm is pulled once before the Top Two rule starts, so that the posteriors are
proper. Here the sample of an arm that has not been pulled is `⊤`, as in `Bandits.gaussianTS`: such
an arm is the leader as long as there is one. Ties between the challengers are broken by LML's
`argmin` rather than at random.

The stopping rule is the generalized likelihood ratio test, the Chernoff stopping rule of
[SdHMKV20]; the Bayesian stopping rule of the paper is not treated.

## References

* [SdHMKV20] X. Shang, R. de Heide, P. Ménard, E. Kaufmann and M. Valko, *Fixed-confidence
  guarantees for Bayesian best-arm identification*, AISTATS 2020. Sections and theorems in the
  numbering of arXiv:1910.10945v3.
-/

public section

open MeasureTheory ProbabilityTheory Learning Real Filter Topology

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α]

namespace TopTwoRule

/-! ### The Thompson sampling leader -/

section Leader

variable [Nonempty α] {σ2 : ℝ≥0} {n : ℕ}

/-- The law of the *Thompson sampling leader* for Gaussian arms of variance `σ2` and a flat prior:
after `n` rounds with history `h`, the arm of largest sample, for independent samples from the
posterior laws `𝒩(μ̂_a, σ2 / N_a)` of the means of the arms, the sample of an arm that has not been
pulled being `⊤` (`Bandits.gaussianTSLaw`). -/
noncomputable def gaussianTSLeader (σ2 : ℝ≥0) (n : ℕ) : Kernel (Hist Unit α ℝ n) α :=
  Bandits.perturbedLeaderKernel (Bandits.gaussianTSLaw σ2 n)
    (Bandits.measurable_gaussianTSLaw σ2 n) fun _ _ ↦ inferInstance

lemma gaussianTSLeader_def (σ2 : ℝ≥0) (n : ℕ) : gaussianTSLeader (α := α) σ2 n =
    Bandits.perturbedLeaderKernel (Bandits.gaussianTSLaw σ2 n)
      (Bandits.measurable_gaussianTSLaw σ2 n) fun _ _ ↦ inferInstance := (rfl)

instance : IsMarkovKernel (gaussianTSLeader (α := α) σ2 n) := by
  rw [gaussianTSLeader_def]
  infer_instance

/-- The Thompson sampling leader is the arm `a` with the probability that `a` has the largest
sample. -/
lemma gaussianTSLeader_apply_singleton (h : Hist Unit α ℝ n) (a : α) :
    gaussianTSLeader σ2 n h {a} = Measure.pi (Bandits.gaussianTSLaw σ2 n h) {θ | argmax θ = a} :=
  Bandits.perturbedLeaderKernel_apply_singleton h a

/-- **The Thompson sampling leader is consistent.** -/
lemma isConsistentLeader_gaussianTSLeader (σ2 : ℝ≥0) :
    IsConsistentLeader (gaussianTSLeader (α := α) σ2) := by
  rw [isConsistentLeader_iff]
  intro r hr p hp
  have h_log : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rcases eq_or_ne σ2 0 with rfl | hσ2
  · -- without noise, the samples of the arms that have been pulled are their empirical means
    refine ⟨1, ?_⟩
    filter_upwards [h_log.eventually_gt_atTop 0] with n hn h b j hb hj hbj
    have h_law {c : α} (hc : 1 * log n ≤ pullCount' n h c) :
        Bandits.gaussianTSLaw 0 n h c = Measure.dirac (empMean' n h c : EReal) := by
      have hc' : pullCount' n h c ≠ 0 := by
        intro h0
        rw [h0, one_mul, Nat.cast_zero] at hc
        exact hc.not_gt hn
      rw [Bandits.gaussianTSLaw_of_pullCount'_ne_zero hc', zero_div, gaussianReal_zero_var,
        Measure.map_dirac' (by fun_prop)]
    -- the sample of `b` is almost surely less than `μ̂_j`, and the sample of `j` is not
    have h_b : Bandits.gaussianTSLaw 0 n h b (Set.Ici (empMean' n h j : EReal)) = 0 := by
      rw [h_law hb, dirac_eq_zero_iff_notMem measurableSet_Ici, Set.notMem_Ici,
        EReal.coe_lt_coe_iff]
      linarith
    have h_j : Bandits.gaussianTSLaw 0 n h j (Set.Iio (empMean' n h j : EReal)) = 0 := by
      rw [h_law hj, dirac_eq_zero_iff_notMem measurableSet_Iio]
      exact Set.self_notMem_Iio
    have h_le := Bandits.measure_pi_argmax_eq_le_add (Bandits.gaussianTSLaw 0 n h) b j
      (empMean' n h j : EReal)
    rw [h_b, h_j, add_zero, ← gaussianTSLeader_apply_singleton] at h_le
    exact ((measureReal_eq_zero_iff).2 (nonpos_iff_eq_zero.1 h_le)).trans_le hp.le
  · -- each of the two terms of the bound is at most `exp (-log n)`
    have hσ2' : (0 : ℝ) < σ2 := by positivity
    refine ⟨8 * σ2 / r ^ 2, ?_⟩
    have h_exp : ∀ᶠ n : ℕ in atTop, exp (-log n) < p / 2 :=
      (tendsto_exp_neg_atTop_nhds_zero.comp h_log).eventually_lt_const (half_pos hp)
    filter_upwards [h_exp] with n hn h b j hb hj hbj
    have h_term {c : α} (hc : 8 * σ2 / r ^ 2 * log n ≤ pullCount' n h c) :
        exp (-(pullCount' n h c * r ^ 2 / (8 * σ2))) ≤ exp (-log n) := by
      gcongr
      rw [le_div_iff₀ (by positivity)]
      calc log n * (8 * σ2)
      _ = 8 * σ2 / r ^ 2 * log n * r ^ 2 := by field_simp
      _ ≤ pullCount' n h c * r ^ 2 := by gcongr
    have h_le := Bandits.measureReal_pi_gaussianTSLaw_argmax_eq_le (σ2 := σ2) hr.le hbj
    rw [measureReal_def, gaussianTSLeader_apply_singleton, ← measureReal_def]
    linarith [h_term hb, h_term hj]

end Leader

/-! ### The rule T3C -/

section T3C

variable {σ2 : ℝ≥0} {n : ℕ} {h : Hist Unit α ℝ n} {b j : α}

/-- The empirical *transportation cost* from the arm `b` to the arm `j` after a history `h` of `n`
rounds, for Gaussian arms of variance `σ2` [SdHMKV20, (1)]:
`W(b, j) = N_b N_j (μ̂_b - μ̂_j)₊² / (2 σ2 (N_b + N_j))`, which is
`(μ̂_b - μ̂_j)² / (2 σ2 (1 / N_b + 1 / N_j))` if both arms have been pulled and `μ̂_j < μ̂_b`, and
`0` otherwise. -/
noncomputable def gaussianTransportCost (σ2 : ℝ≥0) (n : ℕ) (h : Hist Unit α ℝ n) (b j : α) :
    ℝ≥0∞ :=
  ENNReal.ofReal
    (pullCount' n h b * pullCount' n h j * max (empMean' n h b - empMean' n h j) 0 ^ 2 /
      (2 * σ2 * (pullCount' n h b + pullCount' n h j)))

omit [Fintype α] [MeasurableSingletonClass α] in
lemma gaussianTransportCost_def (σ2 : ℝ≥0) (n : ℕ) (h : Hist Unit α ℝ n) (b j : α) :
    gaussianTransportCost σ2 n h b j = ENNReal.ofReal
      (pullCount' n h b * pullCount' n h j * max (empMean' n h b - empMean' n h j) 0 ^ 2 /
        (2 * σ2 * (pullCount' n h b + pullCount' n h j))) := (rfl)

omit [Fintype α] [MeasurableSingletonClass α] in
/-- If the empirical mean of `j` is at most that of `b`, then
`W(b, j) = N_b N_j (μ̂_b - μ̂_j)² / (2 σ2 (N_b + N_j))`. -/
lemma gaussianTransportCost_of_le (hjb : empMean' n h j ≤ empMean' n h b) :
    gaussianTransportCost σ2 n h b j = ENNReal.ofReal
      (pullCount' n h b * pullCount' n h j * (empMean' n h b - empMean' n h j) ^ 2 /
        (2 * σ2 * (pullCount' n h b + pullCount' n h j))) := by
  rw [gaussianTransportCost_def, max_eq_left (sub_nonneg.2 hjb)]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- If the empirical mean of `b` is at most that of `j`, then `W(b, j) = 0`. -/
lemma gaussianTransportCost_eq_zero_of_le (hbj : empMean' n h b ≤ empMean' n h j) :
    gaussianTransportCost σ2 n h b j = 0 := by
  rw [gaussianTransportCost_def, max_eq_right (sub_nonpos.2 hbj)]
  simp

omit [Fintype α] in
/-- The transportation cost is a measurable function of the history. -/
@[fun_prop]
lemma measurable_gaussianTransportCost (σ2 : ℝ≥0) (n : ℕ) (b j : α) :
    Measurable fun h ↦ gaussianTransportCost σ2 n h b j := by
  have hN (c : α) : Measurable fun h : Hist Unit α ℝ n ↦ (pullCount' n h c : ℝ) :=
    measurable_from_top.comp (measurable_pullCount' n c)
  have hμ (c : α) : Measurable fun h : Hist Unit α ℝ n ↦ empMean' n h c := measurable_empMean' n c
  simp_rw [gaussianTransportCost_def]
  fun_prop

variable [Nontrivial α]

/-- The Top Two rule *T3C* for Gaussian arms of variance `σ2` [SdHMKV20, Section 3]: the leader is
the best arm of a sample from the posterior (`gaussianTSLeader`) and the challenger of the leader
`b` is the arm `j ≠ b` of smallest transportation cost `W(b, j)` (`gaussianTransportCost`). -/
noncomputable def gaussianT3C (σ2 : ℝ≥0) : TopTwoRule α ℝ :=
  ofKernelCost (gaussianTSLeader σ2) (gaussianTransportCost σ2)
    (measurable_gaussianTransportCost σ2)

lemma gaussianT3C_def (σ2 : ℝ≥0) : gaussianT3C (α := α) σ2 = ofKernelCost (gaussianTSLeader σ2)
    (gaussianTransportCost σ2) (measurable_gaussianTransportCost σ2) := (rfl)

@[simp]
lemma leader_gaussianT3C (h : Hist Unit α ℝ n) (b : α) :
    (gaussianT3C σ2).leader n h b = (gaussianTSLeader σ2 n h).real {b} := by
  rw [gaussianT3C_def, leader_ofKernelCost]

@[simp]
lemma challenger_gaussianT3C (h : Hist Unit α ℝ n) (b : α) :
    (gaussianT3C σ2).challenger n h b =
      Pi.single (costChallenger (gaussianTransportCost σ2 n h) b) 1 := by
  rw [gaussianT3C_def, challenger_ofKernelCost]

end T3C

end TopTwoRule

/-! ### Sample complexity -/

/-- **Asymptotic `β`-optimality of T3C for Gaussian arms** [SdHMKV20, Theorem 1], for the
generalized likelihood ratio stopping rule. Let the arms be Gaussian with a common variance
`σ2 ≠ 0` and pairwise distinct means `μ`, with best arm `a`, and let `β ∈ (0, 1)`. Let the
recommendation answer a best arm of every vector of means with a unique best arm. Then for
thresholds `thr δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with `r n = O(n ^ p)`, the Top Two algorithm
that samples with T3C, with the empirical means as estimator, satisfies
`limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*_β(μ)`. -/
theorem limsup_expectedStoppingTime_topTwo_gaussianT3C_div_log_le [Nontrivial α] {σ2 : ℝ≥0}
    {μ : α → ℝ} {a : α} {β : ℝ} {hβ : β ∈ Set.Icc 0 1} {rec : (α → ℝ) → α}
    {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
    {thr : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
    {hstop : ∀ δ n, MeasurableSet {h | thr δ n h < (baiTask (Bandits.gaussianBandit · σ2) id).glr
      ((baiTask (Bandits.gaussianBandit · σ2) id).plugInCost empMean') n h (rec (empMean' n h))}}
    {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ} (hσ2 : σ2 ≠ 0) (hμ_inj : Function.Injective μ)
    (ha : ∀ b, μ b ≤ μ a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hthr : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, thr δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        ((baiTask (Bandits.gaussianBandit · σ2) id).topTwo
          ((baiTask (Bandits.gaussianBandit · σ2) id).plugInCost empMean')
          (TopTwoRule.gaussianT3C σ2) hβ (thr δ) (fun n h ↦ rec (empMean' n h)) hrec (hstop δ))
          (Environment.bandit (Bandits.gaussianBandit μ σ2)) /
        ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      (baiTask (Bandits.gaussianBandit · σ2) id).betaCharTime μ β := by
  simp only [TopTwoRule.gaussianT3C_def]
  refine limsup_expectedStoppingTime_topTwo_baiTask_gaussianBandit_div_log_le_of_isConsistentLeader
    (g := 0) hσ2 hμ_inj ha hβ0 hβ1 (TopTwoRule.isConsistentLeader_gaussianTSLeader σ2)
    (fun ε hε ↦ .of_forall fun n ↦ by simpa using by positivity)
    (fun n h b _ j _ hjb ↦ (TopTwoRule.gaussianTransportCost_of_le hjb).ge) (fun n h b _ j _ ↦ ?_)
    hrec_correct hr hthr
  rw [Pi.zero_apply, add_zero]
  rcases le_total (empMean' n h j) (empMean' n h b) with hjb | hbj
  · exact (TopTwoRule.gaussianTransportCost_of_le hjb).le
  · exact (TopTwoRule.gaussianTransportCost_eq_zero_of_le hbj).trans_le zero_le

end LMLExplore.Identification
