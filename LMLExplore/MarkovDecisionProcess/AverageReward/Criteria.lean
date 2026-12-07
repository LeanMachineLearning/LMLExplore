/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.AverageReward.Gain
public import LMLExplore.MarkovDecisionProcess.BackwardInduction

/-!
# The average-reward criteria

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with mean reward `r`. Run in the environment `M.env μ`, an
algorithm `alg` collects in its first `N` rounds the expected total reward
`∑ n < N, E[r (S n, A n)]`, which is its undiscounted `N`-step return `M.runReturn 1 N 0 alg μ`.
The Cesàro averages of these returns need not converge, and the average-reward criterion compares
algorithms through their lower and upper limits:
* the *lower gain* `g₋ = liminf_N N⁻¹ ∑ n < N, E[r (S n, A n)]`, `M.lowerGain alg μ`;
* the *upper gain* `g₊ = limsup_N N⁻¹ ∑ n < N, E[r (S n, A n)]`, `M.upperGain alg μ`;
* the optimal lower and upper gains `g*₋ s` and `g*₊ s`, `M.optLowerGain s` and
  `M.optUpperGain s`: the suprema of the lower and upper gains of all algorithms, that is of all
  history-dependent policies, started at the state `s`.

With rewards bounded by `C`, the Cesàro averages lie in `[-C, C]` from `N = 1` on, so these lower
and upper limits are meaningful and bounded by `C`, and `g₋ ≤ g₊`. A bound `N * g + c` on the
`N`-step returns, for a constant `c`, bounds the upper gain by `g`, and likewise from below for the
lower gain; this is how the average-reward optimality equation controls the gains. For a
stationary policy `π` on a finite state space, both gains from the state `s` are the gain
`g^π s = (P*_π r_π) s` of `π`, since the Cesàro averages converge to it.

## Main definitions

* `Learning.MDP.lowerGain M alg μ`, `Learning.MDP.upperGain M alg μ`: the lower and upper limits of
  the average expected rewards of `alg` from `μ`.
* `Learning.MDP.optLowerGain M s`, `Learning.MDP.optUpperGain M s`: their suprema over all
  algorithms started at `s`.

## Main statements

* `Learning.MDP.abs_lowerGain_le`, `Learning.MDP.abs_upperGain_le`,
  `Learning.MDP.lowerGain_le_upperGain`: with rewards bounded by `C`, `|g₋|, |g₊| ≤ C` and
  `g₋ ≤ g₊`.
* `Learning.MDP.upperGain_le_of_runReturn_le`, `Learning.MDP.le_lowerGain_of_le_runReturn`: if the
  `N`-step returns are at most `N * g + c` for every `N`, the upper gain is at most `g`; if they
  are at least `N * g - c`, the lower gain is at least `g`.
* `Learning.MDP.lowerGain_eq_of_tendsto`, `Learning.MDP.upperGain_eq_of_tendsto`: when the
  average expected rewards converge, both gains are their limit.
* `Learning.MDP.optLowerGain_le_iff`, `Learning.MDP.optUpperGain_le_iff`,
  `Learning.MDP.optLowerGain_le_optUpperGain`: the optimal gains are least upper bounds, and
  `g*₋ ≤ g*₊`.
* `Learning.MDP.lowerGain_markov_const`, `Learning.MDP.upperGain_markov_const`: on a finite state
  space, the lower and upper gains of a stationary policy `π` started at `s` are its gain
  `M.gain π s`.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], §8.1.2 and §8.2
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Finset LMLExplore
open scoped NNReal Topology

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [Nonempty 𝓢]
  {M : MDP 𝓢 𝓐 ℝ} {C g c : ℝ} {alg : Algorithm 𝓢 𝓐 ℝ} {μ : Measure 𝓢}

/-! ### Definitions -/

variable (M) in
/-- The *lower gain* `g₋` of the algorithm `alg` in the MDP `M` from the initial law `μ`: the lower
limit of the average expected reward `N⁻¹ ∑ n < N, E[r (S n, A n)]` of its first `N` rounds, where
`r` is the mean reward and `S n`, `A n` are the state and the action of round `n`. The total
expected reward of the first `N` rounds is the undiscounted `N`-step return
`M.runReturn 1 N 0 alg μ`. -/
noncomputable def lowerGain (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) : ℝ :=
  liminf (fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N) atTop

variable (M) in
lemma lowerGain_def (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) :
    M.lowerGain alg μ = liminf (fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N) atTop :=
  (rfl)

variable (M) in
/-- The *upper gain* `g₊` of the algorithm `alg` in the MDP `M` from the initial law `μ`: the upper
limit of the average expected reward `N⁻¹ ∑ n < N, E[r (S n, A n)]` of its first `N` rounds, where
`r` is the mean reward and `S n`, `A n` are the state and the action of round `n`. The total
expected reward of the first `N` rounds is the undiscounted `N`-step return
`M.runReturn 1 N 0 alg μ`. -/
noncomputable def upperGain (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) : ℝ :=
  limsup (fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N) atTop

variable (M) in
lemma upperGain_def (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) :
    M.upperGain alg μ = limsup (fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N) atTop :=
  (rfl)

variable (M) in
/-- The *optimal lower gain* `g*₋ s` of the MDP `M` at the state `s`: the supremum over all
algorithms, that is over all history-dependent policies, of their lower gains from `s`. -/
noncomputable def optLowerGain (s : 𝓢) : ℝ :=
  ⨆ alg : Algorithm 𝓢 𝓐 ℝ, M.lowerGain alg (Measure.dirac s)

variable (M) in
lemma optLowerGain_def (s : 𝓢) :
    M.optLowerGain s = ⨆ alg : Algorithm 𝓢 𝓐 ℝ, M.lowerGain alg (Measure.dirac s) :=
  (rfl)

variable (M) in
/-- The *optimal upper gain* `g*₊ s` of the MDP `M` at the state `s`: the supremum over all
algorithms, that is over all history-dependent policies, of their upper gains from `s`. -/
noncomputable def optUpperGain (s : 𝓢) : ℝ :=
  ⨆ alg : Algorithm 𝓢 𝓐 ℝ, M.upperGain alg (Measure.dirac s)

variable (M) in
lemma optUpperGain_def (s : 𝓢) :
    M.optUpperGain s = ⨆ alg : Algorithm 𝓢 𝓐 ℝ, M.upperGain alg (Measure.dirac s) :=
  (rfl)

/-! ### Bounds on the gains -/

/-- With rewards bounded by `C`, the average expected reward of the first `N` rounds is bounded by
`C` in absolute value from `N = 1` on. -/
private lemma eventually_abs_runReturn_div_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) :
    ∀ᶠ N : ℕ in atTop, |M.runReturn 1 N 0 alg μ / N| ≤ C := by
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := abs_runReturn_le (γ := 1) (N := N) (u := 0) (B := 0) hR (by simp) alg μ
  simp only [NNReal.coe_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    mul_zero, add_zero] at h
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast hN), mul_comm]
  exact h

private lemma isBoundedUnder_le_runReturn_div (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) :
    IsBoundedUnder (· ≤ ·) atTop fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N :=
  isBoundedUnder_of_eventually_le
    ((eventually_abs_runReturn_div_le hR alg μ).mono fun _ h ↦ (abs_le.1 h).2)

private lemma isBoundedUnder_ge_runReturn_div (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) :
    IsBoundedUnder (· ≥ ·) atTop fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N :=
  isBoundedUnder_of_eventually_ge
    ((eventually_abs_runReturn_div_le hR alg μ).mono fun _ h ↦ (abs_le.1 h).1)

/-- With bounded rewards, the lower gain is at most the upper gain. -/
theorem lowerGain_le_upperGain (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ)
    (μ : Measure 𝓢) :
    M.lowerGain alg μ ≤ M.upperGain alg μ :=
  liminf_le_limsup (isBoundedUnder_le_runReturn_div hR alg μ)
    (isBoundedUnder_ge_runReturn_div hR alg μ)

/-- With rewards bounded by `C`, the lower gain is at least `-C`. -/
private lemma neg_le_lowerGain (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ)
    (μ : Measure 𝓢) :
    -C ≤ M.lowerGain alg μ :=
  le_liminf_of_le (isBoundedUnder_le_runReturn_div hR alg μ).isCoboundedUnder_ge
    ((eventually_abs_runReturn_div_le hR alg μ).mono fun _ h ↦ (abs_le.1 h).1)

/-- With rewards bounded by `C`, the upper gain is at most `C`. -/
private lemma upperGain_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ)
    (μ : Measure 𝓢) :
    M.upperGain alg μ ≤ C :=
  limsup_le_of_le (isBoundedUnder_ge_runReturn_div hR alg μ).isCoboundedUnder_le
    ((eventually_abs_runReturn_div_le hR alg μ).mono fun _ h ↦ (abs_le.1 h).2)

/-- With rewards bounded by `C`, the lower gain is bounded by `C` in absolute value. -/
theorem abs_lowerGain_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ)
    (μ : Measure 𝓢) :
    |M.lowerGain alg μ| ≤ C :=
  abs_le.2 ⟨neg_le_lowerGain hR alg μ,
    (lowerGain_le_upperGain hR alg μ).trans (upperGain_le hR alg μ)⟩

/-- With rewards bounded by `C`, the upper gain is bounded by `C` in absolute value. -/
theorem abs_upperGain_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ)
    (μ : Measure 𝓢) :
    |M.upperGain alg μ| ≤ C :=
  abs_le.2 ⟨(neg_le_lowerGain hR alg μ).trans (lowerGain_le_upperGain hR alg μ),
    upperGain_le hR alg μ⟩

/-! ### Gains from bounds on the returns -/

/-- With bounded rewards, if the `N`-step returns of `alg` from `μ` are at most `N * g + c` for
every `N`, then the upper gain of `alg` from `μ` is at most `g`. -/
theorem upperGain_le_of_runReturn_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (h : ∀ N : ℕ, M.runReturn 1 N 0 alg μ ≤ N * g + c) :
    M.upperGain alg μ ≤ g := by
  -- the averages are at most `g + c / N`, which tends to `g`
  have hlim : Tendsto (fun N : ℕ ↦ g + c / N) atTop (𝓝 g) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [upperGain_def, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_ (isBoundedUnder_ge_runReturn_div hR alg μ).isCoboundedUnder_le
    hlim.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [div_le_iff₀ (by exact_mod_cast hN), add_mul, div_mul_cancel₀ _ (by positivity), mul_comm]
  exact h N

/-- With bounded rewards, if the `N`-step returns of `alg` from `μ` are at least `N * g - c` for
every `N`, then the lower gain of `alg` from `μ` is at least `g`. -/
theorem le_lowerGain_of_le_runReturn (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (h : ∀ N : ℕ, N * g - c ≤ M.runReturn 1 N 0 alg μ) :
    g ≤ M.lowerGain alg μ := by
  -- the averages are at least `g - c / N`, which tends to `g`
  have hlim : Tendsto (fun N : ℕ ↦ g - c / N) atTop (𝓝 g) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [lowerGain_def, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_ hlim.isBoundedUnder_ge
    (isBoundedUnder_le_runReturn_div hR alg μ).isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (by exact_mod_cast hN), sub_mul, div_mul_cancel₀ _ (by positivity), mul_comm]
  exact h N

/-- When the average expected rewards of `alg` from `μ` converge to `g`, the lower gain is `g`. -/
theorem lowerGain_eq_of_tendsto
    (h : Tendsto (fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N) atTop (𝓝 g)) :
    M.lowerGain alg μ = g :=
  h.liminf_eq

/-- When the average expected rewards of `alg` from `μ` converge to `g`, the upper gain is `g`. -/
theorem upperGain_eq_of_tendsto
    (h : Tendsto (fun N : ℕ ↦ M.runReturn 1 N 0 alg μ / N) atTop (𝓝 g)) :
    M.upperGain alg μ = g :=
  h.limsup_eq

/-! ### The optimal gains -/

section OptGain

/-- With rewards bounded by `C`, the lower gains of the algorithms started at `s` are bounded
above. -/
private lemma bddAbove_range_lowerGain (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    BddAbove (Set.range fun alg : Algorithm 𝓢 𝓐 ℝ ↦ M.lowerGain alg (Measure.dirac s)) :=
  ⟨C, Set.forall_mem_range.2 fun alg ↦ (abs_le.1 (abs_lowerGain_le hR alg _)).2⟩

/-- With rewards bounded by `C`, the upper gains of the algorithms started at `s` are bounded
above. -/
private lemma bddAbove_range_upperGain (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    BddAbove (Set.range fun alg : Algorithm 𝓢 𝓐 ℝ ↦ M.upperGain alg (Measure.dirac s)) :=
  ⟨C, Set.forall_mem_range.2 fun alg ↦ upperGain_le hR alg _⟩

/-- With bounded rewards, the lower gain of every algorithm started at `s` is at most the optimal
lower gain at `s`. -/
theorem lowerGain_le_optLowerGain (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ)
    (s : 𝓢) :
    M.lowerGain alg (Measure.dirac s) ≤ M.optLowerGain s :=
  le_ciSup (bddAbove_range_lowerGain hR s) alg

/-- With bounded rewards, the upper gain of every algorithm started at `s` is at most the optimal
upper gain at `s`. -/
theorem upperGain_le_optUpperGain (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ)
    (s : 𝓢) :
    M.upperGain alg (Measure.dirac s) ≤ M.optUpperGain s :=
  le_ciSup (bddAbove_range_upperGain hR s) alg

variable [Nonempty 𝓐]

/-- With bounded rewards, the optimal lower gain at `s` is at most `c` if and only if the lower
gain of every algorithm started at `s` is at most `c`. -/
theorem optLowerGain_le_iff (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {s : 𝓢} {c : ℝ} :
    M.optLowerGain s ≤ c ↔ ∀ alg : Algorithm 𝓢 𝓐 ℝ, M.lowerGain alg (Measure.dirac s) ≤ c :=
  ciSup_le_iff (bddAbove_range_lowerGain hR s)

/-- With bounded rewards, the optimal upper gain at `s` is at most `c` if and only if the upper
gain of every algorithm started at `s` is at most `c`. -/
theorem optUpperGain_le_iff (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {s : 𝓢} {c : ℝ} :
    M.optUpperGain s ≤ c ↔ ∀ alg : Algorithm 𝓢 𝓐 ℝ, M.upperGain alg (Measure.dirac s) ≤ c :=
  ciSup_le_iff (bddAbove_range_upperGain hR s)

/-- With bounded rewards, the optimal lower gain is at most the optimal upper gain. -/
theorem optLowerGain_le_optUpperGain (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    M.optLowerGain s ≤ M.optUpperGain s :=
  (optLowerGain_le_iff hR).2 fun alg ↦
    (lowerGain_le_upperGain hR alg _).trans (upperGain_le_optUpperGain hR alg s)

/-- With rewards bounded by `C`, the optimal lower gain is bounded by `C` in absolute value. -/
theorem abs_optLowerGain_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    |M.optLowerGain s| ≤ C := by
  -- an arbitrary algorithm is a witness for the lower bound
  let alg : Algorithm 𝓢 𝓐 ℝ := Classical.arbitrary _
  refine abs_le.2 ⟨?_, (optLowerGain_le_iff hR).2 fun alg ↦
    (abs_le.1 (abs_lowerGain_le hR alg _)).2⟩
  exact (neg_le_lowerGain hR alg _).trans (lowerGain_le_optLowerGain hR alg s)

/-- With rewards bounded by `C`, the optimal upper gain is bounded by `C` in absolute value. -/
theorem abs_optUpperGain_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    |M.optUpperGain s| ≤ C := by
  -- an arbitrary algorithm is a witness for the lower bound
  let alg : Algorithm 𝓢 𝓐 ℝ := Classical.arbitrary _
  refine abs_le.2 ⟨?_, (optUpperGain_le_iff hR).2 (upperGain_le hR · _)⟩
  exact (abs_le.1 (abs_upperGain_le hR alg _)).1.trans (upperGain_le_optUpperGain hR alg s)

end OptGain

/-! ### Stationary policies on a finite state space -/

section Stationary

variable {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

omit [Nonempty 𝓢] in
/-- With bounded rewards, the undiscounted `N`-step value `T_π^[N] 0 s` of the stationary policy
`π` from `s`, where `T_π` is its evaluation operator for `γ = 1`, is the total expected reward
`∑ n < N, ∫ r_π ∂(P_π ^ n s)` of its first `N` rounds. -/
private lemma bellmanEval_one_iterate_zero (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (N : ℕ) (s : 𝓢) :
    (M.bellmanEval 1 π)^[N] 0 s =
      ∑ n ∈ range N, ∫ s', M.policyReward π s' ∂((M.stateKernel π ^ n) s) := by
  rw [bellmanEval_iterate_eq_add_sum (v := 0) hR measurable_zero (B := 0) (by simp) N s]
  simp [bellmanEval_eq_policyReward_add (v := 0) hR measurable_zero (B := 0) (fun _ ↦ by simp)]

variable [Fintype 𝓢] [MeasurableSingletonClass 𝓢] [DecidableEq 𝓢]

/-- On a finite state space, the average expected rewards of the stationary policy `π` started at
`s` converge to its gain `g^π s`. -/
private lemma tendsto_runReturn_markov_const_div (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    Tendsto (fun N : ℕ ↦ M.runReturn 1 N 0 (Algorithm.markov fun _ ↦ π) (Measure.dirac s) / N)
      atTop (𝓝 (M.gain π s)) := by
  refine (M.tendsto_cesaro_gain π s).congr fun N ↦ ?_
  rw [runReturn_markov_const (u := 0) hR measurable_zero (B := 0) (by simp),
    integral_dirac' _ s (measurable_bellmanEval_iterate measurable_zero N).stronglyMeasurable,
    bellmanEval_one_iterate_zero hR, inv_mul_eq_div]

/-- On a finite state space with bounded rewards, the lower gain of the stationary policy `π`
started at `s` is its gain `g^π s`. -/
theorem lowerGain_markov_const (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    M.lowerGain (Algorithm.markov fun _ ↦ π) (Measure.dirac s) = M.gain π s :=
  lowerGain_eq_of_tendsto (tendsto_runReturn_markov_const_div hR s)

/-- On a finite state space with bounded rewards, the upper gain of the stationary policy `π`
started at `s` is its gain `g^π s`. -/
theorem upperGain_markov_const (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    M.upperGain (Algorithm.markov fun _ ↦ π) (Measure.dirac s) = M.gain π s :=
  upperGain_eq_of_tendsto (tendsto_runReturn_markov_const_div hR s)

end Stationary

end Learning.MDP
