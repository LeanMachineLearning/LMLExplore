/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.GameSampling.SampleComplexity
public import LMLExplore.SequentialLearning.ExpFamilyDeviation
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pure exploration by solving games, for exponential families

This file proves the non-asymptotic sample complexity bound of the pure exploration meta-algorithm
[DKM19, Theorem 2] for real observations dominated by sub-Gaussian exponential families, one per
arm, whose means lie in known compact intervals.

The estimates are the empirical means clipped to the intervals, the confidence intervals are the
Gaussian ones around the estimates, intersected with the intervals (the second type of
[DKM19, Appendix D.1]), and the exploration bonus of an arm is `f n / N_a`, for the exploration rate
`f n = h⁻¹((1 + p) (1 + q) log n)` with `h(u) = u - log u`
(`LMLExplore.Identification.explorationRate`). The probabilities of the deviations of the estimates
are summable, by the self-normalized deviations of [GC11, Theorem 10; DKM19, Lemmas 5 and 6], so
that `𝔼[τ] ≤ T₀ + 2 e K (2 + 1 / p + 1 / p²)`, where `T₀` is a round from which on the stopping
inequality of `Identification/GameSampling/SampleComplexity.lean` fails.

The exploration rate is `O(log n)`, so the slacks of the stopping inequality are `o(n)`. Hence, for
thresholds `log (1 / δ) + o(n)` and learners whose regrets are `o(n)`, the meta-algorithm is
asymptotically optimal: `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > T*(θ)`.

## Main definitions

* `LMLExplore.Identification.GameSamplingRule.clippedRule`: the meta-algorithm with clipped
  empirical means as estimates and clipped Gaussian confidence intervals.
* `LMLExplore.Identification.IdentTask.IsSubgaussianExpFamily`: tasks with arms dominated by
  sub-Gaussian exponential families with means in compact intervals [DKM19, Assumptions 1 and 2].
* `LMLExplore.Identification.explorationRate`: the exploration rate `h⁻¹(c log n)`.

## Main statements

* `GameSamplingRule.isOptimistic_clippedRule`: on a regular task, the rule
  satisfies the assumptions of the sample complexity bound, if its candidate answers come from the
  confidence region and its learners play allocations and distributions on the alternatives.
* `IdentTask.IsSubgaussianExpFamily.isRegular`: tasks with sub-Gaussian
  exponential families are regular.
* `IdentTask.IsSubgaussianExpFamily.tsum_measure_le`: the probabilities of
  the deviations of the clipped empirical means sum to at most `2 e K (2 + 1 / p + 1 / p²)`.
* `IdentTask.IsSubgaussianExpFamily.expectedStoppingTime_gameExploration_le`:
  the sample complexity bound.
* `LMLExplore.Identification.isBigO_explorationRate`: the exploration rate is `O(log n)`.
* `IdentTask.IsSubgaussianExpFamily.eventually_expectedStoppingTime_gameExploration_le`:
  asymptotic optimality, `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every
  `c > T*(θ)`, when the regrets of the learners are `o(n)`.

## Implementation notes

The term `2 e K (2 + 1 / p + 1 / p²)` replaces the `2 e K / p²` of [DKM19, Theorem 2], whose proof
compares a sum with an integral and drops the rounding of [GC11, Theorem 10]; see
`SequentialLearning/SelfNormalizedDeviation.lean`. The separation `ε` of [DKM19, Assumption 3] is
`v² / (4 σ² L²)`, for a lower bound `v` on the value of the game, and the constant
`1 / (3 (1 + b))` of [DKM19, Appendix D.5] is obtained at every horizon
(`explorationRate_mul_le`).

## References

* [DKM19] R. Degenne, W. M. Koolen and P. Ménard, *Non-asymptotic pure exploration by solving
  games*, NeurIPS 2019, Theorem 2 and Appendices B and D (in the numbering of arXiv:1906.10431).
* [GC11] A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
  COLT 2011, Theorem 10.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Convexity Finset

open scoped ENNReal NNReal

namespace LMLExplore.Identification

namespace GameSamplingRule

variable {α Θ ℐ : Type*} [DecidableEq α] {d : α → ℝ → Θ → ℝ} {lo hi : α → ℝ} {σ2 : ℝ≥0}
  {f : ℕ → ℝ} {cand : (n : ℕ) → Hist Unit α ℝ n → ℐ}
  {alloc : ℐ → OnlineLearning.OnlineLearner Unit (α → ℝ) (α → ℝ)}
  {alt : ℐ → OnlineLearning.OnlineLearner (Θ → ℝ) (Θ → ℝ) (StdSimplex ℝ Θ)}

/-- The meta-algorithm with clipped estimates, for divergences `d`, intervals `[lo a, hi a]`, a
variance parameter `σ2`, an exploration rate `f`, a rule `cand` for the candidate answers and the
learners `alloc` and `alt`. The estimate of an arm is its empirical mean clipped to `[lo a, hi a]`,
its confidence interval is the interval of half-width `√(2 σ2 f n) / √(N_a)` around the estimate,
intersected with `[lo a, hi a]`, and `[lo a, hi a]` for an arm that has not been pulled, and its
exploration bonus is `f n / N_a`. -/
noncomputable def clippedRule (d : α → ℝ → Θ → ℝ) (lo hi : α → ℝ) (σ2 : ℝ≥0) (f : ℕ → ℝ)
    (cand : (n : ℕ) → Hist Unit α ℝ n → ℐ)
    (alloc : ℐ → OnlineLearning.OnlineLearner Unit (α → ℝ) (α → ℝ))
    (alt : ℐ → OnlineLearning.OnlineLearner (Θ → ℝ) (Θ → ℝ) (StdSimplex ℝ Θ)) :
    GameSamplingRule α Θ ℐ ℝ where
  cand := cand
  est n h a := max (lo a) (min (hi a) (empMean' n h a))
  lower n h a := if pullCount' n h a = 0 then lo a else
    max (lo a) (max (lo a) (min (hi a) (empMean' n h a)) - √(2 * σ2 * f n) / √(pullCount' n h a))
  upper n h a := if pullCount' n h a = 0 then hi a else
    min (hi a) (max (lo a) (min (hi a) (empMean' n h a)) + √(2 * σ2 * f n) / √(pullCount' n h a))
  bonus n h a := f n / pullCount' n h a
  divergence := d
  alloc := alloc
  alt := alt

section Fields

variable (n : ℕ) (h : Hist Unit α ℝ n) (a : α)

@[simp]
lemma cand_clippedRule : (clippedRule d lo hi σ2 f cand alloc alt).cand = cand := (rfl)

@[simp]
lemma divergence_clippedRule : (clippedRule d lo hi σ2 f cand alloc alt).divergence = d := (rfl)

@[simp]
lemma alloc_clippedRule : (clippedRule d lo hi σ2 f cand alloc alt).alloc = alloc := (rfl)

@[simp]
lemma alt_clippedRule : (clippedRule d lo hi σ2 f cand alloc alt).alt = alt := (rfl)

@[simp]
lemma bonus_clippedRule :
    (clippedRule d lo hi σ2 f cand alloc alt).bonus n h a = f n / pullCount' n h a := (rfl)

@[simp]
lemma est_clippedRule : (clippedRule d lo hi σ2 f cand alloc alt).est n h a =
    max (lo a) (min (hi a) (empMean' n h a)) := (rfl)

lemma lower_clippedRule : (clippedRule d lo hi σ2 f cand alloc alt).lower n h a =
    if pullCount' n h a = 0 then lo a else
      max (lo a) ((clippedRule d lo hi σ2 f cand alloc alt).est n h a -
        √(2 * σ2 * f n) / √(pullCount' n h a)) := (rfl)

lemma upper_clippedRule : (clippedRule d lo hi σ2 f cand alloc alt).upper n h a =
    if pullCount' n h a = 0 then hi a else
      min (hi a) ((clippedRule d lo hi σ2 f cand alloc alt).est n h a +
        √(2 * σ2 * f n) / √(pullCount' n h a)) := (rfl)

/-- The confidence interval of an arm that has not been pulled starts at `lo a`. -/
@[simp]
lemma lower_clippedRule_of_pullCount'_eq_zero (h0 : pullCount' n h a = 0) :
    (clippedRule d lo hi σ2 f cand alloc alt).lower n h a = lo a := by
  simp [lower_clippedRule, h0]

/-- The confidence interval of an arm that has not been pulled ends at `hi a`. -/
@[simp]
lemma upper_clippedRule_of_pullCount'_eq_zero (h0 : pullCount' n h a = 0) :
    (clippedRule d lo hi σ2 f cand alloc alt).upper n h a = hi a := by
  simp [upper_clippedRule, h0]

/-- The lower end of the confidence interval of an arm that has been pulled. -/
@[simp]
lemma lower_clippedRule_of_pullCount'_ne_zero (h0 : pullCount' n h a ≠ 0) :
    (clippedRule d lo hi σ2 f cand alloc alt).lower n h a =
      max (lo a) ((clippedRule d lo hi σ2 f cand alloc alt).est n h a -
        √(2 * σ2 * f n) / √(pullCount' n h a)) := by
  simp [lower_clippedRule, h0]

/-- The upper end of the confidence interval of an arm that has been pulled. -/
@[simp]
lemma upper_clippedRule_of_pullCount'_ne_zero (h0 : pullCount' n h a ≠ 0) :
    (clippedRule d lo hi σ2 f cand alloc alt).upper n h a =
      min (hi a) ((clippedRule d lo hi σ2 f cand alloc alt).est n h a +
        √(2 * σ2 * f n) / √(pullCount' n h a)) := by
  simp [upper_clippedRule, h0]

variable {n h a}

/-- The estimate of an arm lies in its interval `[lo a, hi a]`. -/
lemma est_clippedRule_mem_Icc (hle : lo a ≤ hi a) :
    (clippedRule d lo hi σ2 f cand alloc alt).est n h a ∈ Set.Icc (lo a) (hi a) := by
  rw [est_clippedRule]
  exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

end Fields

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ}

variable [Fintype α] {mα : MeasurableSpace α} {task : IdentTask α Θ ℐ ℝ} {mean : Θ → α → ℝ}
  {L : ℝ≥0} {D : ℝ}

/-- **The clipped rule satisfies the assumptions of the sample complexity bound.** On a task that is
regular on the nonempty intervals `[lo a, hi a]`, the clipped rule satisfies `IsOptimistic`, if its
candidate answer is the only correct answer of a model of the confidence region whenever this region
contains an admissible model, its allocation players play allocations, and the alternative player
of every answer that has alternatives plays distributions on them. -/
theorem isOptimistic_clippedRule
    (hd : task.IsRegular d mean (fun a ↦ Set.Icc (lo a) (hi a)) σ2 L D)
    (hle : ∀ a, lo a ≤ hi a)
    (hcand : ∀ n h, (∃ θ ∈ task.M, ∀ a, pullCount' n h a *
        d a ((clippedRule d lo hi σ2 f cand alloc alt).est n h a) θ ≤ f n) →
      ∃ θ ∈ task.M, task.correct θ = {cand n h} ∧ ∀ a, pullCount' n h a *
        d a ((clippedRule d lo hi σ2 f cand alloc alt).est n h a) θ ≤ f n)
    (halloc : ∀ j t g c, (alloc j).play t g c ∈ simplex α)
    (halt : ∀ j, (task.alt j).Nonempty → ∀ t g c,
      ↑((alt j).play t g c).weights.support ⊆ task.alt j) :
    (clippedRule d lo hi σ2 f cand alloc alt).IsOptimistic task mean
      (fun a ↦ Set.Icc (lo a) (hi a)) σ2 f := by
  set G := clippedRule d lo hi σ2 f cand alloc alt
  have hest : ∀ n h a, G.est n h a ∈ Set.Icc (lo a) (hi a) := fun n h a ↦
    est_clippedRule_mem_Icc (hle a)
  have hr : ∀ n (h : Hist Unit α ℝ n) a, 0 ≤ √(2 * σ2 * f n) / √(pullCount' n h a) :=
    fun n h a ↦ by positivity
  refine ⟨fun n h a ↦ bonus_clippedRule n h a, hest, fun n h a ↦ ?_, fun n h a ↦ ?_,
    fun n h a h0 ↦ ?_, fun n h a h0 ↦ ?_, fun n h a θ hθ hx ↦ ?_, hcand, halloc, halt⟩
  · by_cases h0 : pullCount' n h a = 0
    · rw [lower_clippedRule_of_pullCount'_eq_zero n h a h0]
      exact Set.left_mem_Icc.2 (hle a)
    · rw [lower_clippedRule_of_pullCount'_ne_zero n h a h0]
      exact ⟨le_max_left _ _, max_le (hle a) (by linarith [(hest n h a).2, hr n h a])⟩
  · by_cases h0 : pullCount' n h a = 0
    · rw [upper_clippedRule_of_pullCount'_eq_zero n h a h0]
      exact Set.right_mem_Icc.2 (hle a)
    · rw [upper_clippedRule_of_pullCount'_ne_zero n h a h0]
      exact ⟨le_min (hle a) (by linarith [(hest n h a).1, hr n h a]), min_le_left _ _⟩
  · rw [lower_clippedRule_of_pullCount'_ne_zero n h a h0, abs_le]
    constructor
    · linarith [le_max_right (lo a) (G.est n h a - √(2 * σ2 * f n) / √(pullCount' n h a))]
    · linarith [max_le (hest n h a).1 (sub_le_self (G.est n h a) (hr n h a)), hr n h a]
  · rw [upper_clippedRule_of_pullCount'_ne_zero n h a h0, abs_le]
    constructor
    · linarith [le_min (hest n h a).2 (le_add_of_nonneg_right (a := G.est n h a) (hr n h a)),
        hr n h a]
    · linarith [min_le_right (hi a) (G.est n h a + √(2 * σ2 * f n) / √(pullCount' n h a))]
  · have hm := hd.mean_mem θ hθ a
    by_cases h0 : pullCount' n h a = 0
    · rw [lower_clippedRule_of_pullCount'_eq_zero n h a h0,
        upper_clippedRule_of_pullCount'_eq_zero n h a h0]
      exact hm
    · have habs := hd.abs_sub_mean_le hθ (hest n h a) hx
      rw [confidenceWidth_of_ne_zero _ _ _ h0, zero_div, zero_add, abs_le] at habs
      rw [lower_clippedRule_of_pullCount'_ne_zero n h a h0,
        upper_clippedRule_of_pullCount'_ne_zero n h a h0]
      exact ⟨max_le hm.1 (by linarith), le_min hm.2 (by linarith)⟩

end GameSamplingRule

namespace IdentTask

variable {α Θ ℐ 𝓧 : Type*} {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}

/-- The arms of a task with real observations are dominated by *sub-Gaussian exponential families*
`(ρ a, T a)`, one for each arm, with means in the intervals `[lo a, hi a]` [DKM19, Assumptions 1
and 2]: the families are nondegenerate, the ends `lo a` and `hi a` are means of the family of the
arm `a`, and at every admissible model `θ`, with means `mean θ a ∈ [lo a, hi a]`, the observations
of the arm `a` are dominated in moment generating function by the member of mean `mean θ a`, which
is `σ2`-sub-Gaussian, and the Kullback–Leibler divergences between the arms of admissible models are
at most the divergences of the families. -/
structure IsSubgaussianExpFamily (task : IdentTask α Θ ℐ ℝ) (mean : Θ → α → ℝ)
    (ρ : α → Measure 𝓧) (T : α → 𝓧 → ℝ) (lo hi : α → ℝ) (σ2 : ℝ≥0) : Prop where
  /-- The exponential families are nondegenerate. -/
  not_ae_eq_const : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c
  /-- The lower ends of the intervals are means of the families. -/
  lo_mem : ∀ a, lo a ∈ (ρ a).expFamilyMeans (T a)
  /-- The upper ends of the intervals are means of the families. -/
  hi_mem : ∀ a, hi a ∈ (ρ a).expFamilyMeans (T a)
  /-- The means of the admissible models lie in the intervals. -/
  mean_mem : ∀ θ ∈ task.M, ∀ a, mean θ a ∈ Set.Icc (lo a) (hi a)
  /-- The observations of the arms are dominated, in moment generating function, by the members of
  the same means of the families. -/
  mgfDominatedOn : ∀ θ ∈ task.M, ∀ a, MGFDominatedOn id (task.ν θ a) (T a)
    ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (mean θ a))) Set.univ
  /-- The Kullback–Leibler divergences between the arms of admissible models are at most the
  divergences of the families between their means. -/
  klDiv_le : ∀ θ ∈ task.M, ∀ θ' ∈ task.M, ∀ a, klDiv (task.ν θ a) (task.ν θ' a) ≤
    ENNReal.ofReal ((ρ a).expFamilyDiv (T a) (mean θ a) (mean θ' a))
  /-- The members of the families with the means of the admissible models are `σ2`-sub-Gaussian. -/
  hasSubgaussianMGF : ∀ θ ∈ task.M, ∀ a, HasSubgaussianMGF (fun x ↦ T a x - mean θ a) σ2
    ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (mean θ a)))

variable {task : IdentTask α Θ ℐ ℝ} {mean : Θ → α → ℝ} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ}
  {lo hi : α → ℝ} {σ2 L : ℝ≥0} {D : ℝ}

/-- **Tasks with sub-Gaussian exponential families are regular** [DKM19, Assumption 2], for the
divergences of the families, on the intervals `[lo a, hi a]`, with a variance parameter `σ2 ≠ 0`, a
constant `L ≥ η_a(hi a) - η_a(lo a)` for the natural parameters `η_a`, and a bound
`D ≥ L (hi a - lo a)`. -/
theorem IsSubgaussianExpFamily.isRegular
    (h : task.IsSubgaussianExpFamily mean ρ T lo hi σ2) (hσ0 : σ2 ≠ 0)
    (hL : ∀ a, (ρ a).natParam (T a) (hi a) - (ρ a).natParam (T a) (lo a) ≤ L)
    (hD : ∀ a, L * (hi a - lo a) ≤ D) :
    task.IsRegular (fun a y θ ↦ (ρ a).expFamilyDiv (T a) y (mean θ a)) mean
      (fun a ↦ Set.Icc (lo a) (hi a)) σ2 L D := by
  obtain ⟨hT, hlo, hhi, hmean, -, hkl, hσ⟩ := h
  have hmem : ∀ a, ∀ y ∈ Set.Icc (lo a) (hi a), y ∈ (ρ a).expFamilyMeans (T a) := fun a ↦
    Measure.Icc_subset_expFamilyMeans (hlo a) (hhi a)
  have hmm : ∀ θ ∈ task.M, ∀ a, mean θ a ∈ (ρ a).expFamilyMeans (T a) := fun θ hθ a ↦
    hmem a _ (hmean θ hθ a)
  have hlip : ∀ θ ∈ task.M, ∀ a, LipschitzOnWith L
      (fun y ↦ (ρ a).expFamilyDiv (T a) y (mean θ a)) (Set.Icc (lo a) (hi a)) := fun θ hθ a ↦
    (Measure.lipschitzOnWith_expFamilyDiv_left (hT a) (hlo a) (hhi a) (hmean θ hθ a)).weaken
      (Real.toNNReal_le_iff_le_coe.2 (hL a))
  refine ⟨hmean, hkl, fun θ hθ a y hy ↦ Measure.expFamilyDiv_nonneg (hmem a y hy) (hmm θ hθ a),
    fun θ hθ a y hy ↦ ?_, hlip, fun θ hθ a ↦
      (Measure.strictConvexOn_expFamilyDiv_left (hT a) _).convexOn.subset (hmem a)
        (convex_Icc _ _), fun θ hθ a y hy ↦ ?_⟩
  · have h := (hlip θ hθ a).le_add_mul hy (hmean θ hθ a)
    rw [Measure.expFamilyDiv_self, zero_add, Real.dist_eq] at h
    refine h.trans (le_trans ?_ (hD a))
    gcongr
    exact abs_sub_le_of_le_of_le hy.1 hy.2 (hmean θ hθ a).1 (hmean θ hθ a).2
  · have h := Measure.sq_div_le_expFamilyDiv_of_hasSubgaussianMGF (hmem a y hy) (hmm θ hθ a)
      (hσ θ hθ a)
    rwa [div_le_iff₀ (by positivity), mul_comm] at h

end IdentTask

/-! ### The exploration rate -/

/-- The exploration rate `h⁻¹(c log n)` after `n` rounds, with `h(u) = u - log u` (the function `f`
of [DKM19], for `c = (1 + a) (1 + b)`). -/
noncomputable def explorationRate (c : ℝ) (n : ℕ) : ℝ := Real.subLogInv (c * Real.log n)

lemma explorationRate_def (c : ℝ) (n : ℕ) :
    explorationRate c n = Real.subLogInv (c * Real.log n) := (rfl)

lemma explorationRate_pos (c : ℝ) (n : ℕ) : 0 < explorationRate c n := by
  rw [explorationRate_def]
  exact Real.subLogInv_pos _

/-- The exploration rate is nondecreasing in the number of rounds. -/
lemma monotone_explorationRate {c : ℝ} (hc : 0 ≤ c) : Monotone (explorationRate c) := by
  intro m n hmn
  rw [explorationRate_def, explorationRate_def]
  refine Real.monotone_subLogInv (mul_le_mul_of_nonneg_left ?_ hc)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

/-- The exploration rate with the constant `c` after `n` rounds is at most that with the constant
`c k` after `s ≥ n ^ (1 / k)` rounds. -/
lemma explorationRate_le_explorationRate_mul {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) {n s : ℕ}
    (hns : (n : ℝ) ^ k⁻¹ ≤ s) : explorationRate c n ≤ explorationRate (c * k) s := by
  have hlog : Real.log n ≤ k * Real.log s := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using mul_nonneg hk.le (Real.log_natCast_nonneg s)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hns
    rwa [Real.log_rpow hn0, inv_mul_le_iff₀ hk] at h
  rw [explorationRate_def, explorationRate_def, mul_assoc]
  exact Real.monotone_subLogInv (mul_le_mul_of_nonneg_left hlog hc)

/-- Multiplying the constant of the exploration rate by `k ≥ 1` multiplies it by at most `3 k`. -/
lemma explorationRate_mul_le (c : ℝ) {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    explorationRate (c * k) n ≤ 3 * k * explorationRate c n := by
  rw [explorationRate_def, explorationRate_def, mul_comm c k, mul_assoc k]
  exact Real.subLogInv_mul_le hk _

open Filter Asymptotics in
/-- The exploration rate `h⁻¹(c log n)` is `O(log n)`. -/
theorem isBigO_explorationRate (c : ℝ) :
    explorationRate c =O[atTop] fun n : ℕ ↦ Real.log n := by
  refine IsBigO.of_bound (3 * (|c| + 1)) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (by exact_mod_cast hn : (3 : ℝ) ≤ n)
  have hc : c * Real.log n ≤ |c| * Real.log n :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (zero_le_one.trans hlog)
  have hc0 : 0 ≤ |c| * Real.log n := by positivity
  rw [Real.norm_of_nonneg (explorationRate_pos c n).le,
    Real.norm_of_nonneg (zero_le_one.trans hlog), explorationRate_def, mul_assoc]
  refine (Real.subLogInv_le_three_mul_max _).trans ?_
  gcongr
  exact max_le (by linarith) (by nlinarith)

open Filter Asymptotics in
/-- The slack `max K ⌈n ^ (1 / (1 + q))⌉ + 1 + (R n + gameSlack) / v + C (B R n + 2 optimismSlack)`
of the stopping inequality of
`IdentTask.IsSubgaussianExpFamily.expectedStoppingTime_gameExploration_le` is `o(n)` when the
regrets `R n` are `o(n)` and the exploration rate `F n` is `o(√n)`. -/
private lemma isLittleO_stoppingSlack (K : ℕ) {q : ℝ} (hq : 0 < q) (σ2 L : ℝ≥0) (D v B C : ℝ)
    {R F : ℕ → ℝ} (hR : R =o[atTop] fun n : ℕ ↦ (n : ℝ))
    (hF : F =o[atTop] fun n : ℕ ↦ √(n : ℝ)) :
    (fun n : ℕ ↦ ((max K ⌈(n : ℝ) ^ (1 + q)⁻¹⌉₊ : ℕ) : ℝ) + 1 +
      (R n + gameSlack K n σ2 L D (F n)) / v +
      C * (B * R n + 2 * optimismSlack K n σ2 L D (F n))) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  have hconst (x : ℝ) : (fun _ : ℕ ↦ x) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
    (isLittleO_const_id_atTop x).comp_tendsto tendsto_natCast_atTop_atTop
  -- the burn-in `max K ⌈n ^ (1 / (1 + q))⌉` is at most `K + 1 + n ^ (1 / (1 + q)) = o(n)`
  have hburn : (fun n : ℕ ↦ ((max K ⌈(n : ℝ) ^ (1 + q)⁻¹⌉₊ : ℕ) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) := by
    have hpow : (fun n : ℕ ↦ (n : ℝ) ^ (1 + q)⁻¹) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
      simpa only [Real.rpow_one, Function.comp_def] using (TauCeti.isLittleO_rpow_rpow_atTop
        (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hq))).comp_tendsto tendsto_natCast_atTop_atTop
    refine IsBigO.trans_isLittleO ?_ ((hconst (K + 1)).add hpow)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have h0 : 0 ≤ (n : ℝ) ^ (1 + q)⁻¹ := Real.rpow_nonneg n.cast_nonneg _
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one h0])
  exact ((hburn.add (hconst 1)).add (((hR.add (isLittleO_gameSlack K σ2 L D hF)).const_mul_left
      v⁻¹).congr_left fun n ↦ by ring)).add
    (((hR.const_mul_left B).add
      ((isLittleO_optimismSlack K σ2 L D hF).const_mul_left 2)).const_mul_left C)

/-! ### Theorem 2 for exponential families -/

namespace IdentTask

variable {α Θ ℐ 𝓧 : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {m𝓧 : MeasurableSpace 𝓧} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ}
  {lo hi : α → ℝ} {σ2 L : ℝ≥0} {D p q : ℝ} {task : IdentTask α Θ ℐ ℝ} {mean : Θ → α → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {θ : Θ}

/-- **The deviations of the clipped empirical means are summable** [DKM19, Lemma 6]. Let the arms of
the task be dominated by sub-Gaussian exponential families. In a run of any algorithm against the
bandit of an admissible model `θ`, for `p > 0`, the probabilities that some arm has
`h⁻¹((1 + p) log n) < N_a(s) d_a(x_{s,a}, mean θ a)` at some round `s < n`, for its empirical mean
`x_{s,a}` clipped to `[lo a, hi a]`, sum over `n` to at most `2 e K (2 + 1 / p + 1 / p²)`. -/
theorem IsSubgaussianExpFamily.tsum_measure_le
    (h : task.IsSubgaussianExpFamily mean ρ T lo hi σ2) (hθ : θ ∈ task.M) {alg : Algorithm Unit α ℝ}
    (hseq : IsAlgEnvSeq O A Y alg (Environment.bandit (task.ν θ)) P) (hp : 0 < p) :
    ∑' n : ℕ, P {ω | ∃ s < n, ∃ a, explorationRate (1 + p) n < pullCount A a s ω *
        (ρ a).expFamilyDiv (T a) (max (lo a) (min (hi a) (empMean A Y a s ω))) (mean θ a)} ≤
      ENNReal.ofReal (2 * Real.exp 1 * Fintype.card α * (2 + 1 / p + 1 / p ^ 2)) := by
  have hmem : ∀ a, mean θ a ∈ (ρ a).expFamilyMeans (T a) := fun a ↦
    Measure.Icc_subset_expFamilyMeans (h.lo_mem a) (h.hi_mem a) (h.mean_mem θ hθ a)
  refine (tsum_le_tsum fun n ↦ measure_mono fun ω hω ↦ ?_).trans
    (tsum_measure_exists_mem_exists_subLogInv_le_pullCount_mul_expFamilyRate_le hseq univ
      (fun a _ ↦ hmem a) (fun a _ ↦ h.mgfDominatedOn θ hθ a) hp)
  obtain ⟨s, hs, a, ha⟩ := hω
  refine ⟨a, mem_univ a, s, hs.le, ?_⟩
  rw [← explorationRate_def]
  refine (ENNReal.ofReal_le_ofReal ha.le).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact Measure.ofReal_expFamilyDiv_max_min_le (h.lo_mem a) (h.hi_mem a) (h.mean_mem θ hθ a) _

variable [Nonempty α] [Fintype ℐ] [DecidableEq ℐ] {mℐ : MeasurableSpace ℐ}
  {cand : (n : ℕ) → Hist Unit α ℝ n → ℐ}
  {alloc : ℐ → OnlineLearning.OnlineLearner Unit (α → ℝ) (α → ℝ)}
  {alt : ℐ → OnlineLearning.OnlineLearner (Θ → ℝ) (Θ → ℝ) (StdSimplex ℝ Θ)}
  {G : GameSamplingRule α Θ ℐ ℝ} {hw : ∀ n, Measurable (G.weights n)}
  {hcand : ∀ n, Measurable (G.cand n)}

section NonAsymptotic

variable {β : (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
  {hstop : ∀ n, MeasurableSet {h | β n h < task.glr G.evidence n h (G.cand n h)}}

/-- **Non-asymptotic sample complexity of the pure exploration meta-algorithm** [DKM19, Theorem 2],
for arms dominated by sub-Gaussian exponential families and the clipped rule with the exploration
rate `f n = h⁻¹((1 + p) (1 + q) log n)`, `p > 0` and `q > 0`. Let `σ2 ≠ 0`, let `L ≠ 0` be at least
`η_a(hi a) - η_a(lo a)` for the natural parameters `η_a`, and let `D ≥ L (hi a - lo a)` for every
arm `a`. Let the candidate answer be the only correct answer of a model of the confidence region
whenever this region contains an admissible model, let the allocation players play allocations, and
let the alternative player of every answer that has alternatives play distributions on them. At an
admissible model `θ` with the single correct answer `i` and `D(θ, ¬i) ≥ v > 0`, for every horizon
`n`, let the thresholds of the rounds `t < n` be at most `b n ≥ 0`, and the learners have regrets
`Rk n` and `Rl n` up to the round `n`, with `0 ≤ Rk n + Rl n`. If every `n ≥ T₀` exceeds
`max K ⌈n ^ (1 / (1 + q))⌉ + 1 + (b n + Rk n + Rl n + gameSlack) / v +
24 (1 + q) σ2 L² / v² ((#ℐ - 1) (Rk n + Rl n) + 2 optimismSlack)`,
then `𝔼[τ] ≤ T₀ + 2 e K (2 + 1 / p + 1 / p²)`.

With `v = D(θ, ¬i)`, the thresholds contribute `b n / D(θ, ¬i) = T*(θ) b n`. -/
theorem IsSubgaussianExpFamily.expectedStoppingTime_gameExploration_le
    (h : task.IsSubgaussianExpFamily mean ρ T lo hi σ2) (hσ0 : σ2 ≠ 0) (hL0 : L ≠ 0)
    (hL : ∀ a, (ρ a).natParam (T a) (hi a) - (ρ a).natParam (T a) (lo a) ≤ L)
    (hD : ∀ a, L * (hi a - lo a) ≤ D) (hp : 0 < p) (hq : 0 < q)
    (hG : G = GameSamplingRule.clippedRule (fun a y θ ↦ (ρ a).expFamilyDiv (T a) y (mean θ a))
      lo hi σ2 (explorationRate ((1 + p) * (1 + q))) cand alloc alt)
    (hGcand : ∀ n h, (∃ θ ∈ task.M, ∀ a, pullCount' n h a *
        (ρ a).expFamilyDiv (T a) (G.est n h a) (mean θ a) ≤ explorationRate ((1 + p) * (1 + q)) n) →
      ∃ θ ∈ task.M, task.correct θ = {cand n h} ∧ ∀ a, pullCount' n h a *
        (ρ a).expFamilyDiv (T a) (G.est n h a) (mean θ a) ≤ explorationRate ((1 + p) * (1 + q)) n)
    (halloc : ∀ j t g c, (alloc j).play t g c ∈ simplex α)
    (halt : ∀ j, (task.alt j).Nonempty → ∀ t g c,
      ↑((alt j).play t g c).weights.support ⊆ task.alt j)
    (hθ : θ ∈ task.M)
    (hseq : IsAlgEnvSeq O A Y (cumulativeTracking G.weights hw) (Environment.bandit (task.ν θ)) P)
    {i : ℐ} (hi' : task.correct θ = {i}) {v : ℝ} (hv0 : 0 < v)
    (hv : ENNReal.ofReal v ≤ task.answerValue θ i)
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (hβ : ∀ n, ∀ t < n, ∀ h, β t h ≤ ENNReal.ofReal (b n))
    {Rk Rl : ℕ → ℝ} (hR0 : ∀ n, 0 ≤ Rk n + Rl n)
    (hR : ∀ ω n, ∀ t ≤ n, G.HasLearnerRegret task O A Y ω t (Rk n) (Rl n))
    {T₀ : ℕ} (hT₀ : ∀ n ≥ T₀, (max (Fintype.card α) ⌈(n : ℝ) ^ (1 + q)⁻¹⌉₊ : ℕ) + 1 +
      (b n + (Rk n + Rl n + gameSlack (Fintype.card α) n σ2 L D
        (explorationRate ((1 + p) * (1 + q)) n))) / v +
      24 * (1 + q) * σ2 * L ^ 2 / v ^ 2 * ((Fintype.card ℐ - 1) * (Rk n + Rl n) +
        2 * optimismSlack (Fintype.card α) n σ2 L D
          (explorationRate ((1 + p) * (1 + q)) n)) < n) :
    expectedStoppingTime (task.gameExploration G hw β hcand hstop)
        (Environment.bandit (task.ν θ)) ≤
      T₀ + ENNReal.ofReal (2 * Real.exp 1 * Fintype.card α * (2 + 1 / p + 1 / p ^ 2)) := by
  have hdiv : G.divergence = fun a y θ ↦ (ρ a).expFamilyDiv (T a) y (mean θ a) := by
    rw [hG, GameSamplingRule.divergence_clippedRule]
  have hd : task.IsRegular G.divergence mean (fun a ↦ Set.Icc (lo a) (hi a)) σ2 L D := by
    rw [hdiv]
    exact h.isRegular hσ0 hL hD
  have hG' : G.IsOptimistic task mean (fun a ↦ Set.Icc (lo a) (hi a)) σ2
      (explorationRate ((1 + p) * (1 + q))) := by
    subst hG
    exact GameSamplingRule.isOptimistic_clippedRule (h.isRegular hσ0 hL hD)
      (fun a ↦ (h.mean_mem θ hθ a).1.trans (h.mean_mem θ hθ a).2) hGcand halloc halt
  have hq1 : 1 ≤ 1 + q := le_add_of_nonneg_right hq.le
  have hq0 : 0 < 1 + q := one_pos.trans_le hq1
  have hσpos : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ0)
  have hLpos : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL0)
  have hrate : ∀ n : ℕ, ∀ s < n, max (Fintype.card α) ⌈(n : ℝ) ^ (1 + q)⁻¹⌉₊ ≤ s →
      explorationRate (1 + p) n ≤ explorationRate ((1 + p) * (1 + q)) s := fun n s _ hs₀ ↦
    explorationRate_le_explorationRate_mul (by linarith) hq0
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hs₀))
  have hconst : 2 / ((3 * (1 + q))⁻¹ * (v ^ 2 / (4 * σ2 * L ^ 2))) =
      24 * (1 + q) * σ2 * L ^ 2 / v ^ 2 := by
    field_simp
    norm_num
  refine (task.expectedStoppingTime_gameExploration_le hseq hG' hd
    (fun n ↦ (explorationRate_pos _ n).le) (monotone_explorationRate (by positivity)) hθ hi'
    (ε := v ^ 2 / (4 * σ2 * L ^ 2)) (by positivity) hv0 hv
    (fun θ' hθ' ↦ hd.exists_forall_le_add (fun θ _ a ↦ by
      simp only [hdiv, Measure.expFamilyDiv_self]) hθ
      hv0.le hv hθ') hb0 hβ hR0 hR (c := (3 * (1 + q))⁻¹) (by positivity)
    (x := explorationRate (1 + p))
    (s₀ := fun n ↦ max (Fintype.card α) ⌈(n : ℝ) ^ (1 + q)⁻¹⌉₊) (fun n ↦ le_max_left _ _)
    (fun n s hs hs₀ ↦ ?_) hrate (T₀ := T₀) (fun n hn ↦ ?_)).trans (add_le_add_right ?_ _)
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact (explorationRate_mul_le _ hq1 n).trans
      (mul_le_mul_of_nonneg_left (hrate n s hs hs₀) (by positivity))
  · rw [hconst]
    exact hT₀ n hn
  · refine (tsum_comp_le_tsum_of_injective (add_left_injective T₀) fun n ↦ P {ω | ∃ s < n, ∃ a,
      explorationRate (1 + p) n < pullCount A a s ω *
        G.divergence a (G.est s (history O A Y s ω) a) θ}).trans ?_
    have hest : ∀ s ω a, G.est s (history O A Y s ω) a =
        max (lo a) (min (hi a) (empMean A Y a s ω)) := fun s ω a ↦ by
      rw [hG, GameSamplingRule.est_clippedRule, empMean_eq_empMean' (O := O)]
    simp only [hest, hdiv]
    exact h.tsum_measure_le hθ hseq hp

end NonAsymptotic

section Asymptotic

open Filter Asymptotics Topology

variable {β : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet {h | β δ n h < task.glr G.evidence n h (G.cand n h)}}

omit [Fintype ℐ] in
/-- **Asymptotic optimality of the pure exploration meta-algorithm**, a consequence of
[DKM19, Theorem 2], for arms dominated by sub-Gaussian exponential families and the clipped
rule with the exploration rate `f n = h⁻¹((1 + p) (1 + q) log n)`, `p > 0` and `q > 0`, under the
assumptions of `IdentTask.IsSubgaussianExpFamily.expectedStoppingTime_gameExploration_le`. Let the
thresholds be at most `log (1 / δ) + g n` at the rounds before `n`, for all small enough `δ`, with
`g n ≤ ε n` eventually for every `ε > 0`, and let the regrets of the learners up to the round `n`
be at most `Rk n` and `Rl n`, with `Rk n + Rl n ≤ ε n` eventually for every `ε > 0`. Then at an
admissible model `θ` with a single correct answer, for every `c > T*(θ)`, `𝔼[τ_δ] ≤ c log (1 / δ)`
for all small enough `δ > 0`.

When the algorithms are `δ`-correct for all small enough `δ`, the lower bound
`IdentTask.tendsto_expectedStoppingTime_div_log_of_finite` turns this into
`𝔼[τ_δ] / log (1 / δ) → T*(θ)` as `δ → 0`. -/
theorem IsSubgaussianExpFamily.eventually_expectedStoppingTime_gameExploration_le [Finite ℐ]
    (h : task.IsSubgaussianExpFamily mean ρ T lo hi σ2) (hσ0 : σ2 ≠ 0) (hL0 : L ≠ 0)
    (hL : ∀ a, (ρ a).natParam (T a) (hi a) - (ρ a).natParam (T a) (lo a) ≤ L)
    (hD : ∀ a, L * (hi a - lo a) ≤ D) (hp : 0 < p) (hq : 0 < q)
    (hG : G = GameSamplingRule.clippedRule (fun a y θ ↦ (ρ a).expFamilyDiv (T a) y (mean θ a))
      lo hi σ2 (explorationRate ((1 + p) * (1 + q))) cand alloc alt)
    (hGcand : ∀ n h, (∃ θ ∈ task.M, ∀ a, pullCount' n h a *
        (ρ a).expFamilyDiv (T a) (G.est n h a) (mean θ a) ≤ explorationRate ((1 + p) * (1 + q)) n) →
      ∃ θ ∈ task.M, task.correct θ = {cand n h} ∧ ∀ a, pullCount' n h a *
        (ρ a).expFamilyDiv (T a) (G.est n h a) (mean θ a) ≤ explorationRate ((1 + p) * (1 + q)) n)
    (halloc : ∀ j t g c, (alloc j).play t g c ∈ simplex α)
    (halt : ∀ j, (task.alt j).Nonempty → ∀ t g c,
      ↑((alt j).play t g c).weights.support ⊆ task.alt j)
    (hθ : θ ∈ task.M)
    (hseq : IsAlgEnvSeq O A Y (cumulativeTracking G.weights hw) (Environment.bandit (task.ν θ)) P)
    {i : ℐ} (hi' : task.correct θ = {i}) {g : ℕ → ℝ} (hg : ∀ ε > 0, ∀ᶠ n in atTop, g n ≤ ε * n)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n, ∀ t < n, ∀ h,
      β δ t h ≤ ENNReal.ofReal (Real.log (1 / δ) + g n))
    {Rk Rl : ℕ → ℝ} (hRo : ∀ ε > 0, ∀ᶠ n in atTop, Rk n + Rl n ≤ ε * n)
    (hR : ∀ ω n, ∀ t ≤ n, G.HasLearnerRegret task O A Y ω t (Rk n) (Rl n))
    {c : ℝ≥0} (hc : task.charTime θ < c) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.gameExploration G hw (β δ) hcand (hstop δ))
        (Environment.bandit (task.ν θ)) ≤ c * ENNReal.ofReal (Real.log (1 / δ)) := by
  have := Fintype.ofFinite ℐ
  -- Step 1: choose `v` with `1 / c < v < D(θ, ¬i)`, so that `1 < v c`.
  rw [charTime_eq_inv_answerValue _ hi', ENNReal.inv_lt_iff_inv_lt] at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  rw [← ENNReal.coe_inv hc0] at hc
  obtain ⟨v, hcv, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hcv : c⁻¹ < v := ENNReal.coe_lt_coe.1 hcv
  have hvc : 1 < v * c := (inv_lt_iff_one_lt_mul₀ (pos_iff_ne_zero.2 hc0)).1 hcv
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_of_gt hcv)
  -- Step 2: the stopping inequality of `expectedStoppingTime_gameExploration_le` at the round `n`
  -- is `b n / v + Φ n < n` for the thresholds `b n` and a slack `Φ n = o(n)`.
  set K := Fintype.card α
  set F := explorationRate ((1 + p) * (1 + q))
  set C : ℝ := 24 * (1 + q) * σ2 * L ^ 2 / v ^ 2
  -- the regret bounds `Rk' = max Rk (-Rl) ≥ Rk` and `Rl` have a nonnegative sum, which is `o(n)`
  set Rk' : ℕ → ℝ := fun n ↦ max (Rk n) (-Rl n)
  have hR0 (n : ℕ) : 0 ≤ Rk' n + Rl n := by linarith [le_max_right (Rk n) (-Rl n)]
  set Φ : ℕ → ℝ := fun n ↦ (max K ⌈(n : ℝ) ^ (1 + q)⁻¹⌉₊ : ℕ) + 1 +
    (Rk' n + Rl n + gameSlack K n σ2 L D (F n)) / v +
    C * ((Fintype.card ℐ - 1) * (Rk' n + Rl n) + 2 * optimismSlack K n σ2 L D (F n)) with hΦ
  have hR' : (fun n ↦ Rk' n + Rl n) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [hRo ε hε] with n hn
    rw [Real.norm_of_nonneg (hR0 n), Real.norm_of_nonneg n.cast_nonneg]
    have h0 : 0 ≤ ε * n := by positivity
    linarith [max_le (show Rk n ≤ ε * n - Rl n by linarith)
      (show -Rl n ≤ ε * n - Rl n by linarith)]
  have hΦo : Φ =o[atTop] fun n : ℕ ↦ (n : ℝ) := isLittleO_stoppingSlack K hq σ2 L D v _ C hR'
    ((isBigO_explorationRate _).trans_isLittleO Real.isLittleO_log_natCast_sqrt_natCast)
  have hf : ∀ ε > 0, ∀ᶠ n in atTop, max 0 (g n) + v * Φ n ≤ ε * n := by
    intro ε hε
    filter_upwards [hg (ε / 2) (by positivity),
      (hΦo.const_mul_left (v : ℝ)).bound (c := ε / 2) (by positivity)] with n hgn hΦn
    rw [Real.norm_of_nonneg n.cast_nonneg] at hΦn
    have h0 : 0 ≤ ε / 2 * n := by positivity
    linarith [le_abs_self (v * Φ n), max_le h0 hgn, Real.norm_eq_abs (v * Φ n)]
  -- Step 3: for small `δ`, the stopping inequality holds from a round `N` with
  -- `N + 2 e K (2 + 1 / p + 1 / p²) ≤ c log (1 / δ)` on.
  filter_upwards [hβ, Ioo_mem_nhdsGT one_pos,
    Real.eventually_exists_add_le_mul_and_forall_ofReal_add_lt_mul hvc hf 0
      (S := ENNReal.ofReal (2 * Real.exp 1 * K * (2 + 1 / p + 1 / p ^ 2))) ENNReal.ofReal_ne_top]
    with δ hβδ hδ hδN
  obtain ⟨N, -, hNc, hN⟩ := hδN
  have hlog : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).2 hδ.2.le)
  refine (h.expectedStoppingTime_gameExploration_le hσ0 hL0 hL hD hp hq hG hGcand halloc halt hθ
    hseq hi' hv0 (by rw [ENNReal.ofReal_coe_nnreal]; exact hv.le)
    (b := fun n ↦ max 0 (Real.log (1 / δ) + g n)) (fun n ↦ le_max_left _ _)
    (fun n t ht h ↦ (hβδ n t ht h).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    hR0 (fun ω n t ht ↦ (hR ω n t ht).mono (le_max_left _ _) le_rfl) (T₀ := N)
    fun n hn ↦ ?_).trans hNc
  have hn := hN n hn
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul v.coe_nonneg,
    ENNReal.ofReal_lt_ofReal_iff'] at hn
  have hb : max 0 (Real.log (1 / δ) + g n) ≤ Real.log (1 / δ) + max 0 (g n) :=
    max_le (by positivity) (by linarith [le_max_right 0 (g n)])
  have hdiv : max 0 (Real.log (1 / δ) + g n) / v < n - Φ n := by
    rw [div_lt_iff₀ hv0]
    linarith [hn.1]
  have hsplit : (max K ⌈(n : ℝ) ^ (1 + q)⁻¹⌉₊ : ℕ) + 1 +
      (max 0 (Real.log (1 / δ) + g n) + (Rk' n + Rl n + gameSlack K n σ2 L D (F n))) / v +
      C * ((Fintype.card ℐ - 1) * (Rk' n + Rl n) + 2 * optimismSlack K n σ2 L D (F n)) =
      Φ n + max 0 (Real.log (1 / δ) + g n) / v := by
    rw [hΦ]
    ring
  rw [hsplit]
  linarith

end Asymptotic

end IdentTask

end LMLExplore.Identification
