/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.LogLikelihoodRatio
import LMLExplore.Topology.Semicontinuity.Compact
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Gaussian log-likelihood ratios for deterministic numbers of pulls

Consider finitely many Gaussian arms `𝒩(μ a, v a)`, and pull each arm `a` a deterministic number of
times `n a`. The noises of the arms are then independent with laws `𝒩(0, n a v a)`: they are
`√(n a v a) G_a` for independent standard Gaussian variables `G_a`. The log-likelihood ratio of the
observations between `μ` and another vector of means `l` is
`L_l(n) = ∑ a, (n a (μ a - l a)² / (2 v a) + (μ a - l a) / v a √(n a v a) G_a)`, the value of
`Learning.gaussianLLR` at `n` and these noises. This file bounds the probability that the
log-likelihood ratios against finitely many vectors `l` are all large, uniformly in the numbers of
pulls, when their sum is of order `T`. The mean of `L_l(n)` is of order `T` and its noise is of
order `√T`.

* If `n` is close to `T w`, for a fixed vector `w`, then the numbers of pulls `n a` can be replaced
  by `T w a` in the noise of `L_l(n)`, but not in its mean, at the price of a small change of the
  thresholds at the scale `√T`.
* If `n = T w` for some `w` in a compact set `K`, and if for every `w ∈ K` some `l` in a set `𝓐` has
  the cost `∑ a, w a (μ a - l a)² / (2 v a) < D`, then there are finitely many `l ∈ 𝓐` and `D' < D`
  such that the log-likelihood ratios against these `l` are all at least `D' T` with a probability
  that tends to zero.

They are tools for lower bounds on the second order of the number of observations of a test, when
the sampling rule does not depend on the observations.

## Main statements

In both statements there are finitely many arms and `G` is a vector of independent standard Gaussian
variables. The numbers of pulls are real numbers.

* `Learning.exists_forall_measureReal_forall_le_gaussianLLR_le`: for finitely many vectors `l i`,
  a vector `w`, `c' < c` and `ε > 0`, there is `η > 0` such that for all `T > 0`, all `n` with
  `|n a - T w a| ≤ η T` for every arm `a`, and all thresholds `y i`, the probability that
  `L_{l i}(n) ≥ y i + c √T` for all `i` is at most `ε` plus the probability that, for all `i`, the
  same inequality holds with `c'` in place of `c` and `T w` in place of `n` in the noise.
* `Learning.exists_finset_eventually_measureReal_forall_le_gaussianLLR_le`: for a compact set `K`, a
  set `𝓐` and a number `D` such that every `w ∈ K` has some `l ∈ 𝓐` of cost
  `∑ a, w a (μ a - l a)² / (2 v a) < D`, there are a finite set `𝓢 ⊆ 𝓐` and `D' < D` such that, for
  every `ε > 0`, for all large `T` and all `w ∈ K`, the probability that `L_l(T w) ≥ D' T` for all
  `l ∈ 𝓢` is at most `ε`.

## Implementation notes

On an event `‖G‖ < R` of probability at least `1 - ε`, the noise of `L_l(n)` is a Lipschitz function
of the vector of the `√(n a v a)`, with a constant that does not depend on `n`.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/GaussianCounts.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the arms have variance one, and the
statements are for the alternatives of best arm identification.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set

open scoped NNReal Topology

namespace Learning

variable {α : Type*} [Fintype α]

/-- The log-likelihood ratios for finitely many vectors of means are Lipschitz functions of the
standard deviations of the noises, uniformly in the numbers of pulls, on an event of large
probability for the standard Gaussian vector `g`. -/
private lemma exists_measureReal_compl_le_forall_abs_gaussianLLR_sub_le (v : α → ℝ≥0) (μ : α → ℝ)
    {𝓑 : Set (α → ℝ)} (h𝓑 : 𝓑.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ E : Set (α → ℝ), (Measure.pi fun _ : α ↦ gaussianReal 0 1).real Eᶜ ≤ ε ∧
      ∀ g ∈ E, ∀ l ∈ 𝓑, ∀ n s s' : α → ℝ, ∀ δ ≥ 0, (∀ a, |s a - s' a| ≤ δ) →
        |gaussianLLR v μ l n (fun a ↦ s a * g a) - gaussianLLR v μ l n (fun a ↦ s' a * g a)| ≤
          C * δ := by
  -- the event is that `g` is in a ball
  obtain ⟨R, hR⟩ := ((tendsto_measureReal_norm_ge_atTop
    (μ := Measure.pi fun _ : α ↦ gaussianReal 0 1)
    aestronglyMeasurable_id).eventually_le_const hε).exists
  obtain ⟨C, hC⟩ := (h𝓑.image fun l ↦ ∑ a, |(μ a - l a) / v a|).bddAbove
  refine ⟨C * R, {g | R ≤ ‖g‖}ᶜ, by simpa using hR, fun g hg l hl n s s' δ hδ hs ↦ ?_⟩
  rw [mem_compl_iff, mem_ofPred_eq, not_le] at hg
  have hR0 : 0 ≤ R := (norm_nonneg g).trans hg.le
  have h_noise (a : α) : |s a * g a - s' a * g a| ≤ R * δ := by
    rw [← sub_mul, abs_mul, mul_comm R]
    gcongr
    exacts [hs a, (norm_le_pi_norm g a).trans hg.le]
  refine (abs_gaussianLLR_sub_gaussianLLR_le v μ l n h_noise).trans ?_
  rw [mul_assoc]
  gcongr
  exact hC (mem_image_of_mem _ hl)

/-- **Numbers of pulls close to fixed proportions.** Consider Gaussian arms `𝒩(μ a, v a)`, finitely
many vectors of means `l i` and a vector `w`. For `c' < c` and `ε > 0`, there is `η > 0` such that
for all `T > 0`, all numbers of pulls `n` with `|n a - T * w a| ≤ η * T` for every arm `a` and all
thresholds `y`, the probability that the log-likelihood ratios between `μ` and the `l i` are at
least `y i + c * √T` for all `i` is at most `ε` plus the probability of the same event for `c'` in
place of `c` and for `T * w a` in place of `n a` in the noise. The vector `g` of the normalized
noises has independent standard Gaussian coordinates. -/
theorem exists_forall_measureReal_forall_le_gaussianLLR_le {ι : Type*} [Finite ι] (v : α → ℝ≥0)
    (μ : α → ℝ) (l : ι → α → ℝ) (w : α → ℝ) {c c' ε : ℝ} (hc : c' < c) (hε : 0 < ε) :
    ∃ η > 0, ∀ T > 0, ∀ n : α → ℝ, (∀ a, |n a - T * w a| ≤ η * T) → ∀ y : ι → ℝ,
      (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
          {g | ∀ i, y i + c * √T ≤ gaussianLLR v μ (l i) n fun a ↦ √(n a * v a) * g a} ≤
        (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
          {g | ∀ i, y i + c' * √T ≤ gaussianLLR v μ (l i) n fun a ↦ √(T * w a * v a) * g a} +
            ε := by
  obtain ⟨C, E, hE, hC⟩ :=
    exists_measureReal_compl_le_forall_abs_gaussianLLR_sub_le v μ (finite_range l) hε
  obtain ⟨V, hV⟩ := (finite_range v).bddAbove
  -- for a small `η`, the change of the noise is at most `(c - c') √T` on the event `E`
  obtain ⟨η, hη, hη0⟩ : ∃ η, C * √(η * V) < c - c' ∧ η ∈ Ioi 0 := by
    have h : Tendsto (fun η : ℝ ↦ C * √(η * V)) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact ((h.eventually_lt_const (sub_pos.2 hc)).and self_mem_nhdsWithin).exists
  rw [mem_Ioi] at hη0
  refine ⟨η, hη0, fun T hT n hn y ↦ (measureReal_mono fun g hg ↦ ?_).trans
    ((measureReal_union_le _ Eᶜ).trans (add_le_add_right hE _))⟩
  by_cases hgE : g ∈ E
  swap
  · exact .inr hgE
  refine .inl fun i ↦ ?_
  have h_sqrt (a : α) : |√(n a * v a) - √(T * w a * v a)| ≤ √(η * V) * √T := by
    rw [← Real.sqrt_mul' _ hT.le]
    refine (Real.abs_sqrt_sub_sqrt_le _ _).trans (Real.sqrt_le_sqrt ?_)
    rw [← sub_mul, abs_mul, NNReal.abs_eq, mul_right_comm]
    gcongr
    exacts [hn a, hV (mem_range_self a)]
  have h_diff := (le_abs_self _).trans
    (hC g hgE (l i) (mem_range_self i) n _ _ _ (by positivity) h_sqrt)
  have h_le : C * (√(η * V) * √T) ≤ (c - c') * √T := by
    rw [← mul_assoc]
    gcongr
  linarith [hg i]

/-- **Numbers of pulls for which the log-likelihood ratios are not all large.** Consider Gaussian
arms `𝒩(μ a, v a)`, a compact set `K` of vectors and a set `𝓐` of vectors of means. Suppose that for
every `w ∈ K` there is `l ∈ 𝓐` with the cost `∑ a, w a * ((μ a - l a) ^ 2 / (2 * v a)) < D`. Then
there are a finite set `𝓢 ⊆ 𝓐` and `D' < D` such that, for every `ε > 0`, for all large `T` and for
all numbers of pulls `T * w a` with `w ∈ K`, the log-likelihood ratios between `μ` and the `l ∈ 𝓢`
are all at least `D' * T` with probability at most `ε`. The vector `g` of the normalized noises has
independent standard Gaussian coordinates. -/
theorem exists_finset_eventually_measureReal_forall_le_gaussianLLR_le (v : α → ℝ≥0) (μ : α → ℝ)
    {K 𝓐 : Set (α → ℝ)} (hK : IsCompact K) {D : ℝ}
    (h : ∀ w ∈ K, ∃ l ∈ 𝓐, ∑ a, w a * ((μ a - l a) ^ 2 / (2 * v a)) < D) :
    ∃ 𝓢 : Finset (α → ℝ), ↑𝓢 ⊆ 𝓐 ∧ ∃ D' < D, ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∀ w ∈ K,
      (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
        {g | ∀ l ∈ 𝓢, D' * T ≤
          gaussianLLR v μ l (fun a ↦ T * w a) fun a ↦ √(T * w a * v a) * g a} ≤ ε := by
  obtain ⟨𝓢, h𝓢, D₀, hD₀, h_lt⟩ := hK.exists_finset_forall_exists_lt_of_upperSemicontinuousOn
    (fun l _ ↦ (by fun_prop : Continuous fun w : α → ℝ ↦
      ∑ a, w a * ((μ a - l a) ^ 2 / (2 * v a))).upperSemicontinuous.upperSemicontinuousOn K) h
  obtain ⟨D', hD', hD'D⟩ := exists_between hD₀
  refine ⟨𝓢, h𝓢, D', hD'D, fun ε hε ↦ ?_⟩
  obtain ⟨C, E, hE, hC⟩ :=
    exists_measureReal_compl_le_forall_abs_gaussianLLR_sub_le v μ 𝓢.finite_toSet hε
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (by fun_prop : Continuous fun w : α → ℝ ↦ ‖fun a ↦ w a * v a‖).continuousOn
  -- for a large `T`, the noise is less than `(D' - D₀) T` on the event `E`
  filter_upwards [(Real.tendsto_sqrt_atTop.const_mul_atTop (sub_pos.2 hD')).eventually_gt_atTop
    (C * √B), eventually_gt_atTop 0] with T hT hT0 w hw
  refine (measureReal_mono fun g hg ↦ mem_compl fun hgE ↦ ?_).trans hE
  obtain ⟨l, hl, hlw⟩ := h_lt w hw
  have h_sqrt (a : α) : |√(T * w a * v a) - 0| ≤ √B * √T := by
    rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc, Real.sqrt_mul hT0.le, mul_comm]
    gcongr
    exact ((le_abs_self _).trans (norm_le_pi_norm (fun a ↦ w a * v a) a)).trans
      (hB (mem_image_of_mem _ hw))
  have h_diff := (le_abs_self _).trans
    (hC g hgE l hl (fun a ↦ T * w a) _ _ _ (by positivity) h_sqrt)
  have h_mean : gaussianLLR v μ l (fun a ↦ T * w a) (fun a ↦ 0 * g a) ≤ T * D₀ := by
    simp only [gaussianLLR_def, zero_mul, mul_zero, add_zero, mul_assoc T, ← Finset.mul_sum]
    gcongr
  have h_le : C * (√B * √T) < (D' - D₀) * T := by
    calc C * (√B * √T) = C * √B * √T := (mul_assoc _ _ _).symm
      _ < (D' - D₀) * √T * √T := by gcongr
      _ = (D' - D₀) * T := by rw [mul_assoc, Real.mul_self_sqrt hT0.le]
  linarith [hg l hl]

end Learning
