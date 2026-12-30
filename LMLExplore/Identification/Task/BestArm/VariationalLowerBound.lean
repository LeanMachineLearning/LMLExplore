/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Basic
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Identification.VariationalLowerBound
import LMLExplore.Identification.Task.AlternativesLimit
import LMLExplore.InformationTheory.KullbackLeibler.Gaussian
import LMLExplore.Probability.Distributions.Gaussian.Real

/-!
# The variational lower bound for Gaussian best arm identification

Let `A` be an algorithm for best arm identification with `K ≥ 2` Gaussian arms `𝒩(μ c, v c)` of
known variances `v c ≠ 0`, that is `δ`-correct when it stops, with `δ = exp (-b)`. This file
verifies for `A` the hypotheses of the variational lower bound of
`LMLExplore/Identification/VariationalLowerBound.lean`, for the event `E` that `A` stops and answers
the best arm `a` of `μ`. Two properties of `A` are needed.

* At a vector of means `λ` for which another arm is at least as good as `a`, `P_λ(E) ≤ δ`. This is
  `δ`-correctness if `λ` has a unique best arm; if several arms are tied for the best, `λ` is a
  limit of such vectors, and the bound extends to `λ`
  (`LMLExplore/Identification/Task/AlternativesLimit.lean`).
* On `E`, every arm `c` is pulled a number of times linear in `b`, up to a small probability:
  `P_μ(E, N_c(τ) < ρ b) ≤ exp (-b / 4)`, where the constant `ρ` depends on the gaps of `μ` and on
  the variances. Indeed, if the mean of `c` is moved to that of a well-chosen other arm, then `a` is
  not the unique best arm any more, and `E` has probability at most `exp (-b)`. This change of one
  mean, by `x`, cannot be detected with few pulls of `c`: by the Cauchy–Schwarz inequality, for the
  new vector `λ` of means, `P_μ(E, N_c(τ) ≤ r) ^ 2 ≤ exp (r x ^ 2 / v c) P_λ(E)`
  (`sq_measureReal_histOutputMeasure_pullCount'_le_of_gaussianReal` in
  `LMLExplore/Identification/ChangeOfMeasure.lean`).

The vectors with tied arms are those that matter in the lower bound: the closest alternatives to `μ`
are of this form.

## Main statements

* `exists_pos_forall_two_mul_mul_sq_sub_le`: one constant `ρ > 0` satisfies the condition
  `2 ρ (μ c - μ c') ^ 2 ≤ v c` of the next statements for all the vectors `μ` with `‖μ‖ ≤ r`.
* `IdentTask.IsDeltaCorrectOnStop.measureReal_histOutputMeasure_le_of_gaussianReal`: for Gaussian
  best arm identification, an algorithm `δ`-correct when it stops answers `a` with probability at
  most `δ` on every vector of means `l` with `l a ≤ l k` for some `k ≠ a`.
* `IdentTask.IsDeltaCorrectOnStop.measureReal_pullCount'_lt_le_of_gaussianReal`: for all arms `a`
  and `c`, the probability on `μ` of stopping with the answer `a` after fewer than `ρ b` pulls of
  `c` is at most `exp (-b / 4)`, if `δ = exp (-b)` with `b ≥ 0` and `2 ρ (μ c - μ c') ^ 2 ≤ v c` for
  every arm `c'`.
* `IdentTask.IsDeltaCorrectOnStop.ofReal_le_sum_mul_add_lintegral_exp_of_gaussianReal`: the
  variational lower bound: for `δ = exp (-b)` with `b ≥ 1`, a vector `μ` with unique best arm `a` on
  which `A` stops almost surely, `ρ` with `2 ρ (μ c - μ c') ^ 2 ≤ v c` for all arms `c` and `c'`,
  every vector `l` and every `m`,
  `b + (K / 2) log b - K (K + 2) - m`
  `  ≤ ∑ c, E_μ[N_c(τ)] ((μ c - l c) ^ 2 / (2 v c) + v c / (2 b))`
  `    + exp (-m) ∫ exp (b 𝟙_E + G_μ) dP_l`, with `G_μ` the estimation test
  `estimationTest ρ b μ`.

If `l a ≤ l k` for some `k ≠ a`, then `P_l(E) ≤ exp (-b)`, and the average of the last integral over
a law of `μ` with density at most `B` is bounded by
`lintegral_lintegral_exp_indicator_add_estimationTest_le`, for every such `l`.

## Implementation notes

The statements are adapted from `measureReal_lt_le`, `exists_abs_le_update_le` and
`ofReal_le_add_testIntegral` of
`EValuesResearch/Results/SecondOrderIdentification/VariationalBound.lean` and from
`setLIntegral_exp_neg_histLogLR_le` of `Lemmas.lean` in the same folder, in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms have variance one. There, the
probability that an arm is pulled few times is bounded through the second moment of the noise at the
stopping time, which gives a term of order `E_μ[τ] / b ^ 2`. The Cauchy–Schwarz inequality gives an
exponential bound that does not depend on the expected number of samples.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 67 and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Finset Real

open scoped ENNReal NNReal

namespace LMLExplore.Identification

/-- For variances `v c ≠ 0` and every `r`, some `ρ > 0` satisfies the condition
`2 ρ (μ c - μ c') ^ 2 ≤ v c` of the variational lower bound for all arms `c` and `c'`, at every
vector of means `μ` with `‖μ‖ ≤ r`. -/
lemma exists_pos_forall_two_mul_mul_sq_sub_le {α : Type*} [Fintype α] {v : α → ℝ≥0}
    (hv : ∀ c, v c ≠ 0) (r : ℝ) :
    ∃ ρ > 0, ∀ μ : α → ℝ, ‖μ‖ ≤ r → ∀ c c', 2 * ρ * (μ c - μ c') ^ 2 ≤ v c := by
  cases isEmpty_or_nonempty α
  · exact ⟨1, one_pos, fun μ _ c ↦ isEmptyElim c⟩
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min v
  have hvc₀ : (0 : ℝ) < v c₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv c₀))
  refine ⟨v c₀ / (2 * (2 * |r| + 1) ^ 2), by positivity, fun μ hμ c c' ↦ ?_⟩
  have h : |μ c - μ c'| ≤ 2 * |r| + 1 := by
    have h1 : |μ c| ≤ ‖μ‖ := norm_le_pi_norm μ c
    have h2 : |μ c'| ≤ ‖μ‖ := norm_le_pi_norm μ c'
    linarith [abs_sub (μ c) (μ c'), le_abs_self r]
  calc 2 * (v c₀ / (2 * (2 * |r| + 1) ^ 2)) * (μ c - μ c') ^ 2
  _ ≤ 2 * (v c₀ / (2 * (2 * |r| + 1) ^ 2)) * (2 * |r| + 1) ^ 2 := by
      rw [← sq_abs (μ c - μ c')]
      gcongr
  _ = (v c₀ : ℝ) := by field_simp
  _ ≤ v c := NNReal.coe_le_coe.2 (hc₀ c)

namespace IdentTask.IsDeltaCorrectOnStop

variable {α : Type*} {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {ν : (α → ℝ) → Kernel α ℝ} [∀ μ, IsMarkovKernel (ν μ)] {v : α → ℝ≥0} {A : IdentAlg Unit α ℝ α}
  {δ b ρ : ℝ} {a : α} {μ l : α → ℝ}

/-- **The probability of a wrong answer when several arms are tied for the best.** For best arm
identification with Gaussian arms `𝒩(μ c, v c)` of variances `v c ≠ 0`, let `l` be a vector of means
with `l a ≤ l k` for some arm `k ≠ a`. An algorithm that is `δ`-correct when it stops stops and
answers `a` with probability at most `δ` on `l`, also if `l` has several best arms, `a` among
them. -/
theorem measureReal_histOutputMeasure_le_of_gaussianReal [Finite α]
    (h : (baiTask ν id).IsDeltaCorrectOnStop A δ) (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c))
    (hv : ∀ c, v c ≠ 0) (hl : ∃ k ≠ a, l a ≤ l k) :
    (histOutputMeasure A (Environment.bandit (ν l))).real {p | p.1 ∈ A.stopSet ∧ p.2 = a}
      ≤ δ := by
  have hl' : l ∈ closure ((baiTask ν id).alt a) := by rwa [closure_alt_baiTask]
  have key := h.measureReal_histOutputMeasure_le_of_mem_closure_alt (ν₀ := ν 0)
    (g := fun μ c y ↦ ENNReal.ofReal (exp ((μ c - 0) * (y - (0 + μ c) / 2) / v c)))
    (fun μ _ ↦ measurable_from_prod_countable_right fun c ↦ by fun_prop)
    (fun μ _ c ↦ by
      rw [ν_baiTask, hν, hν, Pi.zero_apply, withDensity_ofReal_exp_gaussianReal 0 _ (hv c)])
    (fun c y ↦ (ENNReal.continuous_ofReal.comp
      (by fun_prop)).continuousWithinAt.lowerSemicontinuousWithinAt) hl'
  simpa only [ν_baiTask] using key

variable [DecidableEq α]

/-- **An answer after few pulls of an arm is unlikely** [EVR26, Note 67, proof of Theorem 8]. For
best arm identification with at least two Gaussian arms `𝒩(μ c, v c)` of variances `v c ≠ 0`, let
the algorithm `A` be `exp (-b)`-correct when it stops, with `b ≥ 0`. Let `c` be an arm and let `ρ`
be such that `2 ρ (μ c - μ c') ^ 2 ≤ v c` for every arm `c'`. For every arm `a`, the probability on
`μ` that `A` stops and answers `a` after fewer than `ρ b` pulls of `c` is at most `exp (-b / 4)`. -/
theorem measureReal_pullCount'_lt_le_of_gaussianReal [Finite α] [Nontrivial α]
    (h : (baiTask ν id).IsDeltaCorrectOnStop A (exp (-b)))
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hb : 0 ≤ b)
    (a : α) {c : α} (hρ : ∀ c', 2 * ρ * (μ c - μ c') ^ 2 ≤ v c) :
    (histOutputMeasure A (Environment.bandit (ν μ))).real
        {p ∈ {p | p.1 ∈ A.stopSet ∧ p.2 = a} | (pullCount' p.1.1 p.1.2 c : ℝ) < ρ * b} ≤
      exp (-b / 4) := by
  have hvc : (0 : ℝ) < v c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv c))
  -- moving the mean of `c` to that of another arm `k` makes `a` tie with another arm
  obtain ⟨k, hk⟩ : ∃ k, ∃ k' ≠ a, Function.update μ c (μ k) a ≤ Function.update μ c (μ k) k' := by
    by_cases hc : c = a
    · obtain ⟨k, hk⟩ := exists_ne a
      exact ⟨k, k, hk, by simp [hc, hk]⟩
    · exact ⟨a, c, hc, by simp [Ne.symm hc]⟩
  have hsq := sq_measureReal_histOutputMeasure_pullCount'_le_of_gaussianReal
    (κ := ν μ) (κ₀ := ν (Function.update μ c (μ k))) (fun c' hc' ↦ by simp [hν, hc']) (hv c)
    (hν μ c) (x := μ k) (by simp [hν]) (A.measurableSet_mem_stopSet_and_eq a) (fun p hp ↦ hp.1)
    (ρ * b)
  have hexp : (μ c - μ k) ^ 2 / v c * (ρ * b) ≤ b / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hvc two_pos]
    nlinarith [hρ k]
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun p hp ↦ ⟨hp.1, hp.2.le⟩)).trans
    (abs_le_of_sq_le_sq' (hsq.trans ?_) (exp_pos _).le).2
  calc _ ≤ exp (b / 2) * exp (-b) := by
        gcongr
        exact h.measureReal_histOutputMeasure_le_of_gaussianReal hν hv hk
  _ = exp (-b / 4) ^ 2 := by
      rw [← exp_add, ← exp_natCast_mul]
      push_cast
      ring_nf

/-- **The variational lower bound for Gaussian best arm identification** [EVR26, Note 67, proof of
Theorem 8]. For `K ≥ 2` Gaussian arms `𝒩(μ c, v c)` of variances `v c ≠ 0`, let the algorithm `A` be
`exp (-b)`-correct when it stops, with `b ≥ 1`, and stop almost surely on a vector of means `μ` with
unique best arm `a`. Let `ρ` be such that `2 ρ (μ c - μ c') ^ 2 ≤ v c` for all arms `c` and `c'`.
Then for every vector of means `l` and every real `m`, with `E` the event that `A` stops and
answers `a`, and `G_μ` the estimation test `estimationTest ρ b μ`,
`b + (K / 2) log b - K (K + 2) - m ≤`
`∑ c, E_μ[N_c(τ)] ((μ c - l c) ^ 2 / (2 v c) + v c / (2 b)) + exp (-m) ∫ exp (b 𝟙_E + G_μ) dP_l`.

If `l a ≤ l k` for some `k ≠ a`, the event `E` has probability at most `exp (-b)` on `l`
(`measureReal_histOutputMeasure_le_of_gaussianReal`). -/
theorem ofReal_le_sum_mul_add_lintegral_exp_of_gaussianReal [Fintype α] [Nontrivial α]
    (h : (baiTask ν id).IsDeltaCorrectOnStop A (exp (-b)))
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hb : 1 ≤ b)
    (hA : StopsAS A (Environment.bandit (ν μ))) (ha : ∀ c ≠ a, μ c < μ a)
    (hρ : ∀ c c', 2 * ρ * (μ c - μ c') ^ 2 ≤ v c) (l : α → ℝ) (m : ℝ) :
    ENNReal.ofReal (b + Fintype.card α * (log b / 2) -
        Fintype.card α * (Fintype.card α + 2) - m) ≤
      ∑ c, (∫⁻ ω, (pullCount IT.action c
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
          ∂(trajMeasure A.alg (Environment.bandit (ν μ)))) *
          (ENNReal.ofReal ((μ c - l c) ^ 2 / (2 * v c)) + ENNReal.ofReal (v c / (2 * b))) +
      ENNReal.ofReal (exp (-m)) * ∫⁻ p, ENNReal.ofReal (exp
          ({p | p.1 ∈ A.stopSet ∧ p.2 = a}.indicator (fun _ ↦ b) p + estimationTest ρ b μ p.1))
        ∂histOutputMeasure A (Environment.bandit (ν l)) := by
  have hP := h.one_sub_le_measureReal_histOutputMeasure (θ := μ) (by rw [M_baiTask]; exact ⟨a, ha⟩)
    ((correct_baiTask_eq_singleton_iff ν id).2 ha) (by simpa only [ν_baiTask])
  simp only [ν_baiTask] at hP
  have hkl (c : α) : klDiv (ν μ c) (ν l c) = ENNReal.ofReal ((μ c - l c) ^ 2 / (2 * v c)) := by
    rw [hν, hν, klDiv_gaussianReal_gaussianReal_same_var (hv c)]
  simp_rw [← hkl]
  exact ofReal_le_sum_mul_add_lintegral_exp_estimationTest
    (fun c ↦ by rw [hν]; exact hasSubgaussianMGF_sub_of_hasLaw_gaussianReal .id) hA hb
    (A.measurableSet_mem_stopSet_and_eq a) hP
    (fun c ↦ h.measureReal_pullCount'_lt_le_of_gaussianReal hν hv (zero_le_one.trans hb) a (hρ c))
    (ν l) m

end IdentTask.IsDeltaCorrectOnStop

end LMLExplore.Identification
