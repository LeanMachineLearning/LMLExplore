/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FeedbackMartingale
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LMLExplore.SequentialLearning.Bandit.Feedback
import LMLExplore.SequentialLearning.FiniteActions

/-!
# The noise of a run, as a vector indexed by the arms

LML's `Learning.noiseSum env O A Y a n` is the noise of the arm `a` in the first `n` rounds of a
run: the sum, over the rounds that play `a`, of the differences between the feedback and its
conditional mean. This file studies the vector `(noiseSum env O A Y a n)_a` for finitely many arms.

A linear combination of its coordinates is a sum over the rounds. Against a stochastic bandit `ν`,
the coordinate `a` is `S_a - N_a m_a`, where `S_a` is the sum of the feedbacks of `a`, `N_a` its
number of pulls and `m_a` the mean of `ν a`. If the laws of the arms are sub-Gaussian around their
means, the supremum norm of the vector satisfies a maximal inequality after any round `u`, on any
event that is known when the action of round `u` is chosen. As this event is arbitrary, the
inequality bounds a conditional probability given the past. It controls the noise of a run between
two times in the second-order analysis of identification [EVR26, Note 67].

## Main statements

* `Learning.sum_smul_noiseSum`: for finitely many arms, `∑ a, θ a • noiseSum env O A Y a n` is the
  sum over the rounds `k < n` of `θ (A k) • (Y k - env.means O A Y (A k) k)`.
* `Learning.meanSum_bandit`, `Learning.noiseSum_bandit`: against the stochastic bandit `ν`, the
  predictable part of the sum of the feedbacks of `a` is `N_a m_a`, and the noise of `a` is
  `S_a - N_a m_a`.
* `Learning.IsAlgEnvSeq.measure_inter_exists_le_norm_noiseSum_sub_le`: for `K` arms whose laws are
  `c`-sub-Gaussian around their means, under a finite measure, for `ε ≥ 0` and an event `F` known
  when the action of round `u` is chosen, the noise vectors `M n` satisfy
  `P(F ∩ {∃ n ≤ N, ε ≤ ‖M (u + n) - M u‖}) ≤ 2 K exp (-ε ^ 2 / (2 N c)) P(F)`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/Lemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms are Gaussian with variance one.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 1 and inequality (E) in the proof of Lemma 5.
-/

public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal

namespace Learning

/-! ### Linear combinations of the noises of the arms -/

section Sum

variable {Ω 𝓞 𝓐 𝓨 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} [NormedAddCommGroup 𝓨] [NormedSpace ℝ 𝓨]
  {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- For finitely many arms, a linear combination `∑ a, θ a • noiseSum env O A Y a n` of the noises
of the arms is the sum over the rounds `k < n` of the difference between the feedback and its
conditional mean, multiplied by the coefficient `θ (A k)` of the action of the round. -/
lemma sum_smul_noiseSum [Fintype 𝓐] (env : Environment 𝓞 𝓐 𝓨) (O : ℕ → Ω → 𝓞) (θ : 𝓐 → ℝ) (n : ℕ)
    (ω : Ω) :
    ∑ a, θ a • noiseSum env O A Y a n ω =
      ∑ k ∈ range n, θ (A k ω) • (Y k ω - env.means O A Y (A k ω) k ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [noiseSum_add_one, Pi.add_apply, smul_add, sum_add_distrib, ih, sum_range_succ]
    congr 1
    -- only the arm `A n ω` contributes to the round `n`
    rw [sum_eq_single_of_mem (A n ω) (mem_univ _) fun a _ ha ↦ by simp [ha.symm]]
    simp

variable [DecidableEq 𝓐] {ν : Kernel 𝓐 𝓨} [IsMarkovKernel ν]

/-- Against the stochastic bandit `ν`, the sum of the conditional means of the feedbacks of the
arm `a` in the first `n` rounds is its number of pulls times the mean of `ν a`. -/
lemma meanSum_bandit (O : ℕ → Ω → Unit) (a : 𝓐) (n : ℕ) (ω : Ω) :
    meanSum (Environment.bandit ν) O A Y a n ω = (pullCount A a n ω : ℝ) • ∫ y, y ∂(ν a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [meanSum_add_one, Pi.add_apply, ih, LMLExplore.cast_pullCount_add_one, add_smul]
    by_cases h : A n ω = a <;> simp [h]

/-- Against the stochastic bandit `ν`, the noise of the arm `a` in the first `n` rounds is the
difference between the sum of its feedbacks and its number of pulls times the mean of `ν a`. -/
lemma noiseSum_bandit (O : ℕ → Ω → Unit) (a : 𝓐) (n : ℕ) (ω : Ω) :
    noiseSum (Environment.bandit ν) O A Y a n ω =
      sumRewards A Y a n ω - (pullCount A a n ω : ℝ) • ∫ y, y ∂(ν a) := by
  rw [← noiseSum_add_meanSum (env := Environment.bandit ν) (O := O), meanSum_bandit,
    add_sub_cancel_right]

end Sum

/-! ### The maximal inequality -/

section Maximal

variable {Ω 𝓐 : Type*} {mΩ : MeasurableSpace Ω} {m𝓐 : MeasurableSpace 𝓐}
  [MeasurableSingletonClass 𝓐] [Fintype 𝓐] {P : Measure Ω} [IsFiniteMeasure P]
  {alg : Algorithm Unit 𝓐 ℝ} {ν : Kernel 𝓐 ℝ} [IsMarkovKernel ν]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → ℝ}

/-- **Maximal inequality for the noise vector of a bandit run, on an event of the past.** Along a
run of any algorithm against a stochastic bandit `ν` with `K` arms, let every arm law `ν a` be
`c`-sub-Gaussian around its mean, and let `F` be an event known when the action of round `u` is
chosen. Then, under a finite measure and for `ε ≥ 0`, the probability that `F` holds and that the
noise vector moves by at least `ε` in supremum norm between the round `u` and one of the `N`
following rounds is at most `2 K exp (-ε ^ 2 / (2 N c)) P(F)`. -/
theorem IsAlgEnvSeq.measure_inter_exists_le_norm_noiseSum_sub_le
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun y ↦ y - (ν a)[id]) c (ν a)) {u : ℕ} {F : Set Ω}
    (hF : MeasurableSet[h.filtrationAction u] F) {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    P (F ∩ {ω | ∃ n ≤ N, ε ≤ ‖fun a ↦ noiseSum (Environment.bandit ν) O A Y a (u + n) ω -
        noiseSum (Environment.bandit ν) O A Y a u ω‖}) ≤
      ENNReal.ofReal (2 * Fintype.card 𝓐 * Real.exp (-ε ^ 2 / (2 * N * c))) * P F := by
  classical
  set M : ℕ → Ω → 𝓐 → ℝ := fun n ω a ↦ noiseSum (Environment.bandit ν) O A Y a n ω
  set p : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * N * c))) * P F
  -- the event that `s` times the increment of the coordinate `a` reaches `ε`, for a sign `s`
  set G : ℝ → 𝓐 → Set Ω := fun s a ↦ F ∩ {ω | ∃ n ≤ N, ε ≤ s * (M (u + n) ω a - M u ω a)}
  have hG (s : ℝ) (a : 𝓐) (hs : HasSubgaussianMGF (fun y ↦ s * (y - (ν a)[id])) c (ν a)) :
      P (G s a) ≤ p := by
    have h_sum (n : ℕ) (ω : Ω) : s * (M (u + n) ω a - M u ω a) = ∑ k ∈ range n,
        (if A (u + k) ω = a then s else 0) * (Y (u + k) ω - (ν (A (u + k) ω))[id]) := by
      have hM (n : ℕ) := sum_smul_noiseSum (Environment.bandit ν) O (A := A) (Y := Y)
        (fun b ↦ if b = a then s else 0) n ω
      simp only [smul_eq_mul, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
        means_bandit] at hM
      rw [mul_sub, hM, hM, sum_range_add, add_sub_cancel_left]
      simp only [ite_mul, zero_mul]
    simp only [G, h_sum]
    refine h.measure_inter_exists_le_sum_le_of_hasSubgaussianMGF_bandit
      (f := fun b y ↦ (if b = a then s else 0) * (y - (ν b)[id]))
      (measurable_from_prod_countable_right fun b ↦ ?_) (fun b ↦ ?_) hF hε N
    · simp only [Function.uncurry_apply_pair]
      fun_prop
    rcases eq_or_ne b a with rfl | hb
    · simpa using hs
    · simpa [hb] using HasSubgaussianMGF.fun_zero.mono (zero_le (a := c))
  -- the norm of the increment is the largest absolute value of its coordinates
  have h_sub : F ∩ {ω | ∃ n ≤ N, ε ≤ ‖fun a ↦ M (u + n) ω a - M u ω a‖} ⊆
      ⋃ a, (G 1 a ∪ G (-1) a) := by
    rintro ω ⟨hω, n, hn, hεn⟩
    have : Nonempty 𝓐 := ⟨A 0 ω⟩
    obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ ‖M (u + n) ω a - M u ω a‖
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    rcases le_abs.1 (hεn.trans ((pi_norm_le_iff_of_nonempty _).2 ha)) with h | h
    · exact .inl ⟨hω, n, hn, by rwa [one_mul]⟩
    · exact .inr ⟨hω, n, hn, by rwa [neg_one_mul]⟩
  calc P (F ∩ {ω | ∃ n ≤ N, ε ≤ ‖fun a ↦ M (u + n) ω a - M u ω a‖})
      ≤ ∑ a, P (G 1 a ∪ G (-1) a) := (measure_mono h_sub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _a : 𝓐, (p + p) := sum_le_sum fun a _ ↦ (measure_union_le _ _).trans <| add_le_add
        (hG 1 a (by simpa using hν a))
        (hG (-1) a (by simpa only [neg_one_mul, Pi.neg_def] using (hν a).neg))
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← two_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        ring

end Maximal

end Learning
