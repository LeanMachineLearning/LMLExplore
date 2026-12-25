/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.MarkovChain.LimitLaw
public import LMLExplore.Probability.Process.WordProb
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Statlib.Divergence.KullbackLeibler.CondKL
import LMLExplore.InformationTheory.KullbackLeibler.CondKL

/-!
# The likelihood ratio of two Markov laws along a path

The probability of the first `n + 1` letters of a sequence `x` under the law of a Markov chain with
initial measure `μ` and transition kernel `κ` is `μ {x 0} * ∏ t < n, κ (x t) {x (t + 1)}`. On a
finite space, it depends on `x` through its first letter and the numbers of its transitions
`(x t, x (t + 1))`. The strong law for these numbers then gives the exponential growth of the
likelihood ratio of two Markov laws `Q` and `P`, with transition kernels `η` and `κ`: for `Q`-almost
every path `x` whose first letters all have a positive probability under `P`,
`(1 / n) log (Q (x 0, …, x (n - 1)) / P (x 0, …, x (n - 1)))` tends to the conditional relative
entropy `∑ y, π {y} * KL(η y ‖ κ y)`, for `π` the invariant law of `η` on the class in which the
path ends. The chain can have any initial measure, any closed classes and any period, and the null
set does not depend on `P`.

## Main statements

* `ProbabilityTheory.wordProb_markovChainLaw_add_one`,
  `ProbabilityTheory.wordProb_markovChainLaw_add_one_eq_prod_pow`: the probability of the first
  letters of a sequence, as a product over the times and over the transitions.
* `ProbabilityTheory.forall_wordProb_markovChainLaw_ne_zero_iff`: the sequences whose first letters
  all have a positive probability.
* `ProbabilityTheory.ae_tendsto_log_wordProb_div_wordProb_markovChainLaw`: the growth of the
  likelihood ratio.

## Implementation notes

The file is adapted from two files of `RemyDegenne/evalues_research` at commit `6db2ef6`: the
probability of the first letters from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/TransitionFrequency.lean`, and the growth of
the likelihood ratio from `EValuesResearch/Results/DependentNulls/MarkovLikelihood.lean`, where it
is a bound for the best law of a family of Markov laws.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62.
* [DZ] A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd edition, 1998,
  Section 3.1
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.Probability InformationTheory
open Finset (range)
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- A transition that occurs among the first `n` transitions of a sequence. -/
private lemma exists_eq_of_visitCount_ne_zero {α : Type*} {x : ℕ → α} {p : α × α} {n : ℕ}
    (h : visitCount (fun k ↦ (x k, x (k + 1))) p n ≠ 0) : ∃ t < n, (x t, x (t + 1)) = p := by
  classical
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_ne_zero] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by simpa using ht⟩

/-- The logarithm of a ratio of positive finite extended nonnegative reals. -/
private lemma log_div_eq_coe {a b : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) (hb : b ≠ 0) (hb' : b ≠ ∞) :
    ENNReal.log (a / b) = ((Real.log a.toReal - Real.log b.toReal : ℝ) : EReal) := by
  rw [ENNReal.log_pos_real (ENNReal.div_ne_zero.2 ⟨ha, hb'⟩) (ENNReal.div_ne_top ha' hb),
    ENNReal.toReal_div, Real.log_div (ENNReal.toReal_ne_zero.2 ⟨ha, ha'⟩)
      (ENNReal.toReal_ne_zero.2 ⟨hb, hb'⟩)]

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-! ### The probability of the first letters -/

/-- **The probability of the first letters under a Markov law**: the initial mass of the first
letter times the product of the transition probabilities. -/
lemma wordProb_markovChainLaw_add_one (μ : Measure α) (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ)
    (x : ℕ → α) :
    wordProb (markovChainLaw μ κ) (n + 1) x = μ {x 0} * ∏ t ∈ range n, κ (x t) {x (t + 1)} := by
  have h : (initSeg (n + 1) : (ℕ → α) → Fin (n + 1) → α) = fun x i ↦ x i.val := by
    ext x i
    rw [initSeg_apply]
  rw [wordProb_eq_map, h, Fin.prod_univ_eq_prod_range (fun t ↦ κ (x t) {x (t + 1)}) n |>.symm]
  exact markovChainLaw_map_prefix_apply_singleton (ν := μ) (κ := κ) n fun i ↦ x i.val

/-- The probability of the first `n + 1` letters of a sequence under a Markov law on a finite space
depends on the first letter and on the numbers of the transitions. -/
lemma wordProb_markovChainLaw_add_one_eq_prod_pow [Fintype α] (μ : Measure α) (κ : Kernel α α)
    [IsMarkovKernel κ] (n : ℕ) (x : ℕ → α) :
    wordProb (markovChainLaw μ κ) (n + 1) x =
      μ {x 0} * ∏ p : α × α, κ p.1 {p.2} ^ visitCount (fun k ↦ (x k, x (k + 1))) p n := by
  classical
  rw [wordProb_markovChainLaw_add_one]
  congr 1
  rw [← Finset.prod_fiberwise (range n) (fun t ↦ (x t, x (t + 1)))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun t ht ↦ by rw [← (Finset.mem_filter.1 ht).2]

/-- The log-likelihood of the first `n + 1` letters of a sequence under a Markov law on a finite
space is affine in the numbers of the transitions, if these letters have a positive probability. -/
lemma log_toReal_wordProb_markovChainLaw_add_one [Fintype α] {μ : Measure α} {κ : Kernel α α}
    [IsMarkovKernel κ] {n : ℕ} {x : ℕ → α}
    (h : wordProb (markovChainLaw μ κ) (n + 1) x ≠ 0) (hμ : μ {x 0} ≠ ∞) :
    Real.log (wordProb (markovChainLaw μ κ) (n + 1) x).toReal = Real.log (μ.real {x 0}) +
      ∑ p : α × α, visitCount (fun k ↦ (x k, x (k + 1))) p n * Real.log ((κ p.1).real {p.2}) := by
  rw [wordProb_markovChainLaw_add_one_eq_prod_pow] at h ⊢
  have h1 := left_ne_zero_of_mul h
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, Real.log_mul (ENNReal.toReal_ne_zero.2 ⟨h1, hμ⟩),
    Real.log_prod]
  · simp [measureReal_def]
  · exact fun p hp ↦ ENNReal.toReal_ne_zero.2 ⟨h2 p hp, by simp [ENNReal.pow_eq_top_iff]⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp ↦
      ENNReal.toReal_ne_zero.2 ⟨h2 p hp, by simp [ENNReal.pow_eq_top_iff]⟩

/-- The first letters of a sequence all have a positive probability under a Markov law if and only
if the first letter has a positive initial mass and all the transitions of the sequence have a
positive probability. -/
lemma forall_wordProb_markovChainLaw_ne_zero_iff {μ : Measure α} {κ : Kernel α α}
    [IsMarkovKernel κ] {x : ℕ → α} : (∀ n, wordProb (markovChainLaw μ κ) n x ≠ 0) ↔
      μ {x 0} ≠ 0 ∧ ∀ t, κ (x t) {x (t + 1)} ≠ 0 := by
  refine ⟨fun h ↦ ⟨?_, fun t ↦ ?_⟩, fun ⟨h0, h⟩ n ↦ ?_⟩
  · have h1 := h (0 + 1)
    rw [wordProb_markovChainLaw_add_one] at h1
    exact left_ne_zero_of_mul h1
  · have h1 := h (t + 1 + 1)
    rw [wordProb_markovChainLaw_add_one] at h1
    exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h1) t (Finset.self_mem_range_succ t)
  · have h1 : wordProb (markovChainLaw μ κ) (n + 1) x ≠ 0 := by
      rw [wordProb_markovChainLaw_add_one]
      exact mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun t _ ↦ h t)
    exact ne_bot_of_le_ne_bot h1 (antitone_wordProb _ x n.le_succ)

/-! ### The likelihood ratio along a path -/

variable [Finite α] (ν : Measure α) (η : Kernel α α) [IsMarkovKernel η]

/-- **The growth of the likelihood ratio of two Markov laws along a path.** Let `Q` be the law of a
Markov chain on a finite space, with any finite initial measure `ν` and transition kernel `η`.
Almost surely, for every Markov law `P` with transition kernel `κ` that gives a positive probability
to all the first letters of the path `x`, the logarithm of the ratio of the probabilities of the
first `n` letters under `Q` and `P`, divided by `n`, tends to the conditional relative entropy of
`η` with respect to `κ` for the invariant law `η.limitLaw x` of the class in which `x` ends. The
null set does not depend on `P`. -/
theorem ae_tendsto_log_wordProb_div_wordProb_markovChainLaw [IsFiniteMeasure ν] :
    ∀ᵐ x ∂markovChainLaw ν η, ∀ (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α α)
      [IsMarkovKernel κ], (∀ n, wordProb (markovChainLaw μ κ) n x ≠ 0) →
      Tendsto (fun n : ℕ ↦ ENNReal.log (wordProb (markovChainLaw ν η) n x /
        wordProb (markovChainLaw μ κ) n x) / (n : EReal)) atTop
          (𝓝 (condKL η κ (η.limitLaw x))) := by
  have := Fintype.ofFinite α
  filter_upwards [η.ae_tendsto_visitCount_transition_div_limitLaw ν,
    η.ae_isProbabilityMeasure_limitLaw ν, ae_forall_wordProb_ne_zero (markovChainLaw ν η)]
    with x hx _ hQ μ _ κ _ hP
  have hsupp (p : α × α) (hp : (η.limitLaw x ⊗ₘ η) {p} ≠ 0) : κ p.1 {p.2} ≠ 0 := by
    have hpos : 0 < (η.limitLaw x ⊗ₘ η).real {p} := ENNReal.toReal_pos hp (measure_ne_top _ _)
    obtain ⟨n, hn⟩ := ((hx p).eventually_const_lt hpos).exists
    obtain ⟨t, -, rfl⟩ := exists_eq_of_visitCount_ne_zero (n := n) (x := x) (p := p) fun h ↦ by
      simp [h] at hn
    exact (forall_wordProb_markovChainLaw_ne_zero_iff.1 hP).2 t
  rw [← ENNReal.ofReal_toReal (condKL_ne_top_of_forall_singleton hsupp),
    EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, toReal_condKL_eq_sum hsupp,
    ← tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun n : ℕ ↦ ((Real.log (ν.real {x 0}) - Real.log (μ.real {x 0})) / n +
      ∑ p : α × α, (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n *
        (Real.log ((η p.1).real {p.2}) - Real.log ((κ p.1).real {p.2}))) *
          ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop
      (𝓝 ((0 + ∑ p : α × α, (η.limitLaw x ⊗ₘ η).real {p} *
        (Real.log ((η p.1).real {p.2}) - Real.log ((κ p.1).real {p.2}))) * 1)) := by
    refine (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_finsetSum _ fun p _ ↦ (hx p).mul_const _))).mul ?_
    simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
  rw [zero_add, mul_one] at hlim
  refine (EReal.tendsto_coe.2 hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [log_div_eq_coe (hQ _) (wordProb_ne_top _ _ _) (hP _) (wordProb_ne_top _ _ _),
    log_toReal_wordProb_markovChainLaw_add_one (hQ _) (measure_ne_top _ _),
    log_toReal_wordProb_markovChainLaw_add_one (hP _) (measure_ne_top _ _),
    ← EReal.coe_coe_eq_natCast, ← EReal.coe_div, EReal.coe_eq_coe_iff]
  simp only [mul_sub, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  ring

end ProbabilityTheory
