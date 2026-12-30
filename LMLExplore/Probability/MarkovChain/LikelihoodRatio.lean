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
* `ProbabilityTheory.exists_ne_zero_forall_pow_le_wordProb_markovChainLaw`: on a finite space, the
  probabilities of the first `n + 1` letters that are not `0` are at least `c ^ (n + 1)`, for some
  `c > 0`.
* `ProbabilityTheory.exists_finset_forall_wordProb_markovChainLaw_ne_zero`: on a finite space, a
  finite part of any family of Markov laws is enough to give a positive probability to the first
  letters of all the sequences for which some law of the family does.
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
  rw [← Finset.prod_fiberwise' (range n) (fun t ↦ (x t, x (t + 1))) fun p ↦ κ p.1 {p.2}]
  simp only [Finset.prod_const, visitCount_eq_count, Nat.count_eq_card_filter_range]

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

/-- **The probabilities of the words of a Markov law decrease at most exponentially**: for a Markov
law on a finite space, there is `c > 0` such that the probability of the first `n + 1` letters of
any sequence is `0` or at least `c ^ (n + 1)`. -/
lemma exists_ne_zero_forall_pow_le_wordProb_markovChainLaw [Finite α] (μ : Measure α)
    (κ : Kernel α α) [IsMarkovKernel κ] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ (n : ℕ) (x : ℕ → α),
      wordProb (markovChainLaw μ κ) (n + 1) x ≠ 0 →
        c ^ (n + 1) ≤ wordProb (markovChainLaw μ κ) (n + 1) x := by
  -- a positive lower bound of the positive masses
  have h : ∀ᶠ c in 𝓝[>] (0 : ℝ≥0∞), (∀ y, μ {y} ≠ 0 → c ≤ μ {y}) ∧
      ∀ p : α × α, κ p.1 {p.2} ≠ 0 → c ≤ κ p.1 {p.2} :=
    (eventually_all.2 fun y ↦ eventually_imp_distrib_left.2 fun hy ↦
      nhdsWithin_le_nhds (Iic_mem_nhds (pos_iff_ne_zero.2 hy))).and
    (eventually_all.2 fun p ↦ eventually_imp_distrib_left.2 fun hp ↦
      nhdsWithin_le_nhds (Iic_mem_nhds (pos_iff_ne_zero.2 hp)))
  obtain ⟨c, ⟨hμ, hκ⟩, hc⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨c, (Set.mem_Ioi.1 hc).ne', fun n x hx ↦ ?_⟩
  rw [wordProb_markovChainLaw_add_one] at hx ⊢
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx)
  calc c ^ (n + 1)
  _ = c * ∏ _t ∈ range n, c := by simp [pow_succ']
  _ ≤ _ := mul_le_mul' (hμ _ (left_ne_zero_of_mul hx))
    (Finset.prod_le_prod fun t ht ↦ hκ (x t, x (t + 1)) (h2 t ht))

/-- **Finitely many laws of a family of Markov laws charge all the sequences that the family
charges**: on a finite space, any family of Markov laws, with initial measures `μ i` and transition
kernels `κ i`, has a finite part `s` such that, for every sequence `x`, if some law of the family
gives a positive probability to all the first letters of `x`, then some law with `i ∈ s` does. -/
lemma exists_finset_forall_wordProb_markovChainLaw_ne_zero [Finite α] {ι : Type*}
    (μ : ι → Measure α) (κ : ι → Kernel α α) [∀ i, IsMarkovKernel (κ i)] :
    ∃ s : Finset ι, ∀ x : ℕ → α, (∃ i, ∀ n, wordProb (markovChainLaw (μ i) (κ i)) n x ≠ 0) →
      ∃ i ∈ s, ∀ n, wordProb (markovChainLaw (μ i) (κ i)) n x ≠ 0 := by
  classical
  simp only [forall_wordProb_markovChainLaw_ne_zero_iff]
  -- whether a law charges a sequence depends on the first letter and on the set of the transitions
  let Z := {z : α × Set (α × α) // ∃ i, μ i {z.1} ≠ 0 ∧ ∀ p ∈ z.2, κ i p.1 {p.2} ≠ 0}
  have := Fintype.ofFinite Z
  choose f hf using fun z : Z ↦ z.property
  refine ⟨Finset.univ.image f, fun x ⟨i, h0, h⟩ ↦ ?_⟩
  let z : Z := ⟨(x 0, Set.range fun t ↦ (x t, x (t + 1))), i, h0, Set.forall_mem_range.2 h⟩
  exact ⟨f z, Finset.mem_image_of_mem f (Finset.mem_univ z), (hf z).1,
    fun t ↦ (hf z).2 _ ⟨t, rfl⟩⟩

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
    have hcount : 0 < visitCount (fun k ↦ (x k, x (k + 1))) p n :=
      Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
    obtain ⟨t, -, rfl⟩ := visitCount_pos_iff.1 hcount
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
  rw [ENNReal.log_div, ENNReal.log_pos_real (hQ _) (wordProb_ne_top _ _ _),
    ENNReal.log_pos_real (hP _) (wordProb_ne_top _ _ _), ← EReal.coe_sub]
  rw [log_toReal_wordProb_markovChainLaw_add_one (hQ _) (measure_ne_top _ _),
    log_toReal_wordProb_markovChainLaw_add_one (hP _) (measure_ne_top _ _),
    ← EReal.coe_coe_eq_natCast, ← EReal.coe_div, EReal.coe_eq_coe_iff]
  simp only [mul_sub, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  ring

end ProbabilityTheory
