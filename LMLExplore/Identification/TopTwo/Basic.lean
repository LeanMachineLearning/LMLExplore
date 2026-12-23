/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LMLExplore.Bandits.WeightAlgorithm
public import LMLExplore.Identification.GLR
public import LMLExplore.SequentialLearning.ActionDeviation

/-!
# Top Two sampling rules

A *Top Two* sampling rule [R16; JDBdHK22, Figure 1] chooses, at every round, a *leader* `B`, an
estimate of the best arm, and a *challenger* `C ≠ B`, and samples the leader with a fixed
probability `β ∈ [0, 1]` and the challenger otherwise. The leader and the challenger may be
randomized: given the history `h` of the first `n` rounds, the leader is `b` with probability
`ℓ b` and, given the leader `b`, the challenger is `i` with probability `c b i`, where `ℓ` and
each `c b` are probability vectors and `c b b = 0`. The arm `i` is then played with probability
`ψ i = β ℓ i + (1 - β) ∑ b, ℓ b c b i` [JDBdHK22, (14)], and the Top Two rule is the
weight-based algorithm (`Bandits.weightAlgorithm`) with these probabilities: only the law of the
arm played, not the leader and the challenger themselves, enters the runs.

The choices of [JDBdHK22, Figure 2] are instances:
* the *empirical best* leader `argmax μ̂` and the UCB leader `argmax U` are deterministic leaders
  maximizing an index, and the *transportation cost* challenger `argmin_{j ≠ B} W(B, j)` (TC) and
  its penalized version `argmin_{j ≠ B} W(B, j) + log N_j` (TCI) are deterministic challengers
  minimizing a cost (`TopTwoRule.ofIndexCost`);
* the *Thompson sampling* leader, the `argmax` of a sample from a posterior, and the re-sampling
  challenger are randomized, with the probabilities of Markov kernels (`TopTwoRule.ofKernel`); the
  Thompson sampling leader is `Bandits.perturbedLeaderKernel` of the posterior laws. With a
  transportation cost challenger (`TopTwoRule.ofKernelCost`), it is the rule T3C [SdHMKV20], studied
  for Gaussian arms in `LMLExplore/Identification/TopTwo/ThompsonSampling.lean`.

**Generic properties** [JDBdHK22, Section C.2]. Write `ψ_t` for the probabilities of round `t`,
`Ψ_a(n) = ∑ t < n, ψ_t a` for their cumulative version and `N_a(n)` for the number of pulls of the
arm `a` before round `n`. For every arm `a`, `|ψ a - β| ≤ max β (1 - β) (1 - ℓ a)`: if the leader
is `a` with high probability, `a` is played with probability close to `β` [JDBdHK22, Lemma 3]. For
an arm `i ≠ a`, `ψ i ≤ (1 - ℓ a) + (1 - β) ℓ a c a i`: if the leader is `a` with high probability,
`i` is played only when it is the challenger of `a` [JDBdHK22, Lemma 4]. The arm `b` most likely to
be the leader is played with probability at least `β / K`, and the arm most likely to be its
challenger with probability at least `(1 - β) / (K (K - 1))` [JDBdHK22, Lemma 6]. Along every run,
the pull counts concentrate around the cumulative probabilities,
`P(ε ≤ |N_a(n) - Ψ_a(n)|) ≤ 2 exp (-2 ε ^ 2 / n)`
(`Learning.IsAlgEnvSeq.measureReal_le_abs_pullCount_sub_sum_policy_le`, the concentration step of
[JDBdHK22, Lemma 5]), which turns these bounds on the probabilities into bounds on the empirical
proportions `N_a(n) / n`.

With the stopping rule of the generalized likelihood ratio test (`IdentTask.glrt`), a Top Two
sampling rule gives a fixed-confidence identification algorithm (`IdentTask.topTwo`), which is
`δ`-PAC on every task for thresholds that control the deviations of the evidence at the true
model, whatever the leader and the challenger, provided it stops almost surely and the sets of
correct answers are measurable (`IdentTask.isDeltaPAC_topTwo`). Its expected stopping time is
bounded in `LMLExplore/Identification/TopTwo/SampleComplexity.lean`.
`LMLExplore/Identification/TopTwo/Exploration.lean` proves that, on good events, every arm is pulled
often enough under a condition on the leader and the challenger, and that every arm is pulled
linearly often for a consistent leader (`LMLExplore/Identification/TopTwo/Leader.lean`), such as the
empirical best arm, with a transportation cost challenger, when `β ∈ (0, 1)` and the rewards are
dominated by an exponential family with pairwise distinct means.

## Main definitions

* `LMLExplore.Identification.topTwoWeights β ℓ c`: the probabilities
  `ψ i = β ℓ i + (1 - β) ∑ b, ℓ b c b i` of playing the arms for the leader probabilities `ℓ` and
  the challenger probabilities `c`.
* `LMLExplore.Identification.TopTwoRule α 𝓨`: the leader and challenger probabilities of a Top Two
  sampling rule, as functions of the history.
* `TopTwoRule.weights R β n h`: the probabilities of playing the arms after `n` rounds with
  history `h`.
* `TopTwoRule.toAlgorithm R β hβ`: the Top Two sampling rule with parameter `β`, as a weight-based
  algorithm.
* `TopTwoRule.ofKernel L C hC`: the rule whose leader and challenger have the laws of the Markov
  kernels `L` and `C`.
* `TopTwoRule.ofKernelCost L cost hcost`: the rule whose leader has the law of the Markov kernel `L`
  and whose challenger is the other arm of smallest cost `cost` from the leader.
* `TopTwoRule.ofIndexCost idx cost hidx hcost`: the rule whose leader is the arm of largest index
  `idx` and whose challenger is the other arm of smallest cost `cost` from the leader.
* `LMLExplore.Identification.IdentTask.topTwo`: the GLRT with a Top Two sampling rule.

## Main statements

* `topTwoWeights_mem_simplex`: the probabilities of playing the arms form a probability vector.
* `topTwoWeights_eq_add_sum_erase`: `ψ i = β ℓ i + (1 - β) ∑ b ≠ i, ℓ b c b i` [JDBdHK22, (14)].
* `abs_topTwoWeights_sub_le`: `|ψ a - β| ≤ max β (1 - β) (1 - ℓ a)`.
* `topTwoWeights_le_of_ne`: for `i ≠ a`, `ψ i ≤ (1 - ℓ a) + (1 - β) ℓ a c a i`.
* `mul_le_topTwoWeights`, `mul_mul_le_topTwoWeights`: `β ℓ i ≤ ψ i` and
  `(1 - β) ℓ b c b i ≤ ψ i` for every arm `b`.
* `div_card_le_topTwoWeights`, `div_card_mul_le_topTwoWeights`: the effective leader is played
  with probability at least `β / K` and the effective challenger with probability at least
  `(1 - β) / (K (K - 1))` [JDBdHK22, Lemma 6].
* `TopTwoRule.abs_sum_weights_sub_mul_le`: along every sequence of histories,
  `|Ψ_a(n) - n β| ≤ max β (1 - β) ∑ t < n, (1 - ℓ_t a)`.
* `TopTwoRule.measureReal_le_abs_pullCount_sub_mul_le`: along every run of a Top Two rule,
  `P(ε + max β (1 - β) ∑ t < n, (1 - ℓ_t a) ≤ |N_a(n) - n β|) ≤ 2 exp (-2 ε ^ 2 / n)`.
* `TopTwoRule.measureReal_le_pullCount_le`: along every run of a Top Two rule, for `i ≠ a`,
  `P(ε + ∑ t < n, ((1 - ℓ_t a) + (1 - β) ℓ_t a c_t a i) ≤ N_i(n)) ≤ 2 exp (-2 ε ^ 2 / n)`.
* `IdentTask.isDeltaPAC_topTwo`: the Top Two algorithm is `δ`-PAC on every task when the deviation
  events of the evidence at the true model have probability at most `δ`, it stops almost surely and
  the sets of correct answers are measurable.

## Implementation notes

The leader and the challenger are given by their probability vectors rather than by random
variables: the law of a run depends on the sampling rule only through the law of the arm played
given the history, which these vectors determine, and the bounds of [JDBdHK22] are stated with
these probabilities (`P|(n-1)[B_n = i]` and `P|(n-1)[C_n = i | B_n = j]` there). The rounds are
numbered from `0`, and the rule is a Top Two rule from the first round on: an initialization that
pulls every arm once, as in [JDBdHK22, Section 2], is a deterministic prefix that changes the
counts by at most `K`.

## References

* [R16] D. Russo, *Simple Bayesian algorithms for best arm identification*, COLT 2016;
  Operations Research 68 (2020).
* [JDBdHK22] M. Jourdan, R. Degenne, D. Baudry, R. de Heide and E. Kaufmann, *Top two algorithms
  revisited*, NeurIPS 2022. Figures, equations and lemmas in the numbering of arXiv:2206.05979v2.
* [SdHMKV20] X. Shang, R. de Heide, P. Ménard, E. Kaufmann and M. Valko, *Fixed-confidence
  guarantees for Bayesian best-arm identification*, AISTATS 2020. Sections in the numbering of
  arXiv:1910.10945v3.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real

open scoped ENNReal

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [Fintype α]

/-! ### The probabilities of a Top Two rule -/

section Weights

variable {β : ℝ} {ℓ : α → ℝ} {c : α → α → ℝ} {a i : α}

/-- The probabilities of playing the arms of a Top Two rule with parameter `β`, when the leader is
the arm `b` with probability `ℓ b` and, given the leader `b`, the challenger is the arm `i` with
probability `c b i`: the arm `i` is played with probability `β ℓ i + (1 - β) ∑ b, ℓ b c b i`. -/
noncomputable def topTwoWeights (β : ℝ) (ℓ : α → ℝ) (c : α → α → ℝ) (i : α) : ℝ :=
  β * ℓ i + (1 - β) * ∑ b, ℓ b * c b i

lemma topTwoWeights_def (β : ℝ) (ℓ : α → ℝ) (c : α → α → ℝ) (i : α) :
    topTwoWeights β ℓ c i = β * ℓ i + (1 - β) * ∑ b, ℓ b * c b i := (rfl)

/-- For `β ∈ [0, 1]` and probability vectors `ℓ` and `c b`, the probabilities of playing the arms
of a Top Two rule form a probability vector. -/
lemma topTwoWeights_mem_simplex (hβ : β ∈ Set.Icc 0 1) (hℓ : ℓ ∈ simplex α)
    (hc : ∀ b, c b ∈ simplex α) : topTwoWeights β ℓ c ∈ simplex α := by
  obtain ⟨hℓ0, hℓ1⟩ := mem_simplex_iff.1 hℓ
  refine mem_simplex_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hβ.1 (hℓ0 i)) (mul_nonneg (sub_nonneg.2 hβ.2)
      (sum_nonneg fun b _ ↦ mul_nonneg (hℓ0 b) ((mem_simplex_iff.1 (hc b)).1 i)))
  -- the probabilities of the challengers of each leader add up to `1`
  have hsum : ∑ i, ∑ b, ℓ b * c b i = 1 := by
    rw [sum_comm]
    simp_rw [← mul_sum, (mem_simplex_iff.1 (hc _)).2, mul_one]
    exact hℓ1
  simp_rw [topTwoWeights_def]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hℓ1, hsum]
  ring

/-- If the challenger of the leader `i` is never `i`, the arm `i` is played with probability
`β ℓ i + (1 - β) ∑ b ≠ i, ℓ b c b i` [JDBdHK22, (14)]. -/
lemma topTwoWeights_eq_add_sum_erase [DecidableEq α] (hii : c i i = 0) :
    topTwoWeights β ℓ c i = β * ℓ i + (1 - β) * ∑ b ∈ univ.erase i, ℓ b * c b i := by
  rw [topTwoWeights_def, sum_erase univ (by rw [hii, mul_zero])]

/-- The leader `a` is played with probability at least `β ℓ a`. -/
lemma mul_le_topTwoWeights (hβ : β ≤ 1) (hℓ : ∀ b, 0 ≤ ℓ b) (hc : ∀ b, 0 ≤ c b a) :
    β * ℓ a ≤ topTwoWeights β ℓ c a := by
  rw [topTwoWeights_def]
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.2 hβ) (sum_nonneg fun b _ ↦ mul_nonneg (hℓ b) (hc b)))

/-- The arm `i` is played with probability at least `(1 - β) ℓ b c b i`, when the leader is `b` and
`i` is its challenger. -/
lemma mul_mul_le_topTwoWeights {b : α} (hβ : β ∈ Set.Icc 0 1) (hℓ : ∀ b', 0 ≤ ℓ b')
    (hc : ∀ b', 0 ≤ c b' i) : (1 - β) * (ℓ b * c b i) ≤ topTwoWeights β ℓ c i := by
  rw [topTwoWeights_def]
  have h := single_le_sum (f := fun b' ↦ ℓ b' * c b' i)
    (fun b' _ ↦ mul_nonneg (hℓ b') (hc b')) (mem_univ b)
  nlinarith [hβ.1, hβ.2, hℓ i]

/-- The probability that the leader is not `a` and the challenger is `i` is at most the
probability `1 - ℓ a` that the leader is not `a`. -/
lemma sum_erase_mul_le_one_sub [DecidableEq α] (hℓ : ℓ ∈ simplex α) (hc : ∀ b, c b i ≤ 1) :
    ∑ b ∈ univ.erase a, ℓ b * c b i ≤ 1 - ℓ a := by
  obtain ⟨hℓ0, hℓ1⟩ := mem_simplex_iff.1 hℓ
  calc ∑ b ∈ univ.erase a, ℓ b * c b i
  _ ≤ ∑ b ∈ univ.erase a, ℓ b := sum_le_sum fun b _ ↦ mul_le_of_le_one_right (hℓ0 b) (hc b)
  _ = 1 - ℓ a := by rw [sum_erase_eq_sub (mem_univ a), hℓ1]

/-- **The probability of playing a likely leader** [JDBdHK22, Lemma 3]. If the challenger of the
leader `a` is never `a`, the arm `a` is played with probability `ψ a` such that
`|ψ a - β| ≤ max β (1 - β) (1 - ℓ a)`, where `1 - ℓ a` is the probability that the leader is not
`a`. -/
lemma abs_topTwoWeights_sub_le (hβ : β ∈ Set.Icc 0 1) (hℓ : ℓ ∈ simplex α)
    (hc : ∀ b, c b a ∈ Set.Icc 0 1) (haa : c a a = 0) :
    |topTwoWeights β ℓ c a - β| ≤ max β (1 - β) * (1 - ℓ a) := by
  classical
  set S := ∑ b ∈ univ.erase a, ℓ b * c b a
  have hS0 : 0 ≤ S := sum_nonneg fun b _ ↦ mul_nonneg ((mem_simplex_iff.1 hℓ).1 b) (hc b).1
  have hS1 : S ≤ 1 - ℓ a := sum_erase_mul_le_one_sub hℓ fun b ↦ (hc b).2
  have hmax₁ := le_max_left β (1 - β)
  have hmax₂ := le_max_right β (1 - β)
  rw [topTwoWeights_eq_add_sum_erase haa, abs_le]
  constructor <;> nlinarith [hβ.1, hβ.2]

/-- **The probability of playing an arm other than a likely leader** [JDBdHK22, Lemma 4]. For arms
`i ≠ a`, the arm `i` is played with probability at most `(1 - ℓ a) + (1 - β) ℓ a c a i`: either
the leader is not `a`, or it is `a` and `i` is its challenger. -/
lemma topTwoWeights_le_of_ne (hβ : β ∈ Set.Icc 0 1) (hℓ : ℓ ∈ simplex α) (hc : ∀ b, c b i ≤ 1)
    (hia : i ≠ a) : topTwoWeights β ℓ c i ≤ (1 - ℓ a) + (1 - β) * ℓ a * c a i := by
  classical
  obtain ⟨hℓ0, hℓ1⟩ := mem_simplex_iff.1 hℓ
  -- the leader is `i ≠ a` with probability at most `1 - ℓ a`
  have hi : ℓ i ≤ 1 - ℓ a := by
    rw [← hℓ1, ← sum_erase_eq_sub (mem_univ a)]
    exact single_le_sum (fun b _ ↦ hℓ0 b) (mem_erase.2 ⟨hia, mem_univ i⟩)
  have hS := sum_erase_mul_le_one_sub (a := a) hℓ hc
  rw [topTwoWeights_def, ← add_sum_erase univ _ (mem_univ a)]
  nlinarith [hβ.1, hβ.2]

/-- **The effective leader is played with probability at least `β / K`**, the bound of
[JDBdHK22, Lemma 6] for the effective leader: if the leader is the arm `a` with the largest
probability, then `a` is played with probability at least `β / K`, with `K` the number of arms. -/
lemma div_card_le_topTwoWeights (hβ : β ∈ Set.Icc 0 1) (hℓ : ℓ ∈ simplex α)
    (hc : ∀ b, 0 ≤ c b a) (ha : ∀ b, ℓ b ≤ ℓ a) : β / Fintype.card α ≤ topTwoWeights β ℓ c a := by
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hla := one_le_card_mul_of_mem_simplex hℓ ha
  refine le_trans ?_ (mul_le_topTwoWeights hβ.2 (mem_simplex_iff.1 hℓ).1 hc)
  rw [div_le_iff₀ hK]
  nlinarith [hβ.1]

/-- **The effective challenger is played with probability at least `(1 - β) / (K (K - 1))`**, the
bound of [JDBdHK22, Lemma 6] for the effective challenger: if the leader is the arm `b` with the
largest probability, its challenger is never `b`, and the challenger of `b` is the arm `j` with the
largest probability among the arms other than `b`, then `j` is played with probability at least
`(1 - β) / (K (K - 1))`, with `K` the number of arms. -/
lemma div_card_mul_le_topTwoWeights {b j : α} (hβ : β ∈ Set.Icc 0 1) (hℓ : ℓ ∈ simplex α)
    (hcb : c b ∈ simplex α) (hc : ∀ b', 0 ≤ c b' j) (hbb : c b b = 0) (hb : ∀ i, ℓ i ≤ ℓ b)
    (hj : ∀ i ≠ b, c b i ≤ c b j) :
    (1 - β) / (Fintype.card α * (Fintype.card α - 1)) ≤ topTwoWeights β ℓ c j := by
  classical
  have : Nonempty α := ⟨b⟩
  obtain ⟨hℓ0, -⟩ := mem_simplex_iff.1 hℓ
  have hlb := one_le_card_mul_of_mem_simplex hℓ hb
  -- the largest of the `K - 1` challenger probabilities of `b` is at least `1 / (K - 1)`
  have hcj := one_le_card_sub_one_mul_of_mem_simplex hcb hbb hj
  have hK1 : (0 : ℝ) < Fintype.card α - 1 := by
    by_contra hK
    nlinarith [hc b]
  have hK : (0 : ℝ) < Fintype.card α := by linarith
  refine le_trans ?_ (mul_mul_le_topTwoWeights (b := b) hβ hℓ0 hc)
  rw [div_le_iff₀ (mul_pos hK hK1)]
  have h1 : 1 ≤ (Fintype.card α * ℓ b) * ((Fintype.card α - 1) * c b j) := by nlinarith
  nlinarith [hβ.2]

end Weights

/-! ### Top Two rules -/

/-- The leader and challenger probabilities of a *Top Two sampling rule* [JDBdHK22, Figure 1] on
the arms `α` with observations in `𝓨`: after `n` rounds with history `h`, the leader is the arm `b`
with probability `leader n h b` and, given the leader `b`, the challenger is the arm `i ≠ b` with
probability `challenger n h b i`. -/
structure TopTwoRule (α 𝓨 : Type*) [Fintype α] [MeasurableSpace α] [MeasurableSpace 𝓨] where
  /-- The probability that the leader is the arm `b` after `n` rounds with history `h`. -/
  leader : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ
  /-- The probability that the challenger is the arm `i`, given the leader `b`, after `n` rounds
  with history `h`. -/
  challenger : (n : ℕ) → Hist Unit α 𝓨 n → α → α → ℝ
  /-- The leader probabilities are measurable functions of the history. -/
  measurable_leader : ∀ n b, Measurable fun h ↦ leader n h b
  /-- The challenger probabilities are measurable functions of the history. -/
  measurable_challenger : ∀ n b i, Measurable fun h ↦ challenger n h b i
  /-- The leader probabilities form a probability vector. -/
  leader_mem_simplex : ∀ n h, leader n h ∈ simplex α
  /-- Given each leader, the challenger probabilities form a probability vector. -/
  challenger_mem_simplex : ∀ n h b, challenger n h b ∈ simplex α
  /-- The challenger is not the leader. -/
  challenger_self : ∀ n h b, challenger n h b b = 0

namespace TopTwoRule

variable [MeasurableSpace α] [MeasurableSpace 𝓨] (R : TopTwoRule α 𝓨) (β : ℝ)

/-- The probabilities of playing the arms of the Top Two rule `R` with parameter `β` after `n`
rounds with history `h`. -/
noncomputable def weights (n : ℕ) (h : Hist Unit α 𝓨 n) : α → ℝ :=
  topTwoWeights β (R.leader n h) (R.challenger n h)

lemma weights_def (n : ℕ) (h : Hist Unit α 𝓨 n) :
    R.weights β n h = topTwoWeights β (R.leader n h) (R.challenger n h) := (rfl)

/-- The probability of playing an arm is a measurable function of the history. -/
lemma measurable_weights (n : ℕ) (i : α) : Measurable fun h ↦ R.weights β n h i := by
  simp_rw [weights_def, topTwoWeights_def]
  exact (measurable_const.mul (R.measurable_leader n i)).add (measurable_const.mul
    (Finset.measurable_sum _ fun b _ ↦
      (R.measurable_leader n b).mul (R.measurable_challenger n b i)))

lemma weights_mem_simplex {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (n : ℕ) (h : Hist Unit α 𝓨 n) :
    R.weights β n h ∈ simplex α :=
  topTwoWeights_mem_simplex hβ (R.leader_mem_simplex n h) (R.challenger_mem_simplex n h)

/-- **The cumulative probability of playing a likely leader** [JDBdHK22, Lemma 3]. Along any
sequence of histories `h t`, the cumulative probability `∑ t < n, ψ_t a` that a Top Two rule with
parameter `β ∈ [0, 1]` plays the arm `a` is within `max β (1 - β) ∑ t < n, (1 - ℓ_t a)` of `n β`,
where `ℓ_t a` is the probability that the leader of round `t` is `a`. -/
lemma abs_sum_weights_sub_mul_le {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (h : (t : ℕ) → Hist Unit α 𝓨 t)
    (a : α) (n : ℕ) :
    |∑ t ∈ range n, R.weights β t (h t) a - n * β| ≤
      max β (1 - β) * ∑ t ∈ range n, (1 - R.leader t (h t) a) := by
  have h_eq : ∑ t ∈ range n, R.weights β t (h t) a - n * β =
      ∑ t ∈ range n, (R.weights β t (h t) a - β) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [h_eq, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ ↦ ?_)
  rw [weights_def]
  exact abs_topTwoWeights_sub_le hβ (R.leader_mem_simplex t _)
    (fun b ↦ simplex_subset_Icc (R.challenger_mem_simplex t _ b) |>.imp (· a) (· a))
    (R.challenger_self t _ a)

/-- The *Top Two sampling rule* with leader and challenger probabilities `R` and parameter
`β ∈ [0, 1]` [JDBdHK22, Figure 1]: after `n` rounds with history `h`, it samples a leader and a
challenger, plays the leader with probability `β` and the challenger otherwise. It is the
weight-based algorithm with the probabilities `R.weights β n h` of the arms. -/
noncomputable def toAlgorithm {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : Algorithm Unit α 𝓨 :=
  Bandits.weightAlgorithm (fun n x ↦ R.weights β n x.1)
    (fun n i ↦ (R.measurable_weights β n i).comp measurable_fst)
    (fun n x ↦ R.weights_mem_simplex hβ n x.1)

variable {β} {hβ : β ∈ Set.Icc 0 1}

lemma toAlgorithm_def : R.toAlgorithm hβ = Bandits.weightAlgorithm (fun n x ↦ R.weights β n x.1)
    (fun n i ↦ (R.measurable_weights β n i).comp measurable_fst)
    (fun n x ↦ R.weights_mem_simplex hβ n x.1) := (rfl)

/-- The Top Two sampling rule plays the arm `i` after `n` rounds with history `h` with probability
`R.weights β n h i`. -/
@[simp]
lemma measureReal_policy_toAlgorithm_singleton [MeasurableSingletonClass α] (n : ℕ)
    (x : Hist Unit α 𝓨 n × Unit) (i : α) :
    ((R.toAlgorithm hβ).policy n x).real {i} = R.weights β n x.1 i := by
  rw [toAlgorithm_def, Bandits.weightAlgorithm_policy, Bandits.weightKernel_apply,
    measureReal_weightedMeasure_singleton_of_mem_simplex (R.weights_mem_simplex hβ n x.1)]

/-! ### The pull counts along a run -/

variable [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
  {env : Environment Unit α 𝓨}

/-- Along a run of a Top Two rule, the number of pulls `N_i(n)` of an arm before round `n`
deviates from the cumulative probability `Ψ_i(n) = ∑ t < n, ψ_t i` of playing it by at least `ε`
with probability at most `2 exp (-2 ε ^ 2 / n)`. -/
lemma measureReal_le_abs_pullCount_sub_sum_weights_le [DecidableEq α]
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P) (i : α) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(pullCount A i n ω : ℝ) -
        ∑ t ∈ range n, R.weights β t (history O A Y t ω) i|} ≤
      2 * exp (-2 * ε ^ 2 / n) := by
  have := nonempty_of_mem_simplex (R.leader_mem_simplex 0 default)
  simpa using h.measureReal_le_abs_pullCount_sub_sum_policy_le i n hε

/-- **The proportion of pulls of a likely leader** [JDBdHK22, Lemmas 3 and 5]. Along a run of a
Top Two rule with parameter `β ∈ [0, 1]` against any environment, write `ℓ_t a` for the
probability that the leader of round `t` is the arm `a` and `N_a(n)` for the number of pulls of `a`
before round `n`. Then for `ε ≥ 0`,
`P(ε + max β (1 - β) ∑ t < n, (1 - ℓ_t a) ≤ |N_a(n) - n β|) ≤ 2 exp (-2 ε ^ 2 / n)`: if the leader
is `a` at most rounds, the proportion of pulls of `a` is close to `β`. -/
theorem measureReal_le_abs_pullCount_sub_mul_le [DecidableEq α]
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P) (a : α) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε + max β (1 - β) * ∑ t ∈ range n, (1 - R.leader t (history O A Y t ω) a) ≤
        |(pullCount A a n ω : ℝ) - n * β|} ≤
      2 * exp (-2 * ε ^ 2 / n) := by
  refine le_trans (measureReal_mono fun ω hω ↦ ?_)
    (R.measureReal_le_abs_pullCount_sub_sum_weights_le h a n hε)
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hΨ := R.abs_sum_weights_sub_mul_le hβ (history O A Y · ω) a n
  have htri := abs_sub_le (pullCount A a n ω : ℝ)
    (∑ t ∈ range n, R.weights β t (history O A Y t ω) a) (n * β)
  linarith

/-- **The pulls of an arm other than a likely leader** [JDBdHK22, Lemmas 4 and 5]. Along a run of
a Top Two rule with parameter `β ∈ [0, 1]` against any environment, write `ℓ_t a` for the
probability that the leader of round `t` is the arm `a`, `c_t a i` for the probability that the
challenger of round `t` is the arm `i` given the leader `a`, and `N_i(n)` for the number of pulls
of `i` before round `n`. Then for `i ≠ a` and `ε ≥ 0`,
`P(ε + ∑ t < n, ((1 - ℓ_t a) + (1 - β) ℓ_t a c_t a i) ≤ N_i(n)) ≤ 2 exp (-2 ε ^ 2 / n)`: if the
leader is `a` at most rounds, the arm `i` is pulled only about as often as it is the challenger of
`a`. -/
theorem measureReal_le_pullCount_le [DecidableEq α]
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P) {a i : α} (hia : i ≠ a) (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P.real {ω | ε + ∑ t ∈ range n, ((1 - R.leader t (history O A Y t ω) a) +
          (1 - β) * R.leader t (history O A Y t ω) a * R.challenger t (history O A Y t ω) a i) ≤
        pullCount A i n ω} ≤
      2 * exp (-2 * ε ^ 2 / n) := by
  refine le_trans (measureReal_mono fun ω hω ↦ ?_)
    (R.measureReal_le_abs_pullCount_sub_sum_weights_le h i n hε)
  rw [Set.mem_ofPred_eq] at hω ⊢
  -- the cumulative probability of playing `i` is at most the sum of the bounds of each round
  have hΨ : ∑ t ∈ range n, R.weights β t (history O A Y t ω) i ≤
      ∑ t ∈ range n, ((1 - R.leader t (history O A Y t ω) a) +
        (1 - β) * R.leader t (history O A Y t ω) a * R.challenger t (history O A Y t ω) a i) :=
    sum_le_sum fun t _ ↦ topTwoWeights_le_of_ne hβ (R.leader_mem_simplex t _)
      (fun b ↦ (simplex_subset_Icc (R.challenger_mem_simplex t _ b)).2 i) hia
  exact le_trans (by linarith) (le_abs_self _)

end TopTwoRule

/-! ### Leaders and challengers -/

namespace TopTwoRule

section CostChallenger

variable [DecidableEq α] [Nontrivial α]

/-- The challenger of the leader `b` that minimizes a cost: the arm `j ≠ b` of smallest cost
`cost b j`, ties being broken by LML's `argmin`. -/
noncomputable def costChallenger (cost : α → α → ℝ≥0∞) (b : α) : α :=
  have : Nonempty {j // j ≠ b} := nonempty_subtype.2 (exists_ne b)
  (argmin fun j : {j // j ≠ b} ↦ cost b j).val

/-- The challenger that minimizes a cost is not the leader. -/
lemma costChallenger_ne (cost : α → α → ℝ≥0∞) (b : α) : costChallenger cost b ≠ b :=
  have : Nonempty {j // j ≠ b} := nonempty_subtype.2 (exists_ne b)
  (argmin fun j : {j // j ≠ b} ↦ cost b j).property

/-- The challenger that minimizes a cost has the smallest cost among the arms other than the
leader. -/
lemma cost_costChallenger_le (cost : α → α → ℝ≥0∞) {b j : α} (hj : j ≠ b) :
    cost b (costChallenger cost b) ≤ cost b j :=
  have : Nonempty {j // j ≠ b} := nonempty_subtype.2 (exists_ne b)
  isMinOn_univ_iff.1 (isMinOn_argmin fun j : {j // j ≠ b} ↦ cost b j) ⟨j, hj⟩

/-- The challenger that minimizes a cost is a measurable function of the costs. -/
@[fun_prop]
lemma measurable_costChallenger [MeasurableSpace α] {X : Type*} [MeasurableSpace X]
    {cost : X → α → α → ℝ≥0∞} {b : α} (hcost : ∀ j, Measurable fun x ↦ cost x b j) :
    Measurable fun x ↦ costChallenger (cost x) b :=
  have : Nonempty {j // j ≠ b} := nonempty_subtype.2 (exists_ne b)
  measurable_subtypeVal.comp (measurable_argmin.comp
    (Measurable.of_eval fun j : {j // j ≠ b} ↦ hcost j))

end CostChallenger

variable [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace 𝓨]

/-- The Top Two rule whose leader after `n` rounds with history `h` has the law `L n h` and whose
challenger, given the leader `b`, has the law `C n (h, b)`, for Markov kernels `L` and `C` such that
the challenger is never the leader. The Thompson sampling leader [JDBdHK22, Figure 2], the `argmax`
of a sample from a posterior, is the case `L n = Bandits.perturbedLeaderKernel` of the posterior
laws of the means. -/
noncomputable def ofKernel (L : (n : ℕ) → Kernel (Hist Unit α 𝓨 n) α) [∀ n, IsMarkovKernel (L n)]
    (C : (n : ℕ) → Kernel (Hist Unit α 𝓨 n × α) α) [∀ n, IsMarkovKernel (C n)]
    (hC : ∀ n h b, C n (h, b) {b} = 0) : TopTwoRule α 𝓨 where
  leader n h b := (L n h).real {b}
  challenger n h b i := (C n (h, b)).real {i}
  measurable_leader n b := by
    simp_rw [measureReal_def]
    exact ((L n).measurable_coe (measurableSet_singleton b)).ennreal_toReal
  measurable_challenger n b i := by
    simp_rw [measureReal_def]
    exact (((C n).measurable_coe (measurableSet_singleton i)).comp
      measurable_prodMk_right).ennreal_toReal
  leader_mem_simplex n h := mem_simplex_measureReal_singleton (L n h)
  challenger_mem_simplex n h b := mem_simplex_measureReal_singleton (C n (h, b))
  challenger_self n h b := by rw [measureReal_def, hC, ENNReal.toReal_zero]

variable {L : (n : ℕ) → Kernel (Hist Unit α 𝓨 n) α} [∀ n, IsMarkovKernel (L n)]
  {C : (n : ℕ) → Kernel (Hist Unit α 𝓨 n × α) α} [∀ n, IsMarkovKernel (C n)]
  {hC : ∀ n h b, C n (h, b) {b} = 0}

@[simp]
lemma leader_ofKernel (n : ℕ) (h : Hist Unit α 𝓨 n) (b : α) :
    (ofKernel L C hC).leader n h b = (L n h).real {b} := (rfl)

@[simp]
lemma challenger_ofKernel (n : ℕ) (h : Hist Unit α 𝓨 n) (b i : α) :
    (ofKernel L C hC).challenger n h b i = (C n (h, b)).real {i} := (rfl)

variable [DecidableEq α] [Nontrivial α]

/-- The Top Two rule whose leader after `n` rounds with history `h` has the law `L n h`, for a
Markov kernel `L n`, and whose challenger, given the leader `b`, is the arm `j ≠ b` of smallest cost
`cost n h b j` (`costChallenger`). The rule T3C [SdHMKV20, Section 3] is the case of a Thompson
sampling leader and of the empirical transportation costs. -/
noncomputable def ofKernelCost (L : (n : ℕ) → Kernel (Hist Unit α 𝓨 n) α)
    [∀ n, IsMarkovKernel (L n)]
    (cost : (n : ℕ) → Hist Unit α 𝓨 n → α → α → ℝ≥0∞)
    (hcost : ∀ n b j, Measurable fun h ↦ cost n h b j) : TopTwoRule α 𝓨 :=
  ofKernel L (fun n ↦ Kernel.deterministic (fun x ↦ costChallenger (cost n x.1) x.2)
      (measurable_from_prod_countable_left fun b ↦ measurable_costChallenger (hcost n b)))
    fun n h b ↦ by
      rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton b)]
      exact Set.indicator_of_notMem (costChallenger_ne (cost n h) b) _

variable {cost : (n : ℕ) → Hist Unit α 𝓨 n → α → α → ℝ≥0∞}
  {hcost : ∀ n b j, Measurable fun h ↦ cost n h b j}

@[simp]
lemma leader_ofKernelCost (n : ℕ) (h : Hist Unit α 𝓨 n) (b : α) :
    (ofKernelCost L cost hcost).leader n h b = (L n h).real {b} := (rfl)

@[simp]
lemma challenger_ofKernelCost (n : ℕ) (h : Hist Unit α 𝓨 n) (b : α) :
    (ofKernelCost L cost hcost).challenger n h b =
      Pi.single (costChallenger (cost n h) b) 1 := by
  ext i
  rw [ofKernelCost, challenger_ofKernel, Kernel.deterministic_apply, Measure.dirac_real_apply]
  simp [Set.indicator_apply, Pi.single_apply, eq_comm]

/-- The Top Two rule with deterministic leader and challenger whose leader after `n` rounds with
history `h` is the arm of largest index `idx n h`, ties being broken by LML's `argmax`, and whose
challenger, given the leader `b`, is the arm `j ≠ b` of smallest cost `cost n h b j`
(`costChallenger`). The empirical best leader is the index of the empirical means, and the
transportation cost challengers TC and TCI [JDBdHK22, Figure 2] are the costs `W(b, j)` and
`W(b, j) + log N_j`, for the empirical transportation costs `W(b, j)` from `b` to `j`. -/
noncomputable def ofIndexCost (idx : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ)
    (cost : (n : ℕ) → Hist Unit α 𝓨 n → α → α → ℝ≥0∞)
    (hidx : ∀ n b, Measurable fun h ↦ idx n h b)
    (hcost : ∀ n b j, Measurable fun h ↦ cost n h b j) : TopTwoRule α 𝓨 :=
  ofKernelCost (fun n ↦ Kernel.deterministic (fun h ↦ argmax (idx n h))
    (measurable_argmax.comp (Measurable.of_eval (hidx n)))) cost hcost

variable {idx : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ} {hidx : ∀ n b, Measurable fun h ↦ idx n h b}

lemma ofIndexCost_def : ofIndexCost idx cost hidx hcost =
    ofKernelCost (fun n ↦ Kernel.deterministic (fun h ↦ argmax (idx n h))
      (measurable_argmax.comp (Measurable.of_eval (hidx n)))) cost hcost := (rfl)

@[simp]
lemma leader_ofIndexCost (n : ℕ) (h : Hist Unit α 𝓨 n) :
    (ofIndexCost idx cost hidx hcost).leader n h = Pi.single (argmax (idx n h)) 1 := by
  ext b
  rw [ofIndexCost_def, leader_ofKernelCost, Kernel.deterministic_apply, Measure.dirac_real_apply]
  simp [Set.indicator_apply, Pi.single_apply, eq_comm]

@[simp]
lemma challenger_ofIndexCost (n : ℕ) (h : Hist Unit α 𝓨 n) (b : α) :
    (ofIndexCost idx cost hidx hcost).challenger n h b =
      Pi.single (costChallenger (cost n h) b) 1 := by
  rw [ofIndexCost_def, challenger_ofKernelCost]

end TopTwoRule

/-! ### The GLRT with a Top Two sampling rule -/

namespace IdentTask

variable {Θ ℐ : Type*} [MeasurableSpace α] [MeasurableSpace 𝓨] {mℐ : MeasurableSpace ℐ}
  (task : IdentTask α Θ ℐ 𝓨) (Z : (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞) (R : TopTwoRule α 𝓨)
  {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (thr : (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
  (rec : (n : ℕ) → Hist Unit α 𝓨 n → ℐ) (hrec : ∀ n, Measurable (rec n))
  (hstop : ∀ n, MeasurableSet {h | thr n h < task.glr Z n h (rec n h)})

/-- The *Top Two algorithm* [JDBdHK22, Section 2]: the GLRT of the task with statistic `Z`,
thresholds `thr` and recommendation rule `rec`, and the Top Two sampling rule of `R` with
parameter `β`. After `n` rounds with history `h`, it stops if `thr n h < GLR_n(h, ¬rec n h)` and
then answers `rec n h`. -/
noncomputable def topTwo : IdentAlg Unit α 𝓨 ℐ :=
  task.glrt Z (R.toAlgorithm hβ) thr rec hrec hstop

lemma topTwo_def :
    task.topTwo Z R hβ thr rec hrec hstop = task.glrt Z (R.toAlgorithm hβ) thr rec hrec hstop :=
  (rfl)

/-- The sampling rule of the Top Two algorithm is the Top Two sampling rule. -/
@[simp]
lemma alg_topTwo : (task.topTwo Z R hβ thr rec hrec hstop).alg = R.toAlgorithm hβ := by
  rw [topTwo_def, alg_glrt]

/-- The Top Two algorithm stops after the history `h` of the first `n` rounds iff the GLR statistic
of the recommended answer exceeds the threshold. -/
@[simp]
lemma mem_stopSet_topTwo {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (task.topTwo Z R hβ thr rec hrec hstop).stopSet ↔
      thr h.1 h.2 < task.glr Z h.1 h.2 (rec h.1 h.2) := by
  rw [topTwo_def, mem_stopSet_glrt]

/-- The Top Two algorithm answers the recommended answer. -/
@[simp]
lemma output_topTwo (h : Σ n, Hist Unit α 𝓨 n) :
    (task.topTwo Z R hβ thr rec hrec hstop).output h = Measure.dirac (rec h.1 h.2) := by
  rw [topTwo_def, output_glrt]

/-- **The Top Two algorithm is `δ`-PAC** on every task, whatever the leader and the challenger: if
on every admissible model `θ` the set of correct answers is measurable, the deviation event
`∃ n, thr n hₙ < Z n hₙ θ` has probability at most `δ` under the Top Two sampling rule and the
Top Two algorithm stops almost surely, then it is `δ`-PAC on the task. -/
theorem isDeltaPAC_topTwo {δ : ℝ} (hc : ∀ θ ∈ task.M, MeasurableSet (task.correct θ))
    (hdev : ∀ θ ∈ task.M, (trajMeasure (R.toAlgorithm hβ) (Environment.bandit (task.ν θ))).real
      {ω | ∃ n, thr n (history IT.obs IT.action IT.feedback n ω) <
        Z n (history IT.obs IT.action IT.feedback n ω) θ} ≤ δ)
    (h_stops : ∀ θ ∈ task.M,
      StopsAS (task.topTwo Z R hβ thr rec hrec hstop) (Environment.bandit (task.ν θ))) :
    task.IsDeltaPAC (task.topTwo Z R hβ thr rec hrec hstop) δ := by
  rw [topTwo_def] at h_stops ⊢
  exact task.isDeltaPAC_glrt Z (R.toAlgorithm hβ) thr rec hrec hstop hc hdev h_stops

end IdentTask

end LMLExplore.Identification
