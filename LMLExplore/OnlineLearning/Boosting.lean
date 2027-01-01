/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.ExpertsBetting
public import LMLExplore.OnlineLearning.ExponentialWeights
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.UniformOn
import LMLExplore.InformationTheory.KullbackLeibler.Cond
import LMLExplore.OnlineLearning.Simplex
import LMLExplore.Optimization.MatrixGame

/-!
# Boosting as a game

A labelled sample consists of the examples `z i : X` with the labels `y i = ±1`, for `i` in a
finite type `ι` with `m` elements, and the **margin** of a score `f : X → ℝ` on the example `i` is
`y i * f (z i)` (`sampleMargin`). It is positive exactly when the sign of the score is the label.
Boosting combines hypotheses `h b : X → ℝ`, `b : β`, each of which may be barely better than
chance, into a vote whose margins are all positive. Following [Ora, Section 15.4], this is the
matrix game whose row player chooses an example, whose column player chooses a hypothesis, and
whose payoff is the margin.

* **Weak learnability** with edge `γ` (`IsWeaklyLearnable`) says that for every distribution `q` on
  the examples, some hypothesis has mean margin at least `γ` under `q`. For finitely many
  hypotheses, this holds if and only if some weighted majority vote `∑ b, p b • h b` has margin at
  least `γ` on every example (`isWeaklyLearnable_iff_exists_forall_le_sampleMargin`).
* **The boosting algorithm** [Ora, Algorithm 15.5] finds such a vote by online learning. At round
  `t`, an online learner `A` on the simplex of the examples plays the weights
  `q t = A.boostingWeights c z y W t`, a weak learner `W` returns the hypothesis `W t (q t)`, and
  `A` receives the margins of this hypothesis as its losses. The vote `A.boostingVote c z y W n` is
  the average of the first `n` hypotheses. If the hypotheses have mean margin at least `γ` under
  the weights, then the mean margin of the vote under a distribution `u` is at least `γ - R / n`,
  with `R` the regret of `A` against `u`.

The number of hypotheses, which may be infinite, plays no role in the algorithm: the number of
rounds only depends on `γ` and on the regret of the learner on the `m` examples.

## Main definitions

* `LMLExplore.OnlineLearning.sampleMargin z y f`: the margins of the score `f` on the sample.
* `LMLExplore.OnlineLearning.IsWeaklyLearnable z y h γ`: weak learnability with edge `γ`.
* `LMLExplore.OnlineLearning.OnlineLearner.boostingWeights`,
  `LMLExplore.OnlineLearning.OnlineLearner.boostingVote`: the weights of the examples and the vote
  of the boosting algorithm, for an online learner on the simplex and a weak learner.

## Main statements

* `isWeaklyLearnable_iff_exists_forall_le_sampleMargin`: weak learnability with edge `γ` by
  finitely many hypotheses is the existence of a majority vote with margin at least `γ`.
* `IsWeaklyLearnable.exists_weakLearner`: weak learnability gives a weak learner for the algorithm.
* `OnlineLearner.boostingWeights_eq_run`, `OnlineLearner.eq_boostingWeights_of_forall_lt`,
  `OnlineLearner.boostingWeights_unique`: the weights of boosting are the unique plays of the
  learner on the margins of the hypotheses returned for them, also on a finite horizon.
* `OnlineLearner.sub_div_le_dotProduct_sampleMargin_boostingVote`: the margins of the vote of
  boosting through the regret, and `OnlineLearner.sampleMargin_boostingVote_pos`: the vote
  classifies an example correctly once the regret against it is less than `n γ`.
* `OnlineLearner.sub_sqrt_le_sampleMargin_boostingVote_exponentialWeights`: with exponentiated
  gradient, all margins are at least `γ - √(2 log m / n)`, and they are positive for
  `n > 2 log m / γ ^ 2` (`OnlineLearner.sampleMargin_boostingVote_exponentialWeights_pos`).
* `OnlineLearner.measureReal_sampleMargin_boostingVote_bettingWeights_nonpos_le`: with the
  parameter-free experts of `bettingWeights` and the prior `μ`, the misclassified examples have
  prior mass at most `exp (1 - γ ^ 2 n / 20)`. For the uniform prior, this bounds the fraction of
  mistakes (`OnlineLearner.card_sampleMargin_boostingVote_bettingWeights_nonpos_div_le`), which is
  zero for `n > 20 (log m + 1) / γ ^ 2`
  (`OnlineLearner.sampleMargin_boostingVote_bettingWeights_pos`).

## Implementation notes

[Ora] states the game with the misclassification losses `1{h (z i) ≠ y i}` and asks for a weighted
error of at most `1 / 2 - γ'`. For labels and predictions `±1`, the mean margin is one minus twice
the weighted error (`dotProduct_sampleMargin_eq_one_sub_two_mul`), so this is an edge `γ = 2 γ'`
here. Margins also make sense for real-valued hypotheses, and the theorems only ask for margins in
`[-1, 1]` where a learner needs bounded losses.

The learners of the two instances are tuned to the horizon `n`. An example with margin `0`, on which
the vote is undecided, counts as misclassified.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Section 15.4.
* Y. Freund and R. E. Schapire, *Game theory, on-line prediction and boosting*, COLT 1996.
-/

public section

open Finset InformationTheory Matrix MeasureTheory ProbabilityTheory Real

namespace LMLExplore.OnlineLearning

variable {ι X β : Type*} {z : ι → X} {y : ι → ℝ}

section Margin

/-- The **margins** `i ↦ y i * f (z i)` of a score `f : X → ℝ` on the sample of the examples `z i`
with the labels `y i`. For labels `±1`, the margin of an example is positive exactly when the sign
of the score is its label (`sampleMargin_pos_iff`). -/
def sampleMargin (z : ι → X) (y : ι → ℝ) (f : X → ℝ) : ι → ℝ := fun i ↦ y i * f (z i)

@[simp]
lemma sampleMargin_apply (z : ι → X) (y : ι → ℝ) (f : X → ℝ) (i : ι) :
    sampleMargin z y f i = y i * f (z i) := (rfl)

/-- The margins are homogeneous in the score. -/
lemma sampleMargin_smul (z : ι → X) (y : ι → ℝ) (r : ℝ) (f : X → ℝ) :
    sampleMargin z y (r • f) = r • sampleMargin z y f := by
  ext i
  simp [mul_left_comm]

/-- The margins are additive in the score. -/
lemma sampleMargin_sum {κ : Type*} (z : ι → X) (y : ι → ℝ) (s : Finset κ) (f : κ → X → ℝ) :
    sampleMargin z y (∑ k ∈ s, f k) = ∑ k ∈ s, sampleMargin z y (f k) := by
  ext i
  simp [mul_sum]

/-- For a label `y i = ±1`, the margin of the example `i` is positive if and only if the sign of
the score is the label. -/
lemma sampleMargin_pos_iff {i : ι} (hy : y i = 1 ∨ y i = -1) (f : X → ℝ) :
    0 < sampleMargin z y f i ↔ Real.sign (f (z i)) = y i := by
  rcases lt_trichotomy (f (z i)) 0 with h | h | h <;> rcases hy with hy | hy <;>
    norm_num [hy, h, Real.sign_of_neg, Real.sign_of_pos, not_lt.2 h.le]

variable [Fintype ι]

/-- **The edge through the weighted error.** For labels and predictions `±1` and a distribution
`q` on the sample, the mean margin `q ⬝ᵥ sampleMargin z y h` of a hypothesis `h` is `1 - 2 ε`, with
`ε` its weighted error `∑ i, q i 1{h (z i) ≠ y i}`. An edge of at least `γ` is therefore a weighted
error of at most `1 / 2 - γ / 2`. -/
lemma dotProduct_sampleMargin_eq_one_sub_two_mul {q : ι → ℝ} (hq : q ∈ simplex ι)
    (hy : ∀ i, y i = 1 ∨ y i = -1) {h : X → ℝ} (hh : ∀ i, h (z i) = 1 ∨ h (z i) = -1) :
    q ⬝ᵥ sampleMargin z y h = 1 - 2 * ∑ i, q i * (if h (z i) = y i then 0 else 1) := by
  nth_rw 1 [← (mem_simplex_iff.1 hq).2]
  rw [mul_sum, ← sum_sub_distrib, dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases hy i with hy | hy <;> rcases hh i with hh | hh <;> norm_num [hy, hh] <;> ring

end Margin

section WeaklyLearnable

variable [Fintype ι] {h : β → X → ℝ} {γ : ℝ}

/-- The labelled sample `(z, y)` is **weakly learnable** by the hypotheses `h b` with **edge** `γ`
if for every distribution `q` on the sample, some hypothesis has mean margin at least `γ`. For
labels and predictions `±1`, this means a weighted error of at most `1 / 2 - γ / 2`
(`dotProduct_sampleMargin_eq_one_sub_two_mul`). -/
def IsWeaklyLearnable (z : ι → X) (y : ι → ℝ) (h : β → X → ℝ) (γ : ℝ) : Prop :=
  ∀ q ∈ simplex ι, ∃ b, γ ≤ q ⬝ᵥ sampleMargin z y (h b)

lemma isWeaklyLearnable_iff :
    IsWeaklyLearnable z y h γ ↔ ∀ q ∈ simplex ι, ∃ b, γ ≤ q ⬝ᵥ sampleMargin z y (h b) := Iff.rfl

/-- A weakly learnable sample is weakly learnable with every smaller edge. -/
lemma IsWeaklyLearnable.mono {γ' : ℝ} (hγ : IsWeaklyLearnable z y h γ) (hle : γ' ≤ γ) :
    IsWeaklyLearnable z y h γ' := fun q hq ↦ (hγ q hq).imp fun _ hb ↦ hle.trans hb

/-- A sample that is weakly learnable with edge `γ` has a **weak learner**: a map `W` that returns
for every distribution `q` on the sample one of the hypotheses `h b`, with mean margin at least `γ`
under `q`. The constant sequence `fun _ ↦ W` is a weak learner for the boosting algorithm
(`OnlineLearner.boostingVote`). -/
lemma IsWeaklyLearnable.exists_weakLearner (hγ : IsWeaklyLearnable z y h γ) :
    ∃ W : (ι → ℝ) → X → ℝ, ∀ q ∈ simplex ι,
      W q ∈ Set.range h ∧ γ ≤ q ⬝ᵥ sampleMargin z y (W q) := by
  have hex (q : ι → ℝ) (hq : q ∈ simplex ι) :
      ∃ f ∈ Set.range h, γ ≤ q ⬝ᵥ sampleMargin z y f := Set.exists_range_iff.2 (hγ q hq)
  choose! W hW using hex
  exact ⟨W, hW⟩

/-- **Weak learnability is the existence of a majority vote with a margin** [Ora, Section 15.4].
For finitely many hypotheses `h b`, at least one, and a finite sample, every distribution on the
sample gives some hypothesis a mean margin of at least `γ` if and only if some weighted majority
vote `∑ b, p b • h b`, with `p` in the simplex, has margin at least `γ` on every example. -/
theorem isWeaklyLearnable_iff_exists_forall_le_sampleMargin [Fintype β] [Nonempty β] :
    IsWeaklyLearnable z y h γ ↔
      ∃ p ∈ simplex β, ∀ i, γ ≤ sampleMargin z y (∑ b, p b • h b) i := by
  -- the game with payoff the margin of the hypothesis `b` on the example `i`
  set A : Matrix ι β ℝ := Matrix.of fun i b ↦ sampleMargin z y (h b) i
  have hcol (q : ι → ℝ) (b : β) : (q ᵥ* A) b = q ⬝ᵥ sampleMargin z y (h b) := rfl
  have hrow (p : β → ℝ) : A *ᵥ p = sampleMargin z y (∑ b, p b • h b) := by
    ext i
    simp [A, mulVec, dotProduct, mul_sum, mul_comm, mul_left_comm]
  simp_rw [← hrow]
  refine ⟨fun hγ ↦ A.exists_mem_simplex_forall_le_mulVec fun q hq ↦ ?_, ?_⟩
  · simpa only [hcol] using hγ q hq
  · rintro ⟨p, hp, hpγ⟩ q hq
    -- the best hypothesis for `q` does at least as well as the vote
    obtain ⟨b, hb⟩ := Finite.exists_max (q ᵥ* A)
    refine ⟨b, (le_dotProduct_of_mem_simplex hq hpγ).trans ?_⟩
    rw [dotProduct_mulVec, dotProduct_comm, ← hcol]
    exact dotProduct_le_of_mem_simplex hp hb

end WeaklyLearnable

namespace OnlineLearner

variable {C : Type*}

section Vote

variable (A : OnlineLearner C (ι → ℝ) (ι → ℝ)) (c : ℕ → C) (z : ι → X) (y : ι → ℝ)
  (W : ℕ → (ι → ℝ) → X → ℝ)

/-- **The weights of the examples in boosting** [Ora, Algorithm 15.5]: the plays of the learner `A`
when its loss vector at round `t` is the vector of the margins of the hypothesis `W t q` that the
weak learner `W` returns for the play `q` of this round. -/
def boostingWeights : ℕ → ι → ℝ :=
  A.run c (A.closedLoopFeedback c fun t q ↦ sampleMargin z y (W t q))

/-- The weights of boosting are the plays of `A` on the margins of the hypotheses returned for
these weights. -/
lemma boostingWeights_eq_run :
    A.boostingWeights c z y W =
      A.run c fun t ↦ sampleMargin z y (W t (A.boostingWeights c z y W t)) :=
  congrArg (A.run c) (funext (A.closedLoopFeedback_eq c _))

variable {c z y W} in
/-- **Uniqueness of the weights of boosting on a finite horizon.** Weights `q t` that are, at each
round `t < n`, the play of `A` on the margins of the hypotheses returned for these weights agree
with the weights of boosting on the rounds `t < n`. -/
lemma eq_boostingWeights_of_forall_lt {q : ℕ → ι → ℝ} {n : ℕ}
    (hq : ∀ t < n, q t = A.run c (fun s ↦ sampleMargin z y (W s (q s))) t) {t : ℕ} (ht : t < n) :
    q t = A.boostingWeights c z y W t := by
  rw [hq t ht, boostingWeights]
  refine A.run_congr_feedback c fun s hs ↦ ?_
  exact A.eq_closedLoopFeedback_of_forall_lt (φ := fun t q ↦ sampleMargin z y (W t q))
    (fun r hr ↦ by rw [← hq r hr]) (hs.trans ht)

variable {c z y W} in
/-- **Uniqueness of the weights of boosting.** The weights of boosting are the unique sequence `q`
of plays of `A` on the margins of the hypotheses returned for `q`. -/
lemma boostingWeights_unique {q : ℕ → ι → ℝ}
    (hq : ∀ t, q t = A.run c (fun s ↦ sampleMargin z y (W s (q s))) t) :
    q = A.boostingWeights c z y W :=
  funext fun t ↦ A.eq_boostingWeights_of_forall_lt (n := t + 1) (fun s _ ↦ hq s) t.lt_succ_self

/-- **The vote of boosting** [Ora, Algorithm 15.5]: the average
`n⁻¹ • ∑ t < n, W t (boostingWeights t)` of the hypotheses returned in the first `n` rounds. -/
noncomputable def boostingVote (n : ℕ) : X → ℝ :=
  (n : ℝ)⁻¹ • ∑ t ∈ range n, W t (A.boostingWeights c z y W t)

lemma boostingVote_def (n : ℕ) :
    A.boostingVote c z y W n = (n : ℝ)⁻¹ • ∑ t ∈ range n, W t (A.boostingWeights c z y W t) := (rfl)

/-- The vote after no round is zero. -/
@[simp]
lemma boostingVote_zero : A.boostingVote c z y W 0 = 0 := by
  simp [boostingVote_def]

end Vote

variable [Fintype ι] {c : ℕ → C} {W : ℕ → (ι → ℝ) → X → ℝ} {γ R : ℝ} {n : ℕ}

section AnyLearner

variable {A : OnlineLearner C (ι → ℝ) (ι → ℝ)}

/-- **The margins of boosting through the regret** [Ora, Section 15.4]. Let `n ≠ 0`, and let the
hypothesis returned at each round `t < n` have mean margin at least `γ` under the weights of this
round. If the regret after `n` rounds of these weights against the vector `u`, for the margins of
the hypotheses as losses, is at most `R`, then the mean margin `u ⬝ᵥ ·` of the vote of boosting is
at least `γ - R / n`. -/
theorem sub_div_le_dotProduct_sampleMargin_boostingVote {u : ι → ℝ} (hn : n ≠ 0)
    (hγ : ∀ t < n, γ ≤ A.boostingWeights c z y W t ⬝ᵥ
      sampleMargin z y (W t (A.boostingWeights c z y W t)))
    (hR : regret (fun t q ↦ q ⬝ᵥ sampleMargin z y (W t (A.boostingWeights c z y W t)))
      (A.boostingWeights c z y W) u n ≤ R) :
    γ - R / n ≤ u ⬝ᵥ sampleMargin z y (A.boostingVote c z y W n) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hsum := card_nsmul_le_sum (range n) _ γ fun t ht ↦ hγ t (mem_range.1 ht)
  rw [card_range, nsmul_eq_mul] at hsum
  rw [regret_eq_sum_sub_sum] at hR
  rw [boostingVote_def, sampleMargin_smul, sampleMargin_sum, dotProduct_smul, dotProduct_sum,
    smul_eq_mul, inv_mul_eq_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
  linarith

/-- **Boosting classifies an example correctly once the regret is less than `n γ`**
[Ora, Section 15.4]. Let the hypothesis returned at each round `t < n` have mean margin at least
`γ` under the weights of this round. If the regret after `n` rounds of these weights against the
vertex `i` of the simplex, for the margins of the hypotheses as losses, is less than `n * γ`, then
the vote of boosting has a positive margin on the example `i`. -/
theorem sampleMargin_boostingVote_pos [DecidableEq ι] {i : ι}
    (hγ : ∀ t < n, γ ≤ A.boostingWeights c z y W t ⬝ᵥ
      sampleMargin z y (W t (A.boostingWeights c z y W t)))
    (hR : regret (fun t q ↦ q ⬝ᵥ sampleMargin z y (W t (A.boostingWeights c z y W t)))
      (A.boostingWeights c z y W) (Pi.single i 1) n < n * γ) :
    0 < sampleMargin z y (A.boostingVote c z y W n) i := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hR
  have h := sub_div_le_dotProduct_sampleMargin_boostingVote (u := Pi.single i 1) hn hγ le_rfl
  rw [single_one_dotProduct] at h
  refine lt_of_lt_of_le (sub_pos.2 ?_) h
  rwa [div_lt_iff₀ (by positivity), mul_comm]

end AnyLearner

section ExponentialWeights

/-- **The margins of boosting with exponentiated gradient** [Ora, Section 15.4]. Let `n ≠ 0`, and
let the weak learner return at each round `t < n`, for every distribution `q` on the `m` examples,
a hypothesis with margins in `[-1, 1]` and mean margin at least `γ` under `q`. With exponential
weights of learning rate `√(2 log m / n)`, the vote of boosting after `n` rounds has margin at
least `γ - √(2 log m / n)` on every example. -/
theorem sub_sqrt_le_sampleMargin_boostingVote_exponentialWeights (hn : n ≠ 0)
    (hγ : ∀ t < n, ∀ q ∈ simplex ι, γ ≤ q ⬝ᵥ sampleMargin z y (W t q))
    (hW : ∀ t < n, ∀ q ∈ simplex ι, ∀ i, |sampleMargin z y (W t q) i| ≤ 1) (i : ι) :
    γ - √(2 * log (Fintype.card ι) / n) ≤ sampleMargin z y
      ((exponentialWeights fun _ ↦ √(2 * log (Fintype.card ι) / n)).boostingVote c z y W n) i := by
  classical
  have : Nonempty ι := ⟨i⟩
  set A : OnlineLearner C (ι → ℝ) (ι → ℝ) :=
    exponentialWeights fun _ ↦ √(2 * log (Fintype.card ι) / n)
  have hq (t : ℕ) : A.boostingWeights c z y W t ∈ simplex ι := by
    rw [boostingWeights_eq_run, run_exponentialWeights]
    exact softmax_mem_simplex _
  have hR : regret (fun t q ↦ q ⬝ᵥ sampleMargin z y (W t (A.boostingWeights c z y W t)))
      (A.boostingWeights c z y W) (Pi.single i 1) n ≤ √(2 * n * log (Fintype.card ι)) := by
    have h := softmax_regret_le_sqrt (fun t ht ↦ hW t ht _ (hq t)) (single_mem_simplex i)
    simp_rw [← run_exponentialWeights (C := C) (fun _ ↦ √(2 * log (Fintype.card ι) / n)) c] at h
    rw [← boostingWeights_eq_run] at h
    simpa only [regret_def, dotProduct] using h
  have h := sub_div_le_dotProduct_sampleMargin_boostingVote hn (fun t ht ↦ hγ t ht _ (hq t)) hR
  have e : √(2 * n * log (Fintype.card ι)) / n = √(2 * log (Fintype.card ι) / n) := by
    rw [mul_right_comm, ← mul_sqrt_div_eq_sqrt_mul _ n.cast_nonneg,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
  rwa [single_one_dotProduct, e] at h

/-- **Boosting with exponentiated gradient has training error zero after more than
`2 log m / γ ^ 2` rounds** [Ora, Section 15.4]. Let `γ > 0`, and let the weak learner return at each
round `t < n`, for every distribution `q` on the `m` examples, a hypothesis with margins in
`[-1, 1]` and mean margin at least `γ` under `q`. If `2 log m < γ ^ 2 * n`, then with exponential
weights of learning rate `√(2 log m / n)`, the vote of boosting after `n` rounds has a positive
margin on every example. -/
theorem sampleMargin_boostingVote_exponentialWeights_pos (hγ0 : 0 < γ)
    (hγ : ∀ t < n, ∀ q ∈ simplex ι, γ ≤ q ⬝ᵥ sampleMargin z y (W t q))
    (hW : ∀ t < n, ∀ q ∈ simplex ι, ∀ i, |sampleMargin z y (W t q) i| ≤ 1)
    (hn : 2 * log (Fintype.card ι) < γ ^ 2 * n) (i : ι) :
    0 < sampleMargin z y
      ((exponentialWeights fun _ ↦ √(2 * log (Fintype.card ι) / n)).boostingVote c z y W n) i := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := log_natCast_nonneg (Fintype.card ι)
    rw [Nat.cast_zero, mul_zero] at hn
    linarith
  refine lt_of_lt_of_le (sub_pos.2 ?_)
    (sub_sqrt_le_sampleMargin_boostingVote_exponentialWeights hn0 hγ hW i)
  rwa [sqrt_lt' hγ0, div_lt_iff₀ (by positivity)]

end ExponentialWeights

section ParameterFree

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **The training error of boosting with parameter-free experts** [Ora, Section 15.4]. Let
`γ ≥ 0`, and let the weak learner return at each round `t < n`, for every distribution `q` on the
examples, a hypothesis with margins in `[-1, 1]` and mean margin at least `γ` under `q`. With the
experts-through-betting learner of prior `μ`, a probability measure, and constant-fraction bettors
of parameter `n / 4`, the examples on which the vote of boosting after `n` rounds has a nonpositive
margin have prior mass at most `exp (1 - γ ^ 2 * n / 20)`. -/
theorem measureReal_sampleMargin_boostingVote_bettingWeights_nonpos_le {μ : Measure ι}
    [IsProbabilityMeasure μ] (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < n, ∀ q ∈ simplex ι, γ ≤ q ⬝ᵥ sampleMargin z y (W t q))
    (hW : ∀ t < n, ∀ q ∈ simplex ι, ∀ i, |sampleMargin z y (W t q) i| ≤ 1) :
    μ.real {i | sampleMargin z y
      ((bettingWeights μ 1 (constantFractionBettor (n / 4) 1)).boostingVote c z y W n) i ≤ 0} ≤
      exp (1 - γ ^ 2 * n / 20) := by
  set A : OnlineLearner C (ι → ℝ) (ι → ℝ) := bettingWeights μ 1 (constantFractionBettor (n / 4) 1)
  set S : Set ι := {i | sampleMargin z y (A.boostingVote c z y W n) i ≤ 0}
  rcases eq_or_ne n 0 with rfl | hn
  · exact measureReal_le_one.trans (by simp)
  rcases eq_or_ne (μ S) 0 with hS | hS
  · rw [measureReal_def, hS, ENNReal.toReal_zero]
    positivity
  have := cond_isProbabilityMeasure hS
  have hS' : 0 < μ.real S := ENNReal.toReal_pos hS (measure_ne_top μ S)
  have hq (t : ℕ) : A.boostingWeights c z y W t ∈ simplex ι := by
    rw [boostingWeights_eq_run]
    exact run_bettingWeights_mem_simplex c _ t
  -- the regret against the prior conditioned on the set `S` of the misclassified examples
  have hR : regret (fun t q ↦ q ⬝ᵥ sampleMargin z y (W t (A.boostingWeights c z y W t)))
      (A.boostingWeights c z y W) (fun i ↦ (μ[|S]).real {i}) n ≤
      √(20 * n * (log (μ.real S)⁻¹ + 1)) := by
    have h := regret_run_bettingExperts_constantFractionBettor_le zero_lt_one c
      (fun t _ ↦ measurable_of_finite _) (fun t ht ↦ hW t ht _ (hq t)) _ (klDiv_cond_ne_top hS)
    rw [← regret_run_bettingWeights, ← boostingWeights_eq_run, one_mul] at h
    refine h.trans ?_
    gcongr
    exact toReal_klDiv_cond_le hS
  -- the mean margin of the vote on the misclassified examples is nonpositive
  have hle : (fun i ↦ (μ[|S]).real {i}) ⬝ᵥ sampleMargin z y (A.boostingVote c z y W n) ≤ 0 := by
    rw [dotProduct]
    refine sum_nonpos fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hi
    · simp [measureReal_def, cond_apply S.toFinite.measurableSet, hi]
  have h := (sub_div_le_dotProduct_sampleMargin_boostingVote hn
    (fun t ht ↦ hγ t ht _ (hq t)) hR).trans hle
  have hn' : (0 : ℝ) < n := by positivity
  rw [sub_nonpos, le_div_iff₀ hn'] at h
  have hlog : 0 ≤ log (μ.real S)⁻¹ := log_nonneg ((one_le_inv₀ hS').2 measureReal_le_one)
  rw [le_sqrt (by positivity) (by positivity), log_inv] at h
  refine (log_le_iff_le_exp hS').1 ?_
  have : γ ^ 2 * n ≤ 20 * (-log (μ.real S) + 1) := le_of_mul_le_mul_left (by linarith) hn'
  linarith

/-- **The fraction of mistakes of boosting with parameter-free experts** [Ora, Section 15.4]: under
the hypotheses of `measureReal_sampleMargin_boostingVote_bettingWeights_nonpos_le` on `γ ≥ 0` and
the weak learner, and for the uniform prior, the fraction of the examples on which the vote of
boosting after `n` rounds has a nonpositive margin is at most `exp (1 - γ ^ 2 * n / 20)`. -/
theorem card_sampleMargin_boostingVote_bettingWeights_nonpos_div_le (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < n, ∀ q ∈ simplex ι, γ ≤ q ⬝ᵥ sampleMargin z y (W t q))
    (hW : ∀ t < n, ∀ q ∈ simplex ι, ∀ i, |sampleMargin z y (W t q) i| ≤ 1) :
    (#{i | sampleMargin z y ((bettingWeights (uniformOn Set.univ) 1
      (constantFractionBettor (n / 4) 1)).boostingVote c z y W n) i ≤ 0} : ℝ) / Fintype.card ι ≤
      exp (1 - γ ^ 2 * n / 20) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using (exp_pos _).le
  refine le_of_eq_of_le ?_ (measureReal_sampleMargin_boostingVote_bettingWeights_nonpos_le
    (μ := uniformOn Set.univ) (c := c) hγ0 hγ hW)
  rw [measureReal_def, uniformOn_univ, ← coe_filter_univ, Measure.count_apply_finset]
  simp

/-- **Boosting with parameter-free experts has training error zero after more than
`20 (log m + 1) / γ ^ 2` rounds**: under the hypotheses of
`measureReal_sampleMargin_boostingVote_bettingWeights_nonpos_le` on `γ ≥ 0` and the weak learner,
for the uniform prior on the `m` examples and `20 * (log m + 1) < γ ^ 2 * n`, the vote of boosting
after `n` rounds has a positive margin on every example. -/
theorem sampleMargin_boostingVote_bettingWeights_pos (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < n, ∀ q ∈ simplex ι, γ ≤ q ⬝ᵥ sampleMargin z y (W t q))
    (hW : ∀ t < n, ∀ q ∈ simplex ι, ∀ i, |sampleMargin z y (W t q) i| ≤ 1)
    (hn : 20 * (log (Fintype.card ι) + 1) < γ ^ 2 * n) (i : ι) :
    0 < sampleMargin z y ((bettingWeights (uniformOn Set.univ) 1
      (constantFractionBettor (n / 4) 1)).boostingVote c z y W n) i := by
  have : Nonempty ι := ⟨i⟩
  by_contra! hi
  have h := card_sampleMargin_boostingVote_bettingWeights_nonpos_div_le (c := c) hγ0 hγ hW
  -- one misclassified example is already a fraction `1 / m` of the sample
  have h1 : (Fintype.card ι : ℝ)⁻¹ ≤ exp (1 - γ ^ 2 * n / 20) := by
    refine le_trans ?_ h
    rw [inv_eq_one_div]
    gcongr
    exact_mod_cast card_pos.2 ⟨i, mem_filter_univ i |>.2 hi⟩
  rw [← log_le_iff_le_exp (by positivity), log_inv] at h1
  linarith

end ParameterFree

end OnlineLearner

end LMLExplore.OnlineLearning
