/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.Laplace.Mixture
public import LMLExplore.Probability.MarkovChain.TransitionEstimate
public import LMLExplore.Probability.Process.WordProb
public import TauCeti.Probability.Process.PathLaw.Shift
import LMLExplore.Algebra.Order.Antidiag.FinsuppEquiv
import LMLExplore.MeasureTheory.Measure.Weighted
import LMLExplore.Probability.Kernel.Basic

/-!
# Laplace's rule for Markov chains of any order

Let `α` be a finite alphabet of `m ≥ 1` letters. *Laplace's rule for Markov chains of order `k`*
predicts the letter that follows a word `u` of `k` letters from the letters that followed the
previous occurrences of `u`, with Laplace's rule of succession
(`LMLExplore.laplacePredictor`): `a` has probability `(N(u a) + 1) / (N(u) + m)`, where `N(u a)` is
the number of times that `a` followed `u` and `N(u)` the number of letters that followed `u`. The
first `k` letters are predicted with the uniform law. These predictions are the conditional laws of
a probability measure on sequences, `LMLExplore.laplaceMarkovMeasure α k`, which does not depend on
any parameter of a Markov chain.

Its loss is polynomial in the number of letters: for every transition kernel `κ` of order `k`, the
product of the probabilities under `κ` of the letters `x k, …, x (n + k - 1)`, each given the `k`
letters before it, is at most `m ^ k * (n + 1) ^ (m ^ k * (m - 1))` times the probability of the
word `x 0, …, x (n + k - 1)` under `laplaceMarkovMeasure α k`. A mixture over all the orders `k`,
`LMLExplore.universalMarkovMeasure α w` with weights `w` of sum `1`, is one law of sequences with
such a bound for the kernels of every order, with the additional factor `1 / w k`. It is the
numerator of the universal likelihood ratio of [EVR26, Note 62, Section 4].

Laplace's rule with the context `C t` of the letter `ξ t` (`LMLExplore.condLaplacePredictor`) is the
common form: it applies the rule of succession to the letters seen in each context. For Markov
chains of order `k` the context is the word of the last `k` letters. The word of length `k` at time
`t` of a sequence `x`, that is `(x t, …, x (t + k - 1))`, is written `initSeg k ((shift α)^[t] x)`.

## Main definitions

* `LMLExplore.condLaplacePredictor C ξ`: Laplace's rule of succession in each context.
* `LMLExplore.laplaceMarkovPredictor k`: Laplace's rule for Markov chains of order `k`.
* `LMLExplore.laplaceMarkovMeasure α k`: the law of sequences with these conditional laws.
* `LMLExplore.universalMarkovMeasure α w`: the mixture of these laws over the orders `k`, with
  weights `w k`.

## Main statements

* `LMLExplore.prod_range_condLaplacePredictor`: the likelihood of Laplace's rule with contexts in a
  finite type, through the counts of the letters in each context.
* `LMLExplore.prod_le_pow_mul_prod_condLaplacePredictor`: its loss against the predictors that draw
  the letters of each context `c` from one sub-probability vector `p c`.
* `LMLExplore.wordProb_laplaceMarkovMeasure`: the probability of a word under
  `laplaceMarkovMeasure α k` is the product of the predictions of its letters.
* `LMLExplore.prod_le_mul_wordProb_laplaceMarkovMeasure`: the loss of Laplace's rule of order `k`
  against a transition kernel of order `k` whose measures have mass at most `1`.
* `LMLExplore.universalMarkovMeasure_apply_univ`: the total mass of the mixture is the sum of the
  weights. It is a finite measure for weights of finite sum
  (`LMLExplore.isFiniteMeasure_universalMarkovMeasure`), and a probability measure for weights of
  sum `1` (`LMLExplore.isProbabilityMeasure_universalMarkovMeasure`).
* `LMLExplore.mul_prod_le_mul_wordProb_universalMarkovMeasure`: the loss of the mixture against such
  a kernel of any order.

## Implementation notes

`LMLExplore.markovPredictor` is the rule of Krichevsky and Trofimov for Markov chains of order `1`,
which adds `1 / 2` instead of `1` to the counts. `ProbabilityTheory.laplaceTransition n x a b` is
Laplace's estimate of the probability of the transition from any state `a` to `b` after `n`
transitions; `LMLExplore.laplaceMarkovPredictor 1` predicts the next letter with the estimates of
the transitions from the last one (`LMLExplore.laplaceMarkovPredictor_one_eq_laplaceTransition`).

The definitions and the statements are adapted from
`EValuesResearch/Results/DependentNulls/Universal.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, where the weights of the orders are `2 ^ (-(k + 1))`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 4.
-/

public section

open MeasureTheory ProbabilityTheory Finset Learning TauCeti.Probability
open scoped ENNReal Nat

namespace LMLExplore

/-! ### Laplace's rule with contexts -/

section Cond

variable {α γ Ω : Type*} [Fintype α] [DecidableEq α] [DecidableEq γ] {C : ℕ → Ω → γ}
  {ξ : ℕ → Ω → α}

/-- **Laplace's rule of succession with contexts**: the letter `ξ t`, which comes with the context
`C t = c`, is predicted to be `a` with probability `(N_t(c, a) + 1) / (N_t(c) + m)`, where
`N_t(c, a)` is the number of times before `t` with context `c` and letter `a`, `N_t(c)` the number
of times with context `c` and `m` the number of letters. -/
noncomputable def condLaplacePredictor (C : ℕ → Ω → γ) (ξ : ℕ → Ω → α) (t : ℕ) (ω : Ω) (a : α) :
    ℝ :=
  (pullCount (fun s ω ↦ (C s ω, ξ s ω)) (C t ω, a) t ω + 1) /
    (pullCount C (C t ω) t ω + Fintype.card α)

lemma condLaplacePredictor_def (t : ℕ) (ω : Ω) (a : α) :
    condLaplacePredictor C ξ t ω a = (pullCount (fun s ω ↦ (C s ω, ξ s ω)) (C t ω, a) t ω + 1) /
      (pullCount C (C t ω) t ω + Fintype.card α) := (rfl)

/-- Laplace's rule with contexts applies Laplace's rule of succession to the letters seen in the
current context: the letter seen with the `(i + 1)`-th occurrence of the context `C t ω` is `ξ` at
the time `stepsUntil C (C t ω) (i + 1)`. -/
lemma condLaplacePredictor_eq_laplacePredictor (t : ℕ) (ω : Ω) (a : α) :
    condLaplacePredictor C ξ t ω a =
      laplacePredictor (fun i ω' ↦ ξ (stepsUntil C (C t ω) (i + 1) ω').toNat ω')
        (pullCount C (C t ω) t ω) ω a := by
  rw [condLaplacePredictor_def, laplacePredictor_def, pullCount_comp_stepsUntil]

/-- With a constant context, Laplace's rule with contexts is Laplace's rule of succession. -/
@[simp]
lemma condLaplacePredictor_const (c : γ) (t : ℕ) (ω : Ω) (a : α) :
    condLaplacePredictor (fun _ _ ↦ c) ξ t ω a = laplacePredictor ξ t ω a := by
  simp [condLaplacePredictor_def, laplacePredictor_def, pullCount]

lemma condLaplacePredictor_pos (t : ℕ) (ω : Ω) (a : α) : 0 < condLaplacePredictor C ξ t ω a := by
  have : Nonempty α := ⟨a⟩
  rw [condLaplacePredictor_def]
  positivity

/-- The predictions of Laplace's rule with contexts are probability vectors. -/
lemma condLaplacePredictor_mem_simplex (t : ℕ) (ω : Ω) :
    condLaplacePredictor C ξ t ω ∈ simplex α := by
  refine mem_simplex_iff.2 ⟨fun a ↦ (condLaplacePredictor_pos t ω a).le, ?_⟩
  simp_rw [condLaplacePredictor_eq_laplacePredictor, sum_laplacePredictor]

/-- The prediction of the letter `t` by Laplace's rule with contexts only depends on the contexts up
to time `t` and on the letters before time `t`. -/
lemma condLaplacePredictor_congr {Ω' : Type*} {C' : ℕ → Ω' → γ} {ξ' : ℕ → Ω' → α} {t : ℕ} {ω : Ω}
    {ω' : Ω'} (hC : ∀ s ≤ t, C s ω = C' s ω') (hξ : ∀ s < t, ξ s ω = ξ' s ω') :
    condLaplacePredictor C ξ t ω = condLaplacePredictor C' ξ' t ω' := by
  ext a
  simp only [condLaplacePredictor_def]
  rw [hC t le_rfl, pullCount_congr_of_forall_lt (A' := C') fun s hs ↦ hC s hs.le,
    pullCount_congr_of_forall_lt (A' := fun s ω ↦ (C' s ω, ξ' s ω)) fun s hs ↦
      Prod.ext (hC s hs.le) (hξ s hs)]

variable [Fintype γ]

/-- **The likelihood of Laplace's rule with contexts** in a finite type: the first `n` letters have
the likelihood `∏ c, (∏ a, N_n(c, a)!) / (m (m + 1) ⋯ (m + N_n(c) - 1))`, a product over the
contexts `c`, where `m` is the number of letters. -/
theorem prod_range_condLaplacePredictor (n : ℕ) (ω : Ω) :
    ∏ t ∈ range n, condLaplacePredictor C ξ t ω (ξ t ω) =
      ∏ c, (∏ a, ((pullCount (fun s ω ↦ (C s ω, ξ s ω)) (c, a) n ω)! : ℝ)) /
        (Fintype.card α).ascFactorial (pullCount C c n ω) := by
  simp_rw [condLaplacePredictor_def, prod_div_distrib, Nat.ascFactorial_eq_prod_range]
  congr 1
  · rw [← Fintype.prod_prod_type'
      (f := fun c a ↦ ((pullCount (fun s ω ↦ (C s ω, ξ s ω)) (c, a) n ω)! : ℝ))]
    exact_mod_cast prod_range_pullCount_action_add_one (A := fun s ω ↦ (C s ω, ξ s ω)) n ω
  · push_cast
    rw [← prod_comp_pullCount (A := C) fun j ↦ (Fintype.card α : ℝ) + j]
    exact prod_congr rfl fun t _ ↦ add_comm _ _

/-- **The loss of Laplace's rule with contexts** in a finite type `γ`. Let `p c ≥ 0`, for every
context `c`, have sum at most `1` on the alphabet of `m` letters. The likelihood of the first `n`
letters when each letter is drawn from `p` at its context is at most `(n + 1) ^ (#γ * (m - 1))`
times their likelihood under Laplace's rule with contexts. -/
theorem prod_le_pow_mul_prod_condLaplacePredictor {p : γ → α → ℝ} (hp0 : ∀ c a, 0 ≤ p c a)
    (hp1 : ∀ c, ∑ a, p c a ≤ 1) (n : ℕ) (ω : Ω) :
    ∏ t ∈ range n, p (C t ω) (ξ t ω) ≤
      (n + 1) ^ (Fintype.card γ * (Fintype.card α - 1)) *
        ∏ t ∈ range n, condLaplacePredictor C ξ t ω (ξ t ω) := by
  set N : γ → α → ℕ := fun c a ↦ pullCount (fun s ω ↦ (C s ω, ξ s ω)) (c, a) n ω with hN
  have hN_sum (c : γ) : ∑ a, N c a = pullCount C c n ω := sum_pullCount_prodMk C ξ c n ω
  have h_choose (c : γ) :
      ((Fintype.card α + pullCount C c n ω - 1).choose (pullCount C c n ω) : ℝ) ≤
        (n + 1) ^ (Fintype.card α - 1) := by
    have h := card_piAntidiag_nat_le_pow (univ : Finset α) (pullCount C c n ω)
    rw [card_piAntidiag_nat_eq_choose, card_univ] at h
    calc ((Fintype.card α + pullCount C c n ω - 1).choose (pullCount C c n ω) : ℝ)
        ≤ (pullCount C c n ω + 1) ^ (Fintype.card α - 1) := by exact_mod_cast h
      _ ≤ (n + 1) ^ (Fintype.card α - 1) := by
          gcongr
          exact pullCount_le _ _ _
  calc ∏ t ∈ range n, p (C t ω) (ξ t ω)
      = ∏ c, ∏ a, p c a ^ N c a := by
        rw [← Fintype.prod_prod_type' (f := fun c a ↦ p c a ^ N c a)]
        exact (prod_pow_pullCount (A := fun s ω ↦ (C s ω, ξ s ω)) ω (fun x ↦ p x.1 x.2) n).symm
    _ ≤ ∏ c, ((n + 1) ^ (Fintype.card α - 1) *
          ((∏ a, ((N c a)! : ℝ)) / (Fintype.card α).ascFactorial (pullCount C c n ω))) := by
        refine prod_le_prod₀ (fun c _ ↦ prod_nonneg fun a _ ↦ pow_nonneg (hp0 c a) _) fun c _ ↦ ?_
        have h := Nat.prod_pow_le_choose_mul_prod_factorial_div_ascFactorial univ (N c)
          (fun a _ ↦ hp0 c a) (hp1 c)
        rw [hN_sum, card_univ] at h
        refine h.trans ?_
        gcongr
        exact h_choose c
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul, mul_comm (Fintype.card α - 1),
          prod_range_condLaplacePredictor]

end Cond

/-! ### Laplace's rule for Markov chains of order `k` -/

section Order

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- **Laplace's rule for Markov chains of order `k`** on a finite alphabet of `m` letters. The first
`k` letters of the sequence `x` are predicted with the uniform law. The letter `x (t + k)`, which
follows the word `u = (x t, …, x (t + k - 1))`, is predicted to be `a` with probability
`(N(u a) + 1) / (N(u) + m)`, where `N(u a)` is the number of times `s < t` at which `u` was followed
by `a`, and `N(u)` the number of times `s < t` at which the word was `u`. -/
noncomputable def laplaceMarkovPredictor (k t : ℕ) (x : ℕ → α) (a : α) : ℝ :=
  if t < k then (Fintype.card α : ℝ)⁻¹ else
    condLaplacePredictor (fun s x ↦ initSeg k ((shift α)^[s] x)) (fun s x ↦ x (s + k)) (t - k) x a

/-- The first `k` letters are predicted with the uniform law. -/
lemma laplaceMarkovPredictor_of_lt {t : ℕ} (ht : t < k) (x : ℕ → α) (a : α) :
    laplaceMarkovPredictor k t x a = (Fintype.card α : ℝ)⁻¹ := by
  rw [laplaceMarkovPredictor, ite_eq_left ht]

/-- After the first `k` letters, the letter `t + k` is predicted by Laplace's rule in the context of
the `k` previous letters. -/
lemma laplaceMarkovPredictor_add (k t : ℕ) (x : ℕ → α) (a : α) :
    laplaceMarkovPredictor k (t + k) x a =
      condLaplacePredictor (fun s x ↦ initSeg k ((shift α)^[s] x)) (fun s x ↦ x (s + k)) t x a := by
  rw [laplaceMarkovPredictor, ite_eq_right (by omega), Nat.add_sub_cancel]

/-- Laplace's rule for Markov chains of order `0` is Laplace's rule of succession. -/
@[simp]
lemma laplaceMarkovPredictor_zero_left (t : ℕ) (x : ℕ → α) (a : α) :
    laplaceMarkovPredictor 0 t x a = laplacePredictor (fun s x ↦ x s) t x a := by
  rw [← condLaplacePredictor_const (default : Fin 0 → α)]
  -- there is only one word of length `0`
  simpa [Subsingleton.elim _ (default : Fin 0 → α)] using laplaceMarkovPredictor_add 0 t x a

/-- Laplace's rule for Markov chains of order `1` predicts the letter `t + 1` with Laplace's
estimates, from the first `t` transitions, of the probabilities of the transitions from the letter
`t`. -/
lemma laplaceMarkovPredictor_one_eq_laplaceTransition (t : ℕ) (x : ℕ → α) (a : α) :
    laplaceMarkovPredictor 1 (t + 1) x a = laplaceTransition t x (x t) a := by
  -- a word of length `1` is its letter
  have h_word (s : ℕ) :
      initSeg 1 ((shift α)^[s] x) = initSeg 1 ((shift α)^[t] x) ↔ x s = x t := by
    simp [funext_iff, initSeg_apply, shift_iterate_apply]
  have h_count (b : α) : pullCount (fun s (x : ℕ → α) ↦ (initSeg 1 ((shift α)^[s] x), x (s + 1)))
      (initSeg 1 ((shift α)^[t] x), b) t x =
        TauCeti.visitCount (fun s ↦ (x s, x (s + 1))) (x t, b) t := by
    rw [← pullCount_eq_visitCount (A := fun s (x : ℕ → α) ↦ (x s, x (s + 1))) (ω := x)]
    simp_rw [pullCount_eq_sum, Prod.mk.injEq, h_word]
  rw [laplaceMarkovPredictor_add, condLaplacePredictor_def, laplaceTransition_def,
    ← sum_pullCount_prodMk (fun s x ↦ initSeg 1 ((shift α)^[s] x)) fun s x ↦ x (s + 1)]
  simp [h_count, sum_add_distrib]

lemma laplaceMarkovPredictor_pos (k t : ℕ) (x : ℕ → α) (a : α) :
    0 < laplaceMarkovPredictor k t x a := by
  have : Nonempty α := ⟨a⟩
  rcases lt_or_ge t k with ht | ht
  · rw [laplaceMarkovPredictor_of_lt ht]
    positivity
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [laplaceMarkovPredictor_add]
    exact condLaplacePredictor_pos t x a

/-- The predictions of Laplace's rule for Markov chains of order `k` are probability vectors. -/
lemma laplaceMarkovPredictor_mem_simplex (k t : ℕ) (x : ℕ → α) :
    laplaceMarkovPredictor k t x ∈ simplex α := by
  have : Nonempty α := ⟨x 0⟩
  rcases lt_or_ge t k with ht | ht
  · simpa only [funext (laplaceMarkovPredictor_of_lt ht x)] using uniform_mem_simplex α
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [funext (laplaceMarkovPredictor_add k t x)]
    exact condLaplacePredictor_mem_simplex t x

/-- The prediction of the letter `t` by Laplace's rule for Markov chains of order `k` only depends
on the letters before time `t`. -/
lemma dependsOn_laplaceMarkovPredictor (k t : ℕ) :
    DependsOn (laplaceMarkovPredictor (α := α) k t) (Set.Iio t) := by
  intro x y hxy
  rcases lt_or_ge t k with ht | ht
  · ext a
    rw [laplaceMarkovPredictor_of_lt ht, laplaceMarkovPredictor_of_lt ht]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp_rw [funext (laplaceMarkovPredictor_add k t _)]
    refine condLaplacePredictor_congr (fun s hs ↦ ?_) fun s hs ↦ hxy _ (Set.mem_Iio.2 (by omega))
    ext i
    simp only [initSeg_apply, shift_iterate_apply]
    exact hxy _ (Set.mem_Iio.2 (by omega))

/-- The likelihood of `n + k` letters under Laplace's rule for Markov chains of order `k` is
`m⁻¹ ^ k` for the first `k` letters, with `m` the number of letters of the alphabet, times the
likelihood of the `n` next ones under Laplace's rule in the contexts of the `k` previous letters. -/
lemma prod_range_add_laplaceMarkovPredictor (k n : ℕ) (x : ℕ → α) :
    ∏ t ∈ range (n + k), laplaceMarkovPredictor k t x (x t) =
      (Fintype.card α : ℝ)⁻¹ ^ k * ∏ t ∈ range n,
        condLaplacePredictor (fun s x ↦ initSeg k ((shift α)^[s] x)) (fun s x ↦ x (s + k)) t x
          (x (t + k)) := by
  rw [add_comm n k, prod_range_add]
  congr 1
  · rw [prod_congr rfl fun t ht ↦ laplaceMarkovPredictor_of_lt (mem_range.1 ht) x (x t)]
    simp
  · exact prod_congr rfl fun t _ ↦ by rw [add_comm k t, laplaceMarkovPredictor_add]

/-- **The loss of Laplace's rule for Markov chains of order `k`.** Let `p u ≥ 0`, for every word `u`
of `k` letters, have sum at most `1` on the alphabet of `m` letters. The product over `t < n` of the
probabilities of the letters `x (t + k)` under `p` at the `k` previous letters is at most
`m ^ k * (n + 1) ^ (m ^ k * (m - 1))` times the likelihood of the first `n + k` letters under
Laplace's rule. -/
theorem prod_le_mul_prod_laplaceMarkovPredictor {p : (Fin k → α) → α → ℝ} (hp0 : ∀ u a, 0 ≤ p u a)
    (hp1 : ∀ u, ∑ a, p u a ≤ 1) (n : ℕ) (x : ℕ → α) :
    ∏ t ∈ range n, p (initSeg k ((shift α)^[t] x)) (x (t + k)) ≤
      Fintype.card α ^ k * (n + 1) ^ (Fintype.card α ^ k * (Fintype.card α - 1)) *
        ∏ t ∈ range (n + k), laplaceMarkovPredictor k t x (x t) := by
  have : Nonempty α := ⟨x 0⟩
  have h := prod_le_pow_mul_prod_condLaplacePredictor (C := fun s x ↦ initSeg k ((shift α)^[s] x))
    (ξ := fun s (x : ℕ → α) ↦ x (s + k)) hp0 hp1 n x
  rw [Fintype.card_fun, Fintype.card_fin] at h
  refine h.trans_eq ?_
  rw [prod_range_add_laplaceMarkovPredictor, inv_pow]
  field_simp

end Order

/-! ### The laws of sequences -/

section Law

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

variable (α) in
/-- The conditional law of the letter `t` given the first `t` letters under Laplace's rule for
Markov chains of order `k`. The predictor reads the word `u` of the first `t` letters off a sequence
that starts with `u`. -/
private noncomputable def laplaceMarkovKernel (k t : ℕ) : Kernel (Fin t → α) α :=
  Kernel.ofFunOfCountable fun u ↦
    weightedMeasure (laplaceMarkovPredictor k t (padSeq (Classical.arbitrary α) u))

private instance (k t : ℕ) : IsMarkovKernel (laplaceMarkovKernel α k t) :=
  have (u : Fin t → α) := isProbabilityMeasure_weightedMeasure
    (laplaceMarkovPredictor_mem_simplex k t (padSeq (Classical.arbitrary α) u))
  Kernel.isMarkovKernel_ofFunOfCountable _

private lemma laplaceMarkovKernel_initSeg_singleton (k t : ℕ) (x : ℕ → α) (a : α) :
    laplaceMarkovKernel α k t (initSeg t x) {a} =
      ENNReal.ofReal (laplaceMarkovPredictor k t x a) := by
  rw [laplaceMarkovKernel, Kernel.ofFunOfCountable_apply, weightedMeasure_singleton,
    dependsOn_laplaceMarkovPredictor k t fun i hi ↦ ?_]
  rw [padSeq_of_lt _ _ (Set.mem_Iio.1 hi), initSeg_apply]

variable (α) in
/-- **The law of sequences of Laplace's rule for Markov chains of order `k`** on a nonempty finite
alphabet: the conditional law of the letter `t` given the previous ones is the prediction
`laplaceMarkovPredictor k t`. The first `k` letters are uniform and independent. -/
noncomputable def laplaceMarkovMeasure (k : ℕ) : Measure (ℕ → α) :=
  Kernel.trajMeasureFin (X := fun _ ↦ α) (laplaceMarkovKernel α k)

instance (k : ℕ) : IsProbabilityMeasure (laplaceMarkovMeasure α k) := by
  unfold laplaceMarkovMeasure
  infer_instance

/-- **The probability of a word under Laplace's rule for Markov chains of order `k`** is the product
of the predictions of its letters. -/
@[simp]
theorem wordProb_laplaceMarkovMeasure (k n : ℕ) (x : ℕ → α) :
    wordProb (laplaceMarkovMeasure α k) n x =
      ENNReal.ofReal (∏ t ∈ range n, laplaceMarkovPredictor k t x (x t)) := by
  rw [laplaceMarkovMeasure, wordProb_trajMeasureFin,
    ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (laplaceMarkovPredictor_pos k t x _).le]
  simp_rw [laplaceMarkovKernel_initSeg_singleton]

/-- **The loss of Laplace's rule for Markov chains of order `k`, for a transition kernel** `κ` of
order `k`, whose measures have mass at most `1`, on an alphabet of `m` letters
[EVR26, Note 62, Section 4]. The product over `t < n` of the probabilities of the letters
`x (t + k)` under `κ` at the `k` previous letters is at most `m ^ k * (n + 1) ^ (m ^ k * (m - 1))`
times the probability of the first `n + k` letters of `x` under `laplaceMarkovMeasure α k`. -/
theorem prod_le_mul_wordProb_laplaceMarkovMeasure {k : ℕ} {κ : Kernel (Fin k → α) α}
    (hκ : ∀ u, κ u Set.univ ≤ 1) (n : ℕ) (x : ℕ → α) :
    ∏ t ∈ range n, κ (initSeg k ((shift α)^[t] x)) {x (t + k)} ≤
      Fintype.card α ^ k * (n + 1) ^ (Fintype.card α ^ k * (Fintype.card α - 1)) *
        wordProb (laplaceMarkovMeasure α k) (n + k) x := by
  have hfin (u : Fin k → α) : IsFiniteMeasure (κ u) := ⟨(hκ u).trans_lt ENNReal.one_lt_top⟩
  have h := prod_le_mul_prod_laplaceMarkovPredictor (p := fun u a ↦ (κ u).real {a})
    (fun _ _ ↦ measureReal_nonneg) (fun u ↦ by
      rw [sum_measureReal_singleton, coe_univ, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hκ u)) n x
  rw [wordProb_laplaceMarkovMeasure]
  calc ∏ t ∈ range n, κ (initSeg k ((shift α)^[t] x)) {x (t + k)}
      = ENNReal.ofReal (∏ t ∈ range n, (κ (initSeg k ((shift α)^[t] x))).real {x (t + k)}) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
        simp
    _ ≤ _ := by
        refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
        -- the constant is a natural number
        rw [← Nat.cast_add_one, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        simp

variable (α) in
/-- **The universal law of sequences** on a nonempty finite alphabet: the mixture over all the
orders `k`, with weights `w k`, of the laws of sequences of Laplace's rule for Markov chains of
order `k` [EVR26, Note 62, Section 4]. The weights have sum `1` in the applications, for instance
`w k = 2⁻¹ ^ (k + 1)`. -/
noncomputable def universalMarkovMeasure (w : ℕ → ℝ≥0∞) : Measure (ℕ → α) :=
  Measure.sum fun k ↦ w k • laplaceMarkovMeasure α k

/-- Unfolding lemma for `universalMarkovMeasure`. -/
lemma universalMarkovMeasure_def (w : ℕ → ℝ≥0∞) :
    universalMarkovMeasure α w = Measure.sum fun k ↦ w k • laplaceMarkovMeasure α k := (rfl)

/-- The total mass of the universal law of sequences is the sum of the weights. -/
@[simp]
lemma universalMarkovMeasure_apply_univ (w : ℕ → ℝ≥0∞) :
    universalMarkovMeasure α w Set.univ = ∑' k, w k := by
  simp [universalMarkovMeasure_def, Measure.sum_apply]

/-- For weights of finite sum, the universal law of sequences is a finite measure. -/
lemma isFiniteMeasure_universalMarkovMeasure {w : ℕ → ℝ≥0∞} (hw : ∑' k, w k ≠ ∞) :
    IsFiniteMeasure (universalMarkovMeasure α w) :=
  ⟨by simpa [lt_top_iff_ne_top] using hw⟩

/-- For weights of sum `1`, the universal law of sequences is a probability measure. -/
lemma isProbabilityMeasure_universalMarkovMeasure {w : ℕ → ℝ≥0∞} (hw : ∑' k, w k = 1) :
    IsProbabilityMeasure (universalMarkovMeasure α w) :=
  ⟨by simpa using hw⟩

/-- **The probability of a word under the universal law of sequences** is the mixture over the
orders `k` of the products of the predictions of its letters by Laplace's rule of order `k`. -/
theorem wordProb_universalMarkovMeasure (w : ℕ → ℝ≥0∞) (n : ℕ) (x : ℕ → α) :
    wordProb (universalMarkovMeasure α w) n x =
      ∑' k, w k * ENNReal.ofReal (∏ t ∈ range n, laplaceMarkovPredictor k t x (x t)) := by
  simp [universalMarkovMeasure_def, wordProb_sum]

/-- **The loss of the universal law of sequences against a transition kernel of any order**
[EVR26, Note 62, Section 4]. Let `κ` be a transition kernel of order `k`, whose measures have mass
at most `1`, on an alphabet of `m` letters. The weight `w k` times the product over `t < n` of the
probabilities of the letters `x (t + k)` under `κ` at the `k` previous letters is at most
`m ^ k * (n + 1) ^ (m ^ k * (m - 1))` times the probability of the first `n + k` letters of `x`
under `universalMarkovMeasure α w`. -/
theorem mul_prod_le_mul_wordProb_universalMarkovMeasure (w : ℕ → ℝ≥0∞) {k : ℕ}
    {κ : Kernel (Fin k → α) α} (hκ : ∀ u, κ u Set.univ ≤ 1) (n : ℕ) (x : ℕ → α) :
    w k * ∏ t ∈ range n, κ (initSeg k ((shift α)^[t] x)) {x (t + k)} ≤
      Fintype.card α ^ k * (n + 1) ^ (Fintype.card α ^ k * (Fintype.card α - 1)) *
        wordProb (universalMarkovMeasure α w) (n + k) x := by
  have h : w k * wordProb (laplaceMarkovMeasure α k) (n + k) x ≤
      wordProb (universalMarkovMeasure α w) (n + k) x := by
    rw [universalMarkovMeasure_def, wordProb_sum]
    simp_rw [wordProb_smul]
    exact le_tsum (fun j ↦ w j * wordProb (laplaceMarkovMeasure α j) (n + k) x) k
  grw [prod_le_mul_wordProb_laplaceMarkovMeasure hκ n x, ← h]
  exact le_of_eq (by ring)

end Law

end LMLExplore
