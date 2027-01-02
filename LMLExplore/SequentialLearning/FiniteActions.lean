/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LMLExplore.Analysis.Convex.Simplex
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
import LMLExplore.MeasureTheory.Integral.Bochner.Set
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add

/-!
# Counting the pulls of each arm

Facts about LML's `pullCount` that hold for any sequence of actions `A : ℕ → Ω → α`.

## Main statements

* `pullCount_eq_zero_iff`, `pullCount_eq_one_iff`: characterisations of an arm pulled zero times
  and exactly once before a given round.
* `pairwise_disjoint_action_eq_and_pullCount_eq`, `iUnion_action_eq_and_pullCount_eq`: the events
  that the action of round `n` is `a` and that `a` was pulled `m` times before partition the space;
  `setLIntegral_eq_tsum_action_eq_and_pullCount_eq` and `measure_eq_tsum_action_eq_and_pullCount_eq`
  split a set integral and a measure over that partition.
* `injective_pullCount_action`: two rounds play different arms or see different numbers of
  previous pulls of their arm.
* `sum_range_ite_action_eq`: a sum over the rounds that play arm `a` of a function of the number
  of previous pulls of `a` is the sum of that function over the pull counts
  `0, …, pullCount A a n - 1`.
* `sum_range_ite_action_eq_mul_le`: a sum over the rounds `t < n` that play arm `a` of a product
  `f (pullCount A a t) * f' (pullCount A b t)` is at most `(∑ s < n, f s) (∑ s < n, f' s)`.
* `card_filter_action_eq_and_pullCount_lt_le`: at most `k` rounds play an arm that was pulled fewer
  than `k` times before.
* `exists_lt_action_eq_and_pullCount_eq`: an arm pulled more than `k` times was played at some
  round before which it had been pulled exactly `k` times.
* `stepsUntil_lt_of_lt_pullCount`: the pulls of an arm counted by `pullCount A a t` happen
  before round `t`.
* `pullCount_add_le`: an arm is pulled at most `m` times during `m` rounds.
* `pullCount_eq_card_filter_fin`: the number of pulls of an arm before round `n` is the number of
  rounds `i : Fin n` that play it.
* `pullCount_le_of_forall_lt_imp`: an arm that is only played after fewer than `L` previous pulls
  is pulled at most `L` times.
* `pullCount_le_ceil_add_card_filter`: an arm that is only played after fewer than `g t` previous
  pulls, or after a number `s` of previous pulls with `¬ p s`, is pulled before round `n` at most
  `⌈g n⌉₊` times plus the number of `s < n` with `¬ p s`.
* `pullCount_congr_of_forall_lt`: the number of pulls of an arm before round `t` depends only on
  the actions of the rounds before `t`.
* `pullCount_comp_stepsUntil`: the counts of a second sequence `B` along the rounds that play `c`
  are the counts of the pairs `(c, a)`.
* `natCast_pullCount_eq_sum_indicator`: the number of pulls of `a` before round `n`, cast to an
  additive commutative monoid with one, is the sum over `t < n` of the indicators of `{A t = a}`.
* `pullCount_eq_visitCount`: the number of pulls of an arm is the number of visits of the sequence
  of actions to it, Tau Ceti's `TauCeti.visitCount`.
* `measurable_pullCount_of_forall_lt`: the number of pulls of an arm before round `n` is measurable
  as soon as the actions of the first `n` rounds are.
* `measurable_pullCount_comp`: the number of pulls of an arm before a measurable random time is
  measurable, for any measurable space of arms with measurable singletons.
* `sum_pullCount_le`: the arms of a finite set have been pulled at most `n` times in total before
  round `n`, and `sum_pullCount'_le`: the same in a history of `n` rounds.
* `sum_natCast_pullCount`: the pull counts of all arms before `K` add up to `K`, cast to an
  additive commutative monoid with one.
* `sum_eq_one_of_tendsto_pullCount_div`: if the frequencies `N_n(a) / n` of the actions converge,
  their limits add up to `1`.
* `tsum_pullCount_mul`: `∑_a N_a(n) f(a) = ∑_{s < n} f(A_s)` for an `ℝ≥0∞`-valued function `f` and
  any set of actions, finite in LML's `sum_pullCount_mul`.
* `pullCount'_le`: an arm has been pulled at most `n` times in a history of length `n`.
* `sum_pullCount'_mul`: `∑_a N_a f(a) = ∑_{s < n} f(A_s)` for the pull counts and the actions of a
  history.
* `pullCount'_div_mem_simplex`: after `n ≠ 0` rounds, the proportions of pulls of a history are a
  vector of the probability simplex.
* `prod_range_ite_action_eq`: the multiplicative form of `sum_range_ite_action_eq`.
* `prod_comp_pullCount`: a product over the rounds of a function of the number of previous pulls
  of the arm played, regrouped arm by arm, the multiplicative form of LML's `sum_comp_pullCount`;
  in particular `prod_range_pullCount_action_add_one`: `∏_{s < t} (N_s(A_s) + 1) = ∏_a N_t(a)!`.
* `prod_pow_pullCount`: `∏_a f(a) ^ N_t(a) = ∏_{s < t} f(A_s)`, the multiplicative form of LML's
  `sum_pullCount_mul`.
* `sum_pullCount_prodMk`: the numbers of rounds that play the pairs `(c, a)` add up over `a` to the
  number of rounds that play `c`.
* `exists_pullCount_eq_zero_of_lt_card`: before round `Fintype.card α`, some arm has not been
  pulled yet.
* `pullCount_card_eq_one_of_forall_pullCount_action_eq_zero`: if each of the first
  `Fintype.card α` rounds plays an arm not pulled before, then every arm is pulled exactly once
  during those rounds.
* `integral_pullCount_eq_sum`: `E[T_a(n)] = ∑_{t < n} P(A t = a)`, and
  `lintegral_pullCount_eq_sum`, its form in `ℝ≥0∞`.
* `sum_probReal_preimage_compl_eq_sub_integral_pullCount`: `∑_{t < n} P(A t ≠ a) = n - E[T_a(n)]`.
* `integral_sub_pullCount_le_add_tsum`: if `P(A t ≠ a) ≤ f t` from round `t₀` on, for a summable
  nonnegative `f`, then `n - E[T_a(n)] ≤ t₀ + ∑' t, f t` for every `n`.
* `lintegral_pullCount_eq_ofReal_integral`: the expected number of pulls is the same whether
  computed as a lower Lebesgue integral in `ℝ≥0∞` or as a Bochner integral in `ℝ`;
  `integral_pullCount_le_toReal`: a finite bound on the first gives a bound on the second.
* `lintegral_pullCount_untopA_mono`: the expected number of pulls before a random time is monotone
  in the random time, below an almost surely finite one.
* `integrable_pullCount_of_le`: the number of pulls before a bounded random time is integrable.
* `measureReal_two_mul_pullCount_le_le`, `measureReal_lt_two_mul_pullCount_le`: Markov's
  inequality for the event `2 T_a(n) ≤ n`, whose probability is at most `δ` if
  `E[n - T_a(n)] ≤ δ n / 2`, and for its complement, whose probability is at most `δ` if
  `E[T_a(n)] ≤ δ n / 2`.
* `sum_integral_pullCount`: the expected numbers of pulls of the arms before `n` add up to `n`.
* `exists_ne_integral_pullCount_le`: for every arm `a₁`, some other arm is pulled at most
  `n / (Fintype.card α - 1)` times in expectation before `n`.

## Implementation notes

`prod_pow_pullCount` is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/StepCount.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`.
-/

public section

open Filter Finset Function Learning MeasureTheory Topology
open scoped ENNReal Nat

namespace LMLExplore

variable {α Ω : Type*} [DecidableEq α] {A : ℕ → Ω → α} {a : α} {n : ℕ} {ω : Ω}

/-- An arm has not been pulled before round `n` if and only if no round `s < n` played it. -/
lemma pullCount_eq_zero_iff : pullCount A a n ω = 0 ↔ ∀ s < n, A s ω ≠ a := by
  simp [pullCount, filter_eq_empty_iff]

/-- An arm has been pulled exactly once before round `n` if and only if exactly one round `s < n`
played it. -/
lemma pullCount_eq_one_iff :
    pullCount A a n ω = 1 ↔ ∃ s < n, A s ω = a ∧ ∀ t < n, A t ω = a → t = s := by
  simp [pullCount, card_eq_one, eq_singleton_iff_unique_mem, and_assoc]

/-- The rounds `t < n` that play arm `a` see the pull counts `pullCount A a t ω = 0, 1, …,
pullCount A a n ω - 1`, each exactly once. Hence a product over those rounds of a function of the
number of previous pulls of `a` is the product of that function over
`range (pullCount A a n ω)`. -/
@[to_additive /-- The rounds `t < n` that play arm `a` see the pull counts
`pullCount A a t ω = 0, 1, …, pullCount A a n ω - 1`, each exactly once. Hence a sum over those
rounds of a function of the number of previous pulls of `a` is the sum of that function over
`range (pullCount A a n ω)`. -/]
lemma prod_range_ite_action_eq {M : Type*} [CommMonoid M] (f : ℕ → M) (a : α) (n : ℕ) (ω : Ω) :
    ∏ t ∈ range n, (if A t ω = a then f (pullCount A a t ω) else 1) =
      ∏ j ∈ range (pullCount A a n ω), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, pullCount_add_one]
    split_ifs <;> simp [prod_range_succ]

/-- For functions `f` and `f'` with values in a canonically ordered semiring and arms `a` and `b`,
the sum over the rounds `t < n` that play arm `a` of
`f (pullCount A a t ω) * f' (pullCount A b t ω)` is at most the product of the sums of `f` and `f'`
over `range n`. -/
lemma sum_range_ite_action_eq_mul_le {M : Type*} [CommSemiring M] [PartialOrder M]
    [IsOrderedRing M] [CanonicallyOrderedAdd M] (f f' : ℕ → M) (a b : α) (n : ℕ) (ω : Ω) :
    ∑ t ∈ range n, (if A t ω = a then f (pullCount A a t ω) * f' (pullCount A b t ω) else 0) ≤
      (∑ s ∈ range n, f s) * ∑ s ∈ range n, f' s := by
  calc _ ≤ ∑ t ∈ range n, (if A t ω = a then f (pullCount A a t ω) else 0) *
          ∑ s ∈ range n, f' s := by
        refine sum_le_sum fun t ht ↦ ?_
        split_ifs
        · gcongr
          exact single_le_sum (f := f') (fun _ _ ↦ zero_le)
            (mem_range.2 ((pullCount_le b t ω).trans_lt (mem_range.1 ht)))
        · exact zero_le
    _ ≤ _ := by
        rw [← sum_mul, sum_range_ite_action_eq]
        exact mul_le_mul_left
          (sum_le_sum_of_subset (range_subset_range.mpr (pullCount_le a n ω))) _

/-- At most `k` rounds play an arm `a` that was pulled fewer than `k` times before. -/
lemma card_filter_action_eq_and_pullCount_lt_le (a : α) (k n : ℕ) (ω : Ω) :
    #{t ∈ range n | A t ω = a ∧ pullCount A a t ω < k} ≤ k := by
  have h := sum_range_ite_action_eq (A := A) (fun j ↦ if j < k then 1 else 0) a n ω
  simp only [← ite_and, sum_boole, Nat.cast_id] at h
  rw [h]
  exact (card_le_card fun j hj ↦ mem_range.2 (mem_filter.1 hj).2).trans_eq (card_range k)

/-- An arm pulled more than `k` times before round `n` was played at some round `t < n` before which
it had been pulled exactly `k` times. -/
lemma exists_lt_action_eq_and_pullCount_eq {k : ℕ} (hk : k < pullCount A a n ω) :
    ∃ t < n, A t ω = a ∧ pullCount A a t ω = k := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
    rcases lt_or_ge k (pullCount A a n ω) with h | h
    · obtain ⟨t, ht, hta⟩ := ih h
      exact ⟨t, ht.trans n.lt_succ_self, hta⟩
    · rw [pullCount_add_one] at hk
      split_ifs at hk with ha
      · exact ⟨n, n.lt_succ_self, ha, by omega⟩
      · omega

/-- An arm is pulled at most `m` times during `m` rounds. -/
lemma pullCount_add_le (a : α) (n m : ℕ) (ω : Ω) :
    pullCount A a (n + m) ω ≤ pullCount A a n ω + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, pullCount_add_one]
    split_ifs <;> omega

/-- The number of pulls of arm `a` before round `n` is the number of rounds `i : Fin n` that play
`a`. -/
lemma pullCount_eq_card_filter_fin :
    pullCount A a n ω = #(univ.filter fun i : Fin n ↦ A i ω = a) := by
  rw [pullCount_eq_sum, card_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if A i ω = a then 1 else 0)]

/-- If every round before `n` that plays arm `a` does so after fewer than `L` previous pulls of `a`,
then `a` is pulled at most `L` times before `n`. -/
lemma pullCount_le_of_forall_lt_imp {L : ℕ} (h : ∀ t < n, A t ω = a → pullCount A a t ω < L) :
    pullCount A a n ω ≤ L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pullCount_add_one]
    split_ifs with hn
    · exact h n n.lt_succ_self hn
    · simpa using ih fun t ht ↦ h t (ht.trans n.lt_succ_self)

/-- **Forced pulls and failed tests.** For a monotone `g`, if every round `t < n` that plays arm `a`
does so after fewer than `g t` previous pulls of `a`, or after a number `s` of previous pulls of
`a` with `¬ p s`, then `a` is pulled before round `n` at most `⌈g n⌉₊` times plus the number of
`s < n` with `¬ p s`. -/
lemma pullCount_le_ceil_add_card_filter {g : ℕ → ℝ} (hg : Monotone g) {p : ℕ → Prop}
    [DecidablePred p]
    (h : ∀ t < n, A t ω = a → (pullCount A a t ω : ℝ) < g t ∨ ¬ p (pullCount A a t ω)) :
    pullCount A a n ω ≤ ⌈g n⌉₊ + #{s ∈ range n | ¬ p s} := by
  -- the failed tests are counted among the numbers of pulls reached so far
  suffices pullCount A a n ω ≤ ⌈g n⌉₊ + #{s ∈ range (pullCount A a n ω) | ¬ p s} from
    this.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _
      (range_subset_range.2 (pullCount_le a n ω)))) _)
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun t ht ↦ h t (ht.trans n.lt_succ_self)
    have hceil : ⌈g n⌉₊ ≤ ⌈g (n + 1)⌉₊ := Nat.ceil_mono (hg n.le_succ)
    rw [pullCount_add_one]
    split_ifs with hn
    · rcases h n n.lt_succ_self hn with hlt | hp
      · have := Nat.lt_ceil.2 hlt
        omega
      · rw [range_add_one, filter_insert, ite_eq_left hp, card_insert_of_notMem (by simp)]
        omega
    · simpa using ih.trans (Nat.add_le_add_right hceil _)

/-- The number of pulls of arm `a` before round `t` depends only on the actions of the rounds before
`t`. -/
lemma pullCount_congr_of_forall_lt {Ω' : Type*} {A' : ℕ → Ω' → α} {ω : Ω} {ω' : Ω'} {t : ℕ}
    (hA : ∀ s < t, A s ω = A' s ω') (a : α) : pullCount A a t ω = pullCount A' a t ω' := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pullCount_add_one, pullCount_add_one, ih fun s hs ↦ hA s (by omega), hA t (by omega)]

/-- If arm `a` has been pulled more than `i` times before round `t`, its `(i + 1)`-th pull happens
at a round before `t`. -/
lemma stepsUntil_lt_of_lt_pullCount {i t : ℕ} (hi : i < pullCount A a t ω) :
    stepsUntil A a (i + 1) ω < t := by
  obtain _ | t := t
  · simp at hi
  exact ((stepsUntil_mono a ω i.succ_ne_zero hi).trans (stepsUntil_pullCount_le ω a t)).trans_lt
    (by exact_mod_cast t.lt_succ_self)

/-- Among the first `N_t(c)` rounds that play `c`, the second sequence `B` is `a` at as many rounds
as the pair `(c, a)` is played before round `t`. The `(i + 1)`-th round that plays `c` is
`stepsUntil C c (i + 1)`. -/
lemma pullCount_comp_stepsUntil {γ : Type*} [DecidableEq γ] (C : ℕ → Ω → γ) (B : ℕ → Ω → α) (c : γ)
    (a : α) (t : ℕ) (ω : Ω) :
    pullCount (fun i ω ↦ B (stepsUntil C c (i + 1) ω).toNat ω) a (pullCount C c t ω) ω =
      pullCount (fun s ω ↦ (C s ω, B s ω)) (c, a) t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pullCount_add_one (A := fun s ω ↦ (C s ω, B s ω)), ← ih]
    by_cases hc : C t ω = c
    · subst hc
      rw [pullCount_action_eq_pullCount_add_one, pullCount_add_one,
        ← pullCount_action_eq_pullCount_add_one, stepsUntil_pullCount_eq]
      by_cases ha : B t ω = a <;> simp [ha]
    · simp [pullCount_eq_pullCount_of_action_ne hc, hc]

/-- The number of pulls of `a` before round `n`, cast to an additive commutative monoid with one, is
the sum over the rounds `t < n` of the indicators of the events that round `t` plays `a`. -/
lemma natCast_pullCount_eq_sum_indicator {R : Type*} [AddCommMonoidWithOne R] (A : ℕ → Ω → α)
    (a : α) (n : ℕ) (ω : Ω) :
    (pullCount A a n ω : R) = ∑ t ∈ range n, (A t ⁻¹' {a}).indicator 1 ω := by
  simp [pullCount_eq_sum, Set.indicator]

/-- The events that the action of round `n` is `p.1` and that `p.1` was pulled `p.2` times before
round `n` are pairwise disjoint. -/
lemma pairwise_disjoint_action_eq_and_pullCount_eq (A : ℕ → Ω → α) (n : ℕ) :
    Pairwise (Disjoint on fun p : α × ℕ ↦ {ω | A n ω = p.1 ∧ pullCount A p.1 n ω = p.2}) := by
  refine fun p q hpq ↦ Set.disjoint_left.2 fun ω hp hq ↦ hpq ?_
  have h1 : p.1 = q.1 := hp.1.symm.trans hq.1
  exact Prod.ext h1 (hp.2.symm.trans (h1 ▸ hq.2))

/-- The events that the action of round `n` is `p.1` and that `p.1` was pulled `p.2` times before
round `n` cover the whole space. -/
lemma iUnion_action_eq_and_pullCount_eq (A : ℕ → Ω → α) (n : ℕ) :
    ⋃ p : α × ℕ, {ω | A n ω = p.1 ∧ pullCount A p.1 n ω = p.2} = Set.univ :=
  Set.eq_univ_of_forall fun ω ↦
    Set.mem_iUnion.2 ⟨(A n ω, pullCount A (A n ω) n ω), rfl, rfl⟩

/-- The arms of a finite set `S` have been pulled at most `n` times in total in a history of `n`
rounds: every round plays at most one of them. -/
lemma sum_pullCount'_le {𝓞 𝓨 : Type*} (S : Finset α) (n : ℕ) (h : Hist 𝓞 α 𝓨 n) :
    ∑ a ∈ S, pullCount' n h a ≤ n := by
  simp_rw [pullCount'_eq_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ 1 fun s _ ↦ ?_).trans_eq (by simp)
  rw [sum_ite_eq]
  split_ifs <;> simp

/-- Two rounds play different arms or see different numbers of previous pulls of their arm: the
map `t ↦ (pullCount A (A t ω) t ω, A t ω)` is injective. In the array model, the round `t` reads
the observation number `pullCount A (A t ω) t ω` of the arm `A t ω`, so no entry of the table of
observations is read twice. -/
lemma injective_pullCount_action (A : ℕ → Ω → α) (ω : Ω) :
    Injective fun t ↦ (pullCount A (A t ω) t ω, A t ω) := by
  have key (t t' : ℕ) (ht : t < t') (ha : A t ω = A t' ω) :
      pullCount A (A t ω) t ω < pullCount A (A t' ω) t' ω := by
    rw [← ha]
    calc pullCount A (A t ω) t ω < pullCount A (A t ω) (t + 1) ω := by
          simp only [pullCount_action_eq_pullCount_add_one, Nat.lt_add_one]
    _ ≤ pullCount A (A t ω) t' ω := pullCount_mono _ ht ω
  intro t t' h
  simp only [Prod.mk.injEq] at h
  rcases lt_trichotomy t t' with htt | htt | htt
  · exact absurd h.1 (key t t' htt h.2).ne
  · exact htt
  · exact absurd h.1.symm (key t' t htt h.2.symm).ne

/-- The arms of a finite set `S` have been pulled at most `n` times in total before round `n`:
every round plays at most one of them. -/
lemma sum_pullCount_le (S : Finset α) (n : ℕ) (ω : Ω) : ∑ a ∈ S, pullCount A a n ω ≤ n := by
  simpa only [pullCount_eq_pullCount' (O := fun _ _ ↦ ()) (R' := fun _ _ ↦ ())] using
    sum_pullCount'_le S n _

/-- The number of pulls of an arm before round `n` is the number of visits of the sequence of
actions to this arm at the times `0, …, n - 1`, Tau Ceti's `TauCeti.visitCount`. -/
lemma pullCount_eq_visitCount (a : α) (n : ℕ) (ω : Ω) :
    pullCount A a n ω = TauCeti.visitCount (fun s ↦ A s ω) a n := by
  rw [pullCount_eq_sum, TauCeti.visitCount_eq_count, Nat.count_eq_card_filter_range, card_filter]

/-- The number of pulls of an arm before round `n` is measurable as soon as the actions of the first
`n` rounds are. LML's `measurable_pullCount` asks for the measurability of all the actions. -/
lemma measurable_pullCount_of_forall_lt {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSingletonClass α] (hA : ∀ s < n, Measurable (A s)) (a : α) :
    Measurable (pullCount A a n) := by
  simp_rw [funext (pullCount_eq_sum (A := A) a n)]
  exact Finset.measurable_sum _ fun s hs ↦ Measurable.ite
    (hA s (mem_range.1 hs) (measurableSet_singleton a)) measurable_const measurable_const

/-- The number of pulls of an arm before a measurable random time is measurable. LML's
`measurable_uncurry_pullCount_comp`, where the arm is random too, asks for countably many arms. -/
@[fun_prop]
lemma measurable_pullCount_comp [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hA : ∀ t, Measurable (A t)) {τ : Ω → ℕ} (hτ : Measurable τ) (a : α) :
    Measurable fun ω ↦ pullCount A a (τ ω) ω :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ pullCount A a p.1 p.2)
    (measurable_pullCount hA a)).comp (hτ.prodMk measurable_id)

/-- `∑_a N_a(n) f(a) = ∑_{s < n} f(A_s)` for an `ℝ≥0∞`-valued function `f`: a sum over the rounds
of a function of the arm played, regrouped arm by arm, for any set of arms. For finitely many arms,
this is LML's `sum_pullCount_mul`. -/
lemma tsum_pullCount_mul (ω : Ω) (f : α → ℝ≥0∞) (n : ℕ) :
    ∑' a, (pullCount A a n ω : ℝ≥0∞) * f a = ∑ s ∈ range n, f (A s ω) := by
  simp_rw [pullCount_eq_sum, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  simp [ite_mul, eq_comm (a := A _ ω)]

/-- An arm has been pulled at most `n` times in a history of length `n`. This is the history form of
LML's `pullCount_le`. -/
lemma pullCount'_le {𝓞 𝓨 : Type*} (n : ℕ) (h : Hist 𝓞 α 𝓨 n) (a : α) : pullCount' n h a ≤ n := by
  simpa [pullCount'] using card_filter_le univ fun s ↦ (h s).action = a

variable [Fintype α]

/-- `∑_x N_K(x) = K` with the counts cast to `R`: every round before `K` plays exactly one
arm. -/
lemma sum_natCast_pullCount {R : Type*} [AddCommMonoidWithOne R] (ω : Ω) (K : ℕ) :
    ∑ a, (pullCount A a K ω : R) = K := by
  rw [← Nat.cast_sum, sum_pullCount]

/-- If the frequencies `N_n(a) / n` of the actions converge to `x a`, then `x` has sum `1`. -/
lemma sum_eq_one_of_tendsto_pullCount_div {x : α → ℝ} {ω : Ω}
    (hx : ∀ a, Tendsto (fun n : ℕ ↦ (pullCount A a n ω : ℝ) / n) atTop (𝓝 (x a))) :
    ∑ a, x a = 1 := by
  have h := tendsto_finsetSum univ fun a _ ↦ hx a
  simp_rw [← sum_div, sum_natCast_pullCount] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (div_self (Nat.cast_ne_zero.2 hn)).symm

/-- `∑_a N_a f(a) = ∑_{s < n} f(A_s)` for the pull counts `N_a = pullCount' n h a` and the actions
`A_s` of a history `h` of length `n`: a sum over the rounds of a function of the arm played,
regrouped arm by arm. This is the history form of LML's `sum_pullCount_mul`. -/
lemma sum_pullCount'_mul {𝓞 R' R : Type*} [NonAssocSemiring R] (n : ℕ) (h : Hist 𝓞 α R' n)
    (f : α → R) : ∑ a, pullCount' n h a * f a = ∑ s : Fin n, f (h s).action := by
  simp_rw [pullCount', card_eq_sum_ones]
  push_cast
  simp_rw [sum_mul, one_mul]
  exact sum_fiberwise' univ (fun s ↦ (h s).action) f

/-- After `n ≠ 0` rounds with history `h`, the proportions of pulls `N_a(h) / n` are in the
probability simplex. -/
lemma pullCount'_div_mem_simplex {𝓞 𝓨 : Type*} {n : ℕ} (h : Hist 𝓞 α 𝓨 n) (hn : n ≠ 0) :
    (fun a ↦ (pullCount' n h a : ℝ) / n) ∈ simplex α := by
  refine mem_simplex_iff.2 ⟨fun a ↦ by positivity, ?_⟩
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_pullCount', div_self (Nat.cast_ne_zero.2 hn)]

/-- `∏_a f(a) ^ N_t(a) = ∏_{s < t} f(A_s)`: the product over the rounds of a function of the arm
played, regrouped arm by arm. This is the multiplicative form of LML's `sum_pullCount_mul`. -/
lemma prod_pow_pullCount {M : Type*} [CommMonoid M] (ω : Ω) (f : α → M) (t : ℕ) :
    ∏ a, f a ^ pullCount A a t ω = ∏ s ∈ range t, f (A s ω) := by
  simp_rw [pullCount, ← prod_const]
  exact prod_fiberwise' (range t) (A · ω) f

/-- `∑_a N_n(c, a) = N_n(c)`: the rounds that play `c` are those that play a pair `(c, a)`, for the
pairs of the actions `C` and of a second sequence `A`, such as the feedback of the rounds. -/
lemma sum_pullCount_prodMk {γ : Type*} [DecidableEq γ] (C : ℕ → Ω → γ) (A : ℕ → Ω → α) (c : γ)
    (n : ℕ) (ω : Ω) :
    ∑ a, pullCount (fun s ω ↦ (C s ω, A s ω)) (c, a) n ω = pullCount C c n ω := by
  simp_rw [pullCount_eq_sum, Prod.mk.injEq, ite_and]
  rw [sum_comm]
  simp

/-- `∏_{s < t} f(N_s(A_s)) = ∏_a ∏_{j < N_t(a)} f(j)`: the product over the rounds of a function of
the number of previous pulls of the arm played is, arm by arm, its product over `0, …, N_t(a) - 1`.
This is the multiplicative form of LML's `sum_comp_pullCount`. -/
lemma prod_comp_pullCount {M : Type*} [CommMonoid M] (f : ℕ → M) (t : ℕ) (ω : Ω) :
    ∏ s ∈ range t, f (pullCount A (A s ω) s ω) = ∏ a, ∏ j ∈ range (pullCount A a t ω), f j := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hf : f (pullCount A (A n ω) n ω) =
        ∏ a, if A n ω = a then f (pullCount A a n ω) else 1 := by simp
    simp_rw [prod_range_succ, ih, hf, ← prod_mul_distrib, pullCount_add_one]
    refine prod_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp [prod_range_succ]

/-- `∏_{s < t} (N_s(A_s) + 1) = ∏_a N_t(a)!`. -/
lemma prod_range_pullCount_action_add_one (t : ℕ) (ω : Ω) :
    ∏ s ∈ range t, (pullCount A (A s ω) s ω + 1) = ∏ a, (pullCount A a t ω)! := by
  simp_rw [prod_comp_pullCount (fun j ↦ j + 1), prod_range_add_one_eq_factorial]

/-- Before round `Fintype.card α`, some arm has not been pulled yet. -/
lemma exists_pullCount_eq_zero_of_lt_card (hn : n < Fintype.card α) :
    ∃ b, pullCount A b n ω = 0 := by
  by_contra! h0
  have : Fintype.card α ≤ n := calc
    Fintype.card α = ∑ _ : α, 1 := by simp
    _ ≤ ∑ a, pullCount A a n ω := sum_le_sum fun a _ ↦ Nat.one_le_iff_ne_zero.mpr (h0 a)
    _ = n := sum_pullCount
  omega

/-- If every round before `Fintype.card α` plays an arm that has not been pulled before, then every
arm is pulled exactly once during the first `Fintype.card α` rounds. -/
lemma pullCount_card_eq_one_of_forall_pullCount_action_eq_zero
    (hA : ∀ n < Fintype.card α, pullCount A (A n ω) n ω = 0) (a : α) :
    pullCount A a (Fintype.card α) ω = 1 := by
  -- The arms played during the first `Fintype.card α` rounds are pairwise distinct.
  have h_inj : Set.InjOn (A · ω) (range (Fintype.card α)) := by
    intro s hs t ht hst
    by_contra hne
    wlog hlt : s < t generalizing s t
    · exact this ht hs hst.symm (Ne.symm hne) (by omega)
    exact pullCount_eq_zero_iff.mp (hA t (by simpa using ht)) s hlt hst
  -- Hence every arm is played during those rounds, at a single round.
  have h_univ : (range (Fintype.card α)).image (A · ω) = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn h_inj, card_range])
  obtain ⟨s, hs, rfl⟩ := mem_image.mp (h_univ ▸ mem_univ a)
  exact pullCount_eq_one_iff.mpr
    ⟨s, by simpa using hs, rfl, fun t ht hts ↦ h_inj (by simpa using ht) hs hts⟩

end LMLExplore

namespace LMLExplore

section Integral

variable {α Ω : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : ℕ → Ω → α}

/-- The expected number of pulls of `a` before `n` is `∑_{t < n} P(A t = a)`. -/
theorem integral_pullCount_eq_sum [IsFiniteMeasure P] (hA : ∀ t, Measurable (A t)) (a : α)
    (n : ℕ) : ∫ ω, (pullCount A a n ω : ℝ) ∂P = ∑ t ∈ range n, P.real (A t ⁻¹' {a}) := by
  simp_rw [natCast_pullCount_eq_sum_indicator]
  exact integral_finsetSum_indicator_one (fun t _ ↦ hA t (measurableSet_singleton a))
    fun _ _ ↦ measure_ne_top _ _

/-- The expected number of pulls of `a` before `n` is `∑_{t < n} P(A t = a)`, in `ℝ≥0∞`. -/
theorem lintegral_pullCount_eq_sum (hA : ∀ t, Measurable (A t)) (a : α) (n : ℕ) :
    ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P = ∑ t ∈ range n, P (A t ⁻¹' {a}) := by
  simp_rw [natCast_pullCount_eq_sum_indicator]
  exact lintegral_finsetSum_indicator_one fun t _ ↦ hA t (measurableSet_singleton a)

/-- The expected number of rounds before `n` that do not play `a` is `∑_{t < n} P(A t ≠ a)`. -/
theorem sum_probReal_preimage_compl_eq_sub_integral_pullCount [IsProbabilityMeasure P]
    (hA : ∀ t, Measurable (A t)) (a : α) (n : ℕ) :
    ∑ t ∈ range n, P.real (A t ⁻¹' {a}ᶜ) = n - ∫ ω, (pullCount A a n ω : ℝ) ∂P := by
  rw [integral_pullCount_eq_sum hA]
  simp_rw [Set.preimage_compl, probReal_compl_eq_one_sub (hA _ (measurableSet_singleton a))]
  simp

/-- If from round `t₀` on, round `t` plays another action than `a` with probability at most `f t`,
for a summable nonnegative `f`, then for every `n` the expected number of rounds before `n` that do
not play `a` is at most `t₀ + ∑' t, f t`. -/
theorem integral_sub_pullCount_le_add_tsum [IsProbabilityMeasure P] (hA : ∀ t, Measurable (A t))
    {a : α} {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ t, 0 ≤ f t) {t₀ : ℕ}
    (h : ∀ t, t₀ ≤ t → P.real (A t ⁻¹' {a}ᶜ) ≤ f t) (n : ℕ) :
    ∫ ω, ((n : ℝ) - pullCount A a n ω) ∂P ≤ t₀ + ∑' t, f t := by
  rw [integral_sub (integrable_const _) (integrable_pullCount hA a n)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← sum_probReal_preimage_compl_eq_sub_integral_pullCount hA]
  -- each round before `t₀` contributes at most `1`, and each later round `t` at most `f t`
  have hround (t : ℕ) : P.real (A t ⁻¹' {a}ᶜ) ≤ (if t < t₀ then 1 else 0) + f t := by
    rcases lt_or_ge t t₀ with ht | ht
    · simpa [ht] using measureReal_le_one.trans (le_add_of_nonneg_right (hf0 t))
    · simpa [not_lt.2 ht] using h t ht
  calc ∑ t ∈ range n, P.real (A t ⁻¹' {a}ᶜ)
      _ ≤ ∑ t ∈ range n, ((if t < t₀ then 1 else 0) + f t) := sum_le_sum fun t _ ↦ hround t
      _ ≤ t₀ + ∑' t, f t := by
        rw [sum_add_distrib, sum_boole]
        gcongr
        · exact_mod_cast (card_le_card (s := {t ∈ range n | t < t₀}) (t := range t₀)
            fun t ht ↦ mem_range.2 (mem_filter.1 ht).2).trans (card_range t₀).le
        · exact hf.sum_le_tsum _ fun t _ ↦ hf0 t

/-- The expected number of pulls of `a` before `n` is the same whether computed as a lower Lebesgue
integral in `ℝ≥0∞` or as a Bochner integral in `ℝ`. -/
theorem lintegral_pullCount_eq_ofReal_integral [IsFiniteMeasure P] (hA : ∀ t, Measurable (A t))
    (a : α) (n : ℕ) :
    ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (pullCount A a n ω : ℝ) ∂P) := by
  have hint : Integrable (fun ω ↦ (pullCount A a n ω : ℝ)) P :=
    .of_bound (by fun_prop) n (ae_of_all _ fun ω ↦ by simpa using pullCount_le a n ω)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  simp

/-- A finite bound on the expected number of pulls of `a` before `n`, computed as a lower Lebesgue
integral in `ℝ≥0∞`, bounds the Bochner integral in `ℝ` by its real part. -/
theorem integral_pullCount_le_toReal [IsFiniteMeasure P] (hA : ∀ t, Measurable (A t)) {a : α}
    {n : ℕ} {r : ℝ≥0∞} (h : ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P ≤ r) (hr : r ≠ ∞) :
    ∫ ω, (pullCount A a n ω : ℝ) ∂P ≤ r.toReal := by
  rw [lintegral_pullCount_eq_ofReal_integral hA] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hr).1 h

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- If `σ ≤ τ` almost surely, for random times in `WithTop ℕ` with `τ` almost surely finite, then
the expected number of pulls of an arm before `σ` is at most that before `τ`. -/
theorem lintegral_pullCount_untopA_mono (a : α) {σ τ : Ω → WithTop ℕ} (hστ : σ ≤ᵐ[P] τ)
    (hτ : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∫⁻ ω, (pullCount A a (σ ω).untopA ω : ℝ≥0∞) ∂P ≤
      ∫⁻ ω, (pullCount A a (τ ω).untopA ω : ℝ≥0∞) ∂P := by
  refine lintegral_mono_ae ?_
  filter_upwards [hστ, hτ] with ω hσω hω
  exact_mod_cast pullCount_mono a (WithTop.untopA_mono hω hσω) ω

/-- The number of pulls of an arm before a measurable random time `τ ≤ n` is integrable. -/
theorem integrable_pullCount_of_le [IsFiniteMeasure P] (hA : ∀ t, Measurable (A t)) (a : α)
    {τ : Ω → ℕ} (hτ : Measurable τ) {n : ℕ} (hτn : ∀ ω, τ ω ≤ n) :
    Integrable (fun ω ↦ (pullCount A a (τ ω) ω : ℝ)) P :=
  .of_bound (measurable_from_nat.comp (measurable_pullCount_comp hA hτ a)).aestronglyMeasurable n
    (ae_of_all _ fun ω ↦ by simpa using (pullCount_le a _ ω).trans (hτn ω))

/-- **Markov's inequality for the rounds that do not play an arm.** If the rounds before `n ≠ 0`
play the arms other than `a` at most `δ n / 2` times in expectation, then `a` is played in at most
half of the rounds with probability at most `δ`. -/
theorem measureReal_two_mul_pullCount_le_le [IsFiniteMeasure P] (hA : ∀ t, Measurable (A t)) {a : α}
    {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (h : ∫ ω, ((n : ℝ) - pullCount A a n ω) ∂P ≤ δ * n / 2) :
    P.real {ω | 2 * pullCount A a n ω ≤ n} ≤ δ := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hsub : {ω | 2 * pullCount A a n ω ≤ n} ⊆ {ω | (n : ℝ) / 2 ≤ n - pullCount A a n ω} :=
    fun ω (hω : 2 * pullCount A a n ω ≤ n) ↦ by
      have : 2 * (pullCount A a n ω : ℝ) ≤ n := by exact_mod_cast hω
      rw [Set.mem_ofPred_eq]
      linarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω ↦ sub_nonneg.2 (Nat.cast_le.2 (pullCount_le a n ω)))
    ((integrable_const _).sub (integrable_pullCount hA a n)) ((n : ℝ) / 2)
  refine (measureReal_mono hsub).trans (le_of_mul_le_mul_left ?_ (half_pos hn0))
  linarith

/-- **Markov's inequality for the pulls of an arm.** If the arm `a` is pulled at most `δ n / 2`
times in expectation before round `n ≠ 0`, then `a` is played in more than half of the rounds with
probability at most `δ`. -/
theorem measureReal_lt_two_mul_pullCount_le [IsFiniteMeasure P] (hA : ∀ t, Measurable (A t)) {a : α}
    {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (h : ∫ ω, (pullCount A a n ω : ℝ) ∂P ≤ δ * n / 2) :
    P.real {ω | n < 2 * pullCount A a n ω} ≤ δ := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hsub : {ω | n < 2 * pullCount A a n ω} ⊆ {ω | (n : ℝ) / 2 ≤ pullCount A a n ω} :=
    fun ω (hω : n < 2 * pullCount A a n ω) ↦ by
      have : (n : ℝ) < 2 * (pullCount A a n ω : ℝ) := by exact_mod_cast hω
      rw [Set.mem_ofPred_eq]
      linarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
    (integrable_pullCount hA a n) ((n : ℝ) / 2)
  refine (measureReal_mono hsub).trans (le_of_mul_le_mul_left ?_ (half_pos hn0))
  linarith

/-- The integral of `f` over a measurable set `B` is the sum of its integrals over the
intersections of `B` with the events that the action of round `n` is `p.1` and that `p.1` was
pulled `p.2` times before. -/
theorem setLIntegral_eq_tsum_action_eq_and_pullCount_eq [Countable α]
    (hA : ∀ t, Measurable (A t)) (n : ℕ) {B : Set Ω} (hB : MeasurableSet B) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in B, f ω ∂P =
      ∑' p : α × ℕ, ∫⁻ ω in {ω | A n ω = p.1 ∧ pullCount A p.1 n ω = p.2} ∩ B, f ω ∂P := by
  have hE (p : α × ℕ) :
      MeasurableSet ({ω | A n ω = p.1 ∧ pullCount A p.1 n ω = p.2} ∩ B) :=
    (measurableSet_action_eq_and_pullCount_eq hA n p.1 p.2).inter hB
  have h_disj : Pairwise (Disjoint on
      fun p : α × ℕ ↦ {ω | A n ω = p.1 ∧ pullCount A p.1 n ω = p.2} ∩ B) :=
    fun p q hpq ↦ (pairwise_disjoint_action_eq_and_pullCount_eq A n hpq).mono
      Set.inter_subset_left Set.inter_subset_left
  rw [← lintegral_iUnion hE h_disj, ← Set.iUnion_inter, iUnion_action_eq_and_pullCount_eq,
    Set.univ_inter]

/-- The measure of a measurable set `B` is the sum of the measures of its intersections with the
events that the action of round `n` is `p.1` and that `p.1` was pulled `p.2` times before. -/
theorem measure_eq_tsum_action_eq_and_pullCount_eq [Countable α] (hA : ∀ t, Measurable (A t))
    (n : ℕ) {B : Set Ω} (hB : MeasurableSet B) :
    P B = ∑' p : α × ℕ, P ({ω | A n ω = p.1 ∧ pullCount A p.1 n ω = p.2} ∩ B) := by
  simpa only [setLIntegral_one] using
    setLIntegral_eq_tsum_action_eq_and_pullCount_eq (P := P) hA n hB fun _ ↦ 1

variable [Fintype α] [IsProbabilityMeasure P]

/-- The expected numbers of pulls of the arms before `n` add up to `n`. -/
theorem sum_integral_pullCount (hA : ∀ t, Measurable (A t)) (n : ℕ) :
    ∑ a, ∫ ω, (pullCount A a n ω : ℝ) ∂P = n := by
  rw [← integral_finsetSum _ fun a _ ↦ integrable_pullCount hA a n]
  simp [← Nat.cast_sum, sum_pullCount]

/-- For every arm `a₁`, some other arm is pulled at most `n / (Fintype.card α - 1)` times in
expectation before `n`. -/
theorem exists_ne_integral_pullCount_le [Nontrivial α] (hA : ∀ t, Measurable (A t)) (a₁ : α)
    (n : ℕ) : ∃ i ≠ a₁, ∫ ω, (pullCount A i n ω : ℝ) ∂P ≤ n / (Fintype.card α - 1) := by
  have hk : 1 < Fintype.card α := Fintype.one_lt_card
  have hne : (univ.erase a₁).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨i, hi, hTi⟩ : ∃ i ∈ univ.erase a₁,
      ∫ ω, (pullCount A i n ω : ℝ) ∂P ≤ n / (Fintype.card α - 1) := by
    refine exists_le_of_sum_le hne ?_
    have hconst : ∑ _a ∈ univ.erase a₁, (n : ℝ) / (Fintype.card α - 1) = n := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
      have : (Fintype.card α : ℝ) - 1 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast hk.ne'
      field_simp
    rw [hconst, ← sum_integral_pullCount (P := P) hA n]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun a _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  exact ⟨i, ne_of_mem_erase hi, hTi⟩

end Integral

end LMLExplore
