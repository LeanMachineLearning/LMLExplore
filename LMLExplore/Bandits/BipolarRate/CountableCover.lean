/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.TestAlgorithm
public import LMLExplore.EValues.BipolarRate.CountableCover
public import LMLExplore.Probability.ProductMeasure.Blocks
import Mathlib.Analysis.PSeries
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Basic
import LMLExplore.Data.EReal.Operations
import LMLExplore.EValues.BipolarRate.SequentialTest
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FiniteActions
import LMLExplore.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Algorithms that attain the bipolar rate along countable covers

A bandit `κ` with countably many arms and observations in any measurable space `𝓧`, and a set `Λ`
of alternative bandits. The arm `a` is the informative one: it is the worse arm at `κ` and the
better arm at every `ν ∈ Λ`. Algorithms that pull the other arms at most `n ^ p` times in
expectation at each `ν ∈ Λ`, for every `p > 0` and every large `n`, pull `a` at least `c log n`
times in expectation at `κ` for every `c` with `c d_σ < 1` and every large `n`, with
`d_σ = sigmaBipolarRate (κ a) {ν a | ν ∈ Λ}` the bipolar rate along countable covers
(`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_sigmaBipolarRate`, when the
bandits of `Λ` differ from `κ` at `a` only). This file proves that the constant `1 / d_σ` is
attained within any factor [EVR26, Note 47, Theorem 2 and Corollary 3, part 2]: for every `c`
with `1 < c d_σ` there is an algorithm that pulls `a` at most `c log n` times in expectation at
`κ` for every large `n`, and pulls the other arms a bounded number of times in expectation at each
`ν ∈ Λ`, with a bound that depends on `ν`.

The algorithm runs one test for each piece `S k` of a countable cover of the laws `ν a`,
`ν ∈ Λ`, whose pieces all have a bipolar rate above `θ`, with `1 < c θ`. The test `k` sums a
bounded function `v k` over the blocks of `m k` observations of `a`, where `exp (v k)` is a bet of
expectation at most `1` under the `m k`-fold products of the members of `S k` and `v k` has mean
above `m k θ` under the law of `a` at `κ`. It is run from the sample size `N k` on: the
observations of `a`, `s` in number, pass the tests
(`LMLExplore.Bandits.PassesBlockTests`) if every sum with `N k ≤ s` is at least `s θ`.
The algorithm `blockTestsAlgorithm` plays the other arm `b` at round `t` if `a` has been pulled at
least `g t` times and its observations pass the tests, and plays `a` otherwise, with
`g t = ⌈q log (t + 1) / θ⌉` and `1 < q < c θ`.

* **At `κ`** (`Learning.IsAlgEnvSeq.lintegral_pullCount_blockTestsAlgorithm_le`): every pull of
  `a` beyond the first `g n` happens at a sample size whose sample fails the tests, so
  `E_κ[N_a(n)]` is at most `g n` plus the expected number of sample sizes that fail. By
  Hoeffding's inequality, the test `k` fails at the sample size `s` with a summable probability
  (`ProbabilityTheory.tsum_measure_sum_seqBlock_lt_ne_top`), and the sample sizes `N k` are chosen
  so that the total over `k` and `s ≥ N k` is at most `1`
  (`LMLExplore.Bandits.tsum_measure_not_passesBlockTests_le`,
  `ENNReal.exists_tsum_tsum_nat_add_lt`).
* **At `ν ∈ Λ`** (`Learning.IsAlgEnvSeq.measure_action_preimage_compl_blockTestsAlgorithm_le`):
  with `ν a` in the piece `S k`, from the first round `t` with `N k ≤ g t` on, playing `b` at round
  `t` needs the product of the bets `exp (v k)` to reach `exp (g t θ) ≥ (t + 1) ^ q`, which by
  Ville's inequality has probability at most `(t + 1) ^ (-q)`, of finite sum over `t`.

## Main definitions

* `LMLExplore.Bandits.PassesBlockTests m v N θ s x`: for every `k` with `N k ≤ s`, the sum of
  `v k` over the complete blocks of `m k` terms among the first `s` terms of `x` is at least `s θ`.
* `LMLExplore.Bandits.blockTestsAlgorithm a b x₀ hv N θ g`: the algorithm that plays `b` at round
  `t` if `a` has been pulled at least `g t` times and its observations pass the tests, and `a`
  otherwise.

## Main statements

* `LMLExplore.Bandits.tsum_measure_not_passesBlockTests_le`: the probabilities of failing the tests
  at the sample sizes `s` have a sum over `s` at most the sum over `k` of the probabilities that the
  test `k` fails at the sample sizes `s ≥ N k`.
* `Learning.IsAlgEnvSeq.lintegral_pullCount_blockTestsAlgorithm_le`: for `a ≠ b` and monotone `g`,
  along a run on the bandit `κ`, the expected number of pulls of `a` before round `n` is at most
  `g n` plus the sum over `s < n` of the probabilities that `s` i.i.d. observations of `κ a` fail
  the tests.
* `Learning.IsAlgEnvSeq.measure_action_preimage_compl_blockTestsAlgorithm_le`: for `θ ≥ 0` and a
  bet `exp (v k)` of expectation at most `1` under `(ν a) ^ (m k)`, along a run on the bandit `ν`,
  every round `t` with `N k ≤ g t` plays an arm other than `a` with probability at most
  `exp (-(g t θ))`.
* `LMLExplore.Bandits.exists_integral_pullCount_le_mul_log_and_exists_integral_sub_pullCount_le`:
  [EVR26, Note 47, Corollary 3, part 2] with at least two arms, for every real `c` with
  `1 < c d_σ` there is an algorithm with `E_κ[N_a(n)] ≤ c log n` for every large `n`, and, for each
  `ν ∈ Λ`, a constant `C` with `E_ν[n - N_a(n)] ≤ C` for all `n`.

## Implementation notes

[EVR26, Note 47, Theorem 2] forces `(1 + ε) log t / θ` pulls of `a`, tests the sample of each size
against the first `J(n)` pieces with a schedule `J` built from explicit Hoeffding constants, and
truncates the bets to make them bounded. Here the bets of `ProbabilityTheory.exists_bounded_bet`
are already bounded, the schedule is given by the sample sizes `N k` from which each test is run,
chosen from the summability of the probabilities of failure only, and the forced number of pulls is
`⌈q log (t + 1) / θ⌉`. The bounds are proved in LML's array model, where the observations of `a`
are the first entries of its row (`LMLExplore.Bandits.ArrayModel.action_ae_all_eq_ite_armTest`),
and transferred to every run through the laws of the actions.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 47,
  `results/47-regret-constants-one-sided-models.md`, Theorem 2 and Corollary 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Learning Finset
open scoped ENNReal

namespace LMLExplore.Bandits

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m : ℕ → ℕ} {v : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ}
  {N : ℕ → ℕ} {θ : ℝ} {s : ℕ} {x x' : ℕ → 𝓧}

/-! ### The block tests -/

variable (m v N θ) in
/-- The first `s` terms of `x` pass the block tests: for every `k` with `N k ≤ s`, the sum of `v k`
over the complete blocks of `m k` terms among the first `s` terms of `x` is at least `s θ`. -/
def PassesBlockTests (s : ℕ) (x : ℕ → 𝓧) : Prop :=
  ∀ k, N k ≤ s → s * θ ≤ ∑ j ∈ range (s / m k), v k (seqBlock (m k) j x)

lemma passesBlockTests_iff : PassesBlockTests m v N θ s x ↔
    ∀ k, N k ≤ s → s * θ ≤ ∑ j ∈ range (s / m k), v k (seqBlock (m k) j x) :=
  Iff.rfl

/-- Whether the first `s` terms pass the block tests depends only on these terms. -/
lemma passesBlockTests_congr (h : ∀ i < s, x i = x' i) :
    PassesBlockTests m v N θ s x ↔ PassesBlockTests m v N θ s x' := by
  simp only [passesBlockTests_iff]
  refine forall₂_congr fun k _ ↦ ?_
  rw [sum_congr rfl fun j hj ↦ congrArg (v k) (dependsOn_seqBlock (m k) j fun i hi ↦ h i ?_)]
  -- the block `j < s / m k` ends before the term `s`
  calc i < j * m k + m k := hi.2
    _ = (j + 1) * m k := by ring
    _ ≤ s / m k * m k := Nat.mul_le_mul_right _ (mem_range.1 hj)
    _ ≤ s := Nat.div_mul_le_self s (m k)

lemma measurableSet_passesBlockTests (hv : ∀ k, Measurable (v k)) (s : ℕ) :
    MeasurableSet {x : ℕ → 𝓧 | PassesBlockTests m v N θ s x} := by
  simp only [passesBlockTests_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
    measurable_const (Finset.measurable_sum _ fun j _ ↦ (hv k).comp (measurable_seqBlock _ j))

/-- **The failures of the block tests.** For every measure on sequences, the measures of the events
that the first `s` terms fail the block tests have a sum over `s` at most the sum over `k` of the
measures of the events that the test `k` fails at the sample sizes `s + N k`. -/
theorem tsum_measure_not_passesBlockTests_le (μ : Measure (ℕ → 𝓧)) :
    ∑' s, μ {x | ¬ PassesBlockTests m v N θ s x} ≤
      ∑' k, ∑' s, μ {x | ∑ j ∈ range ((s + N k) / m k), v k (seqBlock (m k) j x) <
        ((s + N k : ℕ) : ℝ) * θ} := by
  set F : ℕ → ℕ → Set (ℕ → 𝓧) := fun k s ↦
    {x | ∑ j ∈ range (s / m k), v k (seqBlock (m k) j x) < s * θ}
  calc ∑' s, μ {x | ¬ PassesBlockTests m v N θ s x}
      ≤ ∑' s, ∑' k, μ {x | N k ≤ s ∧ x ∈ F k s} := by
        -- failing the tests is failing one of the tests that are run
        refine tsum_le_tsum fun s ↦ (measure_mono fun x hx ↦ ?_).trans (measure_iUnion_le _)
        rw [Set.mem_ofPred_eq, passesBlockTests_iff] at hx
        simp only [not_forall, not_le] at hx
        obtain ⟨k, hk, hlt⟩ := hx
        exact Set.mem_iUnion.2 ⟨k, hk, hlt⟩
    _ = ∑' k, ∑' s, μ {x | N k ≤ s ∧ x ∈ F k s} := tsum_comm
    _ = ∑' k, ∑' s, μ (F k (s + N k)) := by
        -- the test `k` is run only from the sample size `N k` on
        refine tsum_congr fun k ↦ ?_
        rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := N k),
          sum_eq_zero fun s hs ↦ by simp [show ¬ N k ≤ s by simp at hs; omega], zero_add]
        exact tsum_congr fun s ↦ by simp [show N k ≤ s + N k by omega]

/-! ### The algorithm -/

section Algorithm

variable {α : Type*} [MeasurableSpace α] [DecidableEq α] [MeasurableSingletonClass α]

/-- **Testing every piece of a countable cover.** The deterministic algorithm that plays `b` at
round `t` if the arm `a` has been pulled at least `g t` times and its observations, padded by `x₀`
into a sequence, pass the block tests (`PassesBlockTests m v N θ`), and plays `a` otherwise: the
algorithm `armTestAlgorithm` with this test. -/
noncomputable def blockTestsAlgorithm (a b : α) (x₀ : 𝓧) (hv : ∀ k, Measurable (v k))
    (N : ℕ → ℕ) (θ : ℝ) (g : ℕ → ℕ) : Algorithm Unit α 𝓧 :=
  armTestAlgorithm a b x₀ (fun t s y ↦ g t ≤ s ∧ PassesBlockTests m v N θ s (padSeq x₀ y))
    fun _ s ↦ measurable_const.and (measurableSet_setOfPred.1
      ((measurableSet_passesBlockTests hv s).preimage (measurable_padSeq x₀ s)))

/-- `blockTestsAlgorithm` is the algorithm `armTestAlgorithm` with the test that `a` has been
pulled at least `g t` times and that its observations, padded by `x₀`, pass the block tests. -/
lemma blockTestsAlgorithm_def (a b : α) (x₀ : 𝓧) (hv : ∀ k, Measurable (v k)) (N : ℕ → ℕ)
    (θ : ℝ) (g : ℕ → ℕ) :
    blockTestsAlgorithm a b x₀ hv N θ g =
      armTestAlgorithm a b x₀ (fun t s y ↦ g t ≤ s ∧ PassesBlockTests m v N θ s (padSeq x₀ y))
        fun _ s ↦ measurable_const.and (measurableSet_setOfPred.1
          ((measurableSet_passesBlockTests hv s).preimage (measurable_padSeq x₀ s))) :=
  (rfl)

instance (a b : α) (x₀ : 𝓧) (hv : ∀ k, Measurable (v k)) (N : ℕ → ℕ) (θ : ℝ) (g : ℕ → ℕ) :
    (blockTestsAlgorithm a b x₀ hv N θ g).IsDeterministic := by
  rw [blockTestsAlgorithm_def]
  infer_instance

end Algorithm

end LMLExplore.Bandits

namespace Learning.IsAlgEnvSeq

open LMLExplore LMLExplore.Bandits

variable {α 𝓧 Ω : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] [StandardBorelSpace α] {m𝓧 : MeasurableSpace 𝓧}
  {mΩ : MeasurableSpace Ω} {m : ℕ → ℕ} {v : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ}
  {hv : ∀ k, Measurable (v k)} {N : ℕ → ℕ} {θ : ℝ} {g : ℕ → ℕ} {a b : α} {x₀ : 𝓧}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓧} {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- In the array model, almost surely, every round `n` plays `b` if `a` has been pulled at least
`g n` times and the first `N_a(n)` entries of the row of `a` pass the block tests, and `a`
otherwise. -/
private lemma ae_action_eq_ite_row [Nonempty α] (ν : Kernel α 𝓧) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂Bandits.ArrayModel.arrayMeasure ν, ∀ n,
      Bandits.ArrayModel.action (blockTestsAlgorithm a b x₀ hv N θ g) n ω =
        if g n ≤ pullCount (Bandits.ArrayModel.action (blockTestsAlgorithm a b x₀ hv N θ g)) a n ω ∧
          PassesBlockTests m v N θ
            (pullCount (Bandits.ArrayModel.action (blockTestsAlgorithm a b x₀ hv N θ g)) a n ω)
            (fun i ↦ ω.2 i a) then b else a := by
  rw [blockTestsAlgorithm_def]
  filter_upwards [ArrayModel.action_ae_all_eq_ite_armTest ν] with ω hω n
  rw [hω n]
  exact ite_congr (propext (and_congr_right fun _ ↦
    passesBlockTests_congr fun i hi ↦ padSeq_of_lt x₀ _ hi)) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **The pulls of the informative arm at `κ`.** For `a ≠ b` and a monotone `g`, along a run of
`blockTestsAlgorithm` on the bandit `κ`, the expected number of pulls of `a` before round `n` is at
most `g n` plus the sum over `s < n` of the probabilities that `s` i.i.d. observations of `κ a`
fail the block tests. -/
theorem lintegral_pullCount_blockTestsAlgorithm_le {κ : Kernel α 𝓧} [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A Y (blockTestsAlgorithm a b x₀ hv N θ g) (Environment.bandit κ) P)
    (hab : a ≠ b) (hg : Monotone g) (n : ℕ) :
    ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P ≤ g n + ∑ s ∈ range n,
      Measure.infinitePi (fun _ : ℕ ↦ κ a) {x | ¬ PassesBlockTests m v N θ s x} := by
  have : Nonempty α := ⟨a⟩
  classical
  have hA := ArrayModel.isAlgEnvSeq_bandit (blockTestsAlgorithm a b x₀ hv N θ g) κ
  have hrow := Bandits.ArrayModel.hasLaw_row_arrayMeasure κ a
  have hE (s : ℕ) : MeasurableSet {x : ℕ → 𝓧 | ¬ PassesBlockTests m v N θ s x} :=
    (measurableSet_passesBlockTests hv s).compl
  set E : ℕ → Set (Bandits.ArrayModel.ProbSpace α 𝓧) := fun s ↦
    (fun ω i ↦ ω.2 i a) ⁻¹' {x | ¬ PassesBlockTests m v N θ s x} with hE_def
  have hEm (s : ℕ) : MeasurableSet (E s) :=
    (by fun_prop : Measurable fun ω : Bandits.ArrayModel.ProbSpace α 𝓧 ↦ fun i ↦ ω.2 i a) (hE s)
  -- the law of the row of `a` is the i.i.d. law of `κ a`
  have hlaw (s : ℕ) : Bandits.ArrayModel.arrayMeasure κ (E s) =
      Measure.infinitePi (fun _ : ℕ ↦ κ a) {x | ¬ PassesBlockTests m v N θ s x} := by
    rw [← hrow.map_eq, Measure.map_apply_of_aemeasurable hrow.aemeasurable (hE s)]
  rw [h.lintegral_pullCount_eq, ← hA.lintegral_pullCount_eq]
  calc ∫⁻ ω, (pullCount (Bandits.ArrayModel.action _) a n ω : ℝ≥0∞) ∂_
      ≤ ∫⁻ ω, ((g n : ℝ≥0∞) + ∑ s ∈ range n, (E s).indicator 1 ω)
          ∂Bandits.ArrayModel.arrayMeasure κ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_action_eq_ite_row (a := a) (b := b) (x₀ := x₀) (hv := hv) (N := N)
          (θ := θ) (g := g) κ] with ω hω
        -- every pull of `a` beyond the first `g n` is made at a sample size whose sample fails
        -- the tests
        have hle := pullCount_le_add_card_filter (A := Bandits.ArrayModel.action _) (ω := ω)
          (n := n) (a := a) hg (p := fun s ↦ ¬ PassesBlockTests m v N θ s fun i ↦ ω.2 i a)
          fun t _ hta ↦ by
            rw [hω t] at hta
            split_ifs at hta with hc
            · exact absurd hta.symm hab
            rwa [not_and_or, not_le] at hc
        have hcard : ∑ s ∈ range n,
            (E s).indicator (1 : Bandits.ArrayModel.ProbSpace α 𝓧 → ℝ≥0∞) ω =
            #{s ∈ range n | ¬ PassesBlockTests m v N θ s fun i ↦ ω.2 i a} := by
          simp only [hE_def, Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq,
            Pi.one_apply, sum_boole]
        rw [hcard]
        exact_mod_cast hle
    _ = g n + ∑ s ∈ range n, Measure.infinitePi (fun _ : ℕ ↦ κ a)
          {x | ¬ PassesBlockTests m v N θ s x} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun s _ ↦ measurable_one.indicator (hEm s)]
        simp_rw [lintegral_indicator_one (hEm _), hlaw]

/-- **The rounds that do not play the informative arm at an alternative.** For `θ ≥ 0` and a bet
`exp (v k)` of expectation at most `1` under the `m k`-fold product of `ν a`, along a run of
`blockTestsAlgorithm` on the bandit `ν`, every round `t` with `N k ≤ g t` plays an arm other than
`a` with probability at most `exp (-(g t θ))`. -/
theorem measure_action_preimage_compl_blockTestsAlgorithm_le {ν : Kernel α 𝓧} [IsMarkovKernel ν]
    (h : IsAlgEnvSeq O A Y (blockTestsAlgorithm a b x₀ hv N θ g) (Environment.bandit ν) P)
    (hθ : 0 ≤ θ) {k : ℕ}
    (hνv : ∫⁻ x, ENNReal.ofReal (exp (v k x)) ∂Measure.pi (fun _ : Fin (m k) ↦ ν a) ≤ 1)
    {t : ℕ} (ht : N k ≤ g t) :
    P (A t ⁻¹' {a}ᶜ) ≤ ENNReal.ofReal (exp (-(g t * θ))) := by
  have : Nonempty α := ⟨a⟩
  have hA := ArrayModel.isAlgEnvSeq_bandit (blockTestsAlgorithm a b x₀ hv N θ g) ν
  have hrow := Bandits.ArrayModel.hasLaw_row_arrayMeasure ν a
  have hV : Measurable fun y ↦ ENNReal.ofReal (exp (v k y)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (hv k))
  set c := ENNReal.ofReal (exp (g t * θ))
  have hS : MeasurableSet {x : ℕ → 𝓧 | ∃ j, c ≤ seqBlockProd (m k)
      (fun y ↦ ENNReal.ofReal (exp (v k y))) j x} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_le measurable_const
      (measurable_seqBlockProd hV j)
  rw [h.measure_action_preimage _ (measurableSet_singleton a).compl,
    ← hA.measure_action_preimage _ (measurableSet_singleton a).compl]
  -- playing another arm needs the product of the bets of the test `k` on the row of `a` to reach
  -- `c`, which has probability at most `c⁻¹` by Ville's inequality
  refine (measure_mono_ae ?_).trans ((Measure.map_apply_of_aemeasurable hrow.aemeasurable hS).symm
    |>.trans_le ?_)
  · filter_upwards [ae_action_eq_ite_row (a := a) (b := b) (x₀ := x₀) (hv := hv) (N := N)
      (θ := θ) (g := g) ν] with ω hω hne
    rw [Set.mem_preimage, hω t] at hne
    split_ifs at hne with hc
    · obtain ⟨hgs, hpass⟩ := hc
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨_, (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 hgs) hθ).trans (hpass k (ht.trans hgs))))).trans_eq
        (seqBlockProd_ofReal_exp (v k) _ _).symm⟩
    · simp at hne
  · rw [hrow.map_eq, exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos _)]
    exact measure_exists_le_seqBlockProd_le (ν a) hV hνv c

end Learning.IsAlgEnvSeq

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α] [StandardBorelSpace α]
  {m𝓧 : MeasurableSpace 𝓧}

/-- **The bipolar rate along countable covers is attained within any factor**
[EVR26, Note 47, Corollary 3, part 2]. Let `κ` be a bandit with at least two arms, countably many
and forming a standard Borel space, `Λ` a set of bandits and `d_σ` the bipolar rate along countable
covers of the law `κ a` of the arm `a` against its laws `ν a` under the bandits `ν ∈ Λ`. For every
real `c` with `1 < c d_σ`, there is an algorithm that pulls `a` at most `c log n` times in
expectation at `κ` for every large `n`, and that, at each `ν ∈ Λ`, pulls the other arms at most
`C` times in expectation before round `n` for every `n`, for a constant `C` that depends on `ν`. -/
theorem exists_integral_pullCount_le_mul_log_and_exists_integral_sub_pullCount_le [Nontrivial α]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ] {Λ : Set (Kernel α 𝓧)} (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (a : α) {c : ℝ} (hc : 1 < (c : EReal) * sigmaBipolarRate (κ a) ((fun ν ↦ ν a) '' Λ)) :
    ∃ alg : Algorithm Unit α 𝓧,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν], ∃ C, ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C := by
  -- Step 1: a real `θ > 0` with `1 < c θ`, a countable cover `S` of the laws of `a` under the
  -- alternatives whose pieces all have bipolar rates above `θ`, and an exponent `1 < q < c θ`
  obtain ⟨θ, hθ0, hcθ, hθd⟩ := EReal.exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul
    (sigmaBipolarRate_nonneg _ (Set.forall_mem_image.2 fun ν hν ↦ haveI := hΛ ν hν;
      prob_le_one)) hc
  rw [sigmaBipolarRate_def] at hθd
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 hθd
  obtain ⟨hSΛ, hθS⟩ := lt_iSup_iff.1 hS
  have hθk (k : ℕ) : (θ : EReal) < bipolarRate (κ a) (S k) := hθS.trans_le (iInf_le _ k)
  have hc0 : 0 < c := by nlinarith
  set q := (1 + c * θ) / 2 with hq
  have hq1 : 1 < q := by linarith
  have hqθ : q < c * θ := by linarith
  -- Step 2: a bounded bet `exp (v k)` on blocks of `m k` observations against each piece `S k`
  choose m hm v hv hvC hvS hmv using fun k ↦ exists_bounded_bet (κ a) (hθk k)
  -- Step 3: the sample sizes `N k` from which the test `k` is run, so that at `κ` the tests fail
  -- at a total expected number of sample sizes below `1`
  obtain ⟨N, hN⟩ := ENNReal.exists_tsum_tsum_nat_add_lt (fun k s ↦
    Measure.infinitePi (fun _ : ℕ ↦ κ a)
      {x | ∑ j ∈ range (s / m k), v k (seqBlock (m k) j x) < s * θ})
    (fun k ↦ by
      obtain ⟨C, hC⟩ := hvC k
      exact tsum_measure_sum_seqBlock_lt_ne_top (κ a) (hm k) (hv k) hC (hmv k)) one_ne_zero
  have hfail (n : ℕ) : ∑ s ∈ range n, Measure.infinitePi (fun _ : ℕ ↦ κ a)
      {x | ¬ PassesBlockTests m v N θ s x} ≤ 1 :=
    (sum_le_tsum (range n)).trans ((tsum_measure_not_passesBlockTests_le _).trans hN.le)
  -- Step 4: the forced number of pulls `g t = ⌈q log (t + 1) / θ⌉` and the algorithm
  obtain ⟨b, hab⟩ := exists_ne a
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (κ a)
  set g : ℕ → ℕ := fun t ↦ ⌈q * log (t + 1) / θ⌉₊ with hg_def
  have hlog0 (t : ℕ) : 0 ≤ q * log (t + 1) / θ :=
    div_nonneg (mul_nonneg (by linarith) (log_nonneg (by linarith [t.cast_nonneg (α := ℝ)])))
      hθ0.le
  have hg : Monotone g := fun s t hst ↦ Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by gcongr)) (by linarith)) hθ0.le)
  have hgq (t : ℕ) : q * log (t + 1) ≤ g t * θ := (div_le_iff₀ hθ0).1 (Nat.le_ceil _)
  refine ⟨blockTestsAlgorithm a b x₀ hv N θ g, ?_, fun ν hν _ ↦ ?_⟩
  · -- Step 5: at `κ`, `E[N_a(n)] ≤ g n + 1 ≤ (q / θ) log (n + 1) + 2`, with `q / θ < c`
    have hrc : q / θ < c := (div_lt_iff₀ hθ0).2 hqθ
    have hlog := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (sub_pos.2 hrc)).eventually_ge_atTop (q / θ * log 2 + 2)
    filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_apply] at hn
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hle := ((IT.isAlgEnvSeq_trajMeasure (blockTestsAlgorithm a b x₀ hv N θ g)
      (Environment.bandit κ)).lintegral_pullCount_blockTestsAlgorithm_le hab.symm hg n).trans
      (add_le_add le_rfl (hfail n))
    rw [lintegral_pullCount_eq_ofReal_integral IT.measurable_action, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    have hgn : (g n : ℝ) ≤ q / θ * log (n + 1) + 1 := by
      rw [div_mul_eq_mul_div]
      exact (Nat.ceil_lt_add_one (hlog0 n)).le
    have hlog2 : log (n + 1) ≤ log n + log 2 := by
      rw [← log_mul (by linarith) two_ne_zero]
      exact log_le_log (by positivity) (by linarith)
    have hr0 : 0 ≤ q / θ := div_nonneg (by linarith) hθ0.le
    calc _ ≤ (g n : ℝ) + 1 := hle
      _ ≤ q / θ * (log n + log 2) + 2 := by nlinarith
      _ ≤ c * log n := by nlinarith
  · -- Step 6: at `ν ∈ Λ`, with `ν a` in the piece `S k`, every round `t` from the first one with
    -- `N k ≤ g t` on plays another arm with probability at most `(t + 1) ^ (-q)`
    have hνa : ν a ∈ ⋃ k, S k := by
      rw [hSΛ]
      exact ⟨ν, hν, rfl⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hνa
    have hνv := hvS k (ν a) hk inferInstance
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, ∀ t ≥ t₀, N k ≤ g t := by
      have hgt : Tendsto (fun t : ℕ ↦ q * log (t + 1) / θ) atTop atTop :=
        ((tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)).const_mul_atTop (by linarith)).atTop_div_const hθ0
      exact eventually_atTop.1 ((tendsto_nat_ceil_atTop.comp hgt).eventually_ge_atTop (N k))
    have hsum : Summable fun t : ℕ ↦ ((t + 1 : ℝ) ^ q)⁻¹ := by
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq1)
    refine ⟨t₀ + ∑' t : ℕ, ((t + 1 : ℝ) ^ q)⁻¹, fun n ↦ ?_⟩
    rw [integral_sub (integrable_const _) (integrable_pullCount IT.measurable_action a n)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← sum_probReal_preimage_compl_eq_sub_integral_pullCount IT.measurable_action]
    have hround (t : ℕ) : (trajMeasure (blockTestsAlgorithm a b x₀ hv N θ g)
        (Environment.bandit ν)).real (IT.action t ⁻¹' {a}ᶜ) ≤
        (if t < t₀ then 1 else 0) + ((t + 1 : ℝ) ^ q)⁻¹ := by
      split_ifs with ht
      · exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
      rw [zero_add, measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        (((IT.isAlgEnvSeq_trajMeasure (blockTestsAlgorithm a b x₀ hv N θ g)
          (Environment.bandit ν)).measure_action_preimage_compl_blockTestsAlgorithm_le hθ0.le hνv
          (ht₀ t (not_lt.1 ht))).trans (ENNReal.ofReal_le_ofReal ?_))
      -- `exp (-(g t θ)) ≤ exp (-(q log (t + 1))) = (t + 1) ^ (-q)`
      rw [rpow_def_of_pos (by positivity), ← exp_neg, mul_comm (log _)]
      exact exp_le_exp.2 (neg_le_neg (hgq t))
    calc _ ≤ ∑ t ∈ range n, ((if t < t₀ then (1 : ℝ) else 0) + ((t + 1 : ℝ) ^ q)⁻¹) :=
          sum_le_sum fun t _ ↦ hround t
      _ ≤ t₀ + ∑' t : ℕ, ((t + 1 : ℝ) ^ q)⁻¹ := by
          rw [sum_add_distrib, sum_boole]
          gcongr
          · exact_mod_cast (card_le_card fun t ht ↦ by simp at ht ⊢; omega).trans_eq (card_range t₀)
          · exact hsum.sum_le_tsum _ fun t _ ↦ by positivity

end LMLExplore.Bandits
