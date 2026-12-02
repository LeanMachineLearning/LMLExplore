/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.CountableCover
public import LMLExplore.EValues.BipolarRate.SequentialTest
public import LMLExplore.Bandits.BipolarRate.SampleTest
public import LMLExplore.SequentialLearning.SumRewards
import Mathlib.Analysis.PSeries
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Basic
import LMLExplore.Data.EReal.Operations
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.Topology.Instances.ENNReal.Lemmas
import LMLExplore.SequentialLearning.FiniteActions

/-!
# Algorithms that attain the bipolar rates on the pulls of an informative arm

A bandit `κ` with countably many arms and observations in any measurable space `𝓧`, and a set `Λ`
of alternative bandits. The arm `a` is the informative one: an algorithm with small regret pulls
it rarely at `κ`, where it is the worse arm, and pulls the other arms rarely at every `ν ∈ Λ`,
where `a` is the better arm. If the bandits of `Λ` differ from `κ` at `a` only, an algorithm that
pulls the other arms at most `n ^ p` times in expectation for every `p > 0` and every large `n`
pulls `a` at least `c log n` times in expectation at `κ` for every `c` with `c d < 1` and every
large `n`, where `d` is the bipolar rate `bipolarRate (κ a) {ν a | ν ∈ Λ}` when the bound on the
other arms is uniform over `Λ`
(`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_bipolarRate`), and the rate
along countable covers `sigmaBipolarRate (κ a) {ν a | ν ∈ Λ}` when it holds at each `ν ∈ Λ`
(`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_sigmaBipolarRate`). This file
proves that both constants `1 / d` are attained within any factor [EVR26, Note 47, Corollary 3]:
for every `c` with `1 < c d` there is an algorithm that pulls `a` at most `c log n` times in
expectation at `κ` for every large `n`, and pulls the other arms a bounded number of times in
expectation, uniformly over `ν ∈ Λ` and over the horizon for the bipolar rate, and uniformly over
the horizon at each `ν ∈ Λ` for the rate along countable covers.

**The bipolar rate.** The algorithm `blockBetAlgorithm a b x₀ hV c` bets on the observations of
the arm `a`. A bet `V` on blocks of `m` observations has expectation at most `1` under the
`m`-fold product of every law of the arm `a` under the alternatives, so the products of the bets
over the complete blocks of the observations of `a` form an e-process along the blocks for each
alternative. At round `t`, the algorithm plays the other arm `b` if this product has reached the
level `c t` over the observations of `a` made so far (`LMLExplore.Bandits.BlockBetReaches`), and
plays `a` otherwise.

* **At an alternative**
  (`Learning.IsAlgEnvSeq.measure_action_preimage_compl_blockBetAlgorithm_le`): playing `b` at
  round `t` needs the product of the bets to reach `c t`, which by Ville's inequality has
  probability at most `(c t)⁻¹`. With `c t = (t + 1) ^ q` and `q > 1`, the expected number of
  rounds that play `b` is at most `∑ t, ((t + 1) ^ q)⁻¹`.
* **At `κ`** (`Learning.IsAlgEnvSeq.lintegral_pullCount_blockBetAlgorithm_le`): the arm `a` is
  pulled before round `n` at most `m K` times, with `K` the first number of blocks of its
  observations over which the product of the bets reaches `c n`, since the levels increase. For
  bets `exp v` with `v` bounded above and of mean `μ > 0` under `(κ a) ^ m`, Wald's bound gives
  `E[K] ≤ (log (c n) + C) / μ` (`ProbabilityTheory.lintegral_hittingAfter_seqBlockProd_le`). A bet
  with `μ > m L` exists for every `L < d` (`ProbabilityTheory.exists_bounded_bet`), so that
  `E_κ[N_a(n)] ≤ q (log (n + 1) + C') / L`.

**Countable covers.** For countably many sets of bandits `Λ k` and a real `L > 0` below the
bipolar rates `d k` of all of them, there are bounded bets `exp (v k)` on blocks of `m k`
observations with means above `m k L` under `(κ a) ^ (m k)`. The algorithm forces
`g t = q log (t + 1) / L` pulls of `a` before round `t`, and then plays `b` if the sample of `a`,
of some size `s`, passes the tests of the pieces `k` with `N k ≤ s`: the sum of `v k` over its
complete blocks reaches `s L` (the test sets `forcedTest`, for the algorithm
`LMLExplore.Bandits.sampleTestAlgorithm`).

* **At `κ`**: `a` is pulled at most `⌈g n⌉₊` times plus the number of sizes `s < n` at which the
  sample fails a test (`Learning.IsAlgEnvSeq.lintegral_pullCount_sampleTestAlgorithm_le`). By
  Hoeffding's inequality the probabilities that the sample of size `s` fails the test of the
  piece `k` are summable over `s` (`ProbabilityTheory.tsum_measure_sum_seqBlock_lt_mul_ne_top`),
  and the sizes `N k` from which the pieces are tested are chosen so that the total sum over `s`
  and `k` is finite (`ENNReal.exists_tsum_tsum_ite_le_ne_top`).
* **At an alternative of the piece `k`**: once `g t ≥ N k`, playing `b` at round `t` needs the
  product of the bets `exp (v k)` to reach `exp (g t L) = (t + 1) ^ q`, which by Ville's
  inequality has probability at most `(t + 1) ^ (-q)`; the earlier rounds are finitely many.

## Main definitions

* `LMLExplore.Bandits.BlockBetReaches V c s x`: the product of the bets `V` over some number of
  complete blocks among the first `s` terms of `x` reaches `c`.
* `LMLExplore.Bandits.blockBetAlgorithm a b x₀ hV c`: the algorithm that plays `b` at round `t` if
  the product of the bets on the observations of `a` has reached `c t`, and `a` otherwise.

## Main statements

* `Learning.IsAlgEnvSeq.action_ae_all_eq_ite_blockBetReaches`: along a run of
  `blockBetAlgorithm`, almost surely, every round plays `b` if the product of the bets on the
  observations of `a` so far reaches the level of the round, and `a` otherwise.
* `Learning.IsAlgEnvSeq.lintegral_pullCount_blockBetAlgorithm_le`: for `a ≠ b`, `m ≠ 0` and
  increasing levels, along a run on the bandit `κ`, the expected number of pulls of `a` before
  `n` is at most `m` times the expected first number of blocks of `m` i.i.d. observations of
  `κ a` over which the product of the bets reaches `c n`.
* `Learning.IsAlgEnvSeq.measure_action_preimage_compl_blockBetAlgorithm_le`: for a bet of
  expectation at most `1` under `(ν a) ^ m`, along a run on the bandit `ν`, round `t` plays an
  arm other than `a` with probability at most `(c t)⁻¹`.
* `LMLExplore.Bandits.exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le`:
  [EVR26, Note 47, Corollary 3, part 1] with at least two arms, for every real `c` with `1 < c d`
  there is an algorithm with `E_κ[N_a(n)] ≤ c log n` for every large `n`, and a constant `C` with
  `E_ν[n - N_a(n)] ≤ C` for all `ν ∈ Λ` and all `n`.
* `exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_iInf`:
  [EVR26, Note 47, Theorem 2] with at least two arms, for countably many sets of bandits `Λ k` and
  every real `c` with `1 < c ⨅ k, d k`, there is an algorithm with `E_κ[N_a(n)] ≤ c log n` for
  every large `n`, and for each `k` a constant `C` with `E_ν[n - N_a(n)] ≤ C` for all `ν ∈ Λ k`
  and all `n`.
* `exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_sigmaBipolarRate`:
  [EVR26, Note 47, Corollary 3, part 2] with at least two arms, for every real `c` with
  `1 < c d_σ`, `d_σ` the rate along countable covers, there is an algorithm with
  `E_κ[N_a(n)] ≤ c log n` for every large `n`, and for each `ν ∈ Λ` a constant `C` with
  `E_ν[n - N_a(n)] ≤ C` for all `n`.

## Implementation notes

Both algorithms are instances of `LMLExplore.Bandits.sampleTestAlgorithm`, which plays `b` when
the observations of `a` pass a test, and whose bounds are proved in LML's array model
(`Bandits.ArrayModel`) and transferred to every run.

The algorithm `blockBetAlgorithm` is a variant of the algorithm of [EVR26, Note 47, Theorem 2] for
the cover `{Λ}`: instead of forcing `(1 + ε) log t / θ` pulls of `a` and then testing the sample
of each size, it plays `b` as soon as the product of the bets over the sample so far has reached
the level of the round. The bound at `κ` is then Wald's bound on a hitting time instead of
Hoeffding's inequality, and the bound at the alternatives is Ville's inequality. For countably
many pieces the algorithm of [EVR26, Note 47, Theorem 2] is followed, with a schedule of the
pieces, the sizes `N k`, chosen from the summability of the failure probabilities rather than
from explicit Hoeffding constants.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 47,
  `results/47-regret-constants-one-sided-models.md`, Theorem 2 and Corollary 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Learning Finset
open scoped ENNReal

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] {m𝓧 : MeasurableSpace 𝓧} {m : ℕ}
  {V : (Fin m → 𝓧) → ℝ≥0∞}

/-! ### The product of the bets over the complete blocks reaches a level -/

variable (V) in
/-- The product of the bets `V` over some number `j ≤ s / m` of complete blocks of `m` terms among
the first `s` terms of `x` reaches `c`. -/
def BlockBetReaches (c : ℝ≥0∞) (s : ℕ) (x : ℕ → 𝓧) : Prop :=
  ∃ j ≤ s / m, c ≤ seqBlockProd m V j x

lemma blockBetReaches_iff {c : ℝ≥0∞} {s : ℕ} {x : ℕ → 𝓧} :
    BlockBetReaches V c s x ↔ ∃ j ≤ s / m, c ≤ seqBlockProd m V j x :=
  Iff.rfl

/-- The product of the bets reaches `c` among the first `s` terms if and only if the first number
of blocks over which it reaches `c` is at most `s / m`. -/
lemma blockBetReaches_iff_hittingAfter_le {c : ℝ≥0∞} {s : ℕ} {x : ℕ → 𝓧} :
    BlockBetReaches V c s x ↔ hittingAfter (seqBlockProd m V) (Set.Ici c) 0 x ≤ (s / m : ℕ) := by
  rw [blockBetReaches_iff, Nat.cast_withTop, hittingAfter_le_iff]
  simp

/-- A lower level is reached, and it is reached among more terms. -/
lemma BlockBetReaches.mono {c c' : ℝ≥0∞} {s s' : ℕ} {x : ℕ → 𝓧} (h : BlockBetReaches V c s x)
    (hc : c' ≤ c) (hs : s ≤ s') : BlockBetReaches V c' s' x := by
  obtain ⟨j, hj, hjc⟩ := h
  exact ⟨j, hj.trans (Nat.div_le_div_right hs), hc.trans hjc⟩

/-- Whether the product of the bets reaches `c` among the first `s` terms depends only on these
terms. -/
lemma blockBetReaches_congr {c : ℝ≥0∞} {s : ℕ} {x x' : ℕ → 𝓧} (h : ∀ i < s, x i = x' i) :
    BlockBetReaches V c s x ↔ BlockBetReaches V c s x' := by
  simp only [blockBetReaches_iff]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  rw [dependsOn_seqBlockProd V j fun i hi ↦ h i
    ((Set.mem_Iio.1 hi).trans_le ((Nat.mul_le_mul_right m hj).trans (Nat.div_mul_le_self s m)))]

lemma measurableSet_blockBetReaches (hV : Measurable V) (c : ℝ≥0∞) (s : ℕ) :
    MeasurableSet {x : ℕ → 𝓧 | BlockBetReaches V c s x} := by
  simp only [blockBetReaches_iff, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun j ↦ (MeasurableSet.const _).inter
    (measurableSet_le measurable_const (measurable_seqBlockProd hV j))

/-! ### The algorithm -/

section Algorithm

variable [DecidableEq α] [MeasurableSingletonClass α]

/-- **Betting on the informative arm.** The deterministic algorithm that plays `b` at round `t` if
the product of the bets `V` over the complete blocks of `m` observations of the arm `a` made before
round `t` has reached `c t`, and plays `a` otherwise. The point `x₀` pads the observations of `a`
into a sequence; it is never read by the bets. -/
noncomputable def blockBetAlgorithm (a b : α) (x₀ : 𝓧) (hV : Measurable V) (c : ℕ → ℝ≥0∞) :
    Algorithm Unit α 𝓧 :=
  sampleTestAlgorithm a b x₀ (fun t s ↦ {x | BlockBetReaches V (c t) s x})
    fun t s ↦ measurableSet_blockBetReaches hV (c t) s

lemma blockBetAlgorithm_def (a b : α) (x₀ : 𝓧) (hV : Measurable V) (c : ℕ → ℝ≥0∞) :
    blockBetAlgorithm a b x₀ hV c = sampleTestAlgorithm a b x₀
      (fun t s ↦ {x | BlockBetReaches V (c t) s x})
      (fun t s ↦ measurableSet_blockBetReaches hV (c t) s) :=
  (rfl)

/-- The tests of `blockBetAlgorithm` depend only on the observations that they read. -/
private lemma dependsOn_blockBetReaches (c : ℝ≥0∞) (s : ℕ) :
    DependsOn (· ∈ {x : ℕ → 𝓧 | BlockBetReaches V c s x}) (Set.Iio s) :=
  fun _ _ h ↦ propext (blockBetReaches_congr fun i hi ↦ h i (Set.mem_Iio.2 hi))

end Algorithm

end LMLExplore.Bandits

namespace Learning.IsAlgEnvSeq

open LMLExplore LMLExplore.Bandits

variable {α 𝓧 Ω : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] {m𝓧 : MeasurableSpace 𝓧} {mΩ : MeasurableSpace Ω} {m : ℕ}
  {V : (Fin m → 𝓧) → ℝ≥0∞}
  {hV : Measurable V} {a b : α} {x₀ : 𝓧} {c : ℕ → ℝ≥0∞} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {Y : ℕ → Ω → 𝓧} {env : Environment Unit α 𝓧} {P : Measure Ω}

open Classical in
/-- **The run lemma of `blockBetAlgorithm`.** Almost surely, every round `n` plays `b` if the
product of the bets over the complete blocks of the observations of `a` before round `n`, padded
by `x₀`, reaches `c n`, and `a` otherwise. -/
theorem action_ae_all_eq_ite_blockBetReaches [SFinite P]
    (h : IsAlgEnvSeq O A Y (blockBetAlgorithm a b x₀ hV c) env P) :
    ∀ᵐ ω ∂P, ∀ n, A n ω = if BlockBetReaches V (c n) (pullCount A a n ω)
      (padSeq x₀ (armObs A Y a n ω)) then b else a := by
  rw [blockBetAlgorithm_def] at h
  filter_upwards [h.action_ae_all_eq_ite_sampleTestAlgorithm] with ω hω n
  simp only [hω n]

variable [StandardBorelSpace α]

/-- **The pulls of the informative arm at `κ`.** For `a ≠ b`, a block length `m ≠ 0` and
increasing levels, along a run of `blockBetAlgorithm` on the bandit `κ`, the expected number of
pulls of `a` before round `n` is at most `m` times the expectation, under i.i.d. observations of
`κ a`, of the first number of blocks over which the product of the bets reaches `c n`. -/
theorem lintegral_pullCount_blockBetAlgorithm_le [IsProbabilityMeasure P] {κ : Kernel α 𝓧}
    [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A Y (blockBetAlgorithm a b x₀ hV c) (Environment.bandit κ) P)
    (hm : m ≠ 0) (hab : a ≠ b) (hc : Monotone c) (n : ℕ) :
    ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P ≤ m * ∫⁻ x, ENat.toENNReal
      (hittingAfter (seqBlockProd m V) (Set.Ici (c n)) 0 x) ∂Measure.infinitePi fun _ ↦ κ a := by
  have : Nonempty α := ⟨a⟩
  have hrow := Bandits.ArrayModel.hasLaw_row_arrayMeasure κ a
  set K : (ℕ → 𝓧) → ℝ≥0∞ := fun x ↦
    ENat.toENNReal (hittingAfter (seqBlockProd m V) (Set.Ici (c n)) 0 x) with hK
  have hKm : Measurable K := measurable_from_top.comp
    (Adapted.isStoppingTime_hittingAfter (f := Filtration.const ℕ _ le_rfl)
      (fun k ↦ measurable_seqBlockProd hV k) measurableSet_Ici).measurable_enat
  -- the expected number of pulls depends only on the laws of the actions: pass to the array model
  rw [h.lintegral_pullCount_eq_arrayMeasure, ← hrow.lintegral_comp hKm.aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)]
  refine lintegral_mono_ae ?_
  filter_upwards [ArrayModel.ae_action_sampleTestAlgorithm_eq_ite (a := a) (b := b) (x₀ := x₀)
    (hD := fun t s ↦ measurableSet_blockBetReaches hV (c t) s)
    (fun t s ↦ dependsOn_blockBetReaches (c t) s) κ] with ω hω
  -- once `a` has been pulled `m k` times, with `k` the hitting time of `c n` by the row of `a`,
  -- the product of the bets has reached every level `c t ≤ c n`, and `a` is no longer played
  rcases eq_or_ne (hittingAfter (seqBlockProd m V) (Set.Ici (c n)) 0 fun i ↦ ω.2 i a) ⊤
    with htop | htop
  · simp only [hK, htop]
    -- the top of `WithTop ℕ` is the top of `ℕ∞`
    change _ ≤ (m : ℝ≥0∞) * ENat.toENNReal (⊤ : ℕ∞)
    rw [ENat.toENNReal_top, ENNReal.mul_top (by exact_mod_cast hm)]
    exact le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
  have hreach : BlockBetReaches V (c n) (m * k) fun i ↦ ω.2 i a := by
    rw [blockBetReaches_iff_hittingAfter_le, ← hk,
      Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm)]
    -- the two casts of `k` to `ℕ∞` agree by definition
    exact le_rfl
  have hle : pullCount (Bandits.ArrayModel.action (blockBetAlgorithm a b x₀ hV c)) a n ω ≤
      m * k := pullCount_le_of_forall_lt_imp fun t ht hta ↦ by
    rw [blockBetAlgorithm_def] at hta ⊢
    by_contra! hkt
    rw [hω t, ite_eq_left (hreach.mono (hc ht.le) hkt)] at hta
    exact hab hta.symm
  simp only [hK, ← hk, ENat.toENNReal_coe]
  exact_mod_cast hle

/-- **The rounds that do not play the informative arm at an alternative.** For a bet of
expectation at most `1` under the `m`-fold product of `ν a`, along a run of `blockBetAlgorithm`
on the bandit `ν`, round `t` plays an arm other than `a` with probability at most `(c t)⁻¹`. -/
theorem measure_action_preimage_compl_blockBetAlgorithm_le [IsProbabilityMeasure P]
    {ν : Kernel α 𝓧} [IsMarkovKernel ν]
    (h : IsAlgEnvSeq O A Y (blockBetAlgorithm a b x₀ hV c) (Environment.bandit ν) P)
    (hνV : ∫⁻ x, V x ∂Measure.pi (fun _ : Fin m ↦ ν a) ≤ 1) (t : ℕ) :
    P (A t ⁻¹' {a}ᶜ) ≤ (c t)⁻¹ := by
  rw [blockBetAlgorithm_def] at h
  -- playing another arm needs the product of the bets on the observations of `a` to reach `c t`,
  -- which has probability at most `(c t)⁻¹` by Ville's inequality
  refine (h.measure_action_preimage_compl_sampleTestAlgorithm_le
    (fun t s ↦ dependsOn_blockBetReaches (c t) s) t).trans ((measure_mono fun x hx ↦ ?_).trans
      (measure_exists_le_seqBlockProd_le (ν a) hV hνV (c t)))
  obtain ⟨s, j, -, hj⟩ := Set.mem_iUnion.1 hx
  exact ⟨j, hj⟩

end Learning.IsAlgEnvSeq

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α] [StandardBorelSpace α]
  {m𝓧 : MeasurableSpace 𝓧}

/-- **The bipolar rate is attained within any factor** [EVR26, Note 47, Corollary 3, part 1].
Let `κ` be a bandit with at least two arms, countably many and forming a standard Borel space, `Λ`
a set of bandits and `d` the bipolar rate of the law `κ a` of the arm `a` against its laws `ν a`
under the bandits `ν ∈ Λ`. For every real `c` with `1 < c d`, there is an algorithm that pulls `a`
at most `c log n` times in expectation at `κ` for every large `n`, and a constant `C` such that at
every `ν ∈ Λ` and for every `n` it pulls the other arms at most `C` times in expectation before
round `n`. -/
theorem exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le [Nontrivial α]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ] {Λ : Set (Kernel α 𝓧)} (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (a : α) {c : ℝ} (hc : 1 < (c : EReal) * bipolarRate (κ a) ((fun ν ↦ ν a) '' Λ)) :
    ∃ alg : Algorithm Unit α 𝓧,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      ∃ C, ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν], ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C := by
  -- Step 1: a real `L > 0` below the rate with `1 < c L`, and an exponent `1 < q < c L`
  obtain ⟨L, hL0, hcL', hLd⟩ := EReal.exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul
    (bipolarRate_nonneg _ (Set.forall_mem_image.2 fun ν hν ↦ haveI := hΛ ν hν; prob_le_one)) hc
  have hc0 : 0 < c := by nlinarith
  set q := (1 + c * L) / 2 with hq
  have hq1 : 1 < q := by linarith
  have hqL : q < c * L := by linarith
  -- Step 2: a bet `exp v` on blocks of `m` observations, with `m L < ∫ v` under `κ a`
  obtain ⟨m, hm, v, hv, ⟨C₀, hvC₀⟩, hvP, hmv⟩ := exists_bounded_bet (κ a) hLd
  set C := max C₀ 0
  have hvC (x : Fin m → 𝓧) : v x ≤ C := ((le_abs_self _).trans (hvC₀ x)).trans (le_max_left _ _)
  set μ := ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ κ a
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hμ : 0 < μ := (mul_pos hm0 hL0).trans hmv
  -- Step 3: the algorithm, with the levels `(t + 1) ^ q`
  obtain ⟨b, hab⟩ := exists_ne a
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (κ a)
  have hV : Measurable fun x ↦ ENNReal.ofReal (exp (v x)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp hv)
  set ct : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((t + 1 : ℝ) ^ q)
  have hct : Monotone ct := fun s t hst ↦ ENNReal.ofReal_le_ofReal
    (rpow_le_rpow (by positivity) (by gcongr) (by linarith))
  refine ⟨blockBetAlgorithm a b x₀ hV ct, ?_, ∑' t : ℕ, ((t + 1 : ℝ) ^ q)⁻¹,
    fun ν hν _ n ↦ ?_⟩
  · -- Step 4: at `κ`, `E[N_a(n)] ≤ m (q log (n + 1) + C) / μ`, with `m q / μ < c`
    set r := m / μ
    have hrq : r * q < c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hμ]
      calc m * q < m * (c * L) := mul_lt_mul_of_pos_left hqL hm0
        _ = c * (m * L) := by ring
        _ < c * μ := mul_lt_mul_of_pos_left hmv hc0
    filter_upwards [eventually_mul_log_add_one_add_le_mul_log hrq (r * C),
      eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hb : ENNReal.log (ct n) = (q * log (n + 1) : ℝ) := by
      rw [ENNReal.log_ofReal_of_pos (by positivity), log_rpow (by positivity)]
    have hle := ((IT.isAlgEnvSeq_trajMeasure (blockBetAlgorithm a b x₀ hV ct)
      (Environment.bandit κ)).lintegral_pullCount_blockBetAlgorithm_le hm hab.symm hct n).trans
      (mul_le_mul_of_nonneg_left
        (lintegral_hittingAfter_seqBlockProd_le (κ a) hv hvC hμ hb) zero_le)
    rw [lintegral_pullCount_eq_ofReal_integral IT.measurable_action, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm0.le
        (div_nonneg (add_nonneg (mul_nonneg (by linarith) (log_nonneg (by linarith)))
        (le_max_right _ _)) hμ.le))] at hle
    calc _ ≤ m * ((q * log (n + 1) + C) / μ) := hle
      _ = r * q * log (n + 1) + r * C := by ring
      _ ≤ c * log n := hn
  · -- Step 5: at `ν ∈ Λ`, round `t` plays another arm with probability at most `(t + 1) ^ (-q)`
    have hνV := hvP (ν a) ⟨ν, hν, rfl⟩ inferInstance
    have hsum : Summable fun t : ℕ ↦ ((t + 1 : ℝ) ^ q)⁻¹ := by
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq1)
    refine (integral_sub_pullCount_le_add_tsum IT.measurable_action hsum
      (fun t ↦ by positivity) (t₀ := 0) (fun t _ ↦ ?_) n).trans (by simp)
    have ht := (IT.isAlgEnvSeq_trajMeasure (blockBetAlgorithm a b x₀ hV ct)
      (Environment.bandit ν)).measure_action_preimage_compl_blockBetAlgorithm_le hνV t
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)] at ht
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ht

/-! ### Countable covers of the alternatives -/

section CountableCover

variable {m : ℕ → ℕ} {V : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ≥0∞} {N : ℕ → ℕ} {L : ℝ}

variable (m V N L) in
/-- The test of a sample of size `s` against countably many pieces of the alternatives: for every
piece `k` with `N k ≤ s`, the product of the bets `V k` over the complete blocks of `m k` terms
among the first `s` reaches `exp (s L)`. -/
private def CoverTest (s : ℕ) : Set (ℕ → 𝓧) :=
  {x | ∀ k, N k ≤ s → ENNReal.ofReal (exp (s * L)) ≤ seqBlockProd (m k) (V k) (s / m k) x}

private lemma measurableSet_coverTest (hV : ∀ k, Measurable (V k)) (s : ℕ) :
    MeasurableSet (CoverTest m V N L s) := by
  simp only [CoverTest, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (measurable_seqBlockProd (hV k) _)

private lemma dependsOn_coverTest (s : ℕ) :
    DependsOn (· ∈ CoverTest m V N L s) (Set.Iio s) := fun x y h ↦ by
  simp only [CoverTest, Set.mem_ofPred_eq]
  refine propext (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
  rw [(dependsOn_seqBlockProd (V k) (s / m k)).mono
    (Set.Iio_subset_Iio (Nat.div_mul_le_self s (m k))) h]

/-- A sample fails the test of size `s` when the sum of `v k` over its complete blocks is below
`s L` for some piece `k` with `N k ≤ s`. -/
private lemma measure_compl_coverTest_le (Q : Measure 𝓧) {v : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ}
    (s : ℕ) : Measure.infinitePi (fun _ : ℕ ↦ Q)
      (CoverTest m (fun k x ↦ ENNReal.ofReal (exp (v k x))) N L s)ᶜ ≤
      ∑' k, if N k ≤ s then Measure.infinitePi (fun _ : ℕ ↦ Q)
        {x | ∑ j ∈ range (s / m k), v k (seqBlock (m k) j x) < s * L} else 0 := by
  refine (measure_mono fun x hx ↦ Set.mem_iUnion.2 ?_).trans (measure_iUnion_le (fun k ↦
    if N k ≤ s then {x | ∑ j ∈ range (s / m k), v k (seqBlock (m k) j x) < s * L} else ∅))
    |>.trans_eq (tsum_congr fun k ↦ by split_ifs <;> simp)
  simp only [CoverTest, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨k, hk, hlt⟩ := hx
  refine ⟨k, ?_⟩
  rw [seqBlockProd_ofReal_exp, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, exp_le_exp,
    not_le] at hlt
  simpa [hk] using hlt

/-- At a bandit `ν` whose law at `a` gives the bet `V k` an expectation at most `1` on blocks of
`m k` observations, once the forced number of pulls `g t` has reached `N k`, the algorithm that
tests the pieces plays another arm than `a` at round `t` with probability at most
`exp (-g t L)`, by Ville's inequality. -/
private lemma measure_action_preimage_compl_coverTest_le {ν : Kernel α 𝓧} [IsMarkovKernel ν]
    {a b : α} {x₀ : 𝓧} {g : ℕ → ℝ} (hV : ∀ k, Measurable (V k)) (hL : 0 < L) {k : ℕ}
    (hνV : ∫⁻ x, V k x ∂Measure.pi (fun _ : Fin (m k) ↦ ν a) ≤ 1) {t : ℕ} (ht : N k ≤ g t)
    {hD : ∀ t s, MeasurableSet (forcedTest g (CoverTest m V N L) t s)} :
    trajMeasure (sampleTestAlgorithm a b x₀ (forcedTest g (CoverTest m V N L)) hD)
      (Environment.bandit ν) (IT.action t ⁻¹' {a}ᶜ) ≤ (ENNReal.ofReal (exp (g t * L)))⁻¹ := by
  refine ((IT.isAlgEnvSeq_trajMeasure _ _).measure_action_preimage_compl_sampleTestAlgorithm_le
    (dependsOn_forcedTest g dependsOn_coverTest) t).trans ((measure_mono fun x hx ↦ ?_).trans
      (measure_exists_le_seqBlockProd_le (ν a) (hV k) hνV _))
  -- a sample of size `s ≥ g t ≥ N k` that passes reaches `exp (s L) ≥ exp (g t L)` on the piece `k`
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
  obtain ⟨hgs, hx⟩ := mem_forcedTest_iff.1 hs
  simp only [CoverTest, Set.mem_ofPred_eq] at hx
  have hks : N k ≤ s := by exact_mod_cast ht.trans hgs
  exact ⟨s / m k, (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_right hgs
    hL.le))).trans (hx k hks)⟩

/-- **Testing countably many pieces at once** [EVR26, Note 47, Theorem 2]. Let `κ` be a bandit
with at least two arms, countably many and forming a standard Borel space, `Λ k`, `k : ℕ`,
countably many sets of bandits, and `d k` the bipolar rate of the law `κ a` of the arm `a` against
its laws `ν a` under the bandits `ν ∈ Λ k`. For every real `c` with `1 < c ⨅ k, d k`, there is an
algorithm that pulls `a` at most `c log n` times in expectation at `κ` for every large `n`, and for
every `k` a constant `C` such that at every `ν ∈ Λ k` and for every `n` it pulls the other arms at
most `C` times in expectation before round `n`. -/
theorem exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_iInf [Nontrivial α]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ] {Λ : ℕ → Set (Kernel α 𝓧)}
    (hΛ : ∀ k, ∀ ν ∈ Λ k, IsMarkovKernel ν) (a : α) {c : ℝ}
    (hc : 1 < (c : EReal) * ⨅ k, bipolarRate (κ a) ((fun ν ↦ ν a) '' Λ k)) :
    ∃ alg : Algorithm Unit α 𝓧,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      ∀ k, ∃ C, ∀ ν ∈ Λ k, ∀ [IsMarkovKernel ν], ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C := by
  -- Step 1: a real `L > 0` below the rates of all pieces with `1 < c L`, and `1 < q < c L`
  obtain ⟨L, hL0, hcL', hLd⟩ := EReal.exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul
    (le_iInf fun k ↦ bipolarRate_nonneg _
      (Set.forall_mem_image.2 fun ν hν ↦ haveI := hΛ k ν hν; prob_le_one)) hc
  have hc0 : 0 < c := by nlinarith
  set q := (1 + c * L) / 2 with hq
  have hq1 : 1 < q := by linarith
  have hqL : q < c * L := by linarith
  -- Step 2: for each piece `k`, a bounded bet `exp (v k)` on blocks of `m k` observations
  choose m hm v hv hvB hvP hmv using fun k ↦ exists_bounded_bet (κ a) (hLd.trans_le (iInf_le _ k))
  choose B hvB using hvB
  set V : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (exp (v k x))
  have hVm (k : ℕ) : Measurable (V k) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (hv k))
  -- Step 3: the sizes `N k` from which the piece `k` is tested, with a finite total probability `S`
  -- that the sample of `κ a` fails a test
  obtain ⟨N, hN⟩ := ENNReal.exists_tsum_tsum_ite_le_ne_top fun k ↦
    tsum_measure_sum_seqBlock_lt_mul_ne_top (κ a) (hm k) (hv k) (hvB k) (hmv k)
  set S := ∑' s : ℕ, ∑' k, if N k ≤ s then Measure.infinitePi (fun _ : ℕ ↦ κ a)
    {x | ∑ j ∈ range (s / m k), v k (seqBlock (m k) j x) < s * L} else 0 with hS
  -- Step 4: the algorithm forces `g t = q log (t + 1) / L` pulls of `a`, then tests its sample
  obtain ⟨b, hab⟩ := exists_ne a
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (κ a)
  set g : ℕ → ℝ := fun t ↦ q * log (t + 1) / L
  have hg : Monotone g := fun s t hst ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by gcongr)) (by linarith)) hL0.le
  have hgL (t : ℕ) : g t * L = q * log (t + 1) := div_mul_cancel₀ _ hL0.ne'
  set alg := sampleTestAlgorithm a b x₀ (forcedTest g (CoverTest m V N L))
    (measurableSet_forcedTest g (measurableSet_coverTest hVm))
  refine ⟨alg, ?_, fun k ↦ ?_⟩
  · -- Step 5: at `κ`, `E[N_a(n)] ≤ ⌈g n⌉₊ + S`, and `g n` is about `(q / L) log n` with `q / L < c`
    have hle (n : ℕ) : ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ g n + 1 + S.toReal := by
      have h := ((IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit κ)
        ).lintegral_pullCount_sampleTestAlgorithm_le hg (measurableSet_coverTest hVm)
          dependsOn_coverTest hab.symm n).trans
        (add_le_add le_rfl ((sum_le_tsum (range n)).trans
          (tsum_le_tsum fun s ↦ measure_compl_coverTest_le (κ a) s)))
      rw [← hS, lintegral_pullCount_eq_ofReal_integral IT.measurable_action,
        ← ENNReal.ofReal_toReal hN,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _) ENNReal.toReal_nonneg,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)] at h
      have hg0 : 0 ≤ g n := div_nonneg (mul_nonneg (by linarith) (log_nonneg (by simp))) hL0.le
      linarith [Nat.ceil_lt_add_one hg0]
    have hrc : q / L < c := (div_lt_iff₀ hL0).2 (by linarith)
    filter_upwards [eventually_mul_log_add_one_add_le_mul_log hrc (1 + S.toReal)] with n hn
    have hgn : g n = q / L * log (n + 1) := by ring
    linarith [hle n]
  · -- Step 6: at `ν ∈ Λ k`, from the round `t₀` where `g` reaches `N k`, round `t` plays another
    -- arm with probability at most `(t + 1) ^ (-q)`
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((((tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop
        (by linarith : (0 : ℝ) < q)).atTop_div_const hL0).eventually_ge_atTop (N k : ℝ))
    have hsum : Summable fun t : ℕ ↦ ((t + 1 : ℝ) ^ q)⁻¹ := by
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq1)
    refine ⟨t₀ + ∑' t : ℕ, ((t + 1 : ℝ) ^ q)⁻¹, fun ν hν _ n ↦
      integral_sub_pullCount_le_add_tsum IT.measurable_action hsum (fun t ↦ by positivity)
        (fun t ht ↦ ?_) n⟩
    have h := measure_action_preimage_compl_coverTest_le (x₀ := x₀) (b := b) hVm hL0
      (hvP k (ν a) ⟨ν, hν, rfl⟩ inferInstance) (ht₀ t ht)
      (hD := measurableSet_forcedTest g (measurableSet_coverTest hVm))
    rw [hgL, ← ENNReal.ofReal_inv_of_pos (exp_pos _), ← log_rpow (by positivity),
      exp_log (by positivity)] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- **The rate along countable covers is attained within any factor** [EVR26, Note 47,
Corollary 3, part 2]. Let `κ` be a bandit with at least two arms, countably many and forming a
standard Borel space, `Λ` a set of bandits and `d_σ` the rate along countable covers of the law
`κ a` of the arm `a` against its laws `ν a` under the bandits `ν ∈ Λ`. For every real `c` with
`1 < c d_σ`, there is an algorithm that pulls `a` at most `c log n` times in expectation at `κ`
for every large `n`, and that at every `ν ∈ Λ` pulls the other arms at most a constant number of
times in expectation before round `n`, for every `n`. -/
theorem exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_sigmaBipolarRate
    [Nontrivial α] {κ : Kernel α 𝓧} [IsMarkovKernel κ] {Λ : Set (Kernel α 𝓧)}
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (a : α) {c : ℝ}
    (hc : 1 < (c : EReal) * sigmaBipolarRate (κ a) ((fun ν ↦ ν a) '' Λ)) :
    ∃ alg : Algorithm Unit α 𝓧,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν], ∃ C, ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C := by
  obtain ⟨L, hL0, hcL, hLd⟩ := EReal.exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul
    (sigmaBipolarRate_nonneg _ (Set.forall_mem_image.2 fun ν hν ↦ haveI := hΛ ν hν; prob_le_one))
    hc
  have hc0 : 0 < c := by nlinarith
  -- a countable cover `C` of the laws of `a` whose pieces have bipolar rates above `L`, pulled
  -- back to the bandits
  rw [sigmaBipolarRate_def] at hLd
  obtain ⟨C, hC⟩ := lt_iSup_iff.1 hLd
  obtain ⟨hCΛ, hCL⟩ := lt_iSup_iff.1 hC
  have hrate : (L : EReal) ≤ ⨅ k, bipolarRate (κ a) ((fun ν ↦ ν a) '' {ν ∈ Λ | ν a ∈ C k}) :=
    hCL.le.trans (iInf_mono fun k ↦ bipolarRate_anti
      (Set.image_subset_iff.2 fun _ hν ↦ Set.mem_preimage.2 (Set.mem_sep_iff.1 hν).2))
  have hc' : 1 < (c : EReal) * ⨅ k, bipolarRate (κ a) ((fun ν ↦ ν a) '' {ν ∈ Λ | ν a ∈ C k}) :=
    (by exact_mod_cast hcL : (1 : EReal) < ((c * L : ℝ) : EReal)).trans_le
      (by rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left hrate (EReal.coe_nonneg.2 hc0.le))
  obtain ⟨alg, hκ, hΛC⟩ :=
    exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_iInf
      (Λ := fun k ↦ {ν ∈ Λ | ν a ∈ C k}) (fun k ν hν ↦ hΛ ν (Set.mem_sep_iff.1 hν).1) a hc'
  refine ⟨alg, hκ, fun ν hν _ ↦ ?_⟩
  -- the bandit `ν` lies in some piece of the cover
  have hνC : ν a ∈ ⋃ k, C k := hCΛ ▸ Set.mem_image_of_mem (fun ν : Kernel α 𝓧 ↦ ν a) hν
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hνC
  obtain ⟨C', hC'⟩ := hΛC k
  exact ⟨C', hC' ν (Set.mem_sep_iff.2 ⟨hν, hk⟩)⟩

end CountableCover

end LMLExplore.Bandits
