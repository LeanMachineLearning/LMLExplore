/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.ShannonEntropy.Rate
public import LMLExplore.Probability.Process.WordProb
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import LMLExplore.Algebra.BigOperators.Intervals
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Dynamics.BirkhoffSum.Subadditive
import LMLExplore.MeasureTheory.Integral.Lebesgue.ExpGrowth
import LMLExplore.MeasureTheory.Integral.Scheffe
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.Probability.ProductMeasure
import Mathlib.Dynamics.Ergodic.Function
import TauCeti.Topology.Instances.EReal

/-!
# The theorem of Shannon, McMillan and Breiman

Let `Q` be a stationary law on the sequences `X_0, X_1, …` of letters of a countable alphabet `A`,
that is, a law preserved by the shift, with `H(X_0) < ∞`. Let `Q(X_0, …, X_{n-1})` be the
probability of the first `n` letters (`ProbabilityTheory.wordProb`). This file proves that
`-(1/n) log Q(X_0, …, X_{n-1})` converges, almost surely and in `L¹`, to a function that is
invariant under the shift and whose mean is the entropy rate of `Q`
(`InformationTheory.entropyRate`). If the shift is ergodic for `Q`, the limit is the entropy rate,
and no finite measure `P` on the sequences has probabilities `P(X_0, …, X_{n-1})` that decrease at a
smaller exponential rate, almost surely under `Q`.

The condition `H(X_0) < ∞` holds for every law on a finite alphabet
(`InformationTheory.shannonEntropy_ne_top`).

## Main statements

* `InformationTheory.exists_ae_tendsto_log_inv_wordProb_div` [Bre57; Chu61; AC88]: the almost sure
  convergence for a stationary law, to a function that is measurable for the σ-algebra of the sets
  invariant under the shift, with mean `entropyRate Q`.
* `InformationTheory.tendsto_eLpNorm_neg_log_wordProb_div_sub` [Bre57; Chu61; AC88]: the convergence
  in `L¹` for a stationary law.
* `InformationTheory.ae_tendsto_log_inv_wordProb_div_entropyRate` [Bre57; Chu61; AC88]: the almost
  sure convergence to the entropy rate when the shift is ergodic for the law, and
  `InformationTheory.ae_tendsto_neg_log_wordProb_div_entropyRate`: the same convergence in `EReal`.
* `InformationTheory.ae_expGrowthSup_wordProb_le_neg_entropyRate`: if the shift is ergodic for `Q`,
  then the probabilities of the first `n` letters under a finite measure `P` have, almost surely
  under `Q`, an upper exponential growth at most `-entropyRate Q`.

## Implementation notes

The logarithmic loss of a word is `(ENNReal.log (wordProb Q n ω)⁻¹).toENNReal`, in `[0, ∞]`, as in
the definition of the Shannon entropy. The convergence in `L¹` is stated with real logarithms. The
version in `EReal`, for `-ENNReal.log (wordProb Q n ω) / n`, has the form of the limits of the
likelihoods of Markov laws in `LMLExplore.InformationTheory.ShannonEntropy.MarkovCrossEntropy`.

The proof is not one of the proofs of the references: it deduces the theorem from Kingman's
subadditive ergodic theorem. Cut the word of the first `n` letters into blocks in all the possible
ways, and let `U n` be the sum over the ways to cut of the product over the blocks of
`Q(block) / (m (m + 1))`, with `m` the length of the block.

* Two ways to cut can be put one after the other, so `U` is supermultiplicative and `-log (U n)` is
  a subadditive process: `-log (U n) / n` converges almost surely.
* The sum of `U n` over the words is at most `1`, so the mean of `-log (U n)` is at least the
  entropy of the word, by Gibbs' inequality. One block gives `Q(word) / (n (n + 1)) ≤ U n`, so this
  mean is at most the entropy plus `log (n (n + 1))`. The mean of the limit is thus the entropy
  rate.
* By the same two facts, `log (U n / Q(word)) / n` tends to `0` almost surely, so the logarithms of
  `U n` and of the probability of the word have the same limit.
* The means of `-log Q(word) / n` converge to the mean of the limit, so Scheffé's lemma gives the
  convergence in `L¹`.

The proof is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/ShannonMcMillanBreiman.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has the almost sure convergence for an
ergodic law. The version in `EReal` and the bound on the likelihoods of the finite measures are
adapted from `EValuesResearch/Results/DependentNulls/Universal.lean` in the same repository at
commit `d64e10e`.

## References

* [Bre57] L. Breiman, *The individual ergodic theorem of information theory*, Ann. Math. Statist. 28
  (1957).
* [Chu61] K. L. Chung, *A note on the ergodic theorem of information theory*, Ann. Math. Statist. 32
  (1961).
* [AC88] P. H. Algoet and T. M. Cover, *A sandwich proof of the Shannon–McMillan–Breiman theorem*,
  Ann. Probab. 16 (1988).
-/

public section

open ExpGrowth Filter MeasureTheory ProbabilityTheory
open TauCeti.Probability (shift)
open scoped ENNReal Topology

namespace InformationTheory

variable {A : Type*} [MeasurableSpace A] {Q : Measure (ℕ → A)}

/-! ### The weights of the block lengths -/

/-- The weight `1 / ((j + 1) (j + 2))` of a block of length `j + 1`. -/
private noncomputable def blockWeight (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((j + 1 : ℝ) * (j + 2))⁻¹

private lemma sum_blockWeight_le_one (n : ℕ) : ∑ j ∈ Finset.range n, blockWeight j ≤ 1 := by
  simp only [blockWeight]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
  exact ENNReal.ofReal_le_one.2 (LMLExplore.sum_range_inv_add_one_mul_add_two_le_one n)

private lemma blockWeight_le_one (j : ℕ) : blockWeight j ≤ 1 :=
  (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.self_mem_range_succ j)).trans
    (sum_blockWeight_le_one (j + 1))

private lemma blockWeight_ne_zero (j : ℕ) : blockWeight j ≠ 0 :=
  (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- The logarithm of the weight of a block of length `n` is negligible with respect to `n`. -/
private lemma tendsto_log_blockWeight_div :
    Tendsto (fun n : ℕ ↦ ENNReal.log (blockWeight (n - 1)) / n) atTop (𝓝 0) := by
  have h := EReal.tendsto_coe.2 Real.tendsto_log_natCast_mul_add_one_div_natCast.neg
  rw [neg_zero, EReal.coe_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_sub_one, blockWeight, ENNReal.log_ofReal_of_pos (by positivity), Real.log_inv,
    ← EReal.coe_natCast, ← EReal.coe_div, ← neg_div]
  push_cast
  ring_nf

/-! ### The mixture over the ways to cut a word into blocks -/

/-- The **mixture over the ways to cut a word into blocks**: the sum, over the ways to cut the word
of the first `n` letters of `ω` into blocks, of the product over the blocks of the weight of their
length and of their probability under `Q`. The recursion is on the first block, of length
`j + 1`. -/
private noncomputable def blockMixture (Q : Measure (ℕ → A)) : ℕ → (ℕ → A) → ℝ≥0∞
  | 0, _ => 1
  | n + 1, ω => ∑ j : Fin (n + 1),
      blockWeight j * wordProb Q (j + 1) ω * blockMixture Q (n - j) ((shift A)^[j + 1] ω)

private lemma blockMixture_zero (Q : Measure (ℕ → A)) (ω : ℕ → A) : blockMixture Q 0 ω = 1 := by
  rw [blockMixture]

private lemma blockMixture_succ (Q : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    blockMixture Q (n + 1) ω = ∑ j ∈ Finset.range (n + 1),
      blockWeight j * wordProb Q (j + 1) ω * blockMixture Q (n - j) ((shift A)^[j + 1] ω) := by
  rw [blockMixture, Finset.sum_range]

/-- The word seen as one block bounds the mixture from below. -/
private lemma blockWeight_mul_wordProb_le (Q : Measure (ℕ → A)) {n : ℕ} (hn : n ≠ 0) (ω : ℕ → A) :
    blockWeight (n - 1) * wordProb Q n ω ≤ blockMixture Q n ω := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_sub_one, blockMixture_succ]
  refine le_trans (le_of_eq ?_)
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.self_mem_range_succ n))
  rw [Nat.sub_self, blockMixture_zero, mul_one]

/-- The mixture is supermultiplicative: two ways to cut can be put one after the other. -/
private lemma blockMixture_mul_le (Q : Measure (ℕ → A)) (m n : ℕ) (ω : ℕ → A) :
    blockMixture Q m ω * blockMixture Q n ((shift A)^[m] ω) ≤ blockMixture Q (m + n) ω := by
  induction m using Nat.strong_induction_on generalizing ω with
  | ind m ih =>
    rcases m with _ | m
    · simp [blockMixture_zero]
    rw [blockMixture_succ, Finset.sum_mul, Nat.add_right_comm, blockMixture_succ]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by lia : m + 1 ≤ m + n + 1)))
    have hj : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h := ih (m - j) (by lia) ((shift A)^[j + 1] ω)
    rw [← Function.iterate_add_apply, (by lia : m - j + (j + 1) = m + 1),
      (by lia : m - j + n = m + n - j)] at h
    rw [mul_assoc]
    gcongr

/-- The mixture only depends on the first `n` letters. -/
private lemma dependsOn_blockMixture (Q : Measure (ℕ → A)) (n : ℕ) :
    DependsOn (blockMixture Q n) (Set.Iio n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ω ω' h
    rcases n with _ | n
    · simp [blockMixture_zero]
    rw [blockMixture_succ, blockMixture_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [dependsOn_wordProb Q (j + 1) fun i hi ↦ h i (Set.Iio_subset_Iio (by lia) hi),
      ih (n - j) (by lia) fun i hi ↦ shift_iterate_eqOn (t := n + 1) h (j + 1) i
        (by simpa [Nat.add_sub_add_right] using hi)]

section Countable

variable [Countable A] [MeasurableSingletonClass A]

private lemma measurable_blockMixture (Q : Measure (ℕ → A)) (n : ℕ) :
    Measurable (blockMixture Q n) :=
  (Filtration.measurable_piLT_of_dependsOn_of_countable (dependsOn_blockMixture Q n)).mono
    (Filtration.piLT.le n) le_rfl

/-- **The mixture has mass at most `1`** on the words of `n` letters, each read off a sequence
`appendSeq u η` that starts with the word `u`. -/
private lemma tsum_blockMixture_appendSeq_le_one (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q]
    (n : ℕ) (η : ℕ → A) : ∑' u : Fin n → A, blockMixture Q n (appendSeq u η) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [blockMixture_zero]
    -- the sum over the words whose first block has length `a`
    have key (a b : ℕ) : ∑' u : Fin (a + b) → A, wordProb Q a (appendSeq u η) *
        blockMixture Q b ((shift A)^[a] (appendSeq u η)) =
          ∑' u : Fin b → A, blockMixture Q b (appendSeq u η) := by
      have h (u : Fin a → A) (v : Fin b → A) :
          wordProb Q a (appendSeq u (appendSeq v η)) = wordProb Q a (appendSeq u η) :=
        dependsOn_wordProb Q a fun i hi ↦ by
          rw [appendSeq_of_lt _ _ (Set.mem_Iio.1 hi), appendSeq_of_lt _ _ (Set.mem_Iio.1 hi)]
      rw [← (Fin.appendEquiv a b).tsum_eq, tsum_prod']
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, appendSeq_append, h, shift_iterate_appendSeq,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_wordProb_appendSeq, measure_univ,
        one_mul]
    simp only [blockMixture_succ, mul_assoc]
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_blockWeight_le_one (n + 1))
    have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h := key (j + 1) (n - j)
    rw [(by lia : j + 1 + (n - j) = n + 1)] at h
    rw [ENNReal.tsum_mul_left, h]
    exact mul_le_of_le_one_right' (ih (n - j) (by lia))

private lemma blockMixture_le_one (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] (n : ℕ)
    (ω : ℕ → A) : blockMixture Q n ω ≤ 1 := by
  have h := (le_tsum (fun u ↦ blockMixture Q n (appendSeq u fun i ↦ ω (n + i)))
    (initSeg n ω)).trans (tsum_blockMixture_appendSeq_le_one Q n _)
  rwa [appendSeq_initSeg] at h

/-! ### The logarithmic loss of the mixture -/

variable [IsProbabilityMeasure Q]

/-- The logarithmic loss `log (1 / U)` of the mixture `U = blockMixture Q n ω`. -/
private noncomputable def blockLoss (Q : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) : ℝ≥0∞ :=
  (ENNReal.log (blockMixture Q n ω)⁻¹).toENNReal

private lemma coe_blockLoss (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] (n : ℕ) (ω : ℕ → A) :
    (blockLoss Q n ω : EReal) = -ENNReal.log (blockMixture Q n ω) :=
  ENNReal.coe_toENNReal_log_inv (blockMixture_le_one Q n ω)

private lemma measurable_blockLoss (Q : Measure (ℕ → A)) (n : ℕ) : Measurable (blockLoss Q n) :=
  ENNReal.continuous_toENNReal_log_inv.measurable.comp (measurable_blockMixture Q n)

/-- The loss of the mixture is a subadditive process. -/
private lemma blockLoss_add_le (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] (m n : ℕ)
    (ω : ℕ → A) : blockLoss Q (m + n) ω ≤ blockLoss Q m ω + blockLoss Q n ((shift A)^[m] ω) := by
  rw [blockLoss, blockLoss, blockLoss, ← ENNReal.toENNReal_log_inv_mul (blockMixture_le_one Q _ _)
    (blockMixture_le_one Q _ _)]
  exact ENNReal.antitone_toENNReal_log_inv (blockMixture_mul_le Q m n ω)

/-- The mixture is the mass function of a measure of mass at most `1` on the words. -/
private lemma exists_measure_singleton_initSeg_eq (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q]
    (n : ℕ) : ∃ ν : Measure (Fin n → A), ν Set.univ ≤ 1 ∧
      ∀ ω, ν {initSeg n ω} = blockMixture Q n ω := by
  obtain ⟨η⟩ : Nonempty (ℕ → A) := Q.nonempty_of_neZero
  refine ⟨Measure.count.withDensity fun u ↦ blockMixture Q n (appendSeq u η), ?_, fun ω ↦ ?_⟩
  · rw [withDensity_apply _ .univ, Measure.restrict_univ, lintegral_count]
    exact tsum_blockMixture_appendSeq_le_one Q n η
  · rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
      Measure.count_singleton, mul_one]
    exact dependsOn_blockMixture Q n fun i hi ↦ by
      rw [appendSeq_of_lt _ _ (Set.mem_Iio.1 hi), initSeg_apply]

/-- The mean loss of the mixture is at least the entropy of the word. -/
private lemma shannonEntropy_le_lintegral_blockLoss (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q]
    (n : ℕ) : shannonEntropy (Q.map (initSeg n)) ≤ ∫⁻ ω, blockLoss Q n ω ∂Q := by
  obtain ⟨ν, hν1, hν⟩ := exists_measure_singleton_initSeg_eq Q n
  refine (shannonEntropy_le_crossEntropy _ hν1).trans_eq ?_
  rw [crossEntropy_def, lintegral_map (measurable_of_countable _) (measurable_initSeg n)]
  simp only [hν, blockLoss]

/-- The mean loss of the mixture is at most the entropy of the word plus the loss of the weight. -/
private lemma lintegral_blockLoss_le (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] {n : ℕ}
    (hn : n ≠ 0) :
    ∫⁻ ω, blockLoss Q n ω ∂Q ≤
      (ENNReal.log (blockWeight (n - 1))⁻¹).toENNReal + shannonEntropy (Q.map (initSeg n)) := by
  rw [shannonEntropy_map_eq_lintegral (measurable_initSeg n).aemeasurable]
  simp only [← wordProb_eq_map]
  calc ∫⁻ ω, blockLoss Q n ω ∂Q
  _ ≤ ∫⁻ ω, ((ENNReal.log (blockWeight (n - 1))⁻¹).toENNReal +
        (ENNReal.log (wordProb Q n ω)⁻¹).toENNReal) ∂Q := by
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.toENNReal_log_inv_mul (blockWeight_le_one _) (wordProb_le_one Q n ω)]
    exact ENNReal.antitone_toENNReal_log_inv (blockWeight_mul_wordProb_le Q hn ω)
  _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- The mean loss of the mixture per letter tends to the entropy rate. -/
private lemma tendsto_lintegral_blockLoss_div (hQ : MeasurePreserving (shift A) Q Q) :
    Tendsto (fun n : ℕ ↦ (∫⁻ ω, blockLoss Q n ω ∂Q) / n) atTop (𝓝 (entropyRate Q)) := by
  have h := tendsto_shannonEntropy_div_entropyRate hQ
  have hw : Tendsto (fun n : ℕ ↦ (ENNReal.log (blockWeight (n - 1))⁻¹).toENNReal / n) atTop
      (𝓝 0) := by
    rw [← EReal.tendsto_coe_ennreal]
    refine (neg_zero (G := EReal) ▸ tendsto_log_blockWeight_div.neg).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [EReal.coe_ennreal_div (by exact_mod_cast hn),
      ENNReal.coe_toENNReal_log_inv (blockWeight_le_one _), EReal.neg_div]
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h (by simpa using hw.add h)
    (.of_forall fun n ↦ ENNReal.div_le_div_right (shannonEntropy_le_lintegral_blockLoss Q n) _) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (lintegral_blockLoss_le Q hn) _

/-- The mixture and the probability of a word have the same logarithm up to a term `o(n)`. -/
private lemma ae_tendsto_log_blockMixture_div_wordProb_div (Q : Measure (ℕ → A))
    [IsProbabilityMeasure Q] :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦ ENNReal.log (blockMixture Q n ω / wordProb Q n ω) / n) atTop
      (𝓝 0) := by
  -- the ratio has a mean at most `1`
  have h (n : ℕ) : ∫⁻ ω, blockMixture Q n ω / wordProb Q n ω ∂Q ≤ 1 := by
    obtain ⟨ν, hν1, hν⟩ := exists_measure_singleton_initSeg_eq Q n
    simp only [← hν, wordProb_eq_map]
    rw [← lintegral_map (f := fun u ↦ ν {u} / Q.map (initSeg n) {u}) (measurable_of_countable _)
      (measurable_initSeg n), ← setLIntegral_univ, ← withDensity_apply _ .univ]
    exact (Measure.withDensity_measure_singleton_div_le ν _ _).trans hν1
  filter_upwards [ae_expGrowthSup_nonpos_of_lintegral_le
    (fun n ↦ ((measurable_blockMixture Q n).div (measurable_wordProb Q n)).aemeasurable)
    ENNReal.one_ne_top (.of_forall h), ae_forall_wordProb_ne_zero Q] with ω hω h0
  refine tendsto_of_le_liminf_of_limsup_le ?_ hω
  rw [← tendsto_log_blockWeight_div.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  refine EReal.monotone_div_right_of_nonneg (by positivity) (ENNReal.log_monotone ?_)
  rw [ENNReal.le_div_iff_mul_le (.inl (h0 n))
    (.inl ((wordProb_le_one Q n ω).trans_lt ENNReal.one_lt_top).ne)]
  exact blockWeight_mul_wordProb_le Q hn ω

/-! ### The theorem -/

/-- **The theorem of Shannon, McMillan and Breiman** [Bre57; Chu61; AC88], almost sure convergence.
Let the law `Q` of a sequence of letters of a countable alphabet be stationary, with
`H(X_0) < ∞`. Then for `Q`-almost every `ω`, the logarithmic loss `log (1 / Q(ω_0, …, ω_{n-1}))` of
the first `n` letters, divided by `n`, converges. There is a version of the limit that is measurable
for the σ-algebra of the sets invariant under the shift, and its mean is the entropy rate of `Q`. -/
theorem exists_ae_tendsto_log_inv_wordProb_div (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) :
    ∃ L : (ℕ → A) → ℝ≥0∞, Measurable[MeasurableSpace.invariants (shift A)] L ∧
      ∫⁻ ω, L ω ∂Q = entropyRate Q ∧
      ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦ (ENNReal.log (wordProb Q n ω)⁻¹).toENNReal / n) atTop
        (𝓝 (L ω)) := by
  -- Step 1: Kingman's theorem for the loss of the mixture
  have hm (n : ℕ) (_ : n ≠ 0) : AEMeasurable (fun ω ↦ (blockLoss Q n ω : EReal)) Q :=
    (measurable_blockLoss Q n).coe_ereal_ennreal.aemeasurable
  have h1 : ∫⁻ ω, (blockLoss Q 1 ω : EReal).toENNReal ∂Q ≠ ∞ := by
    simp only [EReal.toENNReal_coe]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
      (lintegral_blockLoss_le Q one_ne_zero)
    · rw [ENNReal.toENNReal_log_inv_of_ne_zero (blockWeight_ne_zero _)]
      exact ENNReal.ofReal_ne_top
    · exact shannonEntropy_map_initSeg_ne_top hQ hQ0 1
  have hsub (m : ℕ) (_ : m ≠ 0) (n : ℕ) (_ : n ≠ 0) : ∀ᵐ ω ∂Q, (blockLoss Q (m + n) ω : EReal) ≤
      blockLoss Q m ω + blockLoss Q n ((shift A)^[m] ω) := .of_forall fun ω ↦ by
    exact_mod_cast blockLoss_add_le Q m n ω
  obtain ⟨L, hLm, -, hL, hint⟩ := hQ.exists_ae_tendsto_div_of_subadditive hm h1 hsub
  have hL0 : 0 ≤ᵐ[Q] L := by
    filter_upwards [hL] with ω hω
    exact ge_of_tendsto' hω fun n ↦ EReal.div_nonneg (EReal.coe_ennreal_nonneg _) n.cast_nonneg'
  refine ⟨fun ω ↦ (L ω).toENNReal, EReal.continuous_toENNReal.measurable.comp hLm, ?_, ?_⟩
  · -- Step 2: the mean of the limit is the limit of the means of the loss, the entropy rate
    have hrate : Tendsto (fun n : ℕ ↦ (∫ᵉ ω, (blockLoss Q n ω : EReal) ∂Q) / n) atTop
        (𝓝 (entropyRate Q : EReal)) := by
      refine (EReal.tendsto_coe_ennreal.2 (tendsto_lintegral_blockLoss_div hQ)).congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [eintegral_coe_ennreal, EReal.coe_ennreal_div (by exact_mod_cast hn)]
      simp
    rw [tendsto_nhds_unique (hQ.tendsto_eintegral_div_of_subadditive hm h1 hsub) hrate,
      eintegral_eq_lintegral_of_nonneg_ae hL0] at hint
    exact_mod_cast hint
  · -- Step 3: the loss of the mixture and the loss of the law have the same limit
    filter_upwards [hL, hL0, ae_tendsto_log_blockMixture_div_wordProb_div Q,
      ae_forall_wordProb_ne_zero Q] with ω hω h0 h_ratio hQω
    rw [← EReal.tendsto_coe_ennreal, EReal.coe_toENNReal h0]
    have h := EReal.Tendsto.add hω h_ratio (.inr EReal.zero_ne_bot) (.inr EReal.zero_ne_top)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hU0 : blockMixture Q n ω ≠ 0 := ((ENNReal.mul_pos (blockWeight_ne_zero _) (hQω n)).trans_le
      (blockWeight_mul_wordProb_le Q hn ω)).ne'
    have hU : blockMixture Q n ω ≠ ∞ :=
      ((blockMixture_le_one Q n ω).trans_lt ENNReal.one_lt_top).ne
    rw [EReal.coe_ennreal_div (by exact_mod_cast hn), coe_blockLoss,
      ENNReal.coe_toENNReal_log_inv (wordProb_le_one Q n ω),
      ← EReal.add_div_of_nonneg_right n.cast_nonneg', ← ENNReal.log_inv, ← ENNReal.log_mul_add,
      div_eq_mul_inv (blockMixture Q n ω), ENNReal.inv_mul_cancel_left hU0 hU, ENNReal.log_inv]
    simp

/-- **The theorem of Shannon, McMillan and Breiman** [Bre57; Chu61; AC88], convergence in `L¹`. Let
the law `Q` of a sequence of letters of a countable alphabet be stationary, with `H(X_0) < ∞`. If
the logarithmic loss `log (1 / Q(ω_0, …, ω_{n-1}))` of the first `n` letters, divided by `n`, tends
to `L ω` for `Q`-almost every `ω`, then it also tends to `L` in `L¹(Q)`. -/
theorem tendsto_eLpNorm_neg_log_wordProb_div_sub (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) {L : (ℕ → A) → ℝ≥0∞}
    (hL : ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦ (ENNReal.log (wordProb Q n ω)⁻¹).toENNReal / n) atTop
      (𝓝 (L ω))) :
    Tendsto (fun n : ℕ ↦ eLpNorm
      (fun ω ↦ -Real.log (wordProb Q n ω).toReal / n - (L ω).toReal) 1 Q) atTop (𝓝 0) := by
  obtain ⟨L', hL'm, hint, hL'⟩ := exists_ae_tendsto_log_inv_wordProb_div hQ hQ0
  have hLL' : L' =ᵐ[Q] L := by
    filter_upwards [hL, hL'] with ω h h' using tendsto_nhds_unique h' h
  rw [lintegral_congr_ae hLL'] at hint
  have hm (n : ℕ) : Measurable fun ω ↦ (ENNReal.log (wordProb Q n ω)⁻¹).toENNReal :=
    ENNReal.continuous_toENNReal_log_inv.measurable.comp (measurable_wordProb Q n)
  have h := tendsto_eLpNorm_toReal_sub_toReal_of_tendsto_lintegral
    (fun n : ℕ ↦ ((hm n).div_const (n : ℝ≥0∞)).aemeasurable)
    ((hL'm.mono (MeasurableSpace.invariants_le _) le_rfl).aemeasurable.congr hLL') (l := atTop)
    (by rwa [hint, Ne, entropyRate_eq_top_iff hQ]) hL ?_
  · refine h.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [ae_forall_wordProb_ne_zero Q] with ω hω
    rw [ENNReal.toReal_div, ENNReal.toENNReal_log_inv_of_ne_zero (hω n), ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using wordProb_le_one Q n ω))))]
  · rw [hint]
    refine (tendsto_shannonEntropy_div_entropyRate hQ).congr fun n ↦ ?_
    rw [shannonEntropy_map_eq_lintegral (measurable_initSeg n).aemeasurable]
    simp only [← wordProb_eq_map, div_eq_mul_inv]
    rw [lintegral_mul_const _ (hm n)]

/-- **The theorem of Shannon, McMillan and Breiman for an ergodic law** [Bre57; Chu61; AC88]. Let
the shift be ergodic for the law `Q` of a sequence of letters of a countable alphabet, with
`H(X_0) < ∞`. Then for `Q`-almost every `ω`, the logarithmic loss `log (1 / Q(ω_0, …, ω_{n-1}))` of
the first `n` letters, divided by `n`, converges to the entropy rate of `Q`. -/
theorem ae_tendsto_log_inv_wordProb_div_entropyRate (hQ : Ergodic (shift A) Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦ (ENNReal.log (wordProb Q n ω)⁻¹).toENNReal / n) atTop
      (𝓝 (entropyRate Q)) := by
  obtain ⟨L, hLm, hint, hL⟩ := exists_ae_tendsto_log_inv_wordProb_div hQ.toMeasurePreserving hQ0
  obtain ⟨c, hc⟩ := hQ.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (hLm.mono (MeasurableSpace.invariants_le _) le_rfl)
    (MeasurableSpace.comp_eq_of_measurable_invariants hLm)
  rw [lintegral_congr_ae hc] at hint
  simp only [Function.const_apply, lintegral_const, measure_univ, mul_one] at hint
  filter_upwards [hL, hc] with ω hω hωc
  rwa [hωc, Function.const_apply, hint] at hω

/-- **The theorem of Shannon, McMillan and Breiman for an ergodic law, in `EReal`** [Bre57; Chu61;
AC88]. Let the shift be ergodic for the law `Q` of a sequence of letters of a countable alphabet,
with `H(X_0) < ∞`. Then for `Q`-almost every `ω`, `-(1/n) log Q(ω_0, …, ω_{n-1})` converges to the
entropy rate of `Q`. -/
theorem ae_tendsto_neg_log_wordProb_div_entropyRate (hQ : Ergodic (shift A) Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦ -ENNReal.log (wordProb Q n ω) / (n : EReal)) atTop
      (𝓝 (entropyRate Q : EReal)) := by
  filter_upwards [ae_tendsto_log_inv_wordProb_div_entropyRate hQ hQ0] with ω hω
  refine (EReal.tendsto_coe_ennreal.2 hω).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [EReal.coe_ennreal_div (by exact_mod_cast hn),
    ENNReal.coe_toENNReal_log_inv (wordProb_le_one Q n ω), ENNReal.toEReal_natCast]

/-- **No law of sequences predicts an ergodic sequence better than at its entropy rate.** Let the
shift be ergodic for the law `Q` of a sequence of letters of a countable alphabet, with
`H(X_0) < ∞`, and let `P` be a finite measure on the sequences. Then for `Q`-almost every `ω`, the
`limsup` of `(1/n) log P(ω_0, …, ω_{n-1})` is at most minus the entropy rate of `Q`. -/
theorem ae_expGrowthSup_wordProb_le_neg_entropyRate (hQ : Ergodic (shift A) Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (P : Measure (ℕ → A)) [IsFiniteMeasure P] :
    ∀ᵐ ω ∂Q, expGrowthSup (fun n ↦ wordProb P n ω) ≤ -(entropyRate Q : EReal) := by
  -- the likelihood ratios of `P` to `Q` have bounded means
  have h (n : ℕ) : ∫⁻ ω, wordProb P n ω * (wordProb Q n ω)⁻¹ ∂Q ≤ P Set.univ := by
    simpa [div_eq_mul_inv] using
      lintegral_mul_wordProb_div_le (n := n) P Q (f := fun _ ↦ 1) measurable_const
  filter_upwards [ae_tendsto_neg_log_wordProb_div_entropyRate hQ hQ0,
    ae_expGrowthSup_le_neg_expGrowthInf (fun n ↦ by fun_prop)
      (expGrowthSup_nonpos_of_eventually_le (measure_ne_top P _) (.of_forall h))] with ω hω hPQ
  refine (hPQ.trans_eq ?_).trans (tendsto_neg_log_div_iff_expGrowth.1 hω).2
  rw [← expGrowthSup_inv]
  simp [Pi.inv_def]

end Countable

end InformationTheory
