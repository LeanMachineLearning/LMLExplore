/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.Laplace.Markov
public import LMLExplore.InformationTheory.ShannonEntropy.MarkovCrossEntropy
public import LMLExplore.InformationTheory.ShannonEntropy.Rate
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.InformationTheory.Laplace.EntropyRate
import LMLExplore.InformationTheory.ShannonEntropy.ShannonMcMillanBreiman
import LMLExplore.Topology.Order.CountableSup

/-!
# The divergence rate of a law of sequences from Markov laws of order `k`

Let `Q` be a stationary law on the sequences `X_0, X_1, …` of letters of an alphabet `A`, and let
`κ` be a transition kernel of order `k`: the law `κ (x_0, …, x_{k-1})` of a letter depends on the
`k` letters before it. The divergence rate of `Q` from `κ` is the difference
`𝔼_Q[log (1 / κ(X_k | X_0, …, X_{k-1}))] - h(Q)` of the cross-entropy of `κ` under `Q`
(`InformationTheory.markovCrossEntropy`) and of the entropy rate of `Q`
(`InformationTheory.entropyRate`), in `[0, ∞]`.

Let the measures `P i`, for `i` in any type, be Markov laws of order `k` with kernels `κ i`. The
rate of `Q` against this family along a sequence `ω` is the infimum `𝐝(ω)` of the divergence rates
of `Q` from the `κ i`, over the `i` such that `P i` gives a positive probability to the first `k`
letters of `ω`. On a finite alphabet, if the shift is ergodic for `Q` and the `P i` have mass at
most `1`, then `𝐝` is the exponential rate of the universal likelihood ratio, almost surely under
`Q`: this is the ratio of the probability of the first `n` letters under the universal law of
sequences `LMLExplore.universalMarkovMeasure A w`, which depends neither on `Q` nor on the family,
to the largest one under the laws `P i`.

## Main definitions

* `InformationTheory.markovDivRate Q κ`: the divergence rate of `Q` from the kernel `κ`, in `ℝ≥0∞`.
* `InformationTheory.markovPathDivRate Q P κ`: the rate of `Q` against the family of the `P i`, a
  function of the sequence with values in `ℝ≥0∞`.

## Main statements

Countable and finite alphabets are assumed to have measurable singletons.

* `InformationTheory.markovDivRate_add_entropyRate`: on a countable alphabet, for a stationary
  probability measure `Q` with `H(X_0) < ∞` and a Markov kernel `κ`, the cross-entropy is the sum of
  the divergence rate and of the entropy rate: the difference in the definition is not truncated.
* `InformationTheory.ae_forall_tendsto_log_wordProb_div_wordProb`: on a countable alphabet, for a
  probability measure `Q` with `H(X_0) < ∞` for which the shift is ergodic and a Markov kernel `κ`,
  the divergence rate is the exponential rate of the likelihood ratios of `Q` to the finite measures
  that are Markov laws with kernel `κ` and charge the first `k` letters.
* `InformationTheory.exists_countable_markovPathDivRate_eq`: on a countable alphabet, a countable
  subfamily has the same rate along every sequence.
* `InformationTheory.ae_tendsto_log_wordProb_universalMarkovMeasure_div_maxWordProb`: the rate of
  the universal likelihood ratio, on a finite alphabet, for a probability measure `Q` for which the
  shift is ergodic, Markov laws `P i` of mass at most `1` with Markov kernels `κ i`, and weights `w`
  of the orders with a finite sum, infinitely many of them not zero.

## Implementation notes

`ProbabilityTheory.klRate Q κ`, for a kernel `κ` of order one on any measurable alphabet, is defined
from the relative entropies of the conditional laws of a letter given a past of finite length, and
not as a difference.

Adapted from `EValuesResearch/Results/DependentNulls/StationaryRate.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the alphabet is finite, the `P i` are
probability measures and the weights of the orders are `2 ^ (-(k + 1))`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 4,
  Theorem 5.
-/

public section

open ExpGrowth Filter LMLExplore MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace InformationTheory

variable {A ι : Type*} [MeasurableSpace A] {k : ℕ}

/-! ### The divergence rate from one kernel -/

/-- The **divergence rate** of a law `Q` of sequences `X_0, X_1, …` from a transition kernel `κ` of
order `k`: the cross-entropy `𝔼_Q[log (1 / κ(X_k | X_0, …, X_{k-1}))]` of `κ` minus the entropy rate
of `Q`, in `[0, ∞]`. The difference is truncated at `0`, and is not truncated for a stationary
probability measure `Q` with `H(X_0) < ∞` on a countable alphabet and a Markov kernel
(`markovDivRate_add_entropyRate`). -/
noncomputable def markovDivRate (Q : Measure (ℕ → A)) (κ : Kernel (Fin k → A) A) : ℝ≥0∞ :=
  markovCrossEntropy Q κ - entropyRate Q

/-- Unfolding lemma for `markovDivRate`. -/
lemma markovDivRate_def (Q : Measure (ℕ → A)) (κ : Kernel (Fin k → A) A) :
    markovDivRate Q κ = markovCrossEntropy Q κ - entropyRate Q := (rfl)

section Entropy

variable [Countable A] [MeasurableSingletonClass A] {Q : Measure (ℕ → A)} [IsProbabilityMeasure Q]

/-- On a countable alphabet, the entropy rate of a stationary probability measure `Q` with
`H(X_0) < ∞` is at most the cross-entropy under `Q` of every Markov kernel of order `k`. -/
lemma entropyRate_le_markovCrossEntropy (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] :
    entropyRate Q ≤ markovCrossEntropy Q κ := by
  have : Nonempty A := Q.nonempty_of_neZero.map fun ω ↦ ω 0
  exact (entropyRate_le_condEntropy hQ hQ0 k).trans (condEntropy_le_markovCrossEntropy Q κ)

/-- On a countable alphabet, for a stationary probability measure `Q` with `H(X_0) < ∞` and a Markov
kernel `κ` of order `k`, the cross-entropy of `κ` under `Q` is the divergence rate of `Q` from `κ`
plus the entropy rate of `Q`. -/
theorem markovDivRate_add_entropyRate (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] :
    markovDivRate Q κ + entropyRate Q = markovCrossEntropy Q κ := by
  rw [markovDivRate_def, tsub_add_cancel_of_le (entropyRate_le_markovCrossEntropy hQ hQ0 κ)]

/-- If the exponents of `u` and `v` are `h` and `d + h` in `[0, ∞]`, with `h` finite, then the
exponential rate of the quotient `u n / v n` is `d`. -/
private lemma tendsto_log_div_div_of_add {u v : ℕ → ℝ≥0∞} {d h : ℝ≥0∞} (hh : h ≠ ∞)
    (hu : Tendsto (fun n : ℕ ↦ -ENNReal.log (u n) / (n : EReal)) atTop (𝓝 (h : EReal)))
    (hv : Tendsto (fun n : ℕ ↦ -ENNReal.log (v n) / (n : EReal)) atTop
      (𝓝 ((d + h : ℝ≥0∞) : EReal))) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (u n / v n) / (n : EReal)) atTop (𝓝 (d : EReal)) := by
  have h1 := tendsto_log_div_div (by simpa only [EReal.neg_div, neg_neg] using hu.neg)
    (by simpa only [EReal.neg_div, neg_neg] using hv.neg) (.inl (by simp)) (.inl (by simpa))
  have h2 : ((d + h : ℝ≥0∞) : EReal) - h = d := by
    simpa using EReal.coe_ennreal_sub_eq_of_add_eq (a := d + h) (b := d) (d := 0) (by ring) hh
      ENNReal.zero_ne_top
  convert h1 using 2
  rw [sub_eq_add_neg, neg_neg, add_comm (-(h : EReal)), ← sub_eq_add_neg, h2]

/-- **The divergence rate is the exponent of the likelihood ratios.** Let `Q` be a stationary
ergodic law of sequences `X_0, X_1, …` of letters of a countable alphabet, that is, a probability
measure for which the shift is ergodic, with `H(X_0) < ∞`, and let `κ` be a Markov kernel of order
`k`. For `Q`-almost every sequence `ω`, for all the finite measures `P` that are Markov laws of
order `k` with kernel `κ` and give a positive probability to the first `k` letters of `ω`, the
logarithm of the ratio of the probabilities of the first `n` letters under `Q` and under `P`,
divided by `n`, tends to the divergence rate of `Q` from `κ`, finite or infinite. -/
theorem ae_forall_tendsto_log_wordProb_div_wordProb (hQ : Ergodic (shift A) Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] :
    ∀ᵐ ω ∂Q, ∀ (P : Measure (ℕ → A)) [IsFiniteMeasure P], IsMarkovLaw k κ P →
      wordProb P k ω ≠ 0 → Tendsto (fun n : ℕ ↦
        ENNReal.log (wordProb Q n ω / wordProb P n ω) / (n : EReal)) atTop
          (𝓝 (markovDivRate Q κ : EReal)) := by
  filter_upwards [ae_tendsto_neg_log_wordProb_div_entropyRate hQ hQ0,
    ae_forall_tendsto_neg_log_wordProb_div hQ κ] with ω hωQ hωP P _ hP hPω
  have h := hωP P hP hPω
  rw [← markovDivRate_add_entropyRate hQ.toMeasurePreserving hQ0 κ] at h
  exact tendsto_log_div_div_of_add ((entropyRate_eq_top_iff hQ.toMeasurePreserving).not.2 hQ0) hωQ h

end Entropy

/-! ### The rate against a family, along a sequence -/

/-- The **rate** of a law `Q` of sequences against a family of Markov laws `P i` of order `k`, with
transition kernels `κ i`, along the sequence `ω`: the infimum of the divergence rates of `Q` from
the `κ i`, over the `i` such that `P i` gives a positive probability to the first `k` letters of
`ω`. -/
noncomputable def markovPathDivRate (Q : Measure (ℕ → A)) (P : ι → Measure (ℕ → A))
    (κ : ι → Kernel (Fin k → A) A) (ω : ℕ → A) : ℝ≥0∞ :=
  ⨅ (i : ι) (_ : wordProb (P i) k ω ≠ 0), markovDivRate Q (κ i)

variable {Q : Measure (ℕ → A)} {P : ι → Measure (ℕ → A)} {κ : ι → Kernel (Fin k → A) A} {ω : ℕ → A}

/-- Unfolding lemma for `markovPathDivRate`. -/
lemma markovPathDivRate_def (Q : Measure (ℕ → A)) (P : ι → Measure (ℕ → A))
    (κ : ι → Kernel (Fin k → A) A) (ω : ℕ → A) :
    markovPathDivRate Q P κ ω = ⨅ (i : ι) (_ : wordProb (P i) k ω ≠ 0), markovDivRate Q (κ i) :=
  (rfl)

/-- The rate is at least `c` if and only if the divergence rate from every kernel whose law charges
the first `k` letters is at least `c`. -/
lemma le_markovPathDivRate_iff {c : ℝ≥0∞} :
    c ≤ markovPathDivRate Q P κ ω ↔ ∀ i, wordProb (P i) k ω ≠ 0 → c ≤ markovDivRate Q (κ i) := by
  simp only [markovPathDivRate_def, le_iInf_iff]

/-- The rate is at most the divergence rate from every kernel whose law charges the first `k`
letters. -/
lemma markovPathDivRate_le {i : ι} (h : wordProb (P i) k ω ≠ 0) :
    markovPathDivRate Q P κ ω ≤ markovDivRate Q (κ i) :=
  le_markovPathDivRate_iff.1 le_rfl i h

/-- The rate against a subfamily, or a reindexed family, is at least the rate against the family. -/
lemma markovPathDivRate_le_comp {ι' : Type*} (e : ι' → ι) :
    markovPathDivRate Q P κ ω ≤ markovPathDivRate Q (fun j ↦ P (e j)) (fun j ↦ κ (e j)) ω :=
  le_markovPathDivRate_iff.2 fun _ h ↦ markovPathDivRate_le h

/-- The rate against the empty family is infinite. -/
@[simp]
lemma markovPathDivRate_of_isEmpty [IsEmpty ι] : markovPathDivRate Q P κ ω = ∞ := by
  simp [markovPathDivRate_def]

/-- The rate depends on the first `k` letters only. -/
lemma dependsOn_markovPathDivRate (Q : Measure (ℕ → A)) (P : ι → Measure (ℕ → A))
    (κ : ι → Kernel (Fin k → A) A) : DependsOn (markovPathDivRate Q P κ) (Set.Iio k) := by
  intro ω ω' h
  simp only [markovPathDivRate_def, fun i ↦ dependsOn_wordProb (P i) k h]

/-- On a countable alphabet, the rate is a measurable function of the sequence. -/
@[fun_prop]
lemma measurable_markovPathDivRate [Countable A] [MeasurableSingletonClass A]
    (Q : Measure (ℕ → A)) (P : ι → Measure (ℕ → A)) (κ : ι → Kernel (Fin k → A) A) :
    Measurable (markovPathDivRate Q P κ) :=
  (Filtration.measurable_piLT_of_dependsOn_of_countable (dependsOn_markovPathDivRate Q P κ)).mono
    (Filtration.piLT.le k) le_rfl

/-- On a countable alphabet, a countable subfamily has the same rate along every sequence. -/
lemma exists_countable_markovPathDivRate_eq [Countable A] [MeasurableSingletonClass A]
    (Q : Measure (ℕ → A)) (P : ι → Measure (ℕ → A)) (κ : ι → Kernel (Fin k → A) A) :
    ∃ s : Set ι, s.Countable ∧ ∀ ω,
      markovPathDivRate Q (fun i : s ↦ P i) (fun i : s ↦ κ i) ω = markovPathDivRate Q P κ ω := by
  -- the rate is a function of the word of the first `k` letters, in a countable space
  obtain ⟨s, hs, h⟩ := exists_countable_iInf_eq fun i (u : Fin k → A) ↦
    ⨅ _ : (P i).map (initSeg k) {u} ≠ 0, markovDivRate Q (κ i)
  refine ⟨s, hs, fun ω ↦ ?_⟩
  simpa only [markovPathDivRate_def, wordProb_eq_map] using h (initSeg k ω)

/-- On a countable alphabet, for a stationary probability measure `Q` with `H(X_0) < ∞` and Markov
kernels `κ i`, the rate plus the entropy rate of `Q` is the infimum of the cross-entropies of the
kernels whose laws charge the first `k` letters. -/
lemma markovPathDivRate_add_entropyRate [Countable A] [MeasurableSingletonClass A]
    [IsProbabilityMeasure Q] (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) [∀ i, IsMarkovKernel (κ i)] :
    markovPathDivRate Q P κ ω + entropyRate Q =
      ⨅ (i : ι) (_ : wordProb (P i) k ω ≠ 0), markovCrossEntropy Q (κ i) := by
  simp only [markovPathDivRate_def, ENNReal.iInf_add, markovDivRate_add_entropyRate hQ hQ0]

/-! ### The rate of the universal likelihood ratio -/

/-- **The universal likelihood ratio attains the rate**, the first half of
[EVR26, Note 62, Theorem 5 (a)]. Let `Q` be a stationary ergodic law of sequences of letters of a
finite alphabet, that is, a probability measure for which the shift is ergodic, and let the measures
`P i`, of mass at most `1`, be Markov laws of order `k` with Markov kernels `κ i`, for `i` in any
type. Let the weights `w` of the orders have a finite sum, infinitely many of them not zero, and let
`M n` be the ratio of the probability of the first `n` letters under `universalMarkovMeasure A w` to
the largest one under the `P i`. Then `(1/n) log (M n)` tends to the rate `markovPathDivRate Q P κ`,
finite or infinite, almost surely under `Q`. -/
theorem ae_tendsto_log_wordProb_universalMarkovMeasure_div_maxWordProb [Fintype A] [DecidableEq A]
    [Nonempty A] [MeasurableSingletonClass A] [IsProbabilityMeasure Q] (hQ : Ergodic (shift A) Q)
    (hP1 : ∀ i, P i Set.univ ≤ 1) [∀ i, IsMarkovKernel (κ i)] (hP : ∀ i, IsMarkovLaw k (κ i) (P i))
    {w : ℕ → ℝ≥0∞} (hw : ∃ᶠ k in atTop, w k ≠ 0) (hw_sum : ∑' k, w k ≠ ∞) :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦ ENNReal.log (wordProb (universalMarkovMeasure A w) n ω /
      maxWordProb (Set.range P) n ω) / (n : EReal)) atTop (𝓝 (markovPathDivRate Q P κ ω)) := by
  have hQ0 := shannonEntropy_ne_top (Q.map fun ω ↦ ω 0)
  filter_upwards [ae_tendsto_neg_log_wordProb_universalMarkovMeasure_div hQ hw hw_sum,
    ae_tendsto_neg_log_maxWordProb_div hQ hP1 hP] with ω hU hmax
  rw [← markovPathDivRate_add_entropyRate hQ.toMeasurePreserving hQ0] at hmax
  exact tendsto_log_div_div_of_add ((entropyRate_eq_top_iff hQ.toMeasurePreserving).not.2 hQ0)
    hU hmax

end InformationTheory
