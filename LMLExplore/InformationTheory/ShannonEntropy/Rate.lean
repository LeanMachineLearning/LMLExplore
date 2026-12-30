/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.ShannonEntropy.Conditional
public import LMLExplore.Probability.MarkovChain.MarkovOrder
public import LMLExplore.Probability.Process.WordProb
public import Mathlib.Probability.Kernel.Invariance
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.Asymptotics.SpecificAsymptotics
import LMLExplore.InformationTheory.ShannonEntropy.MarkovCrossEntropy
import LMLExplore.MeasureTheory.MeasurableSpace.Embedding
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.Process.PathLaw.Shift
import LMLExplore.Probability.ProductMeasure
import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# The entropy rate of a law of sequences

Let `Q` be a law on the sequences `X_0, X_1, …` of letters of a countable alphabet `A`. If `Q` is
stationary, that is, preserved by the shift, the entropy per letter `H(X_0, …, X_{n-1}) / n`
decreases. Its limit, in `[0, ∞]`, is the entropy rate of `Q`. If moreover `H(X_0) < ∞`, the
conditional entropies `H(X_n | X_0, …, X_{n-1})` decrease to the same limit, which is equal to
`H(X_k | X_0, …, X_{k-1})` exactly when `Q` is a Markov law of order `k`, and to `H(X_0)` exactly
when the letters are independent.

The word of the first `n` letters of a sequence `ω` is `initSeg n ω`.

## Main definitions

* `InformationTheory.entropyRate Q`: the entropy rate of a measure `Q` on the sequences, in `ℝ≥0∞`.

## Main statements

The alphabet is countable with measurable singletons, except in the last item, and the measure `Q`
is a probability measure, except where a finite measure or any measure is mentioned. In the four
items after the second one, `Q` is stationary: `MeasurePreserving (shift A) Q Q`.

* `InformationTheory.coe_crossEntropy_map_initSeg`: the cross-entropy of the law of the first `n`
  letters under any measure `Q` with respect to their law under a probability measure `P` is the
  opposite of the mean under `Q` of `log P(X_0, …, X_{n-1})`.
* `InformationTheory.shannonEntropy_map_initSeg_eq_sum`: the chain rule, `H(X_0, …, X_{n-1})` is the
  sum over `i < n` of the `H(X_i | X_0, …, X_{i-1})`.
* `InformationTheory.antitoneOn_shannonEntropy_map_initSeg_div`,
  `InformationTheory.tendsto_shannonEntropy_div_entropyRate`: `H(X_0, …, X_{n-1}) / n` decreases for
  `n ≥ 1` and tends to the entropy rate.
* `InformationTheory.antitone_condEntropy_initSeg`: `H(X_n | X_0, …, X_{n-1})` decreases, for a
  finite measure `Q`, and `InformationTheory.tendsto_condEntropy_entropyRate`: it tends to the
  entropy rate if `H(X_0) < ∞`.
* `InformationTheory.entropyRate_eq_condEntropy_iff`: if `H(X_0) < ∞`, the entropy rate is
  `H(X_k | X_0, …, X_{k-1})` if and only if `Q` is a Markov law of order `k`.
* `InformationTheory.entropyRate_eq_shannonEntropy_iff`: if `H(X_0) < ∞`, the entropy rate is
  `H(X_0)` if and only if `Q` is the law of an i.i.d. sequence.
* `InformationTheory.entropyRate_markovChainLaw`,
  `InformationTheory.entropyRate_markovChainLaw_eq_lintegral`: the entropy rate of the chain of a
  Markov kernel `η`, started from an invariant probability measure `π` of finite entropy, is
  `H(X_1 | X_0)`, the mean under `π` of the entropies of the rows of `η`.
* `InformationTheory.entropyRate_infinitePi`,
  `ProbabilityTheory.iIndepFun.entropyRate_map_eq_shannonEntropy_map`: the entropy rate of a
  sequence of independent letters of law `μ`, a probability measure, is `H(μ)`, finite or not.
* `InformationTheory.entropyRate_eq_zero_of_shannonEntropy_ne_top`: a measure `Q` on the sequences
  has entropy rate `0` if its own entropy is finite, and
  `InformationTheory.entropyRate_eq_zero_of_ae_periodic`: this is the case if the sequences have
  almost surely a period `p ≠ 0` and `H(X_0, …, X_{p-1}) < ∞`. The alphabet is any measurable space.

## Implementation notes

The entropy rate is defined as a lower limit, so that the definition needs no proof of convergence.
The statements that compare it with the conditional entropies assume `H(X_0) < ∞`. The entropy rate
of a stationary law is `∞` if and only if `H(X_0) = ∞` (`InformationTheory.entropyRate_eq_top_iff`).

The definition and the limits for stationary laws are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/ShannonEntropy.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The characterization of the Markov laws of order
`k` generalizes two results of that repository, at the same commit, for a finite alphabet:
`isMarkovLaw_condDistrib_of_condEntropy_eq`, the converse direction, in
`EValuesResearch/ForLMLExplore/InformationTheory/MarkovCrossEntropy.lean`, and
`condEntropy_eq_entropyRate_iff`, the equivalence, in
`EValuesResearch/Results/DependentNulls/Stationary.lean`. The proof here is a different one: it uses
the equality case of Gibbs' inequality for each letter given its past, and not the relative entropy
of the words with respect to the Markov law with the same transitions.

## References

* [CT] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace InformationTheory

variable {A : Type*} [MeasurableSpace A] {Q : Measure (ℕ → A)} {k : ℕ}

/-! ### The entropy of the first letters -/

/-- The entropy of the first `n` letters increases with `n`. -/
lemma monotone_shannonEntropy_map_initSeg (Q : Measure (ℕ → A)) :
    Monotone fun n : ℕ ↦ shannonEntropy (Q.map (initSeg n)) := by
  intro m n hmn
  have h : Q.map (initSeg m) =
      (Q.map (initSeg n)).map fun (w : Fin n → A) (i : Fin m) ↦ w (Fin.castLE hmn i) := by
    rw [Measure.map_map (by fun_prop) (measurable_initSeg n)]
    congr 1 with ω i
    simp
  simp only [h]
  exact shannonEntropy_map_le _ _

/-- The first `0` letters have entropy `0`, under a probability measure. -/
@[simp]
lemma shannonEntropy_map_initSeg_zero (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] :
    shannonEntropy (Q.map (initSeg 0)) = 0 := by
  simp [initSeg_zero]

/-- The entropy of the word of length `1` is that of its letter. -/
@[simp]
lemma shannonEntropy_map_initSeg_one (Q : Measure (ℕ → A)) :
    shannonEntropy (Q.map (initSeg 1)) = shannonEntropy (Q.map fun ω ↦ ω 0) := by
  rw [← (MeasurableEquiv.funUnique (Fin 1) A).measurableEmbedding.shannonEntropy_map,
    Measure.map_map (MeasurableEquiv.measurable _) (measurable_initSeg 1)]
  exact congrArg (fun f ↦ shannonEntropy (Q.map f)) (funext MeasurableEquiv.funUnique_initSeg)

/-- The cross-entropy of the law of the first `n` letters under a measure `Q` with respect to their
law under a probability measure `P`, or under the zero measure, is the opposite of the mean under
`Q` of the logarithms of the probabilities of the words under `P`, on a countable alphabet with
measurable singletons. -/
lemma coe_crossEntropy_map_initSeg [Countable A] [MeasurableSingletonClass A]
    (Q P : Measure (ℕ → A)) [IsZeroOrProbabilityMeasure P] (n : ℕ) :
    (crossEntropy (Q.map (initSeg n)) (P.map (initSeg n)) : EReal) =
      -∫ᵉ ω, ENNReal.log (wordProb P n ω) ∂Q := by
  rw [eintegral_eq_neg_lintegral_of_nonpos fun ω ↦ by simpa using wordProb_le_one P n ω, neg_neg,
    crossEntropy_def, lintegral_map .of_discrete (measurable_initSeg n)]
  simp only [wordProb_eq_map, ENNReal.log_inv]

/-- **The conditional entropy of a letter given the past decreases** for a finite measure on the
sequences that is stationary, that is, preserved by the shift: `H(X_n | X_0, …, X_{n-1})` is
antitone in `n`, on a countable alphabet with measurable singletons. This is the monotonicity in
[CT, Theorem 4.2.2]. -/
theorem antitone_condEntropy_initSeg [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [IsFiniteMeasure Q] (hQ : MeasurePreserving (shift A) Q Q) :
    Antitone fun n : ℕ ↦ condEntropy (fun ω ↦ ω n) (initSeg n) Q := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h_tail : Measurable fun (w : Fin (n + 1) → A) (i : Fin n) ↦ w i.succ := by fun_prop
  calc condEntropy (fun ω ↦ ω (n + 1)) (initSeg (n + 1)) Q
      ≤ condEntropy (fun ω ↦ ω (n + 1)) (fun ω (i : Fin n) ↦ initSeg (n + 1) ω i.succ) Q :=
        condEntropy_le_condEntropy_comp (measurable_initSeg _).aemeasurable
          (measurable_pi_apply _).aemeasurable h_tail
    _ = condEntropy (fun ω ↦ ω n) (initSeg n) Q :=
        (hQ.identDistrib_initSeg_succ_prodMk n).condEntropy_eq

/-- For a stationary finite Markov law of order `k` with a finite kernel `κ`, on a nonempty standard
Borel space, the conditional entropy of a letter given the `n + k` letters before it is the mean of
the entropy of `κ` at the first `k` letters, for every `n`. -/
lemma _root_.ProbabilityTheory.IsMarkovLaw.condEntropy_initSeg_add [StandardBorelSpace A]
    [Nonempty A] [IsFiniteMeasure Q] {κ : Kernel (Fin k → A) A} [IsFiniteKernel κ]
    (h : IsMarkovLaw k κ Q) (hQ : MeasurePreserving (shift A) Q Q) (n : ℕ) :
    condEntropy (fun ω ↦ ω (n + k)) (initSeg (n + k)) Q =
      ∫⁻ ω, shannonEntropy (κ (initSeg k ω)) ∂Q := by
  rw [(isMarkovLaw_iff.1 h n).condEntropy_eq]
  simp only [Kernel.comap_apply, lastLetters_initSeg]
  exact (hQ.iterate n).lintegral_comp
    (κ.measurable_shannonEntropy.comp (measurable_initSeg k))

section Countable

variable [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure Q]

section Nonempty

variable [Nonempty A]

/-- **The chain rule for one more letter**: on a countable alphabet with measurable singletons,
`H(X_0, …, X_n) = H(X_0, …, X_{n-1}) + H(X_n | X_0, …, X_{n-1})`. -/
lemma shannonEntropy_map_initSeg_succ (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] (n : ℕ) :
    shannonEntropy (Q.map (initSeg (n + 1))) =
      shannonEntropy (Q.map (initSeg n)) + condEntropy (fun ω ↦ ω n) (initSeg n) Q := by
  rw [← shannonEntropy_map_prodMk (by fun_prop) (measurable_pi_apply n).aemeasurable,
    ← (MeasurableEquiv.finSuccProd A n).measurableEmbedding.shannonEntropy_map,
    Measure.map_map (by fun_prop) (measurable_initSeg _)]
  exact congrArg (fun f ↦ shannonEntropy (Q.map f))
    (funext (MeasurableEquiv.finSuccProd_initSeg n))

/-- **The chain rule for the entropy of the first letters** [CT, Theorem 2.5.1]: on a countable
alphabet with measurable singletons, `H(X_0, …, X_{n-1})` is the sum over `i < n` of the conditional
entropies `H(X_i | X_0, …, X_{i-1})`. -/
theorem shannonEntropy_map_initSeg_eq_sum (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] (n : ℕ) :
    shannonEntropy (Q.map (initSeg n)) =
      ∑ i ∈ Finset.range n, condEntropy (fun ω ↦ ω i) (initSeg i) Q := by
  induction n with
  | zero => simp
  | succ n ih => rw [shannonEntropy_map_initSeg_succ, ih, Finset.sum_range_succ]

/-- The conditional entropy of the first letter given the empty past is its entropy. -/
@[simp]
lemma condEntropy_initSeg_zero (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] :
    condEntropy (fun ω ↦ ω 0) (initSeg 0) Q = shannonEntropy (Q.map fun ω ↦ ω 0) :=
  condEntropy_eq_shannonEntropy_map_of_subsingleton (measurable_pi_apply 0).aemeasurable

/-- For a stationary law on a countable alphabet with measurable singletons, the conditional entropy
of a letter given the past is at most the entropy of a letter. -/
lemma condEntropy_initSeg_le_shannonEntropy (hQ : MeasurePreserving (shift A) Q Q) (n : ℕ) :
    condEntropy (fun ω ↦ ω n) (initSeg n) Q ≤ shannonEntropy (Q.map fun ω ↦ ω 0) := by
  simpa using antitone_condEntropy_initSeg hQ (Nat.zero_le n)

end Nonempty

/-- For a stationary law on a countable alphabet with measurable singletons, the entropy of the
first `n` letters is at most `n` times the entropy of a letter. -/
lemma shannonEntropy_map_initSeg_le_mul (hQ : MeasurePreserving (shift A) Q Q) (n : ℕ) :
    shannonEntropy (Q.map (initSeg n)) ≤ n * shannonEntropy (Q.map fun ω ↦ ω 0) := by
  have : Nonempty A := Q.nonempty_of_neZero.map fun ω ↦ ω 0
  rw [shannonEntropy_map_initSeg_eq_sum]
  simpa using Finset.sum_le_card_nsmul (Finset.range n) _ _ fun i _ ↦
    condEntropy_initSeg_le_shannonEntropy hQ i

/-- For a stationary law on a countable alphabet with measurable singletons, if the entropy of a
letter is finite, so is the entropy of the first `n` letters. -/
lemma shannonEntropy_map_initSeg_ne_top (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (n : ℕ) :
    shannonEntropy (Q.map (initSeg n)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hQ0)
    (shannonEntropy_map_initSeg_le_mul hQ n)

/-- **The entropy per letter decreases** for a stationary law on a countable alphabet with
measurable singletons: `H(X_0, …, X_{n-1}) / n` is antitone in `n ≥ 1`. -/
theorem antitoneOn_shannonEntropy_map_initSeg_div (hQ : MeasurePreserving (shift A) Q Q) :
    AntitoneOn (fun n : ℕ ↦ shannonEntropy (Q.map (initSeg n)) / n) (Set.Ici 1) := by
  have : Nonempty A := Q.nonempty_of_neZero.map fun ω ↦ ω 0
  simpa only [shannonEntropy_map_initSeg_eq_sum] using
    ENNReal.antitoneOn_sum_range_div (antitone_condEntropy_initSeg hQ)

end Countable

/-! ### The entropy rate -/

/-- The **entropy rate** of a law `Q` of sequences of letters: the lower limit of the entropy per
letter `H(X_0, …, X_{n-1}) / n`, in `[0, ∞]`. For a stationary probability measure `Q` on a
countable alphabet it is a limit (`InformationTheory.tendsto_shannonEntropy_div_entropyRate`). -/
noncomputable def entropyRate (Q : Measure (ℕ → A)) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ shannonEntropy (Q.map (initSeg n)) / n) atTop

/-- Unfolding lemma for `entropyRate`. -/
lemma entropyRate_def (Q : Measure (ℕ → A)) :
    entropyRate Q = liminf (fun n : ℕ ↦ shannonEntropy (Q.map (initSeg n)) / n) atTop := (rfl)

/-- The entropy rate of a law of sequences of letters of a finite alphabet with measurable
singletons is at most the logarithm of the number of letters. -/
theorem entropyRate_le_log_card [Finite A] [MeasurableSingletonClass A] (Q : Measure (ℕ → A))
    [IsProbabilityMeasure Q] : entropyRate Q ≤ ENNReal.ofReal (Real.log (Nat.card A)) := by
  have h (n : ℕ) : shannonEntropy (Q.map (initSeg n)) / n ≤
      ENNReal.ofReal (Real.log (Nat.card A)) := by
    refine ENNReal.div_le_of_le_mul' ((shannonEntropy_le_log_card _).trans_eq ?_)
    simp only [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact (liminf_le_liminf (.of_forall h)).trans_eq (liminf_const _)

section Countable

variable [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure Q]

/-- **The entropy rate as a limit**: for a stationary law on a countable alphabet with measurable
singletons, the entropy per letter `H(X_0, …, X_{n-1}) / n` tends to the entropy rate. -/
theorem tendsto_shannonEntropy_div_entropyRate (hQ : MeasurePreserving (shift A) Q Q) :
    Tendsto (fun n : ℕ ↦ shannonEntropy (Q.map (initSeg n)) / n) atTop (𝓝 (entropyRate Q)) := by
  have h_anti : Antitone fun n : ℕ ↦ shannonEntropy (Q.map (initSeg (n + 1))) / (n + 1 : ℕ) :=
    fun m n hmn ↦ antitoneOn_shannonEntropy_map_initSeg_div hQ (Set.mem_Ici.2 (by omega))
      (Set.mem_Ici.2 (by omega)) (by omega)
  have h := (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ shannonEntropy (Q.map (initSeg n)) / n)
    1).1 (tendsto_atTop_iInf h_anti)
  rwa [entropyRate_def, h.liminf_eq]

/-- For a stationary law on a countable alphabet with measurable singletons, the entropy of the
first `n` letters is at least `n` times the entropy rate. -/
theorem natCast_mul_entropyRate_le (hQ : MeasurePreserving (shift A) Q Q) (n : ℕ) :
    n * entropyRate Q ≤ shannonEntropy (Q.map (initSeg n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : entropyRate Q ≤ shannonEntropy (Q.map (initSeg n)) / n := by
    refine le_of_tendsto (tendsto_shannonEntropy_div_entropyRate hQ) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact antitoneOn_shannonEntropy_map_initSeg_div hQ (Set.mem_Ici.2 hn)
      (Set.mem_Ici.2 (hn.trans_le hm)) hm
  exact (mul_le_mul_right h _).trans ENNReal.mul_div_le

/-- For a stationary law on a countable alphabet with measurable singletons, the entropy rate is at
most the entropy of a letter. -/
theorem entropyRate_le_shannonEntropy (hQ : MeasurePreserving (shift A) Q Q) :
    entropyRate Q ≤ shannonEntropy (Q.map fun ω ↦ ω 0) := by
  simpa using natCast_mul_entropyRate_le hQ 1

/-- For a stationary law on a countable alphabet with measurable singletons, the entropy rate is
infinite if and only if the entropy of a letter is infinite. -/
theorem entropyRate_eq_top_iff (hQ : MeasurePreserving (shift A) Q Q) :
    entropyRate Q = ∞ ↔ shannonEntropy (Q.map fun ω ↦ ω 0) = ∞ := by
  refine ⟨fun h ↦ top_le_iff.1 (h.symm.trans_le (entropyRate_le_shannonEntropy hQ)),
    fun h ↦ ?_⟩
  refine tendsto_nhds_unique (tendsto_shannonEntropy_div_entropyRate hQ)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : shannonEntropy (Q.map (initSeg n)) = ∞ := by
    simpa [h] using monotone_shannonEntropy_map_initSeg Q hn
  rw [h1, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

variable [Nonempty A]

/-- **The entropy rate as a limit of conditional entropies** [CT, Theorem 4.2.1]: for a stationary
law on a countable alphabet with measurable singletons, if the entropy of a letter is finite, then
`H(X_n | X_0, …, X_{n-1})` tends to the entropy rate. -/
theorem tendsto_condEntropy_entropyRate (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) :
    Tendsto (fun n : ℕ ↦ condEntropy (fun ω ↦ ω n) (initSeg n) Q) atTop (𝓝 (entropyRate Q)) := by
  have h_lim := tendsto_atTop_iInf (antitone_condEntropy_initSeg hQ)
  have h_avg := ENNReal.tendsto_sum_range_div
    (fun n ↦ ne_top_of_le_ne_top hQ0 (condEntropy_initSeg_le_shannonEntropy hQ n)) h_lim
  simp only [← shannonEntropy_map_initSeg_eq_sum] at h_avg
  rwa [tendsto_nhds_unique (tendsto_shannonEntropy_div_entropyRate hQ) h_avg]

/-- For a stationary law on a countable alphabet with measurable singletons, if the entropy of a
letter is finite, the entropy rate is at most `H(X_n | X_0, …, X_{n-1})`, for every `n`. -/
theorem entropyRate_le_condEntropy (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (n : ℕ) :
    entropyRate Q ≤ condEntropy (fun ω ↦ ω n) (initSeg n) Q :=
  (antitone_condEntropy_initSeg hQ).le_of_tendsto (tendsto_condEntropy_entropyRate hQ hQ0) n

/-! ### Markov laws -/

section Markov

variable {κ : Kernel (Fin k → A) A} [IsFiniteKernel κ]

omit [Nonempty A] in
/-- **The entropy rate of a stationary Markov law of order `k`** with a finite kernel `κ`, on a
countable alphabet with measurable singletons, is the mean of the entropy of `κ` at the first `k`
letters, if the entropy of a letter is finite. -/
theorem _root_.ProbabilityTheory.IsMarkovLaw.entropyRate_eq_lintegral (h : IsMarkovLaw k κ Q)
    (hQ : MeasurePreserving (shift A) Q Q) (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) :
    entropyRate Q = ∫⁻ ω, shannonEntropy (κ (initSeg k ω)) ∂Q := by
  have : Nonempty A := Q.nonempty_of_neZero.map fun ω ↦ ω 0
  have h_lim := (tendsto_add_atTop_iff_nat k).2 (tendsto_condEntropy_entropyRate hQ hQ0)
  simp only [h.condEntropy_initSeg_add hQ] at h_lim
  exact tendsto_nhds_unique h_lim tendsto_const_nhds

/-- **The entropy rate of a stationary Markov law of order `k`** with a finite kernel, on a
countable alphabet with measurable singletons, is `H(X_k | X_0, …, X_{k-1})`, if the entropy of a
letter is finite. -/
theorem _root_.ProbabilityTheory.IsMarkovLaw.entropyRate_eq_condEntropy (h : IsMarkovLaw k κ Q)
    (hQ : MeasurePreserving (shift A) Q Q) (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) :
    entropyRate Q = condEntropy (fun ω ↦ ω k) (initSeg k) Q := by
  have h0 := h.condEntropy_initSeg_add hQ 0
  rw [Nat.zero_add] at h0
  rw [h.entropyRate_eq_lintegral hQ hQ0, h0]

end Markov

/-- **The entropy rate characterizes the Markov laws of order `k`**: for a stationary law on a
countable alphabet with measurable singletons, if the entropy of a letter is finite, the entropy
rate is `H(X_k | X_0, …, X_{k-1})` if and only if the law is a Markov law of order `k`, whose kernel
is then the conditional law of `X_k` given `X_0, …, X_{k-1}`. -/
theorem entropyRate_eq_condEntropy_iff (hQ : MeasurePreserving (shift A) Q Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (k : ℕ) :
    entropyRate Q = condEntropy (fun ω ↦ ω k) (initSeg k) Q ↔
      IsMarkovLaw k (condDistrib (fun ω ↦ ω k) (initSeg k) Q) Q := by
  refine ⟨fun h ↦ isMarkovLaw_iff.2 fun n ↦ ?_, fun h ↦ h.entropyRate_eq_condEntropy hQ hQ0⟩
  have h_X (n : ℕ) : AEMeasurable (fun ω : ℕ → A ↦ ω n) Q := (measurable_pi_apply n).aemeasurable
  have h_past (n : ℕ) : AEMeasurable (initSeg (𝓧 := A) n) Q := (measurable_initSeg n).aemeasurable
  set κ := condDistrib (fun ω ↦ ω k) (initSeg k) Q
  -- `H(X_{n+k} | X_0, …, X_{n+k-1})` is at most the mean of `log (1 / κ {X_{n+k}})`, for `κ` at the
  -- last `k` letters, the cross-entropy of `κ`, which is the entropy rate: these are equal
  rw [← condEntropy_eq_lintegral_log_inv_iff (h_past _) (h_X _)
    (ne_top_of_le_ne_top hQ0 (condEntropy_initSeg_le_shannonEntropy hQ _))]
  refine (condEntropy_le_lintegral_log_inv (h_past _) (h_X _) _).antisymm ?_
  calc ∫⁻ ω, (ENNReal.log (κ.comap (lastLetters n k) (measurable_lastLetters n k)
        (initSeg (n + k) ω) {ω (n + k)})⁻¹).toENNReal ∂Q
      = markovCrossEntropy Q κ := by
        rw [markovCrossEntropy_def,
          ← (hQ.iterate n).lintegral_comp (measurable_toENNReal_log_inv_initSeg κ)]
        simp only [Kernel.comap_apply, lastLetters_initSeg, shift_iterate_apply, Nat.add_comm n k]
    _ = entropyRate Q := by rw [h, markovCrossEntropy_condDistrib]
    _ ≤ condEntropy (fun ω ↦ ω (n + k)) (initSeg (n + k)) Q := entropyRate_le_condEntropy hQ hQ0 _

end Countable

section Countable

variable [Countable A] [MeasurableSingletonClass A]

/-- **The entropy rate of a stationary Markov chain** [CT, Theorem 4.2.4]: for a Markov kernel `η`
with an invariant probability measure `π` of finite entropy, on a countable alphabet with measurable
singletons, the entropy rate of the chain started from `π` is the mean under `π` of the entropies of
the rows of `η`. -/
theorem entropyRate_markovChainLaw_eq_lintegral {π : Measure A} [IsProbabilityMeasure π]
    {η : Kernel A A} [IsMarkovKernel η] (hπ : η.Invariant π) (hH : shannonEntropy π ≠ ∞) :
    entropyRate (markovChainLaw π η) = ∫⁻ x, shannonEntropy (η x) ∂π := by
  have h0 := markovChainLaw_map_eval_zero π η
  have h : IsMarkovLaw 1 (η.comap (fun w ↦ w 0) (measurable_pi_apply 0)) (markovChainLaw π η) :=
    isMarkovLaw_one_iff.2 (by rw [h0])
  rw [h.entropyRate_eq_lintegral hπ.measurePreserving_shift_markovChainLaw (by rwa [h0])]
  conv_rhs => rw [← h0, lintegral_map η.measurable_shannonEntropy (measurable_pi_apply 0)]
  simp only [Kernel.comap_apply, initSeg_apply, Fin.val_zero]

/-- **The entropy rate of a stationary Markov chain is `H(X_1 | X_0)`**: here the chain has a Markov
kernel `η` and is started from an invariant probability measure `π` of finite entropy, on a
countable alphabet with measurable singletons. -/
theorem entropyRate_markovChainLaw [Nonempty A] {π : Measure A} [IsProbabilityMeasure π]
    {η : Kernel A A} [IsMarkovKernel η] (hπ : η.Invariant π) (hH : shannonEntropy π ≠ ∞) :
    entropyRate (markovChainLaw π η) =
      condEntropy (fun ω ↦ ω 1) (fun ω ↦ ω 0) (markovChainLaw π η) := by
  have h : HasCondDistrib (fun ω : ℕ → A ↦ ω 1) (fun ω ↦ ω 0) η (markovChainLaw π η) :=
    Measure.hasCondDistrib_eval_succ_eval_markovChainLaw 0
  rw [entropyRate_markovChainLaw_eq_lintegral hπ hH, h.condEntropy_eq]
  conv_lhs => rw [← markovChainLaw_map_eval_zero π η,
    lintegral_map η.measurable_shannonEntropy (measurable_pi_apply 0)]

/-! ### Independent letters -/

/-- **The entropy rate of an i.i.d. sequence is the entropy of a letter**, finite or not, for a
probability measure `μ` on a countable alphabet with measurable singletons. -/
@[simp]
theorem entropyRate_infinitePi (μ : Measure A) [IsProbabilityMeasure μ] :
    entropyRate (Measure.infinitePi fun _ ↦ μ) = shannonEntropy μ := by
  have hQ := measurePreserving_shift μ
  have h0 : (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω ↦ ω 0) = μ :=
    Measure.infinitePi_map_eval _ _
  by_cases hμ : shannonEntropy μ = ∞
  · rw [hμ, entropyRate_eq_top_iff hQ, h0, hμ]
  · have h : IsMarkovLaw 0 (Kernel.const _ μ) (Measure.infinitePi fun _ ↦ μ) :=
      isMarkovLaw_zero_iff.2 (by simp only [Kernel.const_apply])
    simpa using h.entropyRate_eq_lintegral hQ (by rwa [h0])

/-- **The entropy rate of i.i.d. random variables is the entropy of one of them**, finite or not,
for random variables on any probability space with values in a countable alphabet with measurable
singletons. -/
theorem _root_.ProbabilityTheory.iIndepFun.entropyRate_map_eq_shannonEntropy_map {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → A} (h : iIndepFun X P)
    (hX : ∀ i, IdentDistrib (X i) (X 0) P P) :
    entropyRate (P.map fun ω i ↦ X i ω) = shannonEntropy (P.map (X 0)) := by
  have := h.isProbabilityMeasure
  rw [h.map_fun_eq_infinitePi_map₀' fun i ↦ (hX i).aemeasurable_fst]
  simp only [fun i ↦ (hX i).map_eq, entropyRate_infinitePi]

/-- **The entropy rate is the entropy of a letter exactly for i.i.d. sequences**, among the
stationary laws for which the entropy of a letter is finite, on a countable alphabet with measurable
singletons. -/
theorem entropyRate_eq_shannonEntropy_iff [IsProbabilityMeasure Q]
    (hQ : MeasurePreserving (shift A) Q Q) (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) :
    entropyRate Q = shannonEntropy (Q.map fun ω ↦ ω 0) ↔
      Q = Measure.infinitePi fun _ ↦ Q.map fun ω ↦ ω 0 := by
  have : Nonempty A := Q.nonempty_of_neZero.map fun ω ↦ ω 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := isMarkovLaw_zero_iff.1
      ((entropyRate_eq_condEntropy_iff hQ hQ0 0).1 (by rw [h, condEntropy_initSeg_zero]))
    set ν := condDistrib (fun ω : ℕ → A ↦ ω 0) (initSeg 0) Q default
    rw [h0, Measure.infinitePi_map_eval]
  · conv_lhs => rw [h]
    exact entropyRate_infinitePi _

end Countable

/-! ### Laws of entropy rate `0` -/

/-- **A law of finite entropy has entropy rate `0`**: a measure `Q` on the sequences of letters has
entropy rate `0` if its own entropy, as a measure on the space of sequences, is finite. -/
theorem entropyRate_eq_zero_of_shannonEntropy_ne_top (hQ : shannonEntropy Q ≠ ∞) :
    entropyRate Q = 0 := by
  have h : Tendsto (fun n : ℕ ↦ shannonEntropy Q / n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hQ)
  rw [entropyRate_def]
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ by gcongr; exact shannonEntropy_map_le _ _).liminf_eq

/-- **A periodic sequence has entropy rate `0`**: if almost every sequence under `Q` has the period
`p ≠ 0`, and the entropy of the first `p` letters is finite, then the entropy rate of `Q` is `0`. -/
theorem entropyRate_eq_zero_of_ae_periodic {p : ℕ} (hp : p ≠ 0)
    (hQ : ∀ᵐ ω ∂Q, Function.Periodic ω p) (hfin : shannonEntropy (Q.map (initSeg p)) ≠ ∞) :
    entropyRate Q = 0 := by
  -- the sequence is almost surely the periodic extension of its first `p` letters
  let e (w : Fin p → A) (n : ℕ) : A := w ⟨n % p, Nat.mod_lt n (Nat.pos_of_ne_zero hp)⟩
  have he : Q = (Q.map (initSeg p)).map e := by
    rw [Measure.map_map (by fun_prop) (measurable_initSeg p)]
    conv_lhs => rw [← Measure.map_id (μ := Q)]
    refine Measure.map_congr ?_
    filter_upwards [hQ] with ω hω
    ext n
    simp [e, hω.map_mod_nat]
  refine entropyRate_eq_zero_of_shannonEntropy_ne_top (ne_top_of_le_ne_top hfin ?_)
  conv_lhs => rw [he]
  exact shannonEntropy_map_le _ _

end InformationTheory
