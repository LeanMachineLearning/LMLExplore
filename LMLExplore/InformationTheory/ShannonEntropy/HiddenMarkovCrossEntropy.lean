/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Dynamics.Ergodic.LyapunovExponent
public import LMLExplore.InformationTheory.ShannonEntropy.Basic
public import LMLExplore.Probability.MarkovChain.HiddenMarkov
import LMLExplore.Data.EReal.Basic
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Topology.Compactness.Compact
import LMLExplore.Topology.Instances.EReal.Lemmas
import Statlib.ForMathlib.EReal

/-!
# The exponent of the likelihood of a hidden Markov model along a stationary sequence

Let `Q` be a stationary ergodic law of sequences of letters of a finite alphabet, and consider a
hidden Markov model with finitely many hidden states, transition matrix `t` and emission matrix `b`.
Whether or not `Q` is the law of such a model, the likelihood `P(ω 0, …, ω (n - 1))` of the model
decreases exponentially along `Q`-almost every sequence `ω`: `-(1/n) log P(ω 0, …, ω (n - 1))`
converges to a constant in `[0, ∞]`, the **cross-entropy rate** of the model under `Q`. It is also
the limit of the cross-entropy per letter of the first `n` letters. It does not depend on the
initial law of the hidden chain, if this law charges every hidden state.

The likelihood is a sum of entries of a product of nonnegative matrices, one for each letter, and
the cross-entropy rate is the opposite of their top Lyapunov exponent
(`LMLExplore/Dynamics/Ergodic/LyapunovExponent.lean`). It follows that it is continuous in the
matrices `t` and `b`, and that the exponential bounds on the likelihood are uniform on compact sets
of matrices.

## Main definitions

* `InformationTheory.hiddenMarkovCrossEntropyRate Q t b`: the cross-entropy rate under `Q` of the
  hidden Markov model with transition matrix `t` and emission matrix `b`, in `[0, ∞]`.

## Main statements

The alphabet and the space of hidden states are finite, with measurable singletons, and `Q` is a
probability measure on the sequences of letters. The transition and emission kernels `T` and `B` are
Markov kernels.

* `InformationTheory.continuous_hiddenMarkovCrossEntropyRate`: the rate is a continuous function of
  the transition and emission matrices, with values in `[0, ∞]`.
* `InformationTheory.tendsto_crossEntropy_hiddenMarkovLaw_div`: if `Q` is preserved by the shift,
  the cross-entropy of the law of the first `n` letters under `Q` with respect to their law under
  the model, divided by `n`, converges to the rate, for an initial probability law that charges
  every hidden state.
* `InformationTheory.ae_forall_tendsto_neg_log_wordProb_hiddenMarkovLaw_div`: if the shift is
  ergodic for `Q`, then for `Q`-almost every `ω`, for all the models at once,
  `-(1/n) log P(ω 0, …, ω (n - 1))` converges to the rate, for a finite initial measure that charges
  every hidden state.
* `InformationTheory.ae_forall_isCompact_eventually_lt_neg_log_wordProb_hiddenMarkovLaw_div`: under
  the same hypotheses on `Q`, if the rates are greater than `c` on a compact set of pairs of
  matrices, then for all large `n` so are the `-(1/n) log P(ω 0, …, ω (n - 1))`, for all the models
  with matrices in this set and all the initial probability laws.
* `InformationTheory.ae_forall_isCompact_eventually_neg_log_wordProb_hiddenMarkovLaw_div_lt`: the
  same for rates less than `c`, and for all the initial probability laws that give mass at least `m`
  to every hidden state, with a given `m > 0`.

## Implementation notes

The rate is defined for all matrices with nonnegative entries, and not only for stochastic matrices,
so that it is a function on the topological space of the pairs of matrices. For the matrices of
Markov kernels the exponent of the products is nonpositive, and the rate is its opposite
(`InformationTheory.coe_hiddenMarkovCrossEntropyRate`).

The statements are adapted from `EValuesResearch/Results/DependentNulls/HiddenRate.lean` and
`EValuesResearch/Results/DependentNulls/HiddenMarkov.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the rate is lower semicontinuous and the bounds hold for the maximum over
the initial state. The proof there applies Kingman's theorem to the suprema over neighbourhoods of a
parameter.

## References

* [Kin68] J. F. C. Kingman, *The ergodic theory of subadditive stochastic processes*, Journal of the
  Royal Statistical Society Series B 30, 1968.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62.
-/

public section

open Filter LMLExplore MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace InformationTheory

variable {A S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace A] {Q : Measure (ℕ → A)}

/-! ### The cross-entropy rate -/

/-- The **cross-entropy rate** under a law `Q` of sequences of letters of the hidden Markov model
with transition matrix `t` and emission matrix `b`, in `[0, ∞]`: the opposite of the top Lyapunov
exponent under `Q` of the matrices with entries `b s a * t s s'`, or `0` if this exponent is
positive, which does not happen for stochastic matrices `t` and `b`. For a stationary ergodic `Q`
on a finite alphabet, it is the exponent of the decrease of the likelihood of the model along
`Q`-almost every sequence
(`InformationTheory.ae_forall_tendsto_neg_log_wordProb_hiddenMarkovLaw_div`). -/
noncomputable def hiddenMarkovCrossEntropyRate (Q : Measure (ℕ → A)) (t : Matrix S S ℝ≥0)
    (b : Matrix S A ℝ≥0) : ℝ≥0∞ :=
  (-topLyapunovExponent Q (hiddenMarkovMatrix t b)).toENNReal

/-- Unfolding lemma for `hiddenMarkovCrossEntropyRate`. -/
lemma hiddenMarkovCrossEntropyRate_def (Q : Measure (ℕ → A)) (t : Matrix S S ℝ≥0)
    (b : Matrix S A ℝ≥0) :
    hiddenMarkovCrossEntropyRate Q t b =
      (-topLyapunovExponent Q (hiddenMarkovMatrix t b)).toENNReal := (rfl)

/-- **The cross-entropy rate of a hidden Markov model is continuous in its matrices**, with values
in `[0, ∞]`, for a probability measure `Q` on the sequences of letters of a finite alphabet with
measurable singletons and a finite set of hidden states. The measure `Q` need not be stationary. -/
@[fun_prop]
theorem continuous_hiddenMarkovCrossEntropyRate [Finite A] [MeasurableSingletonClass A]
    (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] :
    Continuous fun p : Matrix S S ℝ≥0 × Matrix S A ℝ≥0 ↦
      hiddenMarkovCrossEntropyRate Q p.1 p.2 := by
  simp only [hiddenMarkovCrossEntropyRate_def]
  exact EReal.continuous_toENNReal.comp (continuous_neg.comp
    ((continuous_topLyapunovExponent Q).comp continuous_hiddenMarkovMatrix))

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  {T : Kernel S S} [IsMarkovKernel T] {B : Kernel S A} [IsMarkovKernel B] {μ : Measure S}

/-! ### The likelihood and the sum of the entries of the product of matrices -/

section Bounds

variable [Countable A] [SFinite μ]

/-- If the initial measure gives mass at most `C` to every hidden state, the logarithm of the
likelihood is at most that of the sum of the entries of the product of the matrices of the letters,
plus `log C`. The initial measure is s-finite, the space of states finite and the alphabet
countable, both with measurable singletons. -/
lemma log_wordProb_hiddenMarkovLaw_le {C : ℝ≥0∞} (hC : ∀ s, μ {s} ≤ C) (n : ℕ) (ω : ℕ → A) :
    ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) ≤
      logSumPrefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω + ENNReal.log C := by
  rw [logSumPrefixProd_def, ← ENNReal.log_mul_add, wordProb_hiddenMarkovLaw_eq_sum, mul_comm]
  push_cast
  rw [Finset.mul_sum]
  gcongr with s
  exact hC s

/-- If the initial measure gives mass at least `c` to every hidden state, the logarithm of the
likelihood is at least that of the sum of the entries of the product of the matrices of the letters,
plus `log c`. The initial measure is s-finite, the space of states finite and the alphabet
countable, both with measurable singletons. -/
lemma le_log_wordProb_hiddenMarkovLaw {c : ℝ≥0∞} (hc : ∀ s, c ≤ μ {s}) (n : ℕ) (ω : ℕ → A) :
    logSumPrefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω + ENNReal.log c ≤
      ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) := by
  rw [logSumPrefixProd_def, ← ENNReal.log_mul_add, wordProb_hiddenMarkovLaw_eq_sum, mul_comm]
  push_cast
  rw [Finset.mul_sum]
  gcongr with s
  exact hc s

end Bounds

/-- For a probability measure `μ`, the logarithm of the likelihood is at most that of the sum of the
entries of the product. -/
private lemma log_wordProb_le_logSumPrefixProd [Countable A] [IsProbabilityMeasure μ] (n : ℕ)
    (ω : ℕ → A) :
    ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) ≤
      logSumPrefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω := by
  simpa using log_wordProb_hiddenMarkovLaw_le (T := T) (B := B) (fun s ↦ prob_le_one (μ := μ)) n ω

/-- For a finite measure `μ` that charges every hidden state, the logarithm of the likelihood is
that of the sum of the entries of the product, up to additive constants. -/
private lemma exists_add_le_log_wordProb_le_add [Countable A] [IsFiniteMeasure μ]
    (hμ : ∀ s, μ {s} ≠ 0) :
    ∃ c C : ℝ, ∀ (T : Kernel S S) [IsMarkovKernel T] (B : Kernel S A) [IsMarkovKernel B] (n : ℕ)
      (ω : ℕ → A), logSumPrefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω + c ≤
          ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) ∧
        ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) ≤
          logSumPrefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω + C := by
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ≥0∞, m ≠ 0 ∧ ∀ s, m ≤ μ {s} := by
    rcases isEmpty_or_nonempty S with _ | _
    · exact ⟨1, one_ne_zero, isEmptyElim⟩
    · obtain ⟨s₀, hs₀⟩ := Finite.exists_min fun s ↦ μ {s}
      exact ⟨μ {s₀}, hμ s₀, hs₀⟩
  refine ⟨Real.log (min m 1).toReal, Real.log (max (μ Set.univ) 1).toReal,
    fun T _ B _ n ω ↦ ⟨?_, ?_⟩⟩
  · rw [← ENNReal.log_pos_real (by simp [hm0]) (by simp)]
    exact le_log_wordProb_hiddenMarkovLaw (fun s ↦ (min_le_left _ _).trans (hm s)) n ω
  · rw [← ENNReal.log_pos_real (by simp) (by simp)]
    exact log_wordProb_hiddenMarkovLaw_le
      (fun s ↦ (measure_mono (Set.subset_univ _)).trans (le_max_left _ _)) n ω

/-- The top Lyapunov exponent of the matrices of a hidden Markov model is nonpositive, for a
probability measure `Q` on the sequences of letters of a countable alphabet with measurable
singletons, and a finite set of hidden states with measurable singletons. -/
lemma topLyapunovExponent_hiddenMarkovMatrix_nonpos [Countable A] (Q : Measure (ℕ → A))
    [IsProbabilityMeasure Q] (T : Kernel S S) [IsMarkovKernel T] (B : Kernel S A)
    [IsMarkovKernel B] :
    topLyapunovExponent Q (hiddenMarkovMatrix T.toMatrix B.toMatrix) ≤ 0 := by
  -- for the counting measure as initial measure, the sum of the entries is the mass of a word, at
  -- most the total mass
  have h (n : ℕ) (ω : ℕ → A) :
      logSumPrefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω ≤ (Fintype.card S : ℝ) := by
    have h1 := le_log_wordProb_hiddenMarkovLaw (T := T) (B := B) (μ := Measure.count) (c := 1)
      (fun s ↦ by simp) n ω
    have h2 : wordProb (hiddenMarkovLaw Measure.count T B) n ω ≤ Fintype.card S := by
      simpa using antitone_wordProb (hiddenMarkovLaw Measure.count T B) ω n.zero_le
    rw [ENNReal.log_one, add_zero] at h1
    refine h1.trans ((ENNReal.log_le_log h2).trans ((ENNReal.log_le_sub_one _).trans ?_))
    simp only [ENNReal.toEReal_natCast, EReal.coe_natCast]
    exact EReal.sub_le_of_le_add (le_add_of_nonneg_right zero_le_one)
  refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card S : ℝ) |>
    EReal.tendsto_coe.2) ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  refine (topLyapunovExponent_le_eintegral_div Q _ hn).trans ?_
  rw [EReal.coe_div]
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _)
    ((eintegral_mono fun ω ↦ h n ω).trans_eq ?_)
  simp

/-- For Markov kernels, the cross-entropy rate is the opposite of the top Lyapunov exponent, for a
probability measure `Q` on the sequences of letters of a countable alphabet with measurable
singletons, and a finite set of hidden states with measurable singletons. -/
lemma coe_hiddenMarkovCrossEntropyRate [Countable A] (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q]
    (T : Kernel S S) [IsMarkovKernel T] (B : Kernel S A) [IsMarkovKernel B] :
    (hiddenMarkovCrossEntropyRate Q T.toMatrix B.toMatrix : EReal) =
      -topLyapunovExponent Q (hiddenMarkovMatrix T.toMatrix B.toMatrix) := by
  rw [hiddenMarkovCrossEntropyRate_def, EReal.coe_toENNReal]
  simpa using topLyapunovExponent_hiddenMarkovMatrix_nonpos Q T B

/-! ### The convergence of the cross-entropies -/

variable [Finite A] [IsProbabilityMeasure Q]

/-- The cross-entropy of the law of the first `n` letters under `Q` with respect to their law under
a probability measure `P` is the opposite of the mean under `Q` of the logarithms of the
probabilities of the words under `P`. -/
private lemma coe_crossEntropy_map_initSeg (Q P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    (n : ℕ) :
    (crossEntropy (Q.map (initSeg n)) (P.map (initSeg n)) : EReal) =
      -∫ᵉ ω, ENNReal.log (wordProb P n ω) ∂Q := by
  rw [eintegral_eq_neg_lintegral_of_nonpos fun ω ↦ by simpa using wordProb_le_one P n ω, neg_neg,
    crossEntropy_def, lintegral_map .of_discrete (measurable_initSeg n)]
  simp only [wordProb_eq_map, ENNReal.log_inv]

/-- **The cross-entropy per letter of a hidden Markov model converges.** Let `Q` be a probability
measure on the sequences of letters of a finite alphabet, preserved by the shift, and consider a
hidden Markov model with a finite space of states, both spaces with measurable singletons. For
every initial probability law `μ` that charges every hidden state, the cross-entropy of the law of
the first `n` letters under `Q` with respect to their law under the model, divided by `n`, converges
to the cross-entropy rate, which does not depend on `μ`. -/
theorem tendsto_crossEntropy_hiddenMarkovLaw_div (hQ : MeasurePreserving (shift A) Q Q)
    (T : Kernel S S) [IsMarkovKernel T] (B : Kernel S A) [IsMarkovKernel B]
    [IsProbabilityMeasure μ] (hμ : ∀ s, μ {s} ≠ 0) :
    Tendsto (fun n : ℕ ↦ crossEntropy (Q.map (initSeg n))
      ((hiddenMarkovLaw μ T B).map (initSeg n)) / n) atTop
      (𝓝 (hiddenMarkovCrossEntropyRate Q T.toMatrix B.toMatrix)) := by
  obtain ⟨c, _, hc⟩ := exists_add_le_log_wordProb_le_add (A := A) hμ
  have h := tendsto_eintegral_logSumPrefixProd_div hQ (hiddenMarkovMatrix T.toMatrix B.toMatrix)
  -- the mean of the logarithm of the likelihood, between two sequences with the same limit
  have h1 : Tendsto (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) ∂Q) / n)
      atTop (𝓝 (topLyapunovExponent Q (hiddenMarkovMatrix T.toMatrix B.toMatrix))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (EReal.tendsto_add_coe_div_natCast tendsto_id h c) h (fun n ↦ ?_) fun n ↦ ?_
    · refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) ?_
      rw [← eintegral_add_const (measurable_logSumPrefixProd _ _).aemeasurable
        (EReal.coe_ne_bot c) (EReal.coe_ne_top c)]
      exact eintegral_mono fun ω ↦ (hc T B n ω).1
    · exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _)
        (eintegral_mono fun ω ↦ log_wordProb_le_logSumPrefixProd n ω)
  rw [← EReal.tendsto_coe_ennreal, coe_hiddenMarkovCrossEntropyRate]
  refine h1.neg.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ .symm ?_)
  beta_reduce
  rw [EReal.coe_ennreal_div (by exact_mod_cast hn), coe_crossEntropy_map_initSeg, EReal.neg_div,
    ENNReal.toEReal_natCast]

/-! ### The likelihood along a stationary ergodic sequence -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- For almost every sequence, the convergence of the logarithm of the sum of the entries of the
product, locally uniform in the pairs of matrices. -/
private lemma ae_forall_tendsto_logSumPrefixProd_hiddenMarkovMatrix_div
    (hQ : Ergodic (shift A) Q) :
    ∀ᵐ ω ∂Q, ∀ p : Matrix S S ℝ≥0 × Matrix S A ℝ≥0,
      Tendsto (fun q : ℕ × (Matrix S S ℝ≥0 × Matrix S A ℝ≥0) ↦
        logSumPrefixProd (hiddenMarkovMatrix q.2.1 q.2.2) q.1 ω / q.1) (atTop ×ˢ 𝓝 p)
        (𝓝 (topLyapunovExponent Q (hiddenMarkovMatrix p.1 p.2))) :=
  (ae_forall_tendsto_logSumPrefixProd_div hQ).mono fun _ hω p ↦
    (hω _).comp (tendsto_id.prodMap (continuous_hiddenMarkovMatrix.tendsto p))

/-- **The exponent of the likelihood of a hidden Markov model along a stationary sequence.** Let `Q`
be a stationary ergodic law of sequences of letters of a finite alphabet, that is, a probability
measure for which the shift is ergodic, and consider the hidden Markov models with a given finite
space of states, both spaces with measurable singletons. For `Q`-almost every sequence `ω`, for all
the transition kernels `T`, the emission kernels `B` and the finite initial measures `μ` that charge
every hidden state, `-(1/n) log P(ω 0, …, ω (n - 1))` tends to the cross-entropy rate, finite or
infinite, for `P` the law of the observations. The null set depends neither on `T` and `B` nor on
`μ`. -/
theorem ae_forall_tendsto_neg_log_wordProb_hiddenMarkovLaw_div (hQ : Ergodic (shift A) Q) :
    ∀ᵐ ω ∂Q, ∀ (T : Kernel S S) [IsMarkovKernel T] (B : Kernel S A) [IsMarkovKernel B]
      (μ : Measure S) [IsFiniteMeasure μ], (∀ s, μ {s} ≠ 0) →
        Tendsto (fun n : ℕ ↦ -ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) / (n : EReal))
          atTop (𝓝 (hiddenMarkovCrossEntropyRate Q T.toMatrix B.toMatrix : EReal)) := by
  filter_upwards [ae_forall_tendsto_logSumPrefixProd_hiddenMarkovMatrix_div (S := S) hQ]
    with ω hω T _ B _ μ _ hμ
  obtain ⟨c, C, hcC⟩ := exists_add_le_log_wordProb_le_add (A := A) hμ
  have h := (hω (T.toMatrix, B.toMatrix)).comp (tendsto_id.prodMk tendsto_const_nhds)
  rw [coe_hiddenMarkovCrossEntropyRate]
  simp only [EReal.neg_div]
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (EReal.tendsto_add_coe_div_natCast tendsto_id h c)
    (EReal.tendsto_add_coe_div_natCast tendsto_id h C)
    (fun n ↦ EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) (hcC T B n ω).1)
    fun n ↦ EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) (hcC T B n ω).2).neg

/-- **An upper bound on the likelihood, uniform on compact sets of parameters.** Let `Q` be a
stationary ergodic law of sequences of letters of a finite alphabet, that is, a probability measure
for which the shift is ergodic, and consider the hidden Markov models with a given finite space of
states, both spaces with measurable singletons. For `Q`-almost every sequence `ω`, for every compact
set `K` of pairs of matrices and every `c` such that all the cross-entropy rates on `K` are greater
than `c`, for all large `n`, `-(1/n) log P(ω 0, …, ω (n - 1))` is greater than `c` for all the laws
`P` of the observations with transition and emission matrices in `K` and any initial probability
law. How large `n` has to be depends on `ω`, `K` and `c` only. -/
theorem ae_forall_isCompact_eventually_lt_neg_log_wordProb_hiddenMarkovLaw_div
    (hQ : Ergodic (shift A) Q) :
    ∀ᵐ ω ∂Q, ∀ K : Set (Matrix S S ℝ≥0 × Matrix S A ℝ≥0), IsCompact K → ∀ c : ℝ≥0∞,
      (∀ p ∈ K, c < hiddenMarkovCrossEntropyRate Q p.1 p.2) →
        ∀ᶠ n : ℕ in atTop, ∀ (T : Kernel S S) [IsMarkovKernel T] (B : Kernel S A)
          [IsMarkovKernel B], (T.toMatrix, B.toMatrix) ∈ K →
            ∀ (μ : Measure S) [IsProbabilityMeasure μ],
              (c : EReal) < -ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) / (n : EReal) := by
  filter_upwards [ae_forall_tendsto_logSumPrefixProd_hiddenMarkovMatrix_div (S := S) hQ]
    with ω hω K hK c hc
  filter_upwards [hK.eventually_forall_mem_of_forall_eventually_prod (P := fun n p ↦
    c < -(logSumPrefixProd (hiddenMarkovMatrix p.1 p.2) n ω / n)) fun p hp ↦
      (hω p).neg.eventually_const_lt (EReal.lt_toENNReal_iff.1 (hc p hp))]
    with n hn T _ B _ hTB μ _
  refine (hn _ hTB).trans_le ?_
  rw [EReal.neg_div, EReal.neg_le_neg_iff]
  exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) (log_wordProb_le_logSumPrefixProd n ω)

/-- **A lower bound on the likelihood, uniform on compact sets of parameters.** Let `Q` be a
stationary ergodic law of sequences of letters of a finite alphabet, that is, a probability measure
for which the shift is ergodic, and consider the hidden Markov models with a given finite space of
states, both spaces with measurable singletons. For `Q`-almost every sequence `ω`, for every compact
set `K` of pairs of matrices, every `c` such that all the cross-entropy rates on `K` are less than
`c` and every `m > 0`, for all large `n`, `-(1/n) log P(ω 0, …, ω (n - 1))` is less than `c` for all
the laws `P` of the observations with transition and emission matrices in `K` and an initial
probability law that gives mass at least `m` to every hidden state. How large `n` has to be depends
on `ω`, `K`, `c` and `m` only. -/
theorem ae_forall_isCompact_eventually_neg_log_wordProb_hiddenMarkovLaw_div_lt
    (hQ : Ergodic (shift A) Q) :
    ∀ᵐ ω ∂Q, ∀ K : Set (Matrix S S ℝ≥0 × Matrix S A ℝ≥0), IsCompact K → ∀ c : ℝ≥0∞,
      (∀ p ∈ K, hiddenMarkovCrossEntropyRate Q p.1 p.2 < c) → ∀ m : ℝ≥0∞, m ≠ 0 →
        ∀ᶠ n : ℕ in atTop, ∀ (T : Kernel S S) [IsMarkovKernel T] (B : Kernel S A)
          [IsMarkovKernel B], (T.toMatrix, B.toMatrix) ∈ K →
            ∀ (μ : Measure S) [IsProbabilityMeasure μ], (∀ s, m ≤ μ {s}) →
              -ENNReal.log (wordProb (hiddenMarkovLaw μ T B) n ω) / (n : EReal) < c := by
  filter_upwards [ae_forall_tendsto_logSumPrefixProd_hiddenMarkovMatrix_div (S := S) hQ]
    with ω hω K hK c hc m hm
  -- a real number below the logarithms of the masses of the hidden states
  obtain ⟨l, hl⟩ : ∃ l : ℝ, ENNReal.log (min m 1) = l :=
    ⟨_, ENNReal.log_pos_real (by simp [hm]) (by simp)⟩
  have h (p) (hp : p ∈ K) : -topLyapunovExponent Q (hiddenMarkovMatrix p.1 p.2) < c := by
    have h1 := EReal.coe_ennreal_lt_coe_ennreal_iff.2 (hc p hp)
    rw [hiddenMarkovCrossEntropyRate_def, EReal.coe_toENNReal_eq_max] at h1
    exact (le_max_right _ _).trans_lt h1
  filter_upwards [hK.eventually_forall_mem_of_forall_eventually_prod (P := fun n p ↦
    -((logSumPrefixProd (hiddenMarkovMatrix p.1 p.2) n ω + l) / n) < (c : EReal)) fun p hp ↦
      (EReal.tendsto_add_coe_div_natCast tendsto_fst (hω p) l).neg.eventually_lt_const (h p hp)]
    with n hn T _ B _ hTB μ _ hμ
  refine lt_of_le_of_lt ?_ (hn _ hTB)
  rw [EReal.neg_div, EReal.neg_le_neg_iff, ← hl]
  exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _)
    (le_log_wordProb_hiddenMarkovLaw (fun s ↦ (min_le_left _ _).trans (hμ s)) n ω)

end InformationTheory
