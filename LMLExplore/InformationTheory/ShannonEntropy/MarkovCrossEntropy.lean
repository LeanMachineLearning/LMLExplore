/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.ShannonEntropy.Conditional
public import LMLExplore.Probability.MarkovChain.MarkovOrder
public import LMLExplore.Probability.Process.MaxWordProb
public import Mathlib.Dynamics.Ergodic.Ergodic
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Dynamics.BirkhoffSum.Average
import LMLExplore.Dynamics.BirkhoffSum.Pointwise
import Statlib.ForMathlib.EReal
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Kernel.Sub
import TauCeti.Topology.Instances.EReal

/-!
# The cross-entropy of a transition kernel, and likelihoods along a stationary sequence

Let `Q` be a law on the sequences `X_0, X_1, …` of letters of an alphabet `A`, and let `κ` be a
transition kernel of order `k`: the law `κ (x_0, …, x_{k-1})` of a letter depends on the `k` letters
before it. The cross-entropy of `κ` under `Q` is
`c_Q(κ) = 𝔼_Q[log (1 / κ(X_k | X_0, …, X_{k-1}))]`, in `[0, ∞]`.

On a countable alphabet, `c_Q(κ)` is the conditional entropy `H(X_k | X_0, …, X_{k-1})` plus the
mean of the relative entropies of the conditional laws of `X_k` with respect to `κ`. If `Q` is
stationary and ergodic, that is, if the shift is ergodic for `Q`, then `c_Q(κ)` is the exponent of
the likelihoods of the Markov laws `P` of order `k` with kernel `κ`: almost surely,
`-(1/n) log P(X_0, …, X_{n-1})` tends to `c_Q(κ)` for all the laws `P` that give a positive
probability to the first `k` letters `X_0, …, X_{k-1}`. On a finite alphabet, one null set is enough
for all the kernels `κ`, and the lower bound on `-(1/n) log P(X_0, …, X_{n-1})` is uniform over all
the kernels and all the laws of mass at most `1`. The largest likelihood over any set of these laws,
with kernels `κ i`, then has an exponent too: the infimum of the `c_Q(κ i)` over the laws of the set
that give a positive probability to the first `k` letters.

The cross-entropy is infinite if `κ` gives probability `0` to a transition that has a positive
probability under `Q`. The limits above hold in this case too, with the limit `∞`.

## Main definitions

* `InformationTheory.markovCrossEntropy Q κ`: the cross-entropy of the kernel `κ` under `Q`, in
  `ℝ≥0∞`.

## Main statements

Countable and finite alphabets are assumed to have measurable singletons.

* `InformationTheory.markovCrossEntropy_eq_condEntropy_add_lintegral_klDiv`: for a finite measure
  `Q` on the sequences of letters of a countable alphabet and a Markov kernel `κ`, the
  cross-entropy is `H(X_k | X_0, …, X_{k-1})` plus the mean of the relative entropies.
* `InformationTheory.iInf_markovCrossEntropy`: for such a `Q`, the smallest cross-entropy of a
  Markov kernel of order `k` is `H(X_k | X_0, …, X_{k-1})`.
* `InformationTheory.markovCrossEntropy_ne_top_iff`: for a finite measure `Q`, a finite alphabet and
  an s-finite kernel `κ`, the cross-entropy is finite if and only if the transition from the first
  `k` letters almost surely has a positive probability under `κ`.
* `InformationTheory.ae_forall_tendsto_neg_log_wordProb_div`: the exponent of the likelihoods, for a
  probability measure `Q` for which the shift is ergodic, a Markov kernel `κ`, and all the finite
  measures that are Markov laws with kernel `κ` and charge the first `k` letters. The alphabet has a
  measurable diagonal: it can be countable, or a standard Borel space.
* `InformationTheory.ae_forall_kernel_tendsto_neg_log_wordProb_div`: on a finite alphabet, the same
  for all the Markov kernels `κ` of order `k` at once.
* `InformationTheory.ae_eventually_forall_mul_markovCrossEntropy_le_neg_log_wordProb_div`: on a
  finite alphabet, for such a `Q`, almost surely, for every `r < 1` and all large `n`,
  `r * c_Q(κ) ≤ -(1/n) log P(X_0, …, X_{n-1})` for all the Markov kernels `κ` of order `k` and all
  the Markov laws `P` with kernel `κ` of mass at most `1`.
* `InformationTheory.ae_tendsto_neg_log_maxWordProb_div`: on a finite alphabet, for such a `Q` and
  Markov laws `P i` of order `k` of mass at most `1`, with Markov kernels `κ i`, the exponent of the
  largest likelihood `⨆ i, P i(X_0, …, X_{n-1})` is almost surely the infimum of the `c_Q(κ i)` over
  the `i` such that `P i` charges the first `k` letters.

## Implementation notes

The cost of the transitions along a sequence is a Birkhoff sum of the function
`ω ↦ log (1 / κ (ω 0, …, ω (k - 1)) {ω k})` for the shift, so that the exponent is given by
Birkhoff's theorem for functions with values in `[0, ∞]`. On a finite alphabet, all these functions
are functions of the first `k + 1` letters, which take finitely many values.

The file is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/MarkovCrossEntropy.lean` and
`EValuesResearch/ForLMLExplore/InformationTheory/TypicalSequence.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the alphabet is finite. The exponent of
the largest likelihood is adapted from `EValuesResearch/Results/DependentNulls/StationaryRate.lean`
in the same repository at commit `d64e10e`.
-/

public section

open ExpGrowth Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace InformationTheory

variable {A : Type*} [MeasurableSpace A] {k : ℕ} {Q : Measure (ℕ → A)} {κ : Kernel (Fin k → A) A}

/-! ### The cross-entropy of a kernel of order `k` -/

/-- The **cross-entropy** of a transition kernel `κ` of order `k` under a law `Q` of sequences
`X_0, X_1, …`: the mean under `Q` of `log (1 / κ(X_k | X_0, …, X_{k-1}))`, in `[0, ∞]`. The
logarithm is replaced by its positive part, which changes nothing if `κ` is a Markov kernel. -/
noncomputable def markovCrossEntropy (Q : Measure (ℕ → A)) (κ : Kernel (Fin k → A) A) : ℝ≥0∞ :=
  ∫⁻ ω, (ENNReal.log (κ (initSeg k ω) {ω k})⁻¹).toENNReal ∂Q

/-- Unfolding lemma for `markovCrossEntropy`. -/
lemma markovCrossEntropy_def (Q : Measure (ℕ → A)) (κ : Kernel (Fin k → A) A) :
    markovCrossEntropy Q κ = ∫⁻ ω, (ENNReal.log (κ (initSeg k ω) {ω k})⁻¹).toENNReal ∂Q := (rfl)

/-- The function whose mean is the cross-entropy of an s-finite kernel `κ` is measurable. The
alphabet has a measurable diagonal, for example it is a countable space with measurable singletons
or a standard Borel space. -/
lemma measurable_toENNReal_log_inv_initSeg [MeasurableEq A] (κ : Kernel (Fin k → A) A)
    [IsSFiniteKernel κ] :
    Measurable fun ω : ℕ → A ↦ (ENNReal.log (κ (initSeg k ω) {ω k})⁻¹).toENNReal :=
  ENNReal.continuous_toENNReal_log_inv.measurable.comp
    ((κ.comap (initSeg k) (by fun_prop)).measurable_apply_singleton (measurable_pi_apply k))

/-- If the cross-entropy of an s-finite kernel `κ` under a measure `Q` is finite, then the
transition from the first `k` letters to the next one has a positive probability under `κ`, for
`Q`-almost every sequence. The alphabet has a measurable diagonal, for example it is a countable
space with measurable singletons or a standard Borel space. -/
lemma ae_ne_zero_of_markovCrossEntropy_ne_top [MeasurableEq A] [IsSFiniteKernel κ]
    (h : markovCrossEntropy Q κ ≠ ∞) : ∀ᵐ ω ∂Q, κ (initSeg k ω) {ω k} ≠ 0 := by
  rw [markovCrossEntropy_def] at h
  filter_upwards [ae_lt_top (measurable_toENNReal_log_inv_initSeg κ) h] with ω hω h0
  simp [h0] at hω

/-- **The kernels of finite cross-entropy**: on a finite alphabet with measurable singletons, the
cross-entropy of an s-finite kernel `κ` under a finite measure `Q` is finite if and only if the
transition from the first `k` letters to the next one has a positive probability under `κ`, for
`Q`-almost every sequence. -/
theorem markovCrossEntropy_ne_top_iff [Finite A] [MeasurableSingletonClass A] [IsFiniteMeasure Q]
    [IsSFiniteKernel κ] :
    markovCrossEntropy Q κ ≠ ∞ ↔ ∀ᵐ ω ∂Q, κ (initSeg k ω) {ω k} ≠ 0 := by
  refine ⟨ae_ne_zero_of_markovCrossEntropy_ne_top, fun h ↦ ?_⟩
  have := Fintype.ofFinite ((Fin k → A) × A)
  have hg : Measurable fun ω : ℕ → A ↦ (initSeg k ω, ω k) := by fun_prop
  have h' : ∀ᵐ p ∂Q.map fun ω : ℕ → A ↦ (initSeg k ω, ω k), κ p.1 {p.2} ≠ 0 :=
    (ae_map_iff hg.aemeasurable .of_discrete).2 h
  rw [markovCrossEntropy_def, ← lintegral_map
    (f := fun p : (Fin k → A) × A ↦ (ENNReal.log (κ p.1 {p.2})⁻¹).toENNReal) .of_discrete hg,
    lintegral_fintype]
  refine ENNReal.sum_ne_top.2 fun p _ ↦ ?_
  by_cases hp : κ p.1 {p.2} = 0
  · simp [not_ne_iff.1 fun hQ ↦ ae_iff_of_countable.1 h' p hQ hp]
  · refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    simp [ENNReal.toENNReal_log_inv_of_ne_zero hp]

section Entropy

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

/-- **The cross-entropy of a kernel is the conditional entropy plus a relative entropy**: for a
finite measure `Q` on the sequences `X_0, X_1, …` of letters of a countable alphabet with measurable
singletons, and a Markov kernel `κ` of order `k`, the cross-entropy of `κ` is
`H(X_k | X_0, …, X_{k-1})` plus the mean under `Q` of the relative entropy of the conditional law of
`X_k` given `X_0, …, X_{k-1}` with respect to `κ (X_0, …, X_{k-1})`, in `[0, ∞]`. -/
theorem markovCrossEntropy_eq_condEntropy_add_lintegral_klDiv (Q : Measure (ℕ → A))
    [IsFiniteMeasure Q] (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] :
    markovCrossEntropy Q κ = condEntropy (fun ω ↦ ω k) (initSeg k) Q +
      ∫⁻ ω, klDiv (condDistrib (fun ω ↦ ω k) (initSeg k) Q (initSeg k ω)) (κ (initSeg k ω)) ∂Q := by
  rw [markovCrossEntropy_def, add_comm]
  exact (lintegral_klDiv_condDistrib_add_condEntropy (measurable_initSeg k).aemeasurable
    (measurable_pi_apply k).aemeasurable κ).symm

/-- **Gibbs' inequality for the kernels of order `k`**: under a finite measure `Q` on the sequences
`X_0, X_1, …` of letters of a countable alphabet with measurable singletons, the cross-entropy of
every Markov kernel of order `k` is at least `H(X_k | X_0, …, X_{k-1})`. -/
theorem condEntropy_le_markovCrossEntropy (Q : Measure (ℕ → A)) [IsFiniteMeasure Q]
    (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] :
    condEntropy (fun ω ↦ ω k) (initSeg k) Q ≤ markovCrossEntropy Q κ := by
  rw [markovCrossEntropy_def]
  exact condEntropy_le_lintegral_log_inv (measurable_initSeg k).aemeasurable
    (measurable_pi_apply k).aemeasurable κ

/-- Under a finite measure `Q` on the sequences `X_0, X_1, …` of letters of a countable alphabet
with measurable singletons, the cross-entropy of the conditional law of `X_k` given
`X_0, …, X_{k-1}` is `H(X_k | X_0, …, X_{k-1})`. -/
@[simp]
lemma markovCrossEntropy_condDistrib (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] (k : ℕ) :
    markovCrossEntropy Q (condDistrib (fun ω ↦ ω k) (initSeg k) Q) =
      condEntropy (fun ω ↦ ω k) (initSeg k) Q := by
  rw [markovCrossEntropy_def]
  exact (condEntropy_eq_lintegral_log_inv (measurable_initSeg k).aemeasurable
    (measurable_pi_apply k).aemeasurable).symm

/-- **The smallest cross-entropy of a kernel of order `k` is a conditional entropy**: under a finite
measure `Q` on the sequences `X_0, X_1, …` of letters of a countable alphabet with measurable
singletons, the infimum of the cross-entropies of the Markov kernels of order `k` is
`H(X_k | X_0, …, X_{k-1})`. -/
theorem iInf_markovCrossEntropy (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] (k : ℕ) :
    ⨅ (κ : Kernel (Fin k → A) A) (_ : IsMarkovKernel κ), markovCrossEntropy Q κ =
      condEntropy (fun ω ↦ ω k) (initSeg k) Q :=
  le_antisymm (iInf₂_le_of_le _ inferInstance (markovCrossEntropy_condDistrib Q k).le)
    (le_iInf₂ fun κ _ ↦ condEntropy_le_markovCrossEntropy Q κ)

end Entropy

/-! ### The likelihood along one sequence -/

section Path

variable [MeasurableSingletonClass A] {P : Measure (ℕ → A)} [IsFiniteMeasure P] [IsMarkovKernel κ]
  {ω : ℕ → A}

/-- The exponent of the probability of the first `n + k` letters under a Markov law of order `k`, as
the contribution of the first `k` letters plus a Birkhoff average for the shift. -/
private lemma neg_log_wordProb_add_div (hP : IsMarkovLaw k κ P) {n : ℕ} (hn : n ≠ 0) (ω : ℕ → A) :
    -ENNReal.log (wordProb P (n + k) ω) / (n + k : ℕ) =
      -ENNReal.log (wordProb P k ω) / (n + k : ℕ) +
        (birkhoffAverage ℝ≥0 (shift A) (fun η ↦ (ENNReal.log (κ (initSeg k η) {η k})⁻¹).toENNReal)
          n ω * (n / (n + k : ℕ)) : ℝ≥0∞) := by
  have h_sum : ∑ t ∈ Finset.range n,
      (ENNReal.log (κ (initSeg k ((shift A)^[t] ω)) {ω (t + k)})⁻¹).toENNReal =
        birkhoffAverage ℝ≥0 (shift A) (fun η ↦ (ENNReal.log (κ (initSeg k η) {η k})⁻¹).toENNReal)
          n ω * n := by
    rw [LMLExplore.birkhoffAverage_nnreal_eq_div, ENNReal.div_mul_cancel (by simpa using hn)
      (by simp), birkhoffSum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [shift_iterate_apply, Nat.add_comm t k]
  rw [hP.neg_log_wordProb_add, h_sum, EReal.add_div_of_nonneg_right (by positivity)]
  rw [← mul_div_assoc, EReal.coe_ennreal_div (by simp [hn]), ENNReal.toEReal_natCast]

/-- If the averages of `log (1 / κ (ω t, …, ω (t + k - 1)) {ω (t + k)})` along a sequence `ω`
converge to `c`, then `c` is the exponent of the likelihood at `ω` of a Markov law with kernel `κ`
that charges the first `k` letters of `ω`. -/
private lemma tendsto_neg_log_wordProb_div (hP : IsMarkovLaw k κ P) (hω : wordProb P k ω ≠ 0)
    {c : ℝ≥0∞} (hc : Tendsto (fun n ↦ birkhoffAverage ℝ≥0 (shift A)
      (fun η ↦ (ENNReal.log (κ (initSeg k η) {η k})⁻¹).toENNReal) n ω) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ -ENNReal.log (wordProb P n ω) / (n : EReal)) atTop (𝓝 (c : EReal)) := by
  rw [← tendsto_add_atTop_iff_nat k]
  have h1 : Tendsto (fun n : ℕ ↦ -ENNReal.log (wordProb P k ω) / (n + k : ℕ)) atTop (𝓝 0) :=
    (EReal.tendsto_const_div_atTop_nhds_zero_nat (by simpa using wordProb_ne_top P k ω)
      (by simpa using hω)).comp (tendsto_add_atTop_nat k)
  have h2 := (continuous_coe_ennreal_ereal.tendsto _).comp
    (ENNReal.Tendsto.mul hc (.inr ENNReal.one_ne_top)
      (ENNReal.tendsto_natCast_div_natCast_add_atTop k) (.inl one_ne_zero))
  have h3 := EReal.Tendsto.add h1 h2 (.inl EReal.zero_ne_top) (.inl EReal.zero_ne_bot)
  simp only [mul_one, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (neg_log_wordProb_add_div hP hn ω).symm

end Path

/-! ### The likelihoods along a stationary ergodic sequence -/

section Ergodic

variable [IsProbabilityMeasure Q]

/-- **The exponent of the likelihood of a Markov law along a stationary sequence.** Let `Q` be a
stationary ergodic law of sequences, that is, a probability measure for which the shift is ergodic,
and `κ` a Markov kernel of order `k`, on an alphabet with a measurable diagonal, for example a
countable space with measurable singletons. For `Q`-almost every sequence `ω`, for all the finite
measures `P` that are Markov laws of order `k` with kernel `κ` and give a positive probability to
the first `k` letters of `ω`, `-(1/n) log P(ω 0, …, ω (n - 1))` tends to the cross-entropy of `κ`
under `Q`, finite or infinite. The null set does not depend on `P`. -/
theorem ae_forall_tendsto_neg_log_wordProb_div [MeasurableEq A]
    (hQ : Ergodic (shift A) Q) (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] :
    ∀ᵐ ω ∂Q, ∀ (P : Measure (ℕ → A)) [IsFiniteMeasure P], IsMarkovLaw k κ P →
      wordProb P k ω ≠ 0 →
        Tendsto (fun n : ℕ ↦ -ENNReal.log (wordProb P n ω) / (n : EReal)) atTop
          (𝓝 (markovCrossEntropy Q κ : EReal)) := by
  filter_upwards [hQ.ae_tendsto_birkhoffAverage_laverage
    (measurable_toENNReal_log_inv_initSeg κ).aemeasurable] with ω hω P _ hP h0
  rw [laverage_eq_lintegral, ← markovCrossEntropy_def] at hω
  exact tendsto_neg_log_wordProb_div hP h0 hω

variable [Finite A] [MeasurableSingletonClass A]

/-- **The exponents of the likelihoods of all the Markov laws of order `k` at once.** Let `Q` be a
stationary ergodic law of sequences of letters of a finite alphabet with measurable singletons, that
is, a probability measure for which the shift is ergodic. For `Q`-almost every sequence `ω`, for all
the Markov kernels `κ` of order `k` and all the finite measures `P` that are Markov laws of order
`k` with kernel `κ` and give a positive probability to the first `k` letters of `ω`,
`-(1/n) log P(ω 0, …, ω (n - 1))` tends to the cross-entropy of `κ` under `Q`, finite or infinite.
The null set depends neither on `κ` nor on `P`. -/
theorem ae_forall_kernel_tendsto_neg_log_wordProb_div (hQ : Ergodic (shift A) Q) (k : ℕ) :
    ∀ᵐ ω ∂Q, ∀ (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] (P : Measure (ℕ → A))
      [IsFiniteMeasure P], IsMarkovLaw k κ P → wordProb P k ω ≠ 0 →
        Tendsto (fun n : ℕ ↦ -ENNReal.log (wordProb P n ω) / (n : EReal)) atTop
          (𝓝 (markovCrossEntropy Q κ : EReal)) := by
  have hg : Measurable fun ω : ℕ → A ↦ (initSeg k ω, ω k) := by fun_prop
  filter_upwards [hQ.ae_forall_tendsto_birkhoffAverage_comp_laverage hg.aemeasurable]
    with ω hω κ _ P _ hP h0
  have h := hω fun p ↦ (ENNReal.log (κ p.1 {p.2})⁻¹).toENNReal
  rw [laverage_eq_lintegral, ← markovCrossEntropy_def] at h
  exact tendsto_neg_log_wordProb_div hP h0 h

/-- **A bound on the likelihoods, uniform over the Markov laws of order `k`.** Let `Q` be a
stationary ergodic law of sequences of letters of a finite alphabet with measurable singletons, that
is, a probability measure for which the shift is ergodic. For `Q`-almost every sequence `ω` and
every `r < 1`, for all large `n`, `-(1/n) log P(ω 0, …, ω (n - 1))` is at least `r` times the
cross-entropy of `κ` under `Q`, for all the Markov kernels `κ` of order `k` and all the measures `P`
of mass at most `1` that are Markov laws of order `k` with kernel `κ`. How large `n` has to be
depends on `ω` and `r`, but neither on `κ` nor on `P`. -/
theorem ae_eventually_forall_mul_markovCrossEntropy_le_neg_log_wordProb_div
    (hQ : Ergodic (shift A) Q) (k : ℕ) :
    ∀ᵐ ω ∂Q, ∀ r < (1 : ℝ≥0∞), ∀ᶠ n : ℕ in atTop, ∀ (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ]
      (P : Measure (ℕ → A)), P Set.univ ≤ 1 → IsMarkovLaw k κ P →
        ((r * markovCrossEntropy Q κ : ℝ≥0∞) : EReal) ≤
          -ENNReal.log (wordProb P n ω) / (n : EReal) := by
  have hg : Measurable fun ω : ℕ → A ↦ (initSeg k ω, ω k) := by fun_prop
  filter_upwards [hQ.ae_forall_eventually_forall_mul_laverage_comp_le_birkhoffAverage
    hg.aemeasurable] with ω hω r hr
  -- the averages are at least `r'` times their limits, for some `r'` between `r` and `1`
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  have hk := ENNReal.Tendsto.const_mul (a := r') (ENNReal.tendsto_natCast_div_natCast_add_atTop k)
    (.inl one_ne_zero)
  rw [mul_one] at hk
  rw [← map_add_atTop_eq_nat k, eventually_map]
  filter_upwards [hω r' hr', hk.eventually_const_lt hrr', eventually_ne_atTop 0]
    with n hn hnk hn0 κ _ P hP1 hP
  have : IsFiniteMeasure P := ⟨hP1.trans_lt ENNReal.one_lt_top⟩
  have h := hn fun p ↦ (ENNReal.log (κ p.1 {p.2})⁻¹).toENNReal
  rw [laverage_eq_lintegral, ← markovCrossEntropy_def] at h
  rw [neg_log_wordProb_add_div hP hn0 ω]
  refine le_add_of_nonneg_of_le ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
  · have hPk := (wordProb_le_measure_univ P k ω).trans hP1
    exact EReal.div_nonneg (by simpa using hPk) (by positivity)
  · calc r * markovCrossEntropy Q κ
        ≤ r' * (n / (n + k : ℕ)) * markovCrossEntropy Q κ := by gcongr
      _ = r' * markovCrossEntropy Q κ * (n / (n + k : ℕ)) := mul_right_comm _ _ _
      _ ≤ _ := by gcongr

/-- **The exponent of the largest likelihood of a set of Markov laws of order `k`.** Let `Q` be a
stationary ergodic law of sequences of letters of a finite alphabet with measurable singletons, that
is, a probability measure for which the shift is ergodic, and let the measures `P i`, of mass at
most `1`, be Markov laws of order `k` with Markov kernels `κ i`, for `i` in any type. For
`Q`-almost every sequence `ω`, `-(1/n) log (⨆ i, P i(ω 0, …, ω (n - 1)))` tends to the infimum of
the cross-entropies of the kernels `κ i` under `Q`, over the `i` such that `P i` gives a positive
probability to the first `k` letters of `ω`. -/
theorem ae_tendsto_neg_log_maxWordProb_div (hQ : Ergodic (shift A) Q) {ι : Type*}
    {P : ι → Measure (ℕ → A)} (hP1 : ∀ i, P i Set.univ ≤ 1) {κ : ι → Kernel (Fin k → A) A}
    [∀ i, IsMarkovKernel (κ i)] (hP : ∀ i, IsMarkovLaw k (κ i) (P i)) :
    ∀ᵐ ω ∂Q, Tendsto
      (fun n : ℕ ↦ -ENNReal.log (maxWordProb (Set.range P) n ω) / (n : EReal)) atTop
      (𝓝 (⨅ (i : ι) (_ : wordProb (P i) k ω ≠ 0), markovCrossEntropy Q (κ i) : ℝ≥0∞)) := by
  have hfin (i : ι) : IsFiniteMeasure (P i) := ⟨(hP1 i).trans_lt ENNReal.one_lt_top⟩
  filter_upwards [ae_forall_kernel_tendsto_neg_log_wordProb_div hQ k,
    ae_eventually_forall_mul_markovCrossEntropy_le_neg_log_wordProb_div hQ k] with ω hω hω'
  refine tendsto_neg_log_div_iff_expGrowth.2 ⟨?_, ?_⟩
  · -- the largest likelihood is at least the one of each law
    rw [EReal.neg_le]
    simp only [EReal.coe_ennreal_iInf, le_iInf_iff]
    refine fun i hi ↦ EReal.neg_le.1 ?_
    exact (tendsto_neg_log_div_iff_expGrowth.1 (hω (κ i) (P i) (hP i) hi)).1.trans
      (expGrowthInf_monotone fun n ↦ wordProb_le_maxWordProb (Set.mem_range_self i) n ω)
  · -- the lower bound on the exponents is uniform over the laws
    set C := ⨅ (i : ι) (_ : wordProb (P i) k ω ≠ 0), markovCrossEntropy Q (κ i)
    have h (r : ℝ≥0∞) (hr : r < 1) :
        ((r * C : ℝ≥0∞) : EReal) ≤ -expGrowthSup fun n ↦ maxWordProb (Set.range P) n ω := by
      refine EReal.le_neg_of_le_neg (Eventually.expGrowthSup_le ?_)
      filter_upwards [hω' r hr, eventually_ge_atTop k, eventually_gt_atTop 0] with n hn hnk hn0
      refine maxWordProb_le_iff.2 (Set.forall_mem_range.2 fun i ↦ ?_)
      by_cases hi : wordProb (P i) k ω = 0
      · exact ((antitone_wordProb (P i) ω hnk).trans_eq hi).trans zero_le
      have hC : r * C ≤ r * markovCrossEntropy Q (κ i) := by
        gcongr
        exact iInf₂_le i hi
      rw [← ENNReal.log_le_log_iff, EReal.log_exp, mul_comm, ← EReal.div_le_iff_le_mul
        (by exact_mod_cast hn0) (EReal.natCast_ne_top n)]
      rw [EReal.le_neg, ← EReal.neg_div]
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 hC).trans (hn (κ i) (P i) (hP1 i) (hP i))
    have h0 : 0 ≤ -expGrowthSup fun n ↦ maxWordProb (Set.range P) n ω := by simpa using h 0 one_pos
    rw [EReal.le_neg, ← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine ENNReal.le_of_forall_lt_one_mul_le fun r hr ↦ ?_
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal h0]
    exact h r hr

end Ergodic

end InformationTheory
