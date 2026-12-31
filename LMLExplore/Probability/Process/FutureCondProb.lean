/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.WordProb
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Process.PathLaw.Shift
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Integral.Lebesgue.ExpGrowth
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.Kernel.CondDistrib
import LMLExplore.Probability.ProductMeasure
import TauCeti.Probability.Kernel.Sub

/-!
# The conditional probability of a letter given the future

Let `Q` be a finite measure on the sequences of letters of an alphabet `A`, for example the law of a
random sequence. For a sequence `ω`, `ProbabilityTheory.futureCondProb Q ω` is the conditional
probability under `Q` that the first letter is `ω 0` given that all the next letters are
`ω 1, ω 2, …`.

On a countable alphabet with measurable singletons, it is almost surely the limit, as `m → ∞`, of
the conditional probabilities of the first letter given the `m` next letters `ω 1, …, ω m`, which
are ratios of probabilities of words. No stationarity is needed for this.

If moreover `Q` is stationary, that is preserved by the shift, the product of the conditional
probabilities `futureCondProb Q` along the orbit `ω, shift ω, …, shift^[n - 1] ω` dominates the
probability of the first `n` letters to first order in the exponent, almost surely:
`limsup (1/n) (log Q(ω 0, …, ω (n - 1)) - ∑ t < n, log (futureCondProb Q (shift^[t] ω))) ≤ 0`. This
is one of the two almost sure inequalities in the sandwich proof by Algoet and Cover of the theorem
of Shannon, McMillan and Breiman [AC88]. They condition a letter on the infinite past, in a
two-sided stationary sequence. Here the letters are conditioned on the future, so that one-sided
sequences are enough. No condition on the entropy of `Q` is needed.

## Main definitions

* `ProbabilityTheory.futureCondProb Q ω`: the conditional probability under `Q` of the first letter
  `ω 0` given all the next letters `ω 1, ω 2, …`.

## Main statements

The alphabet is countable, with measurable singletons.

* `ProbabilityTheory.ae_tendsto_condDistrib_futureCondProb`: for a finite measure `Q`, almost surely
  the conditional probability of the first letter given the `m` next ones tends to
  `futureCondProb Q ω` as `m → ∞`.
* `ProbabilityTheory.condDistrib_initSeg_shift_apply`: for a finite measure `Q`, the conditional
  probability of the first letter given the `m` next ones is `Q(ω 0, …, ω m) / Q'(ω 1, …, ω m)`,
  with `Q'` the law of the shifted sequence, if `Q'(ω 1, …, ω m) ≠ 0`; the convergence of these
  ratios is `ProbabilityTheory.ae_tendsto_wordProb_div_futureCondProb`.
* `ProbabilityTheory.lintegral_div_prod_futureCondProb_le`: for a stationary finite measure `Q`, the
  integral of `G ω / ∏ t < n, futureCondProb Q (shift^[t] ω)` is at most that of the sum of `G` over
  the words of `n` letters put in place of the first `n` letters.
* `ProbabilityTheory.ae_limsup_log_wordProb_sub_sum_log_futureCondProb_div_nonpos`: for a stationary
  finite measure `Q` and every finite measure `P`, for `Q`-almost every `ω`,
  `limsup (1/n) (log P(ω 0, …, ω (n - 1)) - ∑ t < n, log (futureCondProb Q (shift^[t] ω))) ≤ 0`.

## Implementation notes

`futureCondProb Q` is defined with Mathlib's `condDistrib`, for a standard Borel alphabet, so that
it is measurable and at most `1` everywhere. The alphabet has to be nonempty for `condDistrib`.

Adapted from `EValuesResearch/ForLMLExplore/InformationTheory/BackwardRatio.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the limit is defined as an upper limit of
ratios of probabilities of words. The proof of the bound is another one: it integrates one letter at
a time against its conditional distribution given the future.

## References

* [AC88] P. H. Algoet and T. M. Cover, *A sandwich proof of the Shannon–McMillan–Breiman theorem*,
  The Annals of Probability 16(2), 1988.
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

section Definition

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- The **conditional probability of the first letter given the future**: under the finite measure
`Q` on the sequences of letters, the conditional probability that the first letter is `ω 0` given
that all the next letters are `ω 1, ω 2, …`. -/
noncomputable def futureCondProb (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] (ω : ℕ → A) : ℝ≥0∞ :=
  condDistrib (fun η : ℕ → A ↦ η 0) (shift A) Q (shift A ω) {ω 0}

variable (Q : Measure (ℕ → A)) [IsFiniteMeasure Q]

/-- Unfolding lemma for `futureCondProb`. -/
lemma futureCondProb_def (ω : ℕ → A) :
    futureCondProb Q ω =
      condDistrib (fun η : ℕ → A ↦ η 0) (shift A) Q (shift A ω) {ω 0} := (rfl)

/-- The conditional probability of the first letter given the future is at most `1`. -/
lemma futureCondProb_le_one (ω : ℕ → A) : futureCondProb Q ω ≤ 1 := prob_le_one

/-- The conditional probability of the first letter given the future is a measurable function of the
sequence. -/
@[fun_prop]
lemma measurable_futureCondProb : Measurable (futureCondProb Q) :=
  ((condDistrib (fun η : ℕ → A ↦ η 0) (shift A) Q).comap (shift A)
    measurable_shift).measurable_apply_singleton (measurable_pi_apply 0)

/-- The product of the conditional probabilities given the future along the first `n` points of the
orbit of the shift is a measurable function of the sequence. -/
lemma measurable_prod_futureCondProb (n : ℕ) :
    Measurable fun ω ↦ ∏ t ∈ Finset.range n, futureCondProb Q ((shift A)^[t] ω) :=
  Finset.measurable_fun_prod _ fun t _ ↦
    (measurable_futureCondProb Q).comp (measurable_shift_iterate t)

/-- The kernel in the definition of `futureCondProb` is the conditional distribution of the first
letter given the shifted sequence. -/
private lemma hasCondDistrib_eval_zero_shift :
    HasCondDistrib (fun η : ℕ → A ↦ η 0) (shift A)
      (condDistrib (fun η : ℕ → A ↦ η 0) (shift A) Q) Q :=
  hasCondDistrib_of_condDistrib_ae_eq measurable_shift.aemeasurable
    (measurable_pi_apply 0).aemeasurable .rfl

end Definition

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A]

/-- Almost surely, the conditional probability of the first letter given the future is positive. -/
lemma ae_futureCondProb_ne_zero (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] :
    ∀ᵐ ω ∂Q, futureCondProb Q ω ≠ 0 :=
  (hasCondDistrib_eval_zero_shift Q).ae_apply_singleton_ne_zero

/-! ### The conditional probabilities given finitely many letters of the future -/

/-- The variable `initSeg m ∘ shift`, that is the `m` letters after the first one, is measurable. -/
private lemma measurable_initSeg_shift {A : Type*} [MeasurableSpace A] (m : ℕ) :
    Measurable fun η : ℕ → A ↦ initSeg m (shift A η) :=
  (measurable_initSeg m).comp measurable_shift

/-- **The conditional probability of the first letter given the `m` next letters** `ω 1, …, ω m` is
the ratio of the probability of the letters `ω 0, …, ω m` to that of the letters `ω 1, …, ω m` under
the law of the shifted sequence, if the latter is positive. For a stationary `Q`, this law is
`Q`. -/
lemma condDistrib_initSeg_shift_apply (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] {m : ℕ}
    {ω : ℕ → A} (h : wordProb (Q.map (shift A)) m (shift A ω) ≠ 0) :
    condDistrib (fun η : ℕ → A ↦ η 0) (fun η ↦ initSeg m (shift A η)) Q (initSeg m (shift A ω))
      {ω 0} = wordProb Q (m + 1) ω / wordProb (Q.map (shift A)) m (shift A ω) := by
  have hX := measurable_initSeg_shift (A := A) m
  have hY : Measurable fun η : ℕ → A ↦ η 0 := measurable_pi_apply 0
  have hw : wordProb (Q.map (shift A)) m (shift A ω) =
      Q.map (fun η ↦ initSeg m (shift A η)) {initSeg m (shift A ω)} := by
    rw [wordProb_eq_map, Measure.map_map (measurable_initSeg m) measurable_shift,
      Function.comp_def]
  rw [hw] at h ⊢
  rw [condDistrib_apply_of_ne_zero hX hY _ h, mul_comm, ← div_eq_mul_inv,
    Measure.map_apply (hX.prodMk hY) (.prod (.singleton _) (.singleton _)), wordProb_def]
  congr 2
  -- the first `m + 1` letters are the first one and the `m` next ones
  ext η
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, funext_iff, Fin.forall_iff,
    initSeg_apply, shift_apply, Set.mem_ofPred_eq, Nat.forall_lt_succ_left]
  exact and_comm

/-- **The conditional probabilities given the future converge.** For a finite measure `Q` on the
sequences of letters of a countable alphabet, almost surely the conditional probability of the first
letter given the `m` next letters tends, as `m → ∞`, to that given all the next letters. The measure
`Q` need not be stationary. -/
theorem ae_tendsto_condDistrib_futureCondProb (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] :
    ∀ᵐ ω ∂Q, Tendsto (fun m ↦ condDistrib (fun η : ℕ → A ↦ η 0) (fun η ↦ initSeg m (shift A η)) Q
      (initSeg m (shift A ω)) {ω 0}) atTop (𝓝 (futureCondProb Q ω)) := by
  -- the σ-algebra of the `m` letters after the first one, from the filtration `piLT`
  have h_comap (m : ℕ) : MeasurableSpace.comap (fun η : ℕ → A ↦ initSeg m (shift A η))
      inferInstance = (Filtration.piLT (X := fun _ : ℕ ↦ A) m).comap (shift A) := by
    rw [Filtration.piLT_eq_comap_initSeg, MeasurableSpace.comap_comp, Function.comp_def]
  have h (a : A) := ae_tendsto_condDistrib (μ := Q) measurable_initSeg_shift
    (measurable_pi_apply (0 : ℕ)) measurable_shift
    (fun m m' hm ↦ by
      simp only [h_comap]
      exact MeasurableSpace.comap_mono (Filtration.piLT.mono hm))
    (by simp only [h_comap, ← MeasurableSpace.comap_iSup, Filtration.iSup_piLT])
    (measurableSet_singleton a)
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact hω (ω 0)

/-- **The ratios of probabilities of words converge.** For a finite measure `Q` on the sequences of
letters of a countable alphabet, almost surely the ratio of the probability of the letters
`ω 0, …, ω m` to that of the letters `ω 1, …, ω m` under the law of the shifted sequence tends, as
`m → ∞`, to the conditional probability of the first letter given all the next letters. For a
stationary `Q`, the law of the shifted sequence is `Q`. -/
theorem ae_tendsto_wordProb_div_futureCondProb (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] :
    ∀ᵐ ω ∂Q, Tendsto (fun m ↦ wordProb Q (m + 1) ω / wordProb (Q.map (shift A)) m (shift A ω)) atTop
      (𝓝 (futureCondProb Q ω)) := by
  filter_upwards [ae_tendsto_condDistrib_futureCondProb Q,
    ae_of_ae_map measurable_shift.aemeasurable
      (ae_forall_wordProb_ne_zero (Q.map (shift A)))] with ω hω hω0
  exact hω.congr fun m ↦ condDistrib_initSeg_shift_apply Q (hω0 m)

/-! ### The probability of the first letters under a stationary law -/

/-- Division by the conditional probability of the first letter given the future: the integral under
`Q` of `G ω / futureCondProb Q ω` is at most that of the sum of `G` over all the letters put in
place of the first one. -/
private lemma lintegral_div_futureCondProb_le (Q : Measure (ℕ → A)) [IsFiniteMeasure Q]
    {G : (ℕ → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω / futureCondProb Q ω ∂Q ≤ ∫⁻ ω, ∑' a, G (appendSeq ![a] (shift A ω)) ∂Q := by
  have hg : Measurable fun p : (ℕ → A) × A ↦ G (appendSeq ![p.2] p.1) :=
    hG.comp ((measurable_appendSeq 1).comp
      (by fun_prop : Measurable fun p : (ℕ → A) × A ↦ (![p.2], p.1)))
  have hω (ω : ℕ → A) : appendSeq ![ω 0] (shift A ω) = ω := by
    ext i
    rcases i with _ | i
    · simp [appendSeq_of_lt _ _ one_pos]
    · simp [appendSeq_of_le _ _ (Nat.le_add_left 1 i)]
  simpa only [hω, ← futureCondProb_def] using
    (hasCondDistrib_eval_zero_shift Q).lintegral_div_apply_singleton_le hg

variable {Q : Measure (ℕ → A)} [IsFiniteMeasure Q]

/-- **Division by the conditional probabilities given the future.** Let the finite measure `Q` on
the sequences of letters of a countable alphabet be stationary. For a measurable function `G ≥ 0`,
the integral of `G ω` divided by the product of the conditional probabilities given the future of
the first `n` letters is at most the integral of the sum of `G` over all the words of `n` letters
followed by the sequence. -/
theorem lintegral_div_prod_futureCondProb_le (hQ : MeasurePreserving (shift A) Q Q) (n : ℕ)
    {G : (ℕ → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω / ∏ t ∈ Finset.range n, futureCondProb Q ((shift A)^[t] ω) ∂Q ≤
      ∫⁻ ω, ∑' u : Fin n → A, G (appendSeq u ω) ∂Q := by
  induction n generalizing G with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    set H : (ℕ → A) → ℝ≥0∞ := fun ω ↦ ∏ t ∈ Finset.range n, futureCondProb Q ((shift A)^[t] ω)
    have hH : Measurable H := measurable_prod_futureCondProb Q n
    have hq (ω : ℕ → A) : futureCondProb Q ω ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (futureCondProb_le_one Q ω)
    have hH_top (ω : ℕ → A) : H ω ≠ ∞ := ENNReal.prod_ne_top fun t _ ↦ hq _
    have hGa (a : A) : Measurable fun ω ↦ G (appendSeq ![a] ω) :=
      hG.comp ((measurable_appendSeq 1).comp measurable_prodMk_left)
    calc ∫⁻ ω, G ω / ∏ t ∈ Finset.range (n + 1), futureCondProb Q ((shift A)^[t] ω) ∂Q
      _ = ∫⁻ ω, G ω / H (shift A ω) / futureCondProb Q ω ∂Q := by
          refine lintegral_congr fun ω ↦ ?_
          simp only [Finset.prod_range_succ', Function.iterate_succ_apply, Function.iterate_zero,
            id_eq, div_eq_mul_inv]
          rw [ENNReal.mul_inv (.inr (hq ω)) (.inl (hH_top _)), mul_assoc]
      _ ≤ ∫⁻ ω, ∑' a, G (appendSeq ![a] (shift A ω)) / H (shift A ω) ∂Q := by
          have h := lintegral_div_futureCondProb_le Q (hG.div (hH.comp measurable_shift))
          have h_shift (a : A) (ω : ℕ → A) : shift A (appendSeq ![a] ω) = ω := by
            simpa only [Function.iterate_one] using shift_iterate_appendSeq ![a] ω
          simpa only [Pi.div_apply, Function.comp_apply, h_shift] using h
      _ = ∫⁻ ω, ∑' a, G (appendSeq ![a] ω) / H ω ∂Q :=
          hQ.lintegral_comp (f := fun ω ↦ ∑' a, G (appendSeq ![a] ω) / H ω)
            (.tsum fun a ↦ (hGa a).div hH)
      _ = ∫⁻ ω, (∑' a, G (appendSeq ![a] ω)) / H ω ∂Q := by
          simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ ≤ ∫⁻ ω, ∑' (u : Fin n → A) (a : A), G (appendSeq ![a] (appendSeq u ω)) ∂Q :=
          ih (.tsum hGa)
      _ = ∫⁻ ω, ∑' u : Fin (n + 1) → A, G (appendSeq u ω) ∂Q := by
          -- a word of `n + 1` letters is a letter followed by a word of `n` letters
          refine lintegral_congr fun ω ↦ ?_
          rw [tsum_comm, ← tsum_prod, ← (Fin.consEquiv fun _ ↦ A).tsum_eq]
          simp only [Fin.consEquiv_apply, appendSeq_cons]

/-- **The probability of the first letters and the conditional probabilities given the future**
(an inequality of [AC88], with the future in place of the past). Let the finite measure `Q` on the
sequences of letters of a countable alphabet be stationary. For every finite measure `P` on the
sequences, in particular for `P = Q`, for `Q`-almost every `ω`, the logarithm of the probability
under `P` of the first `n` letters exceeds the sum over `t < n` of the logarithms of the conditional
probabilities under `Q` of the letter `ω t` given the next ones by at most `o(n)`: the upper limit
of the difference divided by `n` is at most `0`. The entropy of `Q` may be infinite. -/
theorem ae_limsup_log_wordProb_sub_sum_log_futureCondProb_div_nonpos
    (hQ : MeasurePreserving (shift A) Q Q) (P : Measure (ℕ → A)) [IsFiniteMeasure P] :
    ∀ᵐ ω ∂Q, limsup (fun n : ℕ ↦ (ENNReal.log (wordProb P n ω) -
      ∑ t ∈ Finset.range n, ENNReal.log (futureCondProb Q ((shift A)^[t] ω))) / n) atTop ≤ 0 := by
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ wordProb P n ω /
      ∏ t ∈ Finset.range n, futureCondProb Q ((shift A)^[t] ω)) Q :=
    ((measurable_wordProb P n).div (measurable_prod_futureCondProb Q n)).aemeasurable
  -- the ratio of the probability of the first letters to the product has a bounded integral
  have hle (n : ℕ) : ∫⁻ ω, wordProb P n ω /
      ∏ t ∈ Finset.range n, futureCondProb Q ((shift A)^[t] ω) ∂Q ≤ P .univ * Q .univ := by
    simpa [tsum_wordProb_appendSeq] using
      lintegral_div_prod_futureCondProb_le hQ n (measurable_wordProb P n)
  filter_upwards [ae_expGrowthSup_nonpos_of_lintegral_le hm
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (.of_forall hle)] with ω hω
  simpa only [ExpGrowth.expGrowthSup, div_eq_mul_inv (wordProb P _ ω), ENNReal.log_mul_add,
    ENNReal.log_inv, ENNReal.log_prod, ← sub_eq_add_neg] using hω

end ProbabilityTheory
