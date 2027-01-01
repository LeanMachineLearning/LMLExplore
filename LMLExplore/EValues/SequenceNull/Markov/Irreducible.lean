/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.SequenceNull.LogGrowth
public import LMLExplore.EValues.SequenceNull.TestSize
public import Statlib.Divergence.KullbackLeibler.CondKL
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.Process.MarkovChain
import LMLExplore.EValues.SequenceNull.LikelihoodRatio
import LMLExplore.EValues.SequenceNull.Markov.Rate
import LMLExplore.EValues.SequenceNull.Markov.TestSize
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.MarkovChain.PathRate
import LMLExplore.Probability.Process.Visits
import TauCeti.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The evidence against a null of Markov laws, for an irreducible Markov alternative

The observations are the letters of a sequence in a finite set `A`, with the filtration
`Filtration.piLT`, whose time `n` has seen the first `n` letters. The null is the set of the laws of
the Markov chains with initial measures `μ i` and transition kernels `κ i`, for `i` in any type. The
alternative `Q` is the law of a Markov chain with initial probability measure `ν` and an irreducible
transition kernel `η`, of any period, with invariant probability measure `π`.

Let `d = ⨅ i, condKL η (κ i) π`, the infimum of the means `∑ y, π {y} * KL(η y ‖ κ i y)`. By
`ProbabilityTheory.isLeast_condKL_image_pointwiseClosure`, it is a minimum over the closure of the
set of the kernels `κ i`. Almost every path visits every state infinitely often, and the rate of the
null along the path, `ProbabilityTheory.Kernel.markovPathRate`, is then the constant `d`
(`ProbabilityTheory.Kernel.Invariant.ae_markovPathRate_eq`) if the null contains enough initial
measures: for every `i` with a finite `condKL η (κ i) π` and every state `y` charged by `ν`, some
law `j` of the null charges `y` at the time `0` and has `condKL η (κ j) π ≤ condKL η (κ i) π`. This
holds in particular if `ν ≪ μ i` for every `i`. Under this condition, and if the `μ i` have mass at
most `1`, the constant `d` is the limit of the expected evidence per letter, the limit of the ratio
of `log (1/α)` to the smallest expected number of letters of a test of level `α`, and the exponent
of the size of the tests at every power in `(0, 1)`.

The lower bound on the evidence of the first `n` letters needs no condition on the initial measures,
except for their mass. The upper bounds are in `LMLExplore/EValues/SequenceNull/Markov/Wald.lean`.

## Main statements

* `ProbabilityTheory.tendsto_seqLogGrowth_markovChainLaw_div_iInf_condKL`: the largest expected
  logarithm `a n` of an e-variable of the first `n` letters has `a n / n → d`.
* `ProbabilityTheory.tendsto_log_inv_div_iInf_lintegral_iInf_condKL`: the infimum of the expected
  numbers of letters `E_Q[τ]` of the tests of level `α` has `log (1/α) / inf E_Q[τ] → d` when `α`
  tends to `0`.
* `ProbabilityTheory.tendsto_neg_log_minTestSize_markovChainLaw_div_iInf_condKL`: the smallest size
  `α*_n(β)` of a test of the first `n` letters with power at least `β` has
  `-(1/n) log α*_n(β) → d`, for every `β` in `(0, 1)`.
* `ProbabilityTheory.exists_forall_sub_mul_sqrt_le_seqLogGrowth_markovChainLaw`: for a constant `c`
  that depends on `η` only and every finite `d` which is at most all the `condKL η (κ i) π`,
  `n * d - c * (1 + d) * √n ≤ a n` for every `n`.

## Implementation notes

The limits are those of `LMLExplore/EValues/SequenceNull/Markov/Rate.lean` and
`LMLExplore/EValues/SequenceNull/Markov/TestSize.lean`, which hold for any communicating classes,
with a random rate. The lower bound integrates a bound on the likelihood ratio that is linear in the
deviations of the numbers of the transitions from their means
(`ProbabilityTheory.exists_forall_le_log_wordProb_div_maxWordProb`). These deviations are of order
`√n` in mean, by
`ProbabilityTheory.Kernel.Invariant.exists_integral_abs_visitCount_transition_sub_le`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
  {η : Kernel A A} [IsMarkovKernel η] [η.IsIrreducible Measure.count] {π : Measure A}
  [IsProbabilityMeasure π]

/-! ### The limits -/

section Limits

variable {ι : Type*} (ν : Measure A) [IsProbabilityMeasure ν] {μ : ι → Measure A}
  {κ : ι → Kernel A A} [∀ i, IsMarkovKernel (κ i)]

/-- **The expected evidence per letter for an irreducible Markov alternative.** Let `Q` be the law
of a Markov chain on a finite set, with an initial probability measure `ν` and an irreducible
transition kernel `η`, of any period, with invariant probability measure `π`. Let the null be any
set of Markov laws, with initial measures `μ i` of mass at most `1` and transition kernels `κ i`,
such that, for every `i` with a finite `condKL η (κ i) π` and every state `y` charged by `ν`, some
law `j` of the null charges `y` at the time `0` and has `condKL η (κ j) π ≤ condKL η (κ i) π`. The
largest expected logarithm under `Q` of an e-variable of the first `n` letters, divided by `n`,
tends to `⨅ i, condKL η (κ i) π`, finite or infinite. -/
theorem tendsto_seqLogGrowth_markovChainLaw_div_iInf_condKL (hπ : η.Invariant π)
    (hμ : ∀ i, μ i Set.univ ≤ 1)
    (hκ : ∀ i, condKL η (κ i) π ≠ ∞ → ∀ y, ν {y} ≠ 0 →
      ∃ j, μ j {y} ≠ 0 ∧ condKL η (κ j) π ≤ condKL η (κ i) π) :
    Tendsto (fun n : ℕ ↦ seqLogGrowth Filtration.piLT (markovChainLaw ν η)
        (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n / (n : EReal)) atTop
      (𝓝 (⨅ i, condKL η (κ i) π : ℝ≥0∞)) := by
  have h := tendsto_seqLogGrowth_markovChainLaw_div ν η (κ := κ) hμ
  rwa [lintegral_congr_ae (hπ.ae_markovPathRate_eq ν hκ), lintegral_const, measure_univ,
    mul_one] at h

/-- **The smallest expected number of observations for an irreducible Markov alternative.** Let `Q`
be the law of a Markov chain on a finite set, with an initial probability measure `ν` and an
irreducible transition kernel `η`, of any period, with invariant probability measure `π`. Let the
null be any set of Markov laws, with initial measures `μ i` of mass at most `1` and transition
kernels `κ i`, such that, for every `i` with a finite `condKL η (κ i) π` and every state `y` charged
by `ν`, some law `j` of the null charges `y` at the time `0` and has
`condKL η (κ j) π ≤ condKL η (κ i) π`. The ratio of `log (1/α)` to the infimum of the expected
numbers of letters `E_Q[τ]` of the sequential tests `τ` of level `α` tends to
`⨅ i, condKL η (κ i) π` as `α → 0`. -/
theorem tendsto_log_inv_div_iInf_lintegral_iInf_condKL (hπ : η.Invariant π)
    (hμ : ∀ i, μ i Set.univ ≤ 1)
    (hκ : ∀ i, condKL η (κ i) π ≠ ∞ → ∀ y, ν {y} ≠ 0 →
      ∃ j, μ j {y} ≠ 0 ∧ condKL η (κ j) π ≤ condKL η (κ i) π) :
    Tendsto (fun α ↦ (ENNReal.log α⁻¹).toENNReal /
        ⨅ (τ : (ℕ → A) → WithTop ℕ) (_ : IsLevelStoppingTime τ Filtration.piLT
          (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) α),
          ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η)
      (𝓝[>] 0) (𝓝 (⨅ i, condKL η (κ i) π)) := by
  have hfin (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  set N := Set.range fun i ↦ markovChainLaw (μ i) (κ i)
  set d := ⨅ i, condKL η (κ i) π
  set L : ℝ≥0∞ → ℝ≥0∞ := fun α ↦ (ENNReal.log α⁻¹).toENNReal
  set m : ℝ≥0∞ → ℝ≥0∞ := fun α ↦ ⨅ (τ : (ℕ → A) → WithTop ℕ)
    (_ : IsLevelStoppingTime τ Filtration.piLT N α), ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η
  have hd : ∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η = d⁻¹ := by
    rw [lintegral_congr_ae ((hπ.ae_markovPathRate_eq ν hκ).mono fun _ h ↦ congrArg (·⁻¹) h),
      lintegral_const, measure_univ, mul_one]
  have hm (α : ℝ≥0∞) {τ : (ℕ → A) → WithTop ℕ} (hτ : IsLevelStoppingTime τ Filtration.piLT N α) :
      m α ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η := iInf₂_le τ hτ
  have hL : ∀ᶠ α in 𝓝[>] (0 : ℝ≥0∞), L α ≠ 0 ∧ L α ≠ ∞ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with α h0 h1
    have h2 : 0 < ENNReal.log α⁻¹ := by simpa using Set.mem_Iio.1 h1
    have h3 : ENNReal.log α⁻¹ ≠ ⊤ := by simpa using (Set.mem_Ioi.1 h0).ne'
    exact ⟨EReal.toENNReal_ne_zero_iff.2 h2, EReal.toENNReal_ne_top_iff.2 h3⟩
  -- Step 1: no family of tests does better than `d⁻¹`, so this holds for the infimum
  have hlow : d⁻¹ ≤ liminf (fun α ↦ m α / L α) (𝓝[>] 0) := by
    by_contra! hlt
    obtain ⟨c, hc, hcd⟩ := exists_between hlt
    have hτ (α : ℝ≥0∞) : ∃ τ : (ℕ → A) → WithTop ℕ, IsLevelStoppingTime τ Filtration.piLT N α ∧
        (m α < c * L α → ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η < c * L α) := by
      by_cases h : m α < c * L α
      · have h' := h
        simp only [m, iInf_lt_iff] at h'
        obtain ⟨τ, hτ, h⟩ := h'
        exact ⟨τ, hτ, fun _ ↦ h⟩
      · exact ⟨_, isLevelStoppingTime_top _ _ _, fun h' ↦ absurd h' h⟩
    choose τ hτ hτc using hτ
    have h1 := eventually_lt_of_lt_liminf (hcd.trans_le (hd.symm.trans_le
      (lintegral_inv_markovPathRate_le_liminf_lintegral_div_log ν η (.of_forall hτ))))
    obtain ⟨α, h2, h1, hL0, hLt⟩ :=
      ((frequently_lt_of_liminf_lt (by isBoundedDefault) hc).and_eventually (h1.and hL)).exists
    exact (h1.trans ((ENNReal.div_lt_iff (.inl hL0) (.inl hLt)).2
      (hτc α ((ENNReal.div_lt_iff (.inl hL0) (.inl hLt)).1 h2)))).false
  -- Step 2: the likelihood ratio tests attain `d⁻¹`
  have hup : limsup (fun α ↦ m α / L α) (𝓝[>] 0) ≤ d⁻¹ := by
    have hE := isEProcess_wordProb_div_maxWordProb (Q := markovChainLaw ν η) (by simp) N
    rw [← hd,
      ← (tendsto_lintegral_hittingAfter_wordProb_div_maxWordProb_div_log ν η hμ).limsup_eq]
    exact limsup_le_limsup (.of_forall fun α ↦ ENNReal.div_le_div_right
      (hm α (hE.isLevelStoppingTime_hittingAfter α)) _)
  have h := tendsto_inv_iff.2 (tendsto_of_le_liminf_of_limsup_le hlow hup)
  rw [inv_inv] at h
  refine h.congr' ?_
  filter_upwards [hL] with α hα
  exact ENNReal.inv_div (.inl hα.2) (.inl hα.1)

/-- **The exponent of the size of the tests for an irreducible Markov alternative is the same at
every power.** Let `Q` be the law of a Markov chain on a finite set, with an initial probability
measure `ν` and an irreducible transition kernel `η`, of any period, with invariant probability
measure `π`. Let the null be any set of Markov laws, with initial measures `μ i` of mass at most `1`
and transition kernels `κ i`, such that, for every `i` with a finite `condKL η (κ i) π` and every
state `y` charged by `ν`, some law `j` of the null charges `y` at the time `0` and has
`condKL η (κ j) π ≤ condKL η (κ i) π`. For every `β` in `(0, 1)`, the smallest size `α*_n(β)` of a
test of the first `n` letters with power at least `β` under `Q` has
`-(1/n) log α*_n(β) → ⨅ i, condKL η (κ i) π`. -/
theorem tendsto_neg_log_minTestSize_markovChainLaw_div_iInf_condKL (hπ : η.Invariant π)
    (hμ : ∀ i, μ i Set.univ ≤ 1)
    (hκ : ∀ i, condKL η (κ i) π ≠ ∞ → ∀ y, ν {y} ≠ 0 →
      ∃ j, μ j {y} ≠ 0 ∧ condKL η (κ j) π ≤ condKL η (κ i) π) {β : ℝ≥0∞} (hβ0 : β ≠ 0)
    (hβ1 : β < 1) :
    Tendsto (fun n : ℕ ↦ -ENNReal.log (minTestSize ((markovChainLaw ν η).map (initSeg n))
      (mapNull (initSeg n) (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) β) / (n : EReal))
        atTop (𝓝 (⨅ i, condKL η (κ i) π : ℝ≥0∞)) := by
  have hd := hπ.ae_markovPathRate_eq ν hκ
  refine tendsto_neg_log_minTestSize_markovChainLaw_div ν η hμ ?_ fun s hs ↦ ?_
  · rw [← measure_univ (μ := markovChainLaw ν η)] at hβ1
    exact hβ1.trans_le (measure_mono_ae (hd.mono fun _ h _ ↦ h.ge))
  · refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_lt (pos_iff_ne_zero.2 hβ0)
    filter_upwards [hd] with ω hω
    rwa [hω, not_le]

end Limits

/-! ### The lower bound at a fixed number of letters -/

/-- The sum over the transitions of the distances from their numbers to their means is integrable,
with an integral of order `√n`. -/
private lemma exists_integral_sum_abs_visitCount_transition_sub_le [Fintype A]
    (hπ : η.Invariant π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ),
      Integrable (fun x ↦ ∑ p : A × A, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
        n * (π ⊗ₘ η).real {p}|) (markovChainLaw ν η) ∧
      ∫ x, ∑ p : A × A, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
        n * (π ⊗ₘ η).real {p}| ∂markovChainLaw ν η ≤ C * √n := by
  obtain ⟨C, hC0, hC⟩ := hπ.exists_integral_abs_visitCount_transition_sub_le
  refine ⟨Fintype.card (A × A) * C, by positivity, fun ν _ n ↦ ?_⟩
  have hint (p : A × A) : Integrable (fun x ↦ |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
      n * (π ⊗ₘ η).real {p}|) (markovChainLaw ν η) := by
    have hX (k : ℕ) : Measurable fun x : ℕ → A ↦ (x k, x (k + 1)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    have h := integrable_visitCount (μ := markovChainLaw ν η) (n := n) (measurableSet_singleton p)
      fun k _ ↦ hX k
    exact (h.sub (integrable_const _)).abs
  refine ⟨integrable_finsetSum _ fun p _ ↦ hint p, ?_⟩
  rw [integral_finsetSum _ fun p _ ↦ hint p]
  refine (Finset.sum_le_sum fun p _ ↦ hC ν p n).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The logarithm of the initial mass of the first letter is integrable, and the opposite of its
mean is an entropy, at most the logarithm of the number of letters. -/
private lemma integrable_log_initial_and_le_integral [Fintype A] (η : Kernel A A)
    [IsMarkovKernel η] (ν : Measure A) [IsProbabilityMeasure ν] :
    Integrable (fun x : ℕ → A ↦ Real.log (ν.real {x 0})) (markovChainLaw ν η) ∧
      -Real.log (Fintype.card A) ≤ ∫ x, Real.log (ν.real {x 0}) ∂markovChainLaw ν η := by
  have hX : HasLaw (fun x : ℕ → A ↦ x 0) ν (markovChainLaw ν η) :=
    ⟨(measurable_pi_apply 0).aemeasurable, markovChainLaw_map_eval_zero ν η⟩
  have hint : Integrable (fun y ↦ Real.log (ν.real {y}))
      ((markovChainLaw ν η).map fun x ↦ x 0) := by
    rw [hX.map_eq]
    exact .of_finite
  refine ⟨hint.comp_measurable (measurable_pi_apply 0), ?_⟩
  have h := hX.integral_comp (f := fun y ↦ Real.log (ν.real {y})) .of_discrete
  rw [Function.comp_def] at h
  rw [h, integral_fintype .of_finite, neg_le, ← Finset.sum_neg_distrib]
  have h1 := Real.sum_negMulLog_le (s := Finset.univ) (x := fun y ↦ ν.real {y})
    fun _ _ ↦ measureReal_nonneg
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at h1
  simpa [Real.negMulLog_def] using h1

/-- **The lower bound on the expected evidence, for an irreducible Markov alternative.** Let `η` be
an irreducible Markov kernel on a finite set, of any period, with invariant probability measure `π`.
There is a real `c` that depends on `η` only, such that the following holds for the law `Q` of the
chain with transition kernel `η` and any initial probability measure `ν`, for every null of Markov
laws, with initial measures `μ i` of mass at most `1` and transition kernels `κ i`, and every finite
`d` which is at most all the `condKL η (κ i) π`, for instance their infimum if it is finite: for
every `n`, the largest expected logarithm under `Q` of an e-variable of the first `n` letters is at
least `n * d - c * (1 + d) * √n`. -/
theorem exists_forall_sub_mul_sqrt_le_seqLogGrowth_markovChainLaw (hπ : η.Invariant π) :
    ∃ c : ℝ, ∀ (ν : Measure A) [IsProbabilityMeasure ν] {ι : Type*} (μ : ι → Measure A)
      (κ : ι → Kernel A A) [∀ i, IsMarkovKernel (κ i)] (d : ℝ≥0), (∀ i, μ i Set.univ ≤ 1) →
      (∀ i, d ≤ condKL η (κ i) π) → ∀ n : ℕ,
        ((n * d - c * (1 + d) * √n : ℝ) : EReal) ≤
          seqLogGrowth Filtration.piLT (markovChainLaw ν η)
            (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨c, hc0, hc⟩ := exists_forall_le_log_wordProb_div_maxWordProb η π
  obtain ⟨C, hC0, hC⟩ := exists_integral_sum_abs_visitCount_transition_sub_le hπ
  set a := Real.log (Fintype.card A)
  have ha : 0 ≤ a := Real.log_natCast_nonneg _
  refine ⟨1 + a + c * C, fun ν _ ι μ κ _ d hμ hd n ↦ ?_⟩
  rcases n with _ | n
  · simpa using seqLogGrowth_nonneg Filtration.piLT (markovChainLaw ν η)
      (Set.forall_mem_range.2 fun i ↦ by simpa using hμ i) 0
  set Q := markovChainLaw ν η
  set N := Set.range fun i ↦ markovChainLaw (μ i) (κ i)
  set D : (ℕ → A) → ℝ := fun x ↦ ∑ p : A × A,
    |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) - n * (π ⊗ₘ η).real {p}|
  obtain ⟨hDint, hDle⟩ : Integrable D Q ∧ ∫ x, D x ∂Q ≤ C * √n := hC ν n
  obtain ⟨hνint, hνle⟩ := integrable_log_initial_and_le_integral η ν
  have hνint' : Integrable (fun x : ℕ → A ↦ Real.log (ν.real {x 0}) + n * d) Q :=
    hνint.add (integrable_const _)
  have hE := isEProcess_wordProb_div_maxWordProb (Q := Q) (by simp [Q]) N
  calc (((n + 1 : ℕ) * d - (1 + a + c * C) * (1 + d) * √(n + 1 : ℕ) : ℝ) : EReal)
  _ ≤ ((∫ x, (Real.log (ν.real {x 0}) + n * d - c * (1 + d) * D x) ∂Q : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff, integral_sub hνint' (hDint.const_mul _),
      integral_add hνint (integrable_const _)]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul]
    have hs : 1 ≤ √(n + 1 : ℕ) := Real.one_le_sqrt.2 (by simp)
    have h1 : 1 + (d : ℝ) ≤ (1 + d) * √(n + 1 : ℕ) := le_mul_of_one_le_right (by positivity) hs
    have h2 : a ≤ a * ((1 + d) * √(n + 1 : ℕ)) :=
      le_mul_of_one_le_right ha (by linarith [d.coe_nonneg])
    have h3 : c * (1 + d) * ∫ x, D x ∂Q ≤ c * (1 + d) * (C * √(n + 1 : ℕ)) := by
      refine mul_le_mul_of_nonneg_left (hDle.trans ?_) (by positivity)
      gcongr
      simp
    push_cast at h1 h2 h3 ⊢
    linarith
  _ = ∫ᵉ x, ((Real.log (ν.real {x 0}) + n * d - c * (1 + d) * D x : ℝ) : EReal) ∂Q :=
    (eintegral_eq_integral (hνint'.sub (hDint.const_mul _))).symm
  _ ≤ ∫ᵉ x, ENNReal.log (wordProb Q (n + 1) x / maxWordProb N (n + 1) x) ∂Q := by
    refine eintegral_mono_ae ?_
    filter_upwards [ae_forall_wordProb_ne_zero Q] with x hx
    exact hc ν μ κ d hd x n _ (fun i ↦ (measure_mono (Set.subset_univ _)).trans (hμ i))
      (hx _) fun p ↦ Finset.single_le_sum
        (f := fun p : A × A ↦ |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
          n * (π ⊗ₘ η).real {p}|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  _ ≤ seqLogGrowth Filtration.piLT Q N (n + 1) :=
    (hE.isEVar (n + 1)).eintegral_log_le_seqLogGrowth (hE.adapted (n + 1)) Q

end ProbabilityTheory
