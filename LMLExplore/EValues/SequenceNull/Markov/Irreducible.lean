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
import LMLExplore.InformationTheory.ShannonEntropy.Basic
import LMLExplore.Probability.MarkovChain.LimitLaw
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.MarkovChain.PathRate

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
(`ProbabilityTheory.exists_forall_le_log_wordProb_div_maxWordProb`). The sum of these deviations is
of order `√n` in mean, by the lemma
`Invariant.exists_integrable_and_integral_sum_abs_visitCount_transition_sub_le` of the namespace
`ProbabilityTheory.Kernel`.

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
  have h := tendsto_log_inv_div_iInf_lintegral_markovChainLaw ν η (κ := κ) hμ
  rwa [lintegral_congr_ae ((hπ.ae_markovPathRate_eq ν hκ).mono fun _ h ↦ congrArg (·⁻¹) h),
    lintegral_const, measure_univ, mul_one, inv_inv] at h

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
  obtain ⟨C, hC0, hC⟩ := hπ.exists_integrable_and_integral_sum_abs_visitCount_transition_sub_le
  set a := Real.log (Nat.card A)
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
  -- the mean of the logarithm of the initial mass of the first letter is minus an entropy
  have hX := Measure.hasLaw_eval_zero_markovChainLaw ν η
  have hνint : Integrable (fun x : ℕ → A ↦ Real.log (ν.real {x 0})) Q :=
    hX.integrable_comp (f := fun y ↦ Real.log (ν.real {y})) .of_finite
  have hνle : -a ≤ ∫ x, Real.log (ν.real {x 0}) ∂Q :=
    (InformationTheory.neg_log_card_le_integral_log_measureReal_singleton ν).trans_eq
      (hX.integral_comp (f := fun y ↦ Real.log (ν.real {y})) .of_discrete).symm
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
