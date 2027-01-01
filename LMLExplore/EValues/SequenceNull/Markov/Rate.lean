/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.SequenceNull.LogGrowth
public import LMLExplore.Probability.MarkovChain.PathRate
public import Mathlib.Analysis.Asymptotics.LinearGrowth
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.DependentNulls.StoppingTime
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.SequenceNull.LikelihoodRatio
import LMLExplore.EValues.SequenceNull.Rate
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.Process.LevelCrossing

/-!
# The rate of the e-values against a null of Markov laws, for a Markov alternative

The observations are the letters of a sequence in a finite set `A`, with the filtration
`Filtration.piLT`, whose time `n` has seen the first `n` letters. The null is the set of the laws of
the Markov chains with initial measures `μ i` and transition kernels `κ i`, for `i` in any type. The
alternative `Q` is the law of a Markov chain with initial measure `ν` and transition kernel `η`,
with any communicating classes and any period.

The largest rate of the evidence is the random variable `𝐝 = η.markovPathRate μ κ`: the infimum of
the conditional relative entropies of `η` with respect to `κ i`, for the invariant law of the class
in which the path ends, over the laws of the null that charge the first letter and the transitions
of the path. If the `μ i` have mass at most `1`, the likelihood ratio of `Q` to the null grows at
the rate `𝐝`, almost surely under `Q`
(`ProbabilityTheory.ae_tendsto_log_wordProb_div_maxWordProb_markovChainLaw`), and it is an e-process
for the null if `Q` is a probability measure
(`ProbabilityTheory.isEProcess_wordProb_div_maxWordProb`). This file proves that no sequence of
e-variables grows faster, and that the largest expected logarithm of an e-variable of the first `n`
letters, `ProbabilityTheory.seqLogGrowth`, divided by `n`, tends to `E_Q[𝐝]`. It also proves that
the level-`α` tests stop after at least about `E_Q[1 / 𝐝] * log (1/α)` letters in expectation, when
`α` tends to `0`, and that the first time at which the likelihood ratio reaches `1/α` attains this
bound.

## Main statements

* `ProbabilityTheory.ae_expGrowthSup_le_markovPathRate`: for finite `ν` and `μ i`, a sequence of
  e-variables of the first `n` letters has, almost surely under `Q`, an upper exponential growth at
  most `𝐝`.
* `ProbabilityTheory.linearGrowthSup_seqLogGrowth_markovChainLaw_le`: for a probability measure `ν`
  and finite `μ i`, the largest expected logarithms `a n` of the e-variables of the first `n`
  letters satisfy `limsup a n / n ≤ E_Q[𝐝]`.
* `ProbabilityTheory.tendsto_seqLogGrowth_markovChainLaw_div`: for `μ i` of mass at most `1`,
  `a n / n → E_Q[𝐝]`.
* `ProbabilityTheory.lintegral_inv_markovPathRate_le_liminf_lintegral_div_log`: for finite `ν` and
  `μ i`, tests `τ α` of level `α` have `E_Q[1 / 𝐝] ≤ liminf_{α → 0} E_Q[τ α] / log (1/α)`.
* `ProbabilityTheory.tendsto_lintegral_hittingAfter_wordProb_div_maxWordProb_div_log`: for a
  probability measure `ν` and `μ i` of mass at most `1`, the first time `τ α` at which the
  likelihood ratio reaches `1/α` has `E_Q[τ α] / log (1/α) → E_Q[1 / 𝐝]`.
* `ProbabilityTheory.tendsto_log_inv_div_iInf_lintegral_markovChainLaw`: for a probability measure
  `ν` and `μ i` of mass at most `1`, the infimum of the expected numbers of letters `E_Q[τ]` of the
  tests of level `α` has `log (1/α) / inf E_Q[τ] → 1 / E_Q[1 / 𝐝]` when `α` tends to `0`.

## Implementation notes

The upper bounds compare the null with one law: a countable mixture of the laws of the null
(`ProbabilityTheory.exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le`), for which the
e-variables and the tests for the null are valid. For the expected logarithms, the almost sure
bounds are integrated: along the paths with a finite rate, the logarithm of the ratio of the
probabilities of the first `n` letters under `Q` and under this mixture is between `- b n` and `b n`
for a constant `b`, since the positive probabilities of the words under a Markov law on a finite set
decrease at most exponentially.

The file is adapted from `EValuesResearch/Results/DependentNulls/Markov.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62, Theorem 1.
-/

public section

open ExpGrowth Filter LinearGrowth MeasureTheory TauCeti.Probability Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {A ι : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
  (ν : Measure A) (η : Kernel A A) [IsMarkovKernel η] {μ : ι → Measure A} {κ : ι → Kernel A A}
  [∀ i, IsMarkovKernel (κ i)]

/-- **No sequence of e-variables grows faster than the rate.** Let `Q` be the law of a Markov chain
on a finite set, with a finite initial measure `ν` and transition kernel `η`, and let the null be
any set of Markov laws, with finite initial measures `μ i` and transition kernels `κ i`. If, for
every `n`, `M n` is an e-variable for the null that is a function of the first `n` letters, then
almost surely under `Q` the `limsup` of `(1/n) log (M n)` is at most the rate `η.markovPathRate μ κ`
along the path. -/
theorem ae_expGrowthSup_le_markovPathRate [IsFiniteMeasure ν] [∀ i, IsFiniteMeasure (μ i)]
    {M : ℕ → (ℕ → A) → ℝ≥0∞} (hM : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) M)
    (hMN : ∀ n, IsEVar (M n) (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) :
    ∀ᵐ ω ∂markovChainLaw ν η, expGrowthSup (fun n ↦ M n ω) ≤ η.markovPathRate μ κ ω := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨P, hP, hPQ, -⟩ := exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le ν η μ κ
  filter_upwards [hPQ, ae_expGrowthSup_le_expGrowthSup_wordProb_div (N := effectiveSet _)
    (isSigmaConvex_effectiveSet.sigmaConvexHull_subset subset_effectiveSet hP) hM
      fun n ↦ isEVar_effectiveSet_iff.2 (hMN n)] with ω h1 h2 using h2.trans h1

/-- **The expected evidence per letter is at most the mean rate.** Let `Q` be the law of a Markov
chain on a finite set, with an initial probability measure `ν` and transition kernel `η`, and let
the null be any set of Markov laws, with finite initial measures `μ i` and transition kernels `κ i`.
The largest expected logarithm under `Q` of an e-variable of the first `n` letters, divided by `n`,
has a `limsup` at most the mean under `Q` of the rate `η.markovPathRate μ κ`. -/
theorem linearGrowthSup_seqLogGrowth_markovChainLaw_le [IsProbabilityMeasure ν]
    [∀ i, IsFiniteMeasure (μ i)] :
    linearGrowthSup (seqLogGrowth Filtration.piLT (markovChainLaw ν η)
        (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) ≤
      ∫⁻ ω, η.markovPathRate μ κ ω ∂markovChainLaw ν η := by
  by_cases htop : ∫⁻ ω, η.markovPathRate μ κ ω ∂markovChainLaw ν η = ∞
  · rw [htop]
    exact le_top
  have hfin : ∀ᵐ ω ∂markovChainLaw ν η, η.markovPathRate μ κ ω ≠ ∞ :=
    (ae_lt_top (by fun_prop) htop).mono fun _ h ↦ h.ne
  have hι : Nonempty ι := by
    by_contra! hι
    simp at htop
  obtain ⟨P, hP, hPQ, c, hc0, hc⟩ :=
    exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le ν η μ κ
  refine (linearGrowthSup_seqLogGrowth_le (Q := markovChainLaw ν η) (r := fun n ω ↦ wordProb P n ω /
    wordProb (markovChainLaw ν η) n ω) (C := 1) (g := fun _ ↦ (ENNReal.log c⁻¹).toENNReal)
      (fun n ↦ by fun_prop) (expGrowthSup_const one_ne_zero ENNReal.one_ne_top).le ?_
        (by simp [hc0]) ?_).trans ?_
  -- the e-variables for the null are e-variables for the mixture `P`
  · refine .of_forall fun n E hE hEn ↦ (lintegral_mul_wordProb_div_le P _ hEn).trans ?_
    exact (isEVar_effectiveSet_iff.2 hE).lintegral_le_one
      (isSigmaConvex_effectiveSet.sigmaConvexHull_subset subset_effectiveSet hP)
  -- the logarithm of the likelihood ratio is at most linear in `n`
  · filter_upwards [eventually_ne_atTop 0] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    filter_upwards [hfin] with ω hω
    refine ENNReal.log_inv_le_natCast_mul_of_pow_le ((hc ω hω m).trans ?_)
    simpa using ENNReal.div_le_div_left (wordProb_le_one (markovChainLaw ν η) (m + 1) ω)
      (wordProb P (m + 1) ω)
  -- its growth is at most the rate along almost every path
  · refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae ?_)
    filter_upwards [hPQ, ae_forall_wordProb_ne_zero (markovChainLaw ν η)] with ω hω hω0
    rw [← EReal.toENNReal_coe (x := η.markovPathRate μ κ ω), ← expGrowthSup_inv]
    refine EReal.toENNReal_le_toENNReal (le_of_eq_of_le ?_ hω)
    congr 1 with n
    exact ENNReal.inv_div (.inl (wordProb_ne_top _ n ω)) (.inl (hω0 n))

/-- The largest expected logarithm of an e-variable of the first `n` letters, divided by `n`, has a
`liminf` at least the mean of the rate: the bound is attained by the likelihood ratio. -/
private lemma lintegral_markovPathRate_le_linearGrowthInf_seqLogGrowth [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    ∫⁻ ω, η.markovPathRate μ κ ω ∂markovChainLaw ν η ≤
      linearGrowthInf (seqLogGrowth Filtration.piLT (markovChainLaw ν η)
        (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) := by
  have hE := isEProcess_wordProb_div_maxWordProb (Q := markovChainLaw ν η) (by simp)
    (Set.range fun i ↦ markovChainLaw (μ i) (κ i))
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_forall_pow_le_wordProb_markovChainLaw ν η
  refine le_of_eq_of_le ?_ (eintegral_expGrowthInf_le_linearGrowthInf_seqLogGrowth hE.adapted
    hE.isEVar (g := fun _ ↦ (ENNReal.log c⁻¹).toENNReal) (by simp [hc0]) ?_)
  · rw [← eintegral_coe_ennreal]
    refine eintegral_congr_ae ?_
    filter_upwards [ae_tendsto_log_wordProb_div_maxWordProb_markovChainLaw ν η hμ κ] with ω hω
    exact hω.liminf_eq.symm
  · filter_upwards [eventually_ne_atTop 0] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    filter_upwards [ae_forall_wordProb_ne_zero (markovChainLaw ν η)] with ω hω
    -- the largest probability under the null is at most `1`
    refine ENNReal.log_inv_le_natCast_mul_of_pow_le ((hc m ω (hω _)).trans ?_)
    simpa using ENNReal.div_le_div_left
      (maxWordProb_le_one (Set.forall_mem_range.2 fun i ↦ by simpa using hμ i) (m + 1) ω)
      (wordProb (markovChainLaw ν η) (m + 1) ω)

/-- **The expected evidence per letter against a null of Markov laws tends to the mean rate.** Let
`Q` be the law of a Markov chain on a finite set, with an initial probability measure `ν` and
transition kernel `η`, and let the null be any set of Markov laws, with initial measures `μ i` of
mass at most `1` and transition kernels `κ i`. The largest expected logarithm under `Q` of an
e-variable of the first `n` letters, divided by `n`, tends to `E_Q[𝐝]`, for the random rate
`𝐝 = η.markovPathRate μ κ`, also when this mean is infinite. -/
theorem tendsto_seqLogGrowth_markovChainLaw_div [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    Tendsto (fun n : ℕ ↦ seqLogGrowth Filtration.piLT (markovChainLaw ν η)
        (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n / (n : EReal)) atTop
      (𝓝 (∫⁻ ω, η.markovPathRate μ κ ω ∂markovChainLaw ν η : ℝ≥0∞)) := by
  have hfin (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  exact tendsto_of_le_liminf_of_limsup_le
    (lintegral_markovPathRate_le_linearGrowthInf_seqLogGrowth ν η hμ)
    (linearGrowthSup_seqLogGrowth_markovChainLaw_le ν η)

/-- **Tests of a null of Markov laws stop late, in expectation.** Let `Q` be the law of a Markov
chain on a finite set, with a finite initial measure `ν` and transition kernel `η`, and let the null
be any set of Markov laws, with finite initial measures `μ i` and transition kernels `κ i`. If `τ α`
is a sequential test of level `α` of the null for all small `α > 0`, then
`E_Q[1 / 𝐝] ≤ liminf_{α → 0} E_Q[τ α] / log (1/α)`, for the random rate
`𝐝 = η.markovPathRate μ κ`. -/
theorem lintegral_inv_markovPathRate_le_liminf_lintegral_div_log [IsFiniteMeasure ν]
    [∀ i, IsFiniteMeasure (μ i)] {τ : ℝ≥0∞ → (ℕ → A) → WithTop ℕ}
    (hτ : ∀ᶠ α in 𝓝[>] 0, IsLevelStoppingTime (τ α) Filtration.piLT
      (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) α) :
    ∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η ≤
      liminf (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂markovChainLaw ν η) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨P, hP, hPQ, -⟩ := exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le ν η μ κ
  have hτP : ∀ᶠ α in 𝓝[>] 0, IsLevelStoppingTime (τ α) Filtration.piLT {P} α :=
    hτ.mono fun α h ↦ ⟨h.isStoppingTime, Set.forall_mem_singleton.2
      (measure_le_of_mem_sigmaConvexHull h.measure_lt_top_le hP)⟩
  simpa using lintegral_inv_toENNReal_le_liminf_lintegral_div_log_of_isLevelStoppingTime
    (L := fun ω ↦ (η.markovPathRate μ κ ω : EReal)) (Set.countable_singleton P) subset_rfl
    (hPQ.mono fun ω hω ↦ ⟨P, rfl, hω⟩) hτP

/-- **The likelihood ratio test of a null of Markov laws attains the bound.** Let `Q` be the law of
a Markov chain on a finite set, with an initial probability measure `ν` and transition kernel `η`,
and let the null be any set of Markov laws, with initial measures `μ i` of mass at most `1` and
transition kernels `κ i`. The first time `τ α` at which the ratio of the probability of the first
`n` letters under `Q` to the supremum of their probabilities under the null reaches `1/α` satisfies
`E_Q[τ α] / log (1/α) → E_Q[1 / 𝐝]` as `α → 0`, for the random rate `𝐝 = η.markovPathRate μ κ`. The
limit is infinite if `𝐝 = 0` with a positive probability. -/
theorem tendsto_lintegral_hittingAfter_wordProb_div_maxWordProb_div_log [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    Tendsto (fun α ↦ (∫⁻ ω, ENat.toENNReal
      (Function.hittingAfter (fun n ↦ wordProb (markovChainLaw ν η) n ω /
          maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n ω) (Set.Ici α⁻¹) 0)
        ∂markovChainLaw ν η) / (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η)) := by
  have hfin (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  have hE := isEProcess_wordProb_div_maxWordProb (Q := markovChainLaw ν η) (by simp)
    (Set.range fun i ↦ markovChainLaw (μ i) (κ i))
  refine tendsto_of_le_liminf_of_limsup_le (lintegral_inv_markovPathRate_le_liminf_lintegral_div_log
    ν η (.of_forall fun α ↦ hE.isLevelStoppingTime_hittingAfter α)) ?_
  by_cases hI : ∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η = ∞
  · rw [hI]
    exact le_top
  have hrate : ∀ᵐ ω ∂markovChainLaw ν η, η.markovPathRate μ κ ω ≠ 0 :=
    (ae_lt_top (by fun_prop) hI).mono fun _ h ↦ ENNReal.inv_ne_top.1 h.ne
  simpa using limsup_lintegral_hittingAfter_div_log_le_lintegral_inv
    (L := fun ω ↦ (η.markovPathRate μ κ ω : EReal)) (by fun_prop) fun c _ hc K hK ↦ by
      rw [lintegral_encard_setOf_eq_tsum _ fun k ↦ measurableSet_lt (by fun_prop) (by fun_prop)]
      exact tsum_measure_log_wordProb_div_maxWordProb_lt_mul_min_ne_top ν η hμ hrate hc hK

/-- **The smallest expected number of observations of a test of a null of Markov laws.** Let `Q` be
the law of a Markov chain on a finite set, with an initial probability measure `ν` and transition
kernel `η`, and let the null be any set of Markov laws, with initial measures `μ i` of mass at most
`1` and transition kernels `κ i`. The ratio of `log (1/α)` to the infimum of the expected numbers of
letters `E_Q[τ]` of the sequential tests `τ` of level `α` tends to `1 / E_Q[1 / 𝐝]` as `α → 0`, for
the random rate `𝐝 = η.markovPathRate μ κ`. The limit is `0` if `𝐝 = 0` with a positive
probability. -/
theorem tendsto_log_inv_div_iInf_lintegral_markovChainLaw [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    Tendsto (fun α ↦ (ENNReal.log α⁻¹).toENNReal /
        ⨅ (τ : (ℕ → A) → WithTop ℕ) (_ : IsLevelStoppingTime τ Filtration.piLT
          (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) α),
          ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η)
      (𝓝[>] 0) (𝓝 (∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η)⁻¹) := by
  have hfin (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  have hL := ENNReal.eventually_toENNReal_log_inv_ne_zero_and_ne_top
  have hE := isEProcess_wordProb_div_maxWordProb (Q := markovChainLaw ν η) (by simp)
    (Set.range fun i ↦ markovChainLaw (μ i) (κ i))
  -- no family of tests does better than `E_Q[1 / 𝐝]`, and the likelihood ratio tests attain it
  have hlow := le_liminf_iInf_lintegral_div_of_forall_isLevelStoppingTime (hL.mono fun _ h ↦ h.1)
    fun τ hτ ↦ lintegral_inv_markovPathRate_le_liminf_lintegral_div_log ν η (μ := μ) (κ := κ)
      (.of_forall hτ)
  have hup := tendsto_lintegral_hittingAfter_wordProb_div_maxWordProb_div_log ν η (κ := κ) hμ
  refine (tendsto_inv_iff.2 (tendsto_of_le_liminf_of_limsup_le hlow
    (le_of_le_of_eq ?_ hup.limsup_eq))).congr' ?_
  · refine limsup_le_limsup (.of_forall fun α ↦ ENNReal.div_le_div_right ?_ _)
    exact iInf₂_le (f := fun (τ : (ℕ → A) → WithTop ℕ) _ ↦ ∫⁻ ω, ENat.toENNReal (τ ω) ∂_) _
      (hE.isLevelStoppingTime_hittingAfter α)
  filter_upwards [hL] with α hα
  exact ENNReal.inv_div (.inl hα.2) (.inl hα.1)

end ProbabilityTheory
