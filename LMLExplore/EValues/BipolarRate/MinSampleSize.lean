/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.GeneralizedLikelihoodRatio
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
import LMLExplore.EValues.BipolarRate.SequentialTest
import LMLExplore.EValues.EDetector.Seeded.LowerBound
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.ProductMeasure.MarkovProperty
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Probability.IdentDistrib

/-!
# The smallest expected number of observations of a sequential test

Let `S` be a set of measures on `𝓧` (the null) and `Q` a measure on `𝓧` (the alternative). A
sequential test of level `α` of the i.i.d. null of `S` is a stopping time `τ` of the observations,
which are the coordinates of `ℕ → 𝓧`, with `P^ℕ (τ < ∞) ≤ α` for every `P ∈ S`
(`ProbabilityTheory.IsLevelStoppingTime`). This file defines the infimum of the expected numbers of
observations `𝔼[τ]` of these tests under the i.i.d. law of `Q`, and the infimum over the tests that
also read a variable independent of the observations and known at the start [EVR26, Note 60]. The
second infimum is defined with a variable uniform on `[0, 1]`, and it is a lower bound for the tests
that read any auxiliary variables with a probability law, whatever their space and the filtration
along which they are revealed (`ProbabilityTheory.IsLevelStoppingTime.minRandSampleSize_le`).

The definitions make sense for all `S` and `Q`: the infima are in `ℝ≥0∞`, over nonempty sets, since
the test that never stops has every level.

For a set `S` of probability measures and a probability measure `Q`, let `d` be the bipolar rate of
`Q` against `S`. Both infima are at least `log (1/α) / d` at every level `α`, and at most
`C + log (1/α) / d'` for every real `d' ∈ (0, d)`, with a constant `C` that depends on `d'` and not
on `α`. They are finite at the levels `α ≠ 0` if `d > 0`. If the generalized likelihood ratio
statistic is adapted, for instance for a countable `S`, the first infimum is at most the expected
number of observations of the generalized likelihood ratio test (`ProbabilityTheory.glrTime`).

A member of the effective null of `n` observations that is large compared with `Q^n` gives a lower
bound. If `Q^n` is at most `c • R` on a set `B` of samples, for such a member `R`, then a test of
level `α` stops by the time `n` with probability at most `c * α + Q^n Bᶜ`. The expected number of
observations is the sum over `n` of the probabilities that the test has not stopped by the time `n`,
so these bounds for all `n` give a lower bound on both infima.

E-variables that are known at finitely many times `N 0, …, N J`, the checkpoints, give other upper
bounds on the first infimum. A test may stop at the first checkpoint `N j` at which the e-variable
`X j` is at least `1 / α j`. If there is none, it may continue after the observation `N J` with a
nearly optimal test of the next observations, of a level proportional to `X J`. Until the last
checkpoint, only the probabilities `Q^ℕ (X j < 1 / α j)` matter
(`ProbabilityTheory.minSampleSize_sum_add_le`).

## Main definitions

* `ProbabilityTheory.minSampleSize Q S α`: the infimum of the expected numbers of observations of
  the sequential tests of level `α`.
* `ProbabilityTheory.minRandSampleSize Q S α`: the same infimum for the tests that also read a
  variable uniform on `[0, 1]`, independent of the observations and known at the start.

## Main statements

* `ProbabilityTheory.IsLevelStoppingTime.minSampleSize_le`,
  `ProbabilityTheory.le_minSampleSize_iff`,
  `ProbabilityTheory.exists_lintegral_le_minSampleSize_add`: the first infimum is a lower bound, is
  the largest one, and is almost attained.
* `ProbabilityTheory.IsLevelStoppingTime.minRandSampleSize_le`,
  `ProbabilityTheory.le_minRandSampleSize_iff`,
  `ProbabilityTheory.exists_lintegral_le_minRandSampleSize_add`: the same for the second infimum,
  which is a lower bound for the tests with any auxiliary variables.
* `ProbabilityTheory.minRandSampleSize_le_minSampleSize`: the second infimum is at most the first
  one.
* `ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_minRandSampleSize`,
  `ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_minSampleSize`: both are at least
  `log (1/α) / d`, for probability measures.
* `ProbabilityTheory.IsLevelStoppingTime.measure_le_natCast_le_mul_add_measure_compl`: if `Q^n` is
  at most `c • R` on a measurable set `B`, for a member `R` of the effective null of `n`
  observations, then a test of level `α` stops by the time `n` with probability at most
  `c * α + Q^n Bᶜ`, for probability measures.
* `ProbabilityTheory.tsum_one_sub_le_minRandSampleSize_of_restrict_le`: the lower bound on the
  second infimum that these bounds for all the times `n` give, for probability measures.
* `ProbabilityTheory.exists_forall_minSampleSize_le`, `ProbabilityTheory.minSampleSize_ne_top`,
  `ProbabilityTheory.minRandSampleSize_ne_top`: the upper bound and the finiteness, for probability
  measures and a positive bipolar rate.
* `ProbabilityTheory.minSampleSize_le_lintegral_glrTime`: the bound by the generalized likelihood
  ratio test, for `Q` of mass at most one, if the test statistic is adapted.
* `ProbabilityTheory.exists_isLevelStoppingTime_natCast_add`: for an e-variable `X` of the first `n`
  observations, some test of level `β` waits for `n` observations and then makes in expectation, up
  to an arbitrary `ε`, at most `minSampleSize Q S (β * X / 2)` further ones, for probability
  measures.
* `ProbabilityTheory.minSampleSize_sum_add_le`: the upper bound by e-variables at checkpoints, for
  probability measures.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderRate/Basic.lean`,
`EValuesResearch/Results/SecondOrderRate/Bounds.lean` and
`EValuesResearch/Results/SecondOrderRate/Transfer.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`. There the bound by e-variables at checkpoints is for the numeraires and for ordered
checkpoints, it assumes that the bipolar rate is positive and finite, and its last term is linear in
the logarithm of the numeraire.

The two bounds from domination are adapted from
`EValuesResearch/Results/SecondOrderRate/General.lean` in the same project at commit `5f516c4`,
where the member of the effective null is an average of products of laws of the null.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open MeasureTheory Set
open TauCeti.Probability (shift)
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S T : Set (Measure 𝓧)} {Q P : Measure 𝓧}
  {α β ε : ℝ≥0∞}

/-! ### The tests of the observations -/

/-- The smallest expected number of observations under the i.i.d. law of `Q` of a sequential test of
level `α` of the i.i.d. null of `S`: the infimum of `𝔼[τ]` over the stopping times `τ` of the
filtration of the past observations with `P^ℕ (τ < ∞) ≤ α` for every `P ∈ S`. -/
noncomputable def minSampleSize (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (τ : (ℕ → 𝓧) → WithTop ℕ) (_ : IsLevelStoppingTime τ Filtration.piLT (iidNull S) α),
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q

/-- The definition of the smallest expected number of observations, as an infimum. -/
lemma minSampleSize_def (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    minSampleSize Q S α =
      ⨅ (τ : (ℕ → 𝓧) → WithTop ℕ) (_ : IsLevelStoppingTime τ Filtration.piLT (iidNull S) α),
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  (rfl)

/-- Every sequential test of level `α` makes at least `minSampleSize Q S α` observations in
expectation. -/
theorem IsLevelStoppingTime.minSampleSize_le {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ Filtration.piLT (iidNull S) α) (Q : Measure 𝓧) :
    minSampleSize Q S α ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  iInf₂_le τ hτ

/-- The lower bounds of `minSampleSize Q S α` are the numbers of observations that every sequential
test of level `α` makes in expectation. -/
lemma le_minSampleSize_iff {c : ℝ≥0∞} :
    c ≤ minSampleSize Q S α ↔ ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime τ Filtration.piLT (iidNull S) α →
        c ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  le_iInf₂_iff

/-- For every `ε ≠ 0`, some sequential test of level `α` makes at most `minSampleSize Q S α + ε`
observations in expectation. -/
theorem exists_lintegral_le_minSampleSize_add (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞)
    (hε : ε ≠ 0) :
    ∃ τ : (ℕ → 𝓧) → WithTop ℕ, IsLevelStoppingTime τ Filtration.piLT (iidNull S) α ∧
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
        minSampleSize Q S α + ε := by
  by_cases h : minSampleSize Q S α = ∞
  · exact ⟨_, isLevelStoppingTime_top _ _ _, by simp [h]⟩
  by_contra! hc
  exact (ENNReal.lt_add_right h hε).not_ge (le_minSampleSize_iff.2 fun τ hτ ↦ (hc τ hτ).le)

/-- The smallest expected number of observations is antitone in the level. -/
@[gcongr]
lemma minSampleSize_anti (h : α ≤ β) : minSampleSize Q S β ≤ minSampleSize Q S α :=
  le_minSampleSize_iff.2 fun _ hτ ↦ (hτ.mono h).minSampleSize_le Q

/-- The smallest expected number of observations is monotone in the null. -/
@[gcongr]
lemma minSampleSize_mono_set (hST : S ⊆ T) : minSampleSize Q S α ≤ minSampleSize Q T α :=
  le_minSampleSize_iff.2 fun _ hτ ↦ (hτ.anti_set (iidNull_mono hST)).minSampleSize_le Q

/-- At a level at least one, a test may reject at once, without observations. -/
lemma minSampleSize_eq_zero_of_one_le (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (hα : 1 ≤ α) :
    minSampleSize Q S α = 0 := by
  simpa using (isLevelStoppingTime_zero Filtration.piLT fun μ hμ ↦
    (measure_univ_le_one_of_mem_iidNull S μ hμ).trans hα).minSampleSize_le Q

/-- For the empty null, a test may reject at once, without observations. -/
@[simp]
lemma minSampleSize_empty (Q : Measure 𝓧) (α : ℝ≥0∞) : minSampleSize Q ∅ α = 0 := by
  simpa using (isLevelStoppingTime_zero (S := iidNull ∅) (α := α) Filtration.piLT
    (by simp)).minSampleSize_le Q

/-- For a null that contains a probability measure and a level `α < 1`, a test makes at least one
observation, in expectation under a probability measure `Q`. -/
lemma one_le_minSampleSize [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hP : P ∈ S)
    (hα : α < 1) : 1 ≤ minSampleSize Q S α :=
  le_minSampleSize_iff.2 fun _ hτ ↦ one_le_lintegral_toENNReal <| .of_forall <|
    hτ.one_le Filtration.piLT_zero (infinitePi_mem_iidNull hP) (by simpa using hα)

/-! ### The tests with a variable independent of the observations -/

/-- The smallest expected number of observations under the i.i.d. law of `Q` of a sequential test of
level `α` of the i.i.d. null of `S` that also reads a variable `u` uniform on `[0, 1]`, independent
of the observations and known at the start: the infimum of `𝔼[τ]` over the stopping times `τ` of
`u` and of the past observations that are finite with probability at most `α` for every `P ∈ S`. -/
noncomputable def minRandSampleSize (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (τ : I × (ℕ → 𝓧) → WithTop ℕ)
    (_ : IsLevelStoppingTime τ ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod Filtration.piLT)
      (image2 Measure.prod {volume} (iidNull S)) α),
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂(volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ Q)

/-- The definition of the smallest expected number of observations of the tests that also read a
uniform variable, as an infimum. -/
lemma minRandSampleSize_def (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    minRandSampleSize Q S α = ⨅ (τ : I × (ℕ → 𝓧) → WithTop ℕ)
      (_ : IsLevelStoppingTime τ
        ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod Filtration.piLT)
        (image2 Measure.prod {volume} (iidNull S)) α),
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂(volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ Q) :=
  (rfl)

/-- The lower bounds of `minRandSampleSize Q S α` are the numbers of observations that every
sequential test of level `α` that also reads a uniform variable known at the start makes in
expectation. -/
lemma le_minRandSampleSize_iff {c : ℝ≥0∞} :
    c ≤ minRandSampleSize Q S α ↔ ∀ τ : I × (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime τ ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod Filtration.piLT)
        (image2 Measure.prod {volume} (iidNull S)) α →
      c ≤ ∫⁻ ω, ENat.toENNReal (τ ω)
        ∂(volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ Q) :=
  le_iInf₂_iff

/-- **Every sequential test with auxiliary variables makes at least `minRandSampleSize Q S α`
observations in expectation**: this holds for the tests of level `α` that read auxiliary variables
on any space, with any probability law `π`, revealed along any filtration `𝒢`. -/
theorem IsLevelStoppingTime.minRandSampleSize_le {𝓢 : Type*} {m𝓢 : MeasurableSpace 𝓢}
    {𝒢 : Filtration ℕ m𝓢} {π : Measure 𝓢} [IsProbabilityMeasure π] {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (𝒢.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S)) α)
    (Q : Measure 𝓧) : minRandSampleSize Q S α ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  have := isFiniteMeasure_of_mem_iidNull {Q} _ (infinitePi_mem_iidNull (mem_singleton Q))
  obtain ⟨τ', hτ', hττ'⟩ := hτ.exists_unitInterval fun μ hμ ↦
    have := isFiniteMeasure_of_mem_iidNull S μ hμ
    inferInstance
  have hident : IdentDistrib τ' τ (volume.prod (Measure.infinitePi fun _ : ℕ ↦ Q))
      (π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)) :=
    ⟨hτ'.isStoppingTime.measurable'.aemeasurable, hτ.isStoppingTime.measurable'.aemeasurable,
      hττ' _⟩
  exact (le_minRandSampleSize_iff.1 le_rfl τ' hτ').trans_eq
    (hident.comp (u := fun t : WithTop ℕ ↦ ENat.toENNReal t) .of_discrete).lintegral_eq

/-- For every `ε ≠ 0`, some sequential test of level `α` that also reads a uniform variable known at
the start makes at most `minRandSampleSize Q S α + ε` observations in expectation. -/
theorem exists_lintegral_le_minRandSampleSize_add (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞)
    (hε : ε ≠ 0) :
    ∃ τ : I × (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime τ ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod Filtration.piLT)
        (image2 Measure.prod {volume} (iidNull S)) α ∧
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂(volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≤
        minRandSampleSize Q S α + ε := by
  by_cases h : minRandSampleSize Q S α = ∞
  · exact ⟨_, isLevelStoppingTime_top _ _ _, by simp [h]⟩
  by_contra! hc
  exact (ENNReal.lt_add_right h hε).not_ge (le_minRandSampleSize_iff.2 fun τ hτ ↦ (hc τ hτ).le)

/-- The smallest expected number of observations of the tests that also read a uniform variable is
antitone in the level. -/
@[gcongr]
lemma minRandSampleSize_anti (h : α ≤ β) : minRandSampleSize Q S β ≤ minRandSampleSize Q S α :=
  le_minRandSampleSize_iff.2 fun τ hτ ↦ le_minRandSampleSize_iff.1 le_rfl τ (hτ.mono h)

/-- The smallest expected number of observations of the tests that also read a uniform variable is
monotone in the null. -/
@[gcongr]
lemma minRandSampleSize_mono_set (hST : S ⊆ T) :
    minRandSampleSize Q S α ≤ minRandSampleSize Q T α :=
  le_minRandSampleSize_iff.2 fun τ hτ ↦ le_minRandSampleSize_iff.1 le_rfl τ
    (hτ.anti_set (image2_subset_left (iidNull_mono hST)))

/-- **A variable independent of the observations can only decrease the smallest expected number of
observations.** -/
theorem minRandSampleSize_le_minSampleSize (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    minRandSampleSize Q S α ≤ minSampleSize Q S α := by
  have := isFiniteMeasure_of_mem_iidNull {Q} _ (infinitePi_mem_iidNull (mem_singleton Q))
  refine le_minSampleSize_iff.2 fun τ hτ ↦
    (le_minRandSampleSize_iff.1 le_rfl _ (hτ.comp_snd (S₀ := {volume}) (by simp)
      (fun μ hμ ↦ ?_) ⊤)).trans_eq ?_
  · have := isFiniteMeasure_of_mem_iidNull S μ hμ
    infer_instance
  · exact lintegral_toENNReal_comp_snd _ hτ.isStoppingTime.measurable'

/-- At a level at least one, a test that also reads a uniform variable may reject at once, without
observations. -/
lemma minRandSampleSize_eq_zero_of_one_le (Q : Measure 𝓧) (S : Set (Measure 𝓧))
    (hα : 1 ≤ α) : minRandSampleSize Q S α = 0 :=
  nonpos_iff_eq_zero.1 <| (minRandSampleSize_le_minSampleSize Q S α).trans_eq
    (minSampleSize_eq_zero_of_one_le Q S hα)

/-- For the empty null, a test that also reads a uniform variable may reject at once, without
observations. -/
@[simp]
lemma minRandSampleSize_empty (Q : Measure 𝓧) (α : ℝ≥0∞) : minRandSampleSize Q ∅ α = 0 :=
  nonpos_iff_eq_zero.1 <|
    (minRandSampleSize_le_minSampleSize Q ∅ α).trans_eq (minSampleSize_empty Q α)

/-! ### Lower and upper bounds -/

/-- **The lower bound at the bipolar rate**, for the tests that also read a uniform variable: they
make at least `log (1/α) / d` observations in expectation, where `d` is the bipolar rate of the
probability measure `Q` against the set `S` of probability measures. The left side is in `ℝ≥0∞`,
with `log (1/α)` replaced by `0` for `α ≥ 1`. -/
theorem toENNReal_log_inv_div_bipolarRate_le_minRandSampleSize (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P) (α : ℝ≥0∞) :
    (ENNReal.log α⁻¹).toENNReal / (bipolarRate Q S).toENNReal ≤ minRandSampleSize Q S α :=
  le_minRandSampleSize_iff.2 fun _ hτ ↦
    toENNReal_log_inv_div_bipolarRate_le_lintegral_prod Q hS hτ

/-- **The lower bound at the bipolar rate** [DS26, Corollary 3.4]: a sequential test of level `α`
makes at least `log (1/α) / d` observations in expectation, where `d` is the bipolar rate of the
probability measure `Q` against the set `S` of probability measures. The left side is in `ℝ≥0∞`,
with `log (1/α)` replaced by `0` for `α ≥ 1`. -/
theorem toENNReal_log_inv_div_bipolarRate_le_minSampleSize (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P) (α : ℝ≥0∞) :
    (ENNReal.log α⁻¹).toENNReal / (bipolarRate Q S).toENNReal ≤ minSampleSize Q S α :=
  (toENNReal_log_inv_div_bipolarRate_le_minRandSampleSize Q hS α).trans
    (minRandSampleSize_le_minSampleSize Q S α)

/-- **Domination bounds the probability that a sequential test has stopped.** Let `τ` be a
sequential test of level `α` of the i.i.d. null of a set `S` of probability measures, that reads
auxiliary variables with a probability law `π`, independent of the observations and revealed along a
filtration `𝒢`. Let `Q` be a probability measure, `R` a member of the effective null of `n`
observations, and `B` a measurable set of samples on which `Q^n` is at most `c • R`. Under `π` and
the i.i.d. law of `Q`, the test stops by the time `n` with probability at most
`c * α + Q^n Bᶜ`. -/
theorem IsLevelStoppingTime.measure_le_natCast_le_mul_add_measure_compl {𝓢 : Type*}
    {m𝓢 : MeasurableSpace 𝓢} [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {𝒢 : Filtration ℕ m𝓢} {π : Measure 𝓢} [IsProbabilityMeasure π]
    {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (𝒢.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S)) α)
    {n : ℕ} {B : Set (Fin n → 𝓧)} (hB : MeasurableSet B) {R : Measure (Fin n → 𝓧)}
    (hR : R ∈ effectiveSet (sampleNull S n)) {c : ℝ≥0∞}
    (h : (Measure.pi fun _ ↦ Q).restrict B ≤ c • R) :
    π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) {ω | τ ω ≤ n} ≤
      c * α + Measure.pi (fun _ ↦ Q) Bᶜ := by
  obtain ⟨φ, hφ, -, hφμ⟩ := hτ.exists_isTest hS n
  rw [← hφμ fun _ ↦ Q, ← lintegral_add_compl _ hB]
  refine add_le_add ?_ ((lintegral_mono hφ.le_one).trans_eq (by simp))
  calc ∫⁻ x in B, φ x ∂Measure.pi (fun _ ↦ Q)
  _ ≤ ∫⁻ x, φ x ∂c • R := lintegral_mono' h le_rfl
  _ = c * ∫⁻ x, φ x ∂R := lintegral_smul_measure _ _
  _ ≤ c * α := by gcongr; exact (isTest_effectiveSet_iff.2 hφ).lintegral_le R hR

/-- **Domination bounds the smallest expected number of observations from below**, also for the
tests that read a uniform variable known at the start. Let `S` be a set of probability measures and
`Q` a probability measure. For every `n`, let `R n` be a member of the effective null of `n`
observations and `B n` a measurable set of samples on which `Q^n` is at most `c n • R n`. Then the
expected number of observations of a test of level `α` is at least the sum over the times `n` of
`1 - (c n * α + Q^n (B n)ᶜ)`, where the negative terms are replaced by `0`. -/
theorem tsum_one_sub_le_minRandSampleSize_of_restrict_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (α : ℝ≥0∞) {B : ∀ n, Set (Fin n → 𝓧)}
    (hB : ∀ n, MeasurableSet (B n)) {R : ∀ n, Measure (Fin n → 𝓧)}
    (hR : ∀ n, R n ∈ effectiveSet (sampleNull S n)) {c : ℕ → ℝ≥0∞}
    (h : ∀ n, (Measure.pi fun _ ↦ Q).restrict (B n) ≤ c n • R n) :
    ∑' n, (1 - (c n * α + Measure.pi (fun _ ↦ Q) (B n)ᶜ)) ≤ minRandSampleSize Q S α := by
  refine le_minRandSampleSize_iff.2 fun τ hτ ↦ ?_
  rw [lintegral_toENNReal_eq_tsum_measure_lt hτ.isStoppingTime.measurable'.aemeasurable]
  refine tsum_le_tsum fun n ↦ tsub_le_iff_right.2 ?_
  set μ := (volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ Q)
  calc 1
  _ = μ univ := measure_univ.symm
  _ ≤ μ {ω | (n : WithTop ℕ) < τ ω} + μ {ω | τ ω ≤ n} :=
    (measure_mono fun ω _ ↦ lt_or_ge (n : WithTop ℕ) (τ ω)).trans (measure_union_le _ _)
  _ ≤ _ := by
    gcongr
    exact hτ.measure_le_natCast_le_mul_add_measure_compl hS (hB n) (hR n) (h n)

/-- **The upper bound at every rate below the bipolar rate.** For a real `d' > 0` below the bipolar
rate of the probability measure `Q` against the set `S` of probability measures, the smallest
expected number of observations is at most `C + log (1/α) / d'` at every level `α`, with a finite
`C` that does not depend on `α`. The term `log (1/α)` is replaced by `0` for `α ≥ 1`. -/
theorem exists_forall_minSampleSize_le (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    [IsProbabilityMeasure Q] {d' : ℝ} (hd' : 0 < d') (hd'd : (d' : EReal) < bipolarRate Q S) :
    ∃ C : ℝ≥0, ∀ α,
      minSampleSize Q S α ≤ C + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal d'⁻¹ := by
  obtain ⟨C, τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_forall_lintegral_le_add Q hS hd' hd'd
  refine ⟨C, fun α ↦ ?_⟩
  rcases le_or_gt 1 α with hα1 | hα1
  · simp [minSampleSize_eq_zero_of_one_le Q S hα1]
  rcases eq_or_ne α 0 with rfl | hα0
  · simp [ENNReal.top_mul, hd']
  exact ((hτ α).minSampleSize_le Q).trans (hτQ α hα0.bot_lt hα1)

/-- For a positive bipolar rate of the probability measure `Q` against the set `S` of probability
measures, some sequential test of level `α ≠ 0` has a finite expected number of observations. -/
theorem minSampleSize_ne_top (hS : ∀ P ∈ S, IsProbabilityMeasure P) [IsProbabilityMeasure Q]
    (hd : 0 < bipolarRate Q S) (hα : α ≠ 0) : minSampleSize Q S α ≠ ∞ := by
  obtain ⟨d', hd', hd'd⟩ := EReal.lt_iff_exists_real_btwn.1 hd
  obtain ⟨C, hC⟩ := exists_forall_minSampleSize_le hS (by exact_mod_cast hd') hd'd
  refine ne_top_of_le_ne_top ?_ (hC α)
  have : (ENNReal.log α⁻¹).toENNReal ≠ ∞ := by simpa using hα
  finiteness

/-- For a positive bipolar rate of the probability measure `Q` against the set `S` of probability
measures, some sequential test of level `α ≠ 0` that also reads a uniform variable has a finite
expected number of observations. -/
theorem minRandSampleSize_ne_top (hS : ∀ P ∈ S, IsProbabilityMeasure P) [IsProbabilityMeasure Q]
    (hd : 0 < bipolarRate Q S) (hα : α ≠ 0) : minRandSampleSize Q S α ≠ ∞ :=
  ne_top_of_le_ne_top (minSampleSize_ne_top hS hd hα) (minRandSampleSize_le_minSampleSize Q S α)

/-- **The generalized likelihood ratio test** of level `α` makes at least `minSampleSize Q S α`
observations in expectation, for `Q` of mass at most one and every set `S` of measures, if its
statistic is adapted. -/
theorem minSampleSize_le_lintegral_glrTime (hQ : Q univ ≤ 1)
    (hG : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S)) (α : ℝ≥0∞) :
    minSampleSize Q S α ≤
      ∫⁻ ω, ENat.toENNReal (glrTime Q S α ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  (isLevelStoppingTime_glrTime hQ hG α).minSampleSize_le Q

/-! ### Tests that look at e-variables at checkpoints -/

/-- Rounding the level `α` down to the inverse of an integer, or to `0`, costs at most a factor `2`
on the level. -/
private lemma minSampleSize_inv_ceil_inv_le (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    minSampleSize Q S (⌈α⁻¹⌉ₑ : ℝ≥0∞)⁻¹ ≤ minSampleSize Q S (α / 2) := by
  rcases le_or_gt 1 α with hα | hα
  · have h : ⌈α⁻¹⌉ₑ ≤ 1 := ENat.ceil_le.2 (by simpa using hα)
    rw [minSampleSize_eq_zero_of_one_le Q S (ENNReal.one_le_inv.2 (by exact_mod_cast h))]
    exact zero_le
  · refine minSampleSize_anti ?_
    rw [ENNReal.le_inv_iff_le_inv, ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv, two_mul]
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    · exact (ENat.ceil_lt_add_one (by simpa using hα0)).le.trans
        (by gcongr; exact ENNReal.one_le_inv.2 hα.le)

/-- **Continuing a test after `n` observations.** Let `S` be a set of probability measures, `Q` a
probability measure and `X` an e-variable of the i.i.d. null of `S` which is a function of the first
`n` observations. For every level `β` and every `ε ≠ 0`, some sequential test of level `β` waits for
`n` observations, and then makes `τ` further ones, with an expectation under the i.i.d. law of `Q`
of at most `minSampleSize Q S (β * X / 2) + ε` given the first `n` observations: this bound holds
for the integrals over the events `A` of the first `n` observations. -/
theorem exists_isLevelStoppingTime_natCast_add (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] {n : ℕ} {X : (ℕ → 𝓧) → ℝ≥0∞}
    (hX : IsEVar X (iidNull S)) (hXn : Measurable[Filtration.piLT n] X) (β : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime (fun ω ↦ n + τ ω) Filtration.piLT (iidNull S) β ∧
      ∀ A, MeasurableSet[Filtration.piLT n] A →
        ∫⁻ ω in A, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ∫⁻ ω in A, (minSampleSize Q S (β * X ω / 2) + ε) ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
  -- nearly optimal tests of the levels `1 / z`, for `z : ℕ∞`
  choose κ hκ hκQ using fun z : ℕ∞ ↦ exists_lintegral_le_minSampleSize_add Q S (z : ℝ≥0∞)⁻¹ hε
  have hκm : Measurable fun p : ℕ∞ × (ℕ → 𝓧) ↦ κ p.1 p.2 :=
    measurable_from_prod_countable_right fun z ↦ (hκ z).isStoppingTime.measurable'
  -- after `n` observations, use the one with the largest of these levels that is at most `β * X ω`
  have hceil : Measurable (ENat.ceil : ℝ≥0∞ → ℕ∞) := measurable_to_countable' fun z ↦
    (ordConnected_singleton.preimage_mono ENat.ceil_mono).measurableSet
  have hZ : Measurable[Filtration.piLT n] fun ω ↦ ⌈(β * X ω)⁻¹⌉ₑ :=
    hceil.comp (hXn.const_mul β).inv
  refine ⟨fun ω ↦ κ ⌈(β * X ω)⁻¹⌉ₑ ((shift 𝓧)^[n] ω),
    isLevelStoppingTime_natCast_add_shift_iterate_piLT hS hZ hκ fun P hP ↦ ?_, fun A hA ↦ ?_⟩
  · calc ∫⁻ ω, (⌈(β * X ω)⁻¹⌉ₑ : ℝ≥0∞)⁻¹ ∂P
    _ ≤ ∫⁻ ω, β * X ω ∂P :=
      lintegral_mono fun ω ↦ ENNReal.inv_le_iff_inv_le.1 ENat.le_ceil_self
    _ = β * ∫⁻ ω, X ω ∂P := lintegral_const_mul _ hX.measurable
    _ ≤ β := mul_le_of_le_one_right' (hX.lintegral_le_one hP)
  · rw [TauCeti.Probability.shift_iterate_eq_reindex,
      setLIntegral_prodMk_comp_add_right_infinitePi (fun _ : ℕ ↦ Q) hA hZ
        (f := fun p ↦ ENat.toENNReal (κ p.1 p.2)) (Measurable.of_discrete.comp hκm)]
    exact lintegral_mono fun ω ↦
      (hκQ _).trans (add_le_add_left (minSampleSize_inv_ceil_inv_le Q S _) ε)

/-- **The upper bound by e-variables at checkpoints** [EVR26, Note 60, proof of Theorem 1 (B)]. Let
`S` be a set of probability measures and `Q` a probability measure. For every `j ≤ J`, let `X j` be
an e-variable of the i.i.d. null of `S` which is a function of the first `N j` observations. For all
levels `α j` and `β`, the smallest expected number of observations at the level `∑ j ≤ J, α j + β`
is at most `N 0`, plus the sum over `j < J` of `N (j + 1) - N j` times the probability of
`X j < (α j)⁻¹`, plus the integral of `minSampleSize Q S (β * X J / 2)` over the event
`X J < (α J)⁻¹`. The probabilities and the integral are for i.i.d. observations of law `Q`. The
checkpoints `N j` need not be ordered, and `N (j + 1) - N j` is `0` if `N (j + 1) ≤ N j`. -/
theorem minSampleSize_sum_add_le (hS : ∀ P ∈ S, IsProbabilityMeasure P) [IsProbabilityMeasure Q]
    {J : ℕ} {N : ℕ → ℕ} {X : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hX : ∀ j ≤ J, IsEVar (X j) (iidNull S))
    (hXN : ∀ j ≤ J, Measurable[Filtration.piLT (N j)] (X j)) (α : ℕ → ℝ≥0∞) (β : ℝ≥0∞) :
    minSampleSize Q S (∑ j ∈ Finset.range (J + 1), α j + β) ≤
      N 0 + ∑ j ∈ Finset.range J, ((N (j + 1) - N j : ℕ) : ℝ≥0∞) *
        Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | X j ω < (α j)⁻¹} +
      ∫⁻ ω in {ω | X J ω < (α J)⁻¹}, minSampleSize Q S (β * X J ω / 2)
        ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- the test that stops at the first checkpoint `N j` with `(α j)⁻¹ ≤ X j`, and otherwise continues
  -- after the last checkpoint with a test whose level depends on `X J`
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_natCast_add hS Q (hX J le_rfl)
    (hXN J le_rfl) β (ε := ε) (by exact_mod_cast hε.ne')
  have hσ := IsLevelStoppingTime.iInf fun j : Finset.range (J + 1) ↦
    (hX j (Finset.mem_range_succ_iff.1 j.property)).isLevelStoppingTime_ite
      (hXN j (Finset.mem_range_succ_iff.1 j.property)) (α j)
  have hT := (hσ.min hτ).minSampleSize_le Q
  rw [Finset.tsum_subtype (Finset.range (J + 1)) α] at hT
  refine (hT.trans <| lintegral_toENNReal_le_add_sum_mul_measure_compl_add (N := N) (J := J)
    (E := fun j ↦ {ω | (α j)⁻¹ ≤ X j ω}) (g := fun ω ↦ ENat.toENNReal (τ ω))
    (fun j hj ω hω ↦ ?_) fun ω _ ↦ ?_).trans ?_
  · rw [mem_ofPred_eq] at hω
    refine (min_le_left _ _).trans ((iInf_le _ ⟨j, Finset.mem_range_succ_iff.2 hj⟩).trans ?_)
    simp [hω]
  · rw [← ENat.toENNReal_withTop_natCast, ← ENat.toENNReal_withTop_add]
    exact ENat.toENNReal_le.2 (min_le_right _ _)
  simp only [compl_ofPred, not_le]
  rw [add_assoc _ _ (ε : ℝ≥0∞)]
  gcongr
  refine (hτQ _ (measurableSet_lt (hXN J le_rfl) measurable_const)).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  gcongr
  exact mul_le_of_le_one_right' prob_le_one

end ProbabilityTheory
