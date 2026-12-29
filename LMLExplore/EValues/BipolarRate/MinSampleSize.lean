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
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.BipolarRate.SequentialTest
import LMLExplore.EValues.EDetector.Seeded.LowerBound
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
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
on `α`. They are finite at the levels `α ≠ 0` if `d > 0`. The first infimum is at most the expected
number of observations of the generalized likelihood ratio test (`ProbabilityTheory.glrTime`).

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
  which is a lower bound for the tests with any auxiliary variables, for a null of probability
  measures.
* `ProbabilityTheory.minRandSampleSize_le_minSampleSize`: the second infimum is at most the first
  one, for a probability measure `Q`.
* `ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_minRandSampleSize`,
  `ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_minSampleSize`: both are at least
  `log (1/α) / d`, for probability measures.
* `ProbabilityTheory.exists_forall_minSampleSize_le`, `ProbabilityTheory.minSampleSize_ne_top`,
  `ProbabilityTheory.minRandSampleSize_ne_top`: the upper bound and the finiteness, for probability
  measures and a positive bipolar rate.
* `ProbabilityTheory.minSampleSize_le_lintegral_glrTime`: the bound by the generalized likelihood
  ratio test, for `Q` of mass at most one and σ-finite null measures, if the test statistic is
  adapted.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderRate/Basic.lean` and
`EValuesResearch/Results/SecondOrderRate/Transfer.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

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
observations in expectation**: for a null `S` of probability measures and a probability measure `Q`,
this holds for the tests of level `α` that read auxiliary variables on any space, with any
probability law `π`, revealed along any filtration `𝒢`. -/
theorem IsLevelStoppingTime.minRandSampleSize_le {𝓢 : Type*} {m𝓢 : MeasurableSpace 𝓢}
    {𝒢 : Filtration ℕ m𝓢} {π : Measure 𝓢} [IsProbabilityMeasure π] {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hτ : IsLevelStoppingTime τ (𝒢.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S)) α)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    minRandSampleSize Q S α ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  obtain ⟨τ', hτ', hττ'⟩ := hτ.exists_unitInterval fun μ hμ ↦
    have := isProbabilityMeasure_of_mem_iidNull hS μ hμ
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
observations**, under a probability measure `Q`. -/
theorem minRandSampleSize_le_minSampleSize (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (S : Set (Measure 𝓧)) (α : ℝ≥0∞) : minRandSampleSize Q S α ≤ minSampleSize Q S α := by
  refine le_minSampleSize_iff.2 fun τ hτ ↦
    (le_minRandSampleSize_iff.1 le_rfl _ (hτ.comp_snd (S₀ := {volume}) (by simp)
      (fun μ hμ ↦ ?_) ⊤)).trans_eq ?_
  · have : IsFiniteMeasure μ :=
      ⟨(measure_univ_le_one_of_mem_iidNull S μ hμ).trans_lt ENNReal.one_lt_top⟩
    infer_instance
  · exact measurePreserving_snd.lintegral_comp (f := fun ω ↦ ENat.toENNReal (τ ω))
      (Measurable.of_discrete.comp hτ.isStoppingTime.measurable')

/-- At a level at least one, a test that also reads a uniform variable may reject at once, without
observations. -/
lemma minRandSampleSize_eq_zero_of_one_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (S : Set (Measure 𝓧)) (hα : 1 ≤ α) : minRandSampleSize Q S α = 0 :=
  nonpos_iff_eq_zero.1 <| (minRandSampleSize_le_minSampleSize Q S α).trans_eq
    (minSampleSize_eq_zero_of_one_le Q S hα)

/-- For the empty null, a test that also reads a uniform variable may reject at once, without
observations. -/
@[simp]
lemma minRandSampleSize_empty (Q : Measure 𝓧) [IsProbabilityMeasure Q] (α : ℝ≥0∞) :
    minRandSampleSize Q ∅ α = 0 :=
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

/-- **The upper bound at every rate below the bipolar rate.** For a real `d' > 0` below the bipolar
rate of the probability measure `Q` against the set `S` of probability measures, the smallest
expected number of observations is at most `C + log (1/α) / d'` at every level `α`, with a finite
`C` that does not depend on `α`. The term `log (1/α)` is replaced by `0` for `α ≥ 1`. -/
theorem exists_forall_minSampleSize_le (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    [IsProbabilityMeasure Q] {d' : ℝ} (hd' : 0 < d') (hd'd : (d' : EReal) < bipolarRate Q S) :
    ∃ C : ℝ≥0, ∀ α,
      minSampleSize Q S α ≤ C + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal d'⁻¹ := by
  obtain ⟨m, hm, v, hv, ⟨C, hvC⟩, hvP, hmv⟩ := exists_bounded_bet Q hd'd
  set a := ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have ha : 0 < a := (mul_pos hm0 hd').trans hmv
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_forall_lintegral_le hS hm hv
    (fun x ↦ (le_abs_self _).trans (hvC x)) fun P hP ↦ hvP P hP (hS P hP)
  refine ⟨(m * C / a).toNNReal, fun α ↦ ?_⟩
  rcases le_or_gt 1 α with hα1 | hα1
  · simp [minSampleSize_eq_zero_of_one_le Q S hα1]
  rcases eq_or_ne α 0 with rfl | hα0
  · simp [ENNReal.top_mul, hd']
  refine ((hτ α).minSampleSize_le Q).trans ((hτQ α hα0.bot_lt hα1 Q ha).trans ?_)
  gcongr
  · exact le_rfl
  · rw [inv_eq_one_div, div_le_div_iff₀ ha hd', one_mul]
    exact hmv.le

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
observations in expectation, for `Q` of mass at most one and a set `S` of σ-finite measures, if its
statistic is adapted. -/
theorem minSampleSize_le_lintegral_glrTime (hQ : Q univ ≤ 1) (hS : ∀ P ∈ S, SigmaFinite P)
    (hG : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S)) (α : ℝ≥0∞) :
    minSampleSize Q S α ≤
      ∫⁻ ω, ENat.toENNReal (glrTime Q S α ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  (isLevelStoppingTime_glrTime hQ hS hG α).minSampleSize_le Q

end ProbabilityTheory
