/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.Probability.Process.WordProb
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Probability.Process.StoppingTimeRate
import Mathlib.Analysis.Asymptotics.ExpGrowth

/-!
# Stopping times of tests of a null of laws of sequences

The observations are the letters of a sequence in a countable set `A`, the null `N` is a set of laws
of sequences and the alternative is a law `Q` of sequences. The alternative and the laws of the null
can be Markov laws, for instance, with several classes: then the evidence grows at a random rate.

Let `L` be a random rate such that, for `Q`-almost every sequence, the likelihood ratio of `Q`
against some law `P` of the null grows at most at the rate `L`:
`limsup (1/n) log (wordProb Q n / wordProb P n) ≤ L`. The law `P` can depend on the sequence, if it
stays in a countable part of the null. Then the tests of level `α` of the null stop after at least
about `log (1/α) / L` letters under `Q`, almost surely and in expectation [EVR26, Note 62].

A mixture of the countably many laws of the null, with positive weights, reduces the proof to one
law `P`: the weights are constants, which do not change the rates, and a test of level `α` for the
null has level `α` for the mixture. For one law, the change of measure at a stopping time `τ` gives
`𝔼_Q[(wordProb P τ / wordProb Q τ) 𝟙{τ < ∞}] ≤ P(τ < ∞) ≤ α`, and the bounds are those of
`LMLExplore/Probability/Process/StoppingTimeRate.lean`.

## Main statements

* `ProbabilityTheory.ae_inv_toENNReal_le_liminf_div_log_of_isLevelStoppingTime`: tests `τ k` of
  levels `α k` with `∑ k, α k ^ ε < ∞` for all `ε > 0` have
  `1 / L ≤ liminf_k τ k / log (1 / α k)` almost surely under `Q`.
* `ProbabilityTheory.lintegral_inv_toENNReal_le_liminf_lintegral_div_log_of_isLevelStoppingTime`:
  tests `τ α` of level `α` have `𝔼_Q[1 / L] ≤ liminf_{α → 0} 𝔼_Q[τ α] / log (1/α)`.

## Implementation notes

The results are adapted from `EValuesResearch/Results/DependentNulls/Lemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the law of the null is chosen among
finitely many.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

/-- A mixture `P` of countably many laws of a null `N`: the events of probability at most `α` under
all the laws of `N` have probability at most `α` under `P`, which is at least a positive multiple of
each of the laws. -/
private lemma exists_mixture {Ω : Type*} {mΩ : MeasurableSpace Ω} {N S : Set (Measure Ω)}
    (hS : S.Countable) (hne : S.Nonempty) (hSN : S ⊆ N) :
    ∃ P : Measure Ω, (∀ (s : Set Ω) (α : ℝ≥0∞), MeasurableSet s →
      (∀ P' ∈ N, P' s ≤ α) → P s ≤ α) ∧
      ∀ P' ∈ S, ∃ w : ℝ≥0∞, w ≠ 0 ∧ w ≠ ∞ ∧ w • P' ≤ P := by
  obtain ⟨p, rfl⟩ := hS.exists_eq_range hne
  refine ⟨Measure.sum fun j ↦ (2⁻¹ : ℝ≥0∞) ^ (j + 1) • p j, fun s α hs h ↦ ?_, ?_⟩
  · rw [Measure.sum_apply _ hs]
    calc ∑' j, ((2⁻¹ : ℝ≥0∞) ^ (j + 1) • p j) s
    _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * α :=
      tsum_le_tsum fun j ↦ by
        rw [smul_apply, smul_eq_mul]
        gcongr
        exact h _ (hSN ⟨j, rfl⟩)
    _ = α := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two_add_one, one_mul]
  · rintro _ ⟨j, rfl⟩
    exact ⟨2⁻¹ ^ (j + 1), by simp, by simp,
      Measure.le_sum (fun j ↦ (2⁻¹ : ℝ≥0∞) ^ (j + 1) • p j) j⟩

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {N S : Set (Measure (ℕ → A))} {Q : Measure (ℕ → A)} {L : (ℕ → A) → EReal}

/-- The mean under `Q` of the inverse of the ratio `Q / P` of the probabilities of the letters
observed at a stopping time is at most the probability under `P` that the time is finite. -/
private lemma setLIntegral_inv_stoppedValue_wordProb_div_le (P Q : Measure (ℕ → A))
    [IsFiniteMeasure Q] {τ : (ℕ → A) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ A)) τ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, (stoppedValue (fun n ω ↦ wordProb Q n ω / wordProb P n ω) τ ω)⁻¹ ∂Q ≤
      P {ω | τ ω ≠ ⊤} := by
  have h := setLIntegral_mul_stoppedValue_wordProb_div_le P Q hτ (f := fun _ ↦ 1) measurable_const
  simp only [one_mul, setLIntegral_one] at h
  refine le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_)) h
  filter_upwards [ae_forall_wordProb_ne_zero Q] with ω hω
  exact (ENNReal.inv_div (.inr (wordProb_ne_top Q _ ω)) (.inr (hω _))).le

omit [Countable A] [MeasurableSingletonClass A] in
/-- If the ratio `Q / P` of the probabilities of the first letters grows at most at the rate
`L ≠ ⊤` along a sequence whose first letters have a positive probability under `Q`, it is finite. -/
private lemma wordProb_div_ne_top (P : Measure (ℕ → A)) [IsFiniteMeasure Q] {ω : ℕ → A} {l : EReal}
    (hω : ∀ n, wordProb Q n ω ≠ 0) (hl : l ≠ ⊤)
    (h : limsup (fun n : ℕ ↦ ENNReal.log (wordProb Q n ω / wordProb P n ω) / (n : EReal)) atTop ≤ l)
    (n : ℕ) : wordProb Q n ω / wordProb P n ω ≠ ∞ := by
  intro hn
  have hPn : wordProb P n ω = 0 := by
    by_contra h0
    exact ENNReal.div_ne_top (wordProb_ne_top Q n ω) h0 hn
  refine hl (top_le_iff.1 (le_trans (le_of_eq (Eq.symm ?_)) h))
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 0] with m hm hm0
  have hPm : wordProb P m ω = 0 := le_antisymm ((antitone_wordProb P ω hm).trans_eq hPn) zero_le
  rw [hPm, ENNReal.div_zero (hω m),
    ENNReal.log_top, EReal.top_div_of_pos_ne_top (by exact_mod_cast hm0) (EReal.natCast_ne_top m)]

/-- The reduction to one law `P`, a mixture of laws of the null. -/
private lemma exists_law [IsFiniteMeasure Q] (hS : S.Countable) (hSN : S ⊆ N)
    (hL : ∀ᵐ ω ∂Q, ∃ P ∈ S, limsup (fun n : ℕ ↦
      ENNReal.log (wordProb Q n ω / wordProb P n ω) / (n : EReal)) atTop ≤ L ω) :
    ∃ P : Measure (ℕ → A),
      (∀ (τ : (ℕ → A) → WithTop ℕ) (α : ℝ≥0∞), IsLevelStoppingTime τ Filtration.piLT N α →
        ∫⁻ ω in {ω | τ ω ≠ ⊤},
          (stoppedValue (fun n ω ↦ wordProb Q n ω / wordProb P n ω) τ ω)⁻¹ ∂Q ≤ 1 * α) ∧
      (∀ᵐ ω ∂Q, limsup (fun n : ℕ ↦
        ENNReal.log (wordProb Q n ω / wordProb P n ω) / (n : EReal)) atTop ≤ L ω) ∧
      ∀ᵐ ω ∂Q, L ω ≠ ⊤ → ∀ n, wordProb Q n ω / wordProb P n ω ≠ ∞ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : Q = 0 := by simpa using hL
    exact ⟨0, by simp, by simp, by simp⟩
  obtain ⟨P, hPN, hPS⟩ := exists_mixture hS hne hSN
  have hPL : ∀ᵐ ω ∂Q, limsup (fun n : ℕ ↦
      ENNReal.log (wordProb Q n ω / wordProb P n ω) / (n : EReal)) atTop ≤ L ω := by
    filter_upwards [hL] with ω ⟨P', hP', hω⟩
    obtain ⟨w, hw0, hwt, hw⟩ := hPS P' hP'
    refine le_trans ?_ hω
    refine ExpGrowth.expGrowthSup_le_of_eventually_le (ENNReal.inv_ne_top.2 hw0)
      (.of_forall fun n ↦ ?_)
    calc wordProb Q n ω / wordProb P n ω
    _ ≤ wordProb Q n ω / (w * wordProb P' n ω) := by
      gcongr
      simpa [wordProb_def] using hw {η | ∀ i < n, η i = ω i}
    _ = w⁻¹ * (wordProb Q n ω / wordProb P' n ω) := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (.inl hw0) (.inl hwt), mul_left_comm, div_eq_mul_inv]
  refine ⟨P, fun τ α hτ ↦ ?_, hPL, ?_⟩
  · rw [one_mul]
    refine (setLIntegral_inv_stoppedValue_wordProb_div_le P Q hτ.isStoppingTime).trans ?_
    refine hPN _ α ((measurableSet_singleton ⊤).compl.preimage hτ.isStoppingTime.measurable')
      fun P' hP' ↦ ?_
    simpa only [lt_top_iff_ne_top] using hτ.measure_lt_top_le P' hP'
  · filter_upwards [hPL, ae_forall_wordProb_ne_zero Q] with ω h1 h2 hω
    exact wordProb_div_ne_top P h2 hω h1

variable [IsFiniteMeasure Q]

/-- **Tests of a null of laws of sequences stop late, almost surely.** Let `S` be a countable part
of a null `N`, and `L` a random rate, not necessarily measurable, such that for `Q`-almost every
sequence the likelihood ratio of `Q` against some law of `S`, which can depend on the sequence,
grows at most at the rate `L`. Let `τ k` be sequential tests of `N` of levels `α k > 0` with
`∑ k, α k ^ ε < ∞` for every `ε > 0`, for instance `exp (-k)`. Then
`1 / L ≤ liminf_k τ k / log (1 / α k)` almost surely under `Q`. -/
theorem ae_inv_toENNReal_le_liminf_div_log_of_isLevelStoppingTime (hS : S.Countable) (hSN : S ⊆ N)
    (hL : ∀ᵐ ω ∂Q, ∃ P ∈ S, limsup (fun n : ℕ ↦
      ENNReal.log (wordProb Q n ω / wordProb P n ω) / (n : EReal)) atTop ≤ L ω)
    {α : ℕ → ℝ≥0∞} (hα0 : ∀ k, α k ≠ 0) (hα : ∀ ε : ℝ, 0 < ε → ∑' k, α k ^ ε ≠ ∞)
    {τ : ℕ → (ℕ → A) → WithTop ℕ}
    (hτ : ∀ k, IsLevelStoppingTime (τ k) Filtration.piLT N (α k)) :
    ∀ᵐ ω ∂Q, (L ω).toENNReal⁻¹ ≤
      liminf (fun k ↦ ENat.toENNReal (τ k ω) / (ENNReal.log (α k)⁻¹).toENNReal) atTop := by
  obtain ⟨P, hPτ, hPL, hP⟩ := exists_law hS hSN hL
  exact ae_inv_toENNReal_le_liminf_div_log
    (fun n ↦ (measurable_wordProb Q n).div (measurable_wordProb P n))
    (fun k ↦ (hτ k).isStoppingTime.measurable') ENNReal.one_ne_top hα0 hα
    (fun k ↦ hPτ _ _ (hτ k)) hPL hP

/-- **Tests of a null of laws of sequences stop late, in expectation.** Let `S` be a countable part
of a null `N`, and `L` a random rate, not necessarily measurable, such that for `Q`-almost every
sequence the likelihood ratio of `Q` against some law of `S`, which can depend on the sequence,
grows at most at the rate `L`. If `τ α` is a sequential test of `N` of level `α` for all small
`α > 0`, then `𝔼_Q[1 / L] ≤ liminf_{α → 0} 𝔼_Q[τ α] / log (1/α)`. By Jensen's inequality the left
side is at least `1 / 𝔼_Q[L]`, for a probability measure `Q`. -/
theorem lintegral_inv_toENNReal_le_liminf_lintegral_div_log_of_isLevelStoppingTime
    (hS : S.Countable) (hSN : S ⊆ N)
    (hL : ∀ᵐ ω ∂Q, ∃ P ∈ S, limsup (fun n : ℕ ↦
      ENNReal.log (wordProb Q n ω / wordProb P n ω) / (n : EReal)) atTop ≤ L ω)
    {τ : ℝ≥0∞ → (ℕ → A) → WithTop ℕ}
    (hτ : ∀ᶠ α in 𝓝[>] 0, IsLevelStoppingTime (τ α) Filtration.piLT N α) :
    ∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q ≤
      liminf (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Q) / (ENNReal.log α⁻¹).toENNReal)
        (𝓝[>] 0) := by
  obtain ⟨P, hPτ, hPL, hP⟩ := exists_law hS hSN hL
  exact lintegral_inv_toENNReal_le_liminf_lintegral_div_log
    (fun n ↦ (measurable_wordProb Q n).div (measurable_wordProb P n))
    (hτ.mono fun α h ↦ h.isStoppingTime.measurable') ENNReal.one_ne_top
    (hτ.mono fun α h ↦ hPτ _ _ h) hPL hP

end ProbabilityTheory
