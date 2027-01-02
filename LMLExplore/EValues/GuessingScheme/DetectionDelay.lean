/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.Block.BetAlarm
public import LMLExplore.EValues.EDetector.Seeded.GuessedAlarm
public import LMLExplore.EValues.GuessingScheme.Basic

import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Order.Filter.ENNReal
import TauCeti.Probability.Process.Stopping

/-!
# The detection delay of a guessing scheme

An alarm is raised after a change of the law of i.i.d. observations from an unknown `P ∈ S₁` to
`Q`. Suppose that false alarms are controlled by the average run length only: the mean of the alarm
time without a change is at least `γ`, under every `P ∈ S₁`. This file makes such alarms from
guessing schemes, and attains the delay `log γ / guessRate Q S₁` to first order, for every null `S₁`
of probability measures [EVR26, Note 61, Theorem 4].

A guessing scheme (`ProbabilityTheory.IsGuessingScheme`) reads a seed and `t` observations, and
chooses a bet on `m` observations. Its alarm `ProbabilityTheory.schemeAlarm E b` chooses the bet
once, at the start, and then runs the alarm `ProbabilityTheory.blockBetAlarm` of this bet at the
level `b`. Under `P ∈ S₁`, the bet is valid with probability at least the confidence `c`, and the
alarm of a valid bet has mean at least `b`: the average run length is at least `c b`, whatever the
other bets do. A confidence `c < 1` only costs the constant `log (1 / c)` in the level. Under `Q`,
every bet grows at the rate `r` of the scheme, so the delay is at most `t + (log b + B) / r` for
bets at most `exp B`, wherever the change is, the first `t` observations included.

## Main definitions

* `ProbabilityTheory.schemeAlarm E b`: the alarm at the level `b` of a guessing scheme with the bets
  `E`.

## Main statements

* `ProbabilityTheory.IsGuessingScheme.mul_le_robustARL_schemeAlarm`: the alarm at the level `b` of a
  scheme of confidence `c` has robust average run length at least `c * b`, for a null of probability
  measures.
* `ProbabilityTheory.IsGuessingScheme.seededLordenDelay_schemeAlarm_le`: for a scheme of rate
  `r > 0` with bets at most `exp B`, a null of probability measures, a probability measure `Q` and
  `b ≥ 1`, its delay of Lorden is at most `t + (log b + B) / r`.
* `ProbabilityTheory.IsGuessingScheme.exists_le_robustARL_seededLordenDelay_le_add`: for such a
  scheme, there is a constant `K < ∞` such that, for every `γ ≥ 1`, some alarm has robust average
  run length at least `γ` and delay of Lorden at most `K + (log γ) / r`.
* `ProbabilityTheory.exists_le_robustARL_limsup_seededLordenDelay_div_log_le`: for every null `S₁`
  of probability measures and every probability measure `Q`, some alarms `T γ`, which read a seed
  uniform on `[0, 1]`, have robust average run length at least `γ` and a delay of Lorden `D γ` with
  `limsup D γ / log γ ≤ 1 / guessRate Q S₁`.

## Implementation notes

The seed is known at the start, so that the delay is bounded given the seed. The delay of Pollak is
at most the delay of Lorden (`ProbabilityTheory.seededPollakDelay_le_seededLordenDelay`), so the
bounds hold for it too.

The alarms are in general not fixed-horizon ARL-valid: a wrong guess may raise a false alarm
early, with a probability that need not decrease when `γ` increases. Under this stronger control,
the constant is `1 / bipolarRate Q S₁`, which is at least `1 / guessRate Q S₁`.

The statements are adapted from `EValuesResearch/Results/DetectionDelay/AverageRunLength.lean` and
`GuessedAlarm.lean` in the same folder, in `RemyDegenne/evalues_research` at commit `d64e10e`.
There, the products of the bet only restart at the ends of the blocks of one sequence, and the delay
bound has one more term `m`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory Filter Set unitInterval
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {π : Measure 𝓢}
  {Q : Measure 𝓧} {S₁ : Set (Measure 𝓧)} {t m : ℕ} {c : ℝ≥0∞} {r : ℝ}
  {E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞}

/-- **The alarm of a guessing scheme** with the bets `E`, at the level `b`: it reads the seed `s`
and the first `t` observations `x`, and then runs the alarm of the block bet `E (s, x)` at the level
`b` on the observations after the first `t`. -/
noncomputable def schemeAlarm (E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞) (b : ℝ≥0∞) :
    𝓢 × (ℕ → 𝓧) → WithTop ℕ :=
  guessedAlarm t fun p ↦ blockBetAlarm m (E p.1) b p.2

/-- The alarm of a guessing scheme is the alarm chosen after the guess of the scheme. -/
lemma schemeAlarm_def (E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞) (b : ℝ≥0∞) :
    schemeAlarm E b = guessedAlarm t fun p ↦ blockBetAlarm m (E p.1) b p.2 :=
  (rfl)

/-- The alarm of a guessing scheme is monotone in its level. -/
@[gcongr]
lemma schemeAlarm_mono {b b' : ℝ≥0∞} (hb : b ≤ b') : schemeAlarm E b ≤ schemeAlarm E b' := by
  rw [schemeAlarm_def, schemeAlarm_def]
  exact guessedAlarm_mono fun p ↦ blockBetAlarm_mono hb p.2

namespace IsGuessingScheme

/-- The alarm of a guessing scheme is an alarm, for a seed known at the start. -/
theorem isAlarm_schemeAlarm (hE : IsGuessingScheme π Q S₁ t m c r E) (b : ℝ≥0∞) :
    IsAlarm (schemeAlarm E b) ((⊤ : Filtration ℕ m𝓢).prod Filtration.piLT) := by
  rw [schemeAlarm_def]
  exact (isAlarm_blockBetAlarm_prod hE.measurable b).guessedAlarm

/-- **The average run length of a guessing scheme** [EVR26, Note 61, Theorem 4]. Under every member
of a null of probability measures, the bet of a scheme of confidence `c` is valid with probability
at least `c`, so that its alarm at the level `b` has robust average run length at least `c * b`. -/
theorem mul_le_robustARL_schemeAlarm [SFinite π] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hE : IsGuessingScheme π Q S₁ t m c r E) (b : ℝ≥0∞) :
    c * b ≤ robustARL (schemeAlarm E b) (image2 Measure.prod {π} (iidNull S₁)) := by
  rw [schemeAlarm_def]
  refine mul_le_robustARL_guessedAlarm hS₁
    (isAlarm_blockBetAlarm_prod hE.measurable b).isStoppingTime.measurable' fun P hP ↦
      (hE.confidence_le P hP).trans (measure_mono fun h hh ↦ ?_)
  have := hS₁ P hP
  -- the alarm of a valid bet has mean at least `b`
  simpa using (isOptionallyARLValid_blockBetAlarm hE.length_ne_zero
    ((hE.isEVar_sampleNull_singleton_iff P h).2 hh) b).mul_measure_univ_le_lintegral
      (infinitePi_mem_iidNull (mem_singleton P))

/-- **The delay of a guessing scheme** [EVR26, Note 61, Theorem 4]. For a scheme of rate `r > 0`
that reads `t` observations and whose bets are at most `exp B`, a null of probability measures and a
probability measure `Q`, the alarm at the level `b ≥ 1` has a delay of Lorden at most
`t + (log b + B) / r`, for a seed known at the start. -/
theorem seededLordenDelay_schemeAlarm_le [IsFiniteMeasure π]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) [IsProbabilityMeasure Q]
    (hE : IsGuessingScheme π Q S₁ t m c r E) (hr : 0 < r) {B : ℝ}
    (hB : ∀ h x, E h x ≤ ENNReal.ofReal (Real.exp B)) {b : ℝ} (hb : 1 ≤ b) :
    seededLordenDelay (schemeAlarm E (ENNReal.ofReal b)) ⊤ π S₁ Q ≤
      t + ENNReal.ofReal ((Real.log b + B) / r) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hE.length_ne_zero)
  rw [schemeAlarm_def]
  refine seededLordenDelay_guessedAlarm_le hS₁
    (isAlarm_blockBetAlarm_prod hE.measurable _).isStoppingTime.measurable' fun h ↦ ?_
  have hlog (x : Fin m → 𝓧) : min (ENNReal.log (E h x)) B = ENNReal.log (E h x) :=
    min_eq_left ((ENNReal.log_le_log (hB h x)).trans_eq (ENNReal.log_ofReal_exp B))
  refine (lordenDelay_blockBetAlarm_le hE.length_ne_zero (hE.measurable_bet h) S₁
    (mul_pos hm hr) ?_ hb).trans_eq (by rw [mul_div_mul_left _ _ hm.ne'])
  simpa only [hlog] using hE.rate_le h

/-- **A guessing scheme of rate `r` has delays at most `(log γ) / r` plus a constant**
[EVR26, Note 61, Theorem 4]. For a scheme of rate `r > 0`, a null of probability measures and a
probability measure `Q`, there is a finite `K` such that, for every `γ ≥ 1`, some alarm that reads a
seed of law `π`, known at the start, and the observations has robust average run length at least `γ`
and delay of Lorden at most `K + (log γ) / r`. -/
theorem exists_le_robustARL_seededLordenDelay_le_add [IsFiniteMeasure π]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) [IsProbabilityMeasure Q]
    (hE : IsGuessingScheme π Q S₁ t m c r E) (hr : 0 < r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ γ : ℝ, 1 ≤ γ → ∃ T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ,
      IsAlarm T ((⊤ : Filtration ℕ m𝓢).prod Filtration.piLT) ∧
      ENNReal.ofReal γ ≤ robustARL T (image2 Measure.prod {π} (iidNull S₁)) ∧
      seededLordenDelay T ⊤ π S₁ Q ≤ K + ENNReal.ofReal (Real.log γ / r) := by
  obtain ⟨_, B, -, hB⟩ := hE.exists_exp_bounds
  -- a real confidence `c' ≤ 1`, and the level `γ / c'`
  obtain ⟨c', hc'0, hc'1, hc'c⟩ : ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ ENNReal.ofReal c' ≤ c := by
    have h1 : min c 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨(min c 1).toReal, ENNReal.toReal_pos (by simp [hE.confidence_ne_zero]) h1, ?_, ?_⟩
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
    · rw [ENNReal.ofReal_toReal h1]
      exact min_le_left _ _
  refine ⟨t + ENNReal.ofReal ((B - Real.log c') / r), by finiteness, fun γ hγ ↦
    ⟨schemeAlarm E (ENNReal.ofReal (γ / c')), hE.isAlarm_schemeAlarm _, ?_, ?_⟩⟩
  · calc ENNReal.ofReal γ
    _ = ENNReal.ofReal c' * ENNReal.ofReal (γ / c') := by
      rw [← ENNReal.ofReal_mul hc'0.le, mul_div_cancel₀ _ hc'0.ne']
    _ ≤ c * ENNReal.ofReal (γ / c') := by gcongr
    _ ≤ _ := hE.mul_le_robustARL_schemeAlarm hS₁ _
  · calc seededLordenDelay (schemeAlarm E (ENNReal.ofReal (γ / c'))) ⊤ π S₁ Q
    _ ≤ t + ENNReal.ofReal ((Real.log (γ / c') + B) / r) :=
      hE.seededLordenDelay_schemeAlarm_le hS₁ hr (fun h x ↦ (hB h x).2)
        ((one_le_div hc'0).2 (hc'1.trans hγ))
    _ = t + ENNReal.ofReal ((B - Real.log c') / r + Real.log γ / r) := by
      rw [Real.log_div (one_pos.trans_le hγ).ne' hc'0.ne']
      ring_nf
    _ ≤ _ := by
      rw [add_assoc]
      gcongr
      exact ENNReal.ofReal_add_le

end IsGuessingScheme

/-- **The delay `log γ / guessRate Q S₁` is attained under the control of the average run length**
[EVR26, Note 61, Theorem 4]. For every null `S₁` of probability measures and every probability
measure `Q`, there are times `T γ` that read a seed uniform on `[0, 1]`, known at the start, and the
observations, such that every `T γ` is an alarm of robust average run length at least `γ`, and such
that the delay of Lorden `D γ` of `T γ` satisfies `limsup_{γ → ∞} D γ / log γ ≤ 1 / guessRate Q S₁`.
Here `1 / 0 = ∞` and `1 / ∞ = 0`. -/
theorem exists_le_robustARL_limsup_seededLordenDelay_div_log_le
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    ∃ T : ℝ → I × (ℕ → 𝓧) → WithTop ℕ,
      (∀ γ, IsAlarm (T γ) ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod .piLT) ∧
        ENNReal.ofReal γ ≤ robustARL (T γ) (image2 Measure.prod {volume} (iidNull S₁))) ∧
      limsup (fun γ ↦ seededLordenDelay (T γ) ⊤ volume S₁ Q / ENNReal.ofReal (Real.log γ)) atTop ≤
        (guessRate Q S₁).toENNReal⁻¹ := by
  refine ENNReal.exists_forall_and_limsup_div_le_inv_toENNReal
    (V := fun γ T ↦ IsAlarm T ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod .piLT) ∧
      ENNReal.ofReal γ ≤ robustARL T (image2 Measure.prod {volume} (iidNull S₁)))
    (D := fun _ T ↦ seededLordenDelay T ⊤ volume S₁ Q)
    (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_log_atTop) (fun γ ↦ ?_) fun r' hr' hr'Q ↦ ?_
  · -- the alarm that is never raised
    refine ⟨fun _ ↦ ⊤, ⟨isStoppingTime_top _, fun _ ↦ le_top⟩, ?_⟩
    rw [le_robustARL_iff, image2_singleton_left]
    rintro _ ⟨_, hμ, rfl⟩
    obtain ⟨P, hP, rfl⟩ := mem_iidNull.1 hμ
    have := hS₁ P hP
    rw [lintegral_const, measure_univ, mul_one]
    exact le_top.trans_eq ENat.toENNReal_top.symm
  -- a guessing scheme of rate `r > r'`
  obtain ⟨t, m, c, r, E, hE, hr'r⟩ := (lt_guessRate_iff (EReal.coe_nonneg.2 hr'.le)).1 hr'Q
  rw [EReal.coe_lt_coe_iff] at hr'r
  obtain ⟨K, hK, h⟩ := hE.exists_le_robustARL_seededLordenDelay_le_add hS₁ (hr'.trans hr'r)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with γ hγ
  obtain ⟨T, hT, hTγ, hTD⟩ := h γ hγ
  refine ⟨T, ⟨hT, hTγ⟩, hTD.trans ?_⟩
  have hlog : 0 ≤ Real.log γ := Real.log_nonneg hγ
  rw [← ENNReal.ofReal_mul hlog, ← div_eq_mul_inv]
  gcongr

end ProbabilityTheory
