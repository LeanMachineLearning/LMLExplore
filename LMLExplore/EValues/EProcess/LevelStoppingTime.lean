/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.SequentialTest
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Process.PathLaw.Shift
import LMLExplore.MeasureTheory.Measure.Prod
import LMLExplore.Probability.Process.AuxiliaryVariables
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Probability.ProductMeasure.MarkovProperty
import TauCeti.Probability.Process.Stopping

/-!
# Sequential tests as stopping times

A level-`α` sequential test for a null hypothesis `S : Set (Measure Ω)` and a filtration `ℱ`
indexed by `ℕ` can be presented as a stopping time `τ : Ω → WithTop ℕ`, the time at which the
null is rejected, with `τ = ⊤` when it never is: its level is the bound `P {τ < ⊤} ≤ α` for every
member `P` of the null. Its power against a measure `Q` is `Q {τ < ⊤}`, it has power one against
`Q` when `τ < ⊤` holds `Q`-almost surely, and its expected number of observations under `Q` is
`∫⁻ ω, ENat.toENNReal (τ ω) ∂Q`. This is the form in which the lower bounds on the expected number
of observations of sequential tests, and the characterizations of the nulls and alternatives
against which tests of power one exist, are stated.

This file relates it to the other instruments of anytime-valid inference
(`ProbabilityTheory.IsTimeUniform`, `ProbabilityTheory.IsSequentialTest`,
`ProbabilityTheory.IsPProcess`, `ProbabilityTheory.IsEProcess`). A stopping time `τ` is a level-`α`
sequential test exactly when the events `{τ ≤ n}` are time-uniformly valid at level `α`, and the
first time at which one of time-uniformly valid events occurs is a sequential test. So `τ` is a
level-`α` sequential test exactly when the adapted `{0, 1}`-valued process `𝟙{τ ≤ n}`, which rejects
from time `τ` on, is a level-`α` sequential test in the sense of `IsSequentialTest`; conversely the
rejection events of a `{0, 1}`-valued sequential test `φ` are those of the first time
`Function.hittingAfter (φ · ω) {1} 0` at which it rejects, and the first rejection time of
`𝟙{τ ≤ n}` is `τ` (`MeasureTheory.hittingAfter_indicator_setOf_le_apply`). For every null, the first
time an e-process reaches `α⁻¹` is a level-`α` sequential test, at every level `α`, `0` included, by
Ville's inequality for e-processes; for `α ≠ ∞` every level-`α` sequential test is of this form,
with the e-process `α⁻¹ * 𝟙{τ ≤ n}` [RW, Proposition 7.8]. The first time a p-process is at most `α`
is a level-`α` sequential test [RRLK, Proposition 11]. The minimum of two sequential tests for one
null is a sequential test at the sum of their levels, and their maximum is a sequential test for the
union of their nulls at the common level: these are Bonferroni's correction and the
intersection-union principle for time-uniformly valid events. Bonferroni's correction also applies
to countably many sequential tests.

Two kinds of sequential tests look at the data in stages. A test that looks at the data once
rejects at the time `n` if an e-variable known at this time is at least `α⁻¹`. For i.i.d.
observations, a test may also wait for `n` observations, and then apply to the next ones a
sequential test chosen from the first `n`: its level is any bound, over the null, on the mean of the
level of the chosen test.

The filtration is arbitrary and the null is an arbitrary set of measures, without a dominating
measure, except in the following results. Those on auxiliary variables assume that the members of
the null are s-finite and that the laws of the auxiliary variables have mass at most one. Those for
i.i.d. observations, `IsLevelStoppingTime.exists_isTest` and
`isLevelStoppingTime_natCast_add_shift_iterate_piLT`, are for the filtration `Filtration.piLT` of
the past observations and the i.i.d. null `iidNull S₁` of a set `S₁` of probability measures. The
other restrictions are stated with the results.

## Main definitions

* `ProbabilityTheory.IsLevelStoppingTime τ ℱ S α`: `τ` is a level-`α` sequential test, as a
  stopping time, for the null `S` and the filtration `ℱ`.

## Main statements

* `ProbabilityTheory.isLevelStoppingTime_iff_isTimeUniform`: `τ` is a level-`α` sequential test
  exactly when the events `{τ ≤ n}` are time-uniformly valid at level `α`.
* `ProbabilityTheory.IsTimeUniform.isLevelStoppingTime_hittingAfter`: the first time at which one
  of time-uniformly valid events occurs is a sequential test at the same level.
* `ProbabilityTheory.isLevelStoppingTime_top`, `ProbabilityTheory.isLevelStoppingTime_zero`: the
  test that never rejects has every level, and the test that rejects at the time `0` has the level
  `α` for a null of measures of mass at most `α`.
* `ProbabilityTheory.le_liminf_iInf_lintegral_div_of_forall_isLevelStoppingTime`: an asymptotic
  lower bound on the expected numbers of observations of every family of tests of level `α`, in
  the scale `L α`, holds for their infimum at each level.
* `ProbabilityTheory.IsLevelStoppingTime.min`, `ProbabilityTheory.IsLevelStoppingTime.iInf`:
  the first rejection of two sequential tests of levels `α` and `β` has level `α + β`, and that of
  countably many sequential tests has the sum of their levels.
* `ProbabilityTheory.isLevelStoppingTime_add_one_iff`: for filtrations with `𝒢 (n + 1) = ℱ n`,
  such as `Filtration.piLT` and `Filtration.piLE`, `τ + 1` is a level-`α` sequential test for `𝒢`
  exactly when `τ` is one for `ℱ`.
* `ProbabilityTheory.IsLevelStoppingTime.map`: a sequential test of a filtration sampled along a
  monotone time map, read on the original clock, is a sequential test of the original filtration.
* `ProbabilityTheory.IsLevelStoppingTime.one_le`: for a filtration trivial at time `0`, a
  sequential test whose level is below the mass of a member of the null is at least `1`.
* `ProbabilityTheory.IsLevelStoppingTime.measure_le_natCast_le_mul`: such a test, of level `α`,
  rejects by time `n` with probability at most `n * α` under this member.
* `ProbabilityTheory.IsLevelStoppingTime.comp_snd`: a sequential test that does not read auxiliary
  variables keeps its level when they are added.
* `ProbabilityTheory.IsLevelStoppingTime.exists_unitInterval`: one uniform variable known at the
  start replaces the auxiliary variables of a sequential test.
* `ProbabilityTheory.IsLevelStoppingTime.exists_isTest`: at each time `n`, given the observations,
  the probability that a level-`α` sequential test with auxiliary variables has stopped is a
  level-`α` test of the first `n` observations, for the i.i.d. null of a set of probability
  measures.
* `ProbabilityTheory.isLevelStoppingTime_natCast_add_shift_iterate_piLT`: for the i.i.d. null of a
  set of probability measures, waiting for `n` observations and then applying to the next ones a
  sequential test `σ z` of level `a z`, for a `z` in a countable space with measurable singletons
  chosen measurably from the first `n`, is a sequential test of level `α` if the mean of `a z` is at
  most `α` under every member of the null.
* `ProbabilityTheory.isLevelStoppingTime_iff_isSequentialTest`: `τ` is a level-`α` sequential
  test exactly when the process `𝟙{τ ≤ n}` is one in the sense of `IsSequentialTest`.
* `ProbabilityTheory.isSequentialTest_iff_isLevelStoppingTime_hittingAfter`: a `{0, 1}`-valued
  adapted process is a level-`α` sequential test exactly when its first rejection time is one.
* `ProbabilityTheory.IsEVar.isLevelStoppingTime_ite`: rejecting at the time `n` if an e-variable
  known at this time is at least `α⁻¹`, and never otherwise, is a level-`α` sequential test.
* `ProbabilityTheory.IsEProcess.isLevelStoppingTime_hittingAfter`: the first time an e-process
  reaches `α⁻¹` is a level-`α` sequential test [RW, Fact 7.6].
* `ProbabilityTheory.isLevelStoppingTime_iff_exists_isEProcess`: for `α ≠ ∞`, the level-`α`
  sequential tests are the first times at which e-processes reach `α⁻¹` [RW, Proposition 7.8].
* `ProbabilityTheory.IsEProcess.exists_isLevelStoppingTime_ae_lt_top`: an e-process that is
  unbounded almost surely under every alternative gives, at every level `α ≠ 0`, a sequential
  test with power one against them.
* `ProbabilityTheory.IsPProcess.isLevelStoppingTime_hittingAfter`: the first time a p-process is
  at most `α` is a level-`α` sequential test [RRLK, Proposition 11 (1)].

## Implementation notes

The definition and `ProbabilityTheory.IsEProcess.isLevelStoppingTime_hittingAfter` are adapted
from `notes/book/Suggested.lean` (commit `88fb487`) in the paper project
`RemyDegenne/evalues_research`. `ProbabilityTheory.IsLevelStoppingTime.comp_snd` and
`ProbabilityTheory.IsLevelStoppingTime.exists_isTest` are adapted from
`EValuesResearch/ForLMLExplore/EValues/EDetector/SeededTest.lean` in the same project at commit
`6db2ef6`, where they are for i.i.d. observations and `exists_isTest` is for one stopping time and
does not mention the level. `ProbabilityTheory.IsLevelStoppingTime.exists_unitInterval` is the
version for sequential tests of `MeasureTheory.IsStoppingTime.exists_unitInterval`, which is adapted
from `SeedReduction.lean` in the same directory, where it is for alarms.
`ProbabilityTheory.IsEVar.isLevelStoppingTime_ite` and
`ProbabilityTheory.isLevelStoppingTime_natCast_add_shift_iterate_piLT` are adapted from
`EValuesResearch/Results/SecondOrderRate/Bounds.lean` in the same project at the same commit, where
the first one is for the numeraires, with several times `n`, and the second one for tests of levels
`exp (-j)`.

## References

* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, §7.3, Fact 7.6 and Proposition 7.8.
* [RRLK] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Admissible anytime-valid sequential
  inference must rely on nonnegative martingales*, arXiv:2009.03167v3, §4.1 and Proposition 11.
-/

public section

open Filter MeasureTheory Set
open TauCeti.Probability (shift)
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 ℱ : Filtration ℕ mΩ} {S T : Set (Measure Ω)}
  {τ σ : Ω → WithTop ℕ} {p E φ : ℕ → Ω → ℝ≥0∞} {α β : ℝ≥0∞}

/-- `τ : Ω → WithTop ℕ` is a **level-`α` sequential test**, as a stopping time, for the null `S`
and the filtration `ℱ`: it is a stopping time, the time at which the null is rejected (never when
`τ = ⊤`), and under every member of the null it is finite with probability at most `α`. -/
structure IsLevelStoppingTime (τ : Ω → WithTop ℕ) (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω))
    (α : ℝ≥0∞) : Prop where
  isStoppingTime : IsStoppingTime ℱ τ
  measure_lt_top_le : ∀ P ∈ S, P {ω | τ ω < ⊤} ≤ α

/-- **A stopping time as time-uniformly valid events.** A random time `τ : Ω → WithTop ℕ` is a
level-`α` sequential test exactly when the events `{τ ≤ n}` are time-uniformly valid at level
`α`. -/
theorem isLevelStoppingTime_iff_isTimeUniform :
    IsLevelStoppingTime τ ℱ S α ↔ IsTimeUniform (fun n ↦ {ω | τ ω ≤ n}) ℱ S α := by
  -- one of the events `{τ ≤ n}` occurs exactly where `τ` is finite
  refine ⟨fun hτ ↦ ⟨hτ.isStoppingTime.measurableSet_le_natCast, ?_⟩, fun h ↦ ⟨fun n ↦ ?_, ?_⟩⟩
  · simpa only [iUnion_setOf_le_natCast] using hτ.measure_lt_top_le
  · -- `IsStoppingTime` is stated at the coercion `WithTop.some n`, not at the cast
    simpa only [Nat.cast_withTop] using h.measurableSet n
  · simpa only [iUnion_setOf_le_natCast] using h.measure_iUnion_le

/-- The events `{τ ≤ n}` of a level-`α` sequential test `τ` are time-uniformly valid at level
`α`. -/
theorem IsLevelStoppingTime.isTimeUniform (hτ : IsLevelStoppingTime τ ℱ S α) :
    IsTimeUniform (fun n ↦ {ω | τ ω ≤ n}) ℱ S α :=
  isLevelStoppingTime_iff_isTimeUniform.1 hτ

/-- **The first occurrence of time-uniformly valid events.** For events `A n` time-uniformly valid
at level `α`, the first time at which one of them occurs, `⊤` where none does, is a level-`α`
sequential test. -/
theorem IsTimeUniform.isLevelStoppingTime_hittingAfter {A : ℕ → Set Ω}
    (h : IsTimeUniform A ℱ S α) :
    IsLevelStoppingTime (fun ω ↦ Function.hittingAfter (fun n ↦ (A n).indicator (fun _ ↦ (1 : ℝ)) ω)
      {1} 0) ℱ S α where
  isStoppingTime := Adapted.isStoppingTime_hittingAfter
    (fun n ↦ measurable_const.indicator (h.measurableSet n)) (measurableSet_singleton 1)
  measure_lt_top_le P hP := by
    simpa [lt_top_iff_ne_top, Function.hittingAfter_eq_top_iff, ofPred_exists] using
      h.measure_iUnion_le P hP

/-- The test that never rejects is a sequential test of every level. -/
theorem isLevelStoppingTime_top (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω)) (α : ℝ≥0∞) :
    IsLevelStoppingTime (fun _ ↦ ⊤) ℱ S α :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- **From families of tests to the best test of each level.** Let `L` be a scale that is not `0`
for the levels along a filter `l`, for instance `log (1/α)` as `α → 0`. If every family `τ` of
sequential tests `τ α` of level `α` has `r ≤ liminf E_Q[τ α] / L α` along `l`, then `r` is also at
most the `liminf` of `m α / L α`, for the infimum `m α` of the `E_Q[τ]` over the tests of level
`α`. -/
theorem le_liminf_iInf_lintegral_div_of_forall_isLevelStoppingTime {Q : Measure Ω}
    {l : Filter ℝ≥0∞} {L : ℝ≥0∞ → ℝ≥0∞} (hL : ∀ᶠ α in l, L α ≠ 0) {r : ℝ≥0∞}
    (h : ∀ τ : ℝ≥0∞ → Ω → WithTop ℕ, (∀ α, IsLevelStoppingTime (τ α) ℱ S α) →
      r ≤ liminf (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Q) / L α) l) :
    r ≤ liminf (fun α ↦ (⨅ (τ : Ω → WithTop ℕ) (_ : IsLevelStoppingTime τ ℱ S α),
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂Q) / L α) l := by
  by_contra! hlt
  obtain ⟨c, hc, hcr⟩ := exists_between hlt
  -- a test of each level has a ratio below `c` if the infimum has one
  have hτ (α : ℝ≥0∞) : ∃ τ : Ω → WithTop ℕ, IsLevelStoppingTime τ ℱ S α ∧ (L α ≠ 0 →
      (⨅ (τ : Ω → WithTop ℕ) (_ : IsLevelStoppingTime τ ℱ S α),
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂Q) / L α < c →
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂Q) / L α < c) := by
    have hne : Nonempty {τ : Ω → WithTop ℕ // IsLevelStoppingTime τ ℱ S α} :=
      ⟨_, isLevelStoppingTime_top ℱ S α⟩
    by_cases hα : ∃ τ, IsLevelStoppingTime τ ℱ S α ∧ (∫⁻ ω, ENat.toENNReal (τ ω) ∂Q) / L α < c
    · obtain ⟨τ, hτ, hτc⟩ := hα
      exact ⟨τ, hτ, fun _ _ ↦ hτc⟩
    · refine ⟨_, isLevelStoppingTime_top ℱ S α, fun hL0 hlt ↦ absurd ?_ hα⟩
      rw [iInf_subtype', div_eq_mul_inv, ENNReal.iInf_mul (by simp [hL0]), iInf_lt_iff] at hlt
      obtain ⟨τ, hτc⟩ := hlt
      exact ⟨τ, τ.property, by rwa [div_eq_mul_inv]⟩
  choose τ hτ hτc using hτ
  obtain ⟨α, hα, hrα, hL0⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hc).and_eventually
    ((eventually_lt_of_lt_liminf (hcr.trans_le (h τ hτ))).and hL)).exists
  exact (hrα.trans (hτc α hL0 hα)).false

/-- The test that rejects at the time `0` is a sequential test of level `α` for a null of measures
of mass at most `α`. -/
theorem isLevelStoppingTime_zero (ℱ : Filtration ℕ mΩ) (hS : ∀ P ∈ S, P univ ≤ α) :
    IsLevelStoppingTime (fun _ ↦ 0) ℱ S α :=
  ⟨isStoppingTime_const ℱ 0, fun P hP ↦ (measure_mono (subset_univ _)).trans (hS P hP)⟩

namespace IsLevelStoppingTime

/-- A level-`α` sequential test for `T` is one for every subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hτ : IsLevelStoppingTime τ ℱ T α) :
    IsLevelStoppingTime τ ℱ S α :=
  ⟨hτ.isStoppingTime, fun P hP ↦ hτ.measure_lt_top_le P (hST hP)⟩

/-- A level-`α` sequential test is a level-`β` sequential test for every `β ≥ α`. -/
theorem mono (hτ : IsLevelStoppingTime τ ℱ S α) (hαβ : α ≤ β) : IsLevelStoppingTime τ ℱ S β :=
  ⟨hτ.isStoppingTime, fun P hP ↦ (hτ.measure_lt_top_le P hP).trans hαβ⟩

/-- A level-`α` sequential test for a filtration `𝒢` is one for every finer filtration `ℱ`. -/
theorem mono_filtration (hτ : IsLevelStoppingTime τ 𝒢 S α) (h𝒢ℱ : 𝒢 ≤ ℱ) :
    IsLevelStoppingTime τ ℱ S α :=
  ⟨fun n ↦ h𝒢ℱ n _ (hτ.isStoppingTime n), hτ.measure_lt_top_le⟩

/-- **A sequential test on a sampled clock.** For a monotone time map `t`, a level-`α` sequential
test `κ` of the sampled filtration `ℱ.comp ht`, whose time `k` is `ℱ (t k)`, read on the clock of
`ℱ`, is a level-`α` sequential test of `ℱ`: it rejects on the same event. -/
theorem map {t : ℕ → ℕ} (ht : Monotone t) {κ : Ω → WithTop ℕ}
    (hκ : IsLevelStoppingTime κ (ℱ.comp ht) S α) :
    IsLevelStoppingTime (fun ω ↦ (κ ω).map t) ℱ S α where
  isStoppingTime := hκ.isStoppingTime.map ht
  measure_lt_top_le P hP := by
    have h_eq : {ω | (κ ω).map t < ⊤} = {ω | κ ω < ⊤} := by
      ext ω
      simp only [mem_ofPred_eq, lt_top_iff_ne_top, ne_eq, WithTop.map_eq_top_iff]
    rw [h_eq]
    exact hκ.measure_lt_top_le P hP

/-- **Bonferroni's correction for sequential tests.** Rejecting as soon as one of two sequential
tests of levels `α` and `β` rejects is a sequential test of level `α + β`. -/
protected theorem min (hτ : IsLevelStoppingTime τ ℱ S α) (hσ : IsLevelStoppingTime σ ℱ S β) :
    IsLevelStoppingTime (fun ω ↦ min (τ ω) (σ ω)) ℱ S (α + β) := by
  -- the minimum is at most `n` exactly when one of the two tests is
  simpa only [isLevelStoppingTime_iff_isTimeUniform, min_le_iff, ofPred_or, inter_self] using
    hτ.isTimeUniform.union hσ.isTimeUniform

/-- **Bonferroni's correction for countably many sequential tests.** Rejecting as soon as one of the
sequential tests `τ i`, of levels `α i`, rejects is a sequential test of level `∑' i, α i`. -/
protected theorem iInf {ι : Type*} [Countable ι] {τ : ι → Ω → WithTop ℕ} {α : ι → ℝ≥0∞}
    (hτ : ∀ i, IsLevelStoppingTime (τ i) ℱ S (α i)) :
    IsLevelStoppingTime (fun ω ↦ ⨅ i, τ i ω) ℱ S (∑' i, α i) where
  isStoppingTime := .iInf_nat fun i ↦ (hτ i).isStoppingTime
  measure_lt_top_le P hP := by
    simp only [iInf_lt_iff, ofPred_exists]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ (hτ i).measure_lt_top_le P hP)

/-- **The intersection-union principle for sequential tests.** Rejecting once two level-`α`
sequential tests, for the nulls `S` and `T`, have both rejected is a level-`α` sequential test for
the null `S ∪ T`. -/
protected theorem max (hτ : IsLevelStoppingTime τ ℱ S α) (hσ : IsLevelStoppingTime σ ℱ T α) :
    IsLevelStoppingTime (fun ω ↦ max (τ ω) (σ ω)) ℱ (S ∪ T) α := by
  -- the maximum is at most `n` exactly when both tests are
  simpa only [isLevelStoppingTime_iff_isTimeUniform, max_le_iff, ofPred_and] using
    hτ.isTimeUniform.inter hσ.isTimeUniform

/-- **A sequential test makes at least one observation.** For a filtration whose σ-algebra at
time `0` is trivial, such as `Filtration.piLT`, a level-`α` sequential test with `α` below the
mass of a member `P` of the null is at least `1` everywhere. -/
theorem one_le (hτ : IsLevelStoppingTime τ ℱ S α) (hℱ : ℱ 0 = ⊥) {P : Measure Ω} (hP : P ∈ S)
    (hα : α < P univ) (ω : Ω) : 1 ≤ τ ω :=
  -- the rejections at time `0` have probability at most `α < P univ`
  hτ.isStoppingTime.one_le_of_measure_le_zero_lt hℱ (((measure_mono (ofPred_subset_ofPred.2
    fun _ h ↦ h.trans_lt (WithTop.natCast_lt_top 0))).trans
      (hτ.measure_lt_top_le P hP)).trans_lt hα) ω

/-- **A sequential test as an alarm.** For a filtration whose σ-algebra at time `0` is trivial,
such as `Filtration.piLT`, a level-`α` sequential test with `α` below the mass of a member `P` of
the null rejects by time `n` with probability at most `n * α` under `P`. -/
theorem measure_le_natCast_le_mul (hτ : IsLevelStoppingTime τ ℱ S α) (hℱ : ℱ 0 = ⊥)
    {P : Measure Ω} (hP : P ∈ S) (hα : α < P univ) (n : ℕ) : P {ω | τ ω ≤ n} ≤ n * α := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have h (ω : Ω) : τ ω ≠ 0 := (zero_lt_one.trans_le (hτ.one_le hℱ hP hα ω)).ne'
    simp [h]
  · calc P {ω | τ ω ≤ n}
    _ ≤ P {ω | τ ω < ⊤} := measure_mono <| ofPred_subset_ofPred.2 fun _ h ↦
      h.trans_lt (WithTop.natCast_lt_top n)
    _ ≤ 1 * α := by rw [one_mul]; exact hτ.measure_lt_top_le P hP
    _ ≤ n * α := by gcongr; exact_mod_cast hn

/-! ### Sequential tests with auxiliary variables -/

section AuxiliaryVariables

variable {𝓢 : Type*} {m𝓢 : MeasurableSpace 𝓢}

/-- **Auxiliary variables keep the level of a sequential test.** A level-`α` sequential test that
does not read the auxiliary variables is one at the same level when they are added, for a set `S₀`
of measures of mass at most one and a null of s-finite measures. -/
theorem comp_snd (hτ : IsLevelStoppingTime τ ℱ S α) {S₀ : Set (Measure 𝓢)}
    (hS₀ : ∀ π ∈ S₀, π univ ≤ 1) (hS : ∀ P ∈ S, SFinite P) (𝒢 : Filtration ℕ m𝓢) :
    IsLevelStoppingTime (fun ω : 𝓢 × Ω ↦ τ ω.2) (𝒢.prod ℱ) (image2 Measure.prod S₀ S) α where
  isStoppingTime := hτ.isStoppingTime.comp (𝒢.measurable_prod_snd ℱ)
  measure_lt_top_le := by
    rintro _ ⟨π, hπ, P, hP, rfl⟩
    have := hS P hP
    have h : {ω : 𝓢 × Ω | τ ω.2 < ⊤} = univ ×ˢ {ω | τ ω < ⊤} := by
      ext ω
      simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and]
    rw [h, Measure.prod_prod]
    exact (mul_le_mul' (hS₀ π hπ) (hτ.measure_lt_top_le P hP)).trans_eq (one_mul α)

/-- **One uniform variable known at the start is enough for a sequential test.** Let `τ` be a
level-`α` sequential test, for a null of s-finite measures, that reads auxiliary variables with a
probability law `π`, revealed along a filtration `𝒢`. Some level-`α` sequential test `σ` reads,
instead, one variable known at the start and uniform on `[0, 1]`, and has the same law as `τ` for
every s-finite law `Q` of the data. -/
theorem exists_unitInterval {𝒢 : Filtration ℕ m𝓢} {π : Measure 𝓢} [IsProbabilityMeasure π]
    {τ : 𝓢 × Ω → WithTop ℕ} (hS : ∀ P ∈ S, SFinite P)
    (hτ : IsLevelStoppingTime τ (𝒢.prod ℱ) (image2 Measure.prod {π} S) α) :
    ∃ σ : unitInterval × Ω → WithTop ℕ,
      IsLevelStoppingTime σ ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod ℱ)
        (image2 Measure.prod {volume} S) α ∧
      ∀ (Q : Measure Ω) [SFinite Q], (volume.prod Q).map σ = (π.prod Q).map τ := by
  obtain ⟨σ, hσ, hστ⟩ := hτ.isStoppingTime.exists_unitInterval π
  have hσm : Measurable σ := hσ.measurable'
  have hτm : Measurable τ := hτ.isStoppingTime.measurable'
  have h (Q : Measure Ω) [SFinite Q] : (volume.prod Q).map σ = (π.prod Q).map τ :=
    Measure.map_prod_eq_of_ae_map_eq_symm hσm hτm (.of_forall hστ)
  refine ⟨σ, ⟨hσ, ?_⟩, h⟩
  rintro _ ⟨_, rfl, P, hP, rfl⟩
  have := hS P hP
  calc (volume.prod P) {ω | σ ω < ⊤}
  _ = (volume.prod P).map σ (Iio ⊤) := (Measure.map_apply hσm measurableSet_Iio).symm
  _ = (π.prod P).map τ (Iio ⊤) := by rw [h P]
  _ = (π.prod P) {ω | τ ω < ⊤} := Measure.map_apply hτm measurableSet_Iio
  _ ≤ α := hτ.measure_lt_top_le _ (mem_image2_of_mem rfl hP)

/-- **At each time, a sequential test with auxiliary variables is a test of the observations.** Let
`τ` be a level-`α` sequential test that reads auxiliary variables of law `π`, revealed along a
filtration `𝒢`, for i.i.d. observations with a law in a set `S₁` of probability measures. For every
`n`, some level-`α` test `φ` of `n` observations is, at the first `n` terms of every sequence `x`,
the probability `π {u | τ (u, x) ≤ n}` that `τ` stops by the time `n`. For every law of independent
observations, its mean is the probability of `{τ ≤ n}`. -/
theorem exists_isTest {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}
    {𝒢 : Filtration ℕ m𝓢} {π : Measure 𝓢} [IsZeroOrProbabilityMeasure π]
    {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hτ : IsLevelStoppingTime τ (𝒢.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S₁)) α)
    (n : ℕ) :
    ∃ φ : (Fin n → 𝓧) → ℝ≥0∞, IsTest φ (sampleNull S₁ n) α ∧
      (∀ x : ℕ → 𝓧, φ (initSeg n x) = π {u | τ (u, x) ≤ n}) ∧
      ∀ (μ : ℕ → Measure 𝓧) [∀ k, IsProbabilityMeasure (μ k)],
        ∫⁻ x, φ x ∂Measure.pi (fun i : Fin n ↦ μ i) =
          π.prod (Measure.infinitePi μ) {ω | τ ω ≤ n} := by
  obtain ⟨φ, hφ, hφ1, hφx, hφμ⟩ :=
    hτ.isStoppingTime.exists_measurable_lintegral_pi_eq_measure_le π n
  refine ⟨φ, ⟨hφ, hφ1, forall_mem_sampleNull.2 fun P hP ↦ ?_⟩, hφx, hφμ⟩
  have := hS₁ P hP
  calc ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P)
  _ = π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | τ ω ≤ n} := hφμ fun _ ↦ P
  _ ≤ π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | τ ω < ⊤} := measure_mono <|
    ofPred_subset_ofPred.2 fun _ h ↦ h.trans_lt (WithTop.natCast_lt_top n)
  _ ≤ α := hτ.measure_lt_top_le _ <|
    mem_image2_of_mem (mem_singleton π) (infinitePi_mem_iidNull hP)

end AuxiliaryVariables

end IsLevelStoppingTime

/-- For filtrations with `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and `Filtration.piLE`, the
successor `τ + 1` is a level-`α` sequential test for `𝒢` exactly when `τ` is one for `ℱ`: it is a
stopping time of `𝒢` exactly when `τ` is one of `ℱ` (`MeasureTheory.isStoppingTime_add_one_iff`),
and it is finite exactly where `τ` is. -/
theorem isLevelStoppingTime_add_one_iff (h : ∀ n, 𝒢 (n + 1) = ℱ n) :
    IsLevelStoppingTime (fun ω ↦ τ ω + 1) 𝒢 S α ↔ IsLevelStoppingTime τ ℱ S α := by
  have h_set : {ω | τ ω + 1 < ⊤} = {ω | τ ω < ⊤} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.add_lt_top, WithTop.one_lt_top, and_true]
  refine ⟨fun hτ ↦ ⟨(isStoppingTime_add_one_iff h).1 hτ.isStoppingTime, ?_⟩,
    fun hτ ↦ ⟨(isStoppingTime_add_one_iff h).2 hτ.isStoppingTime, ?_⟩⟩
  · exact h_set ▸ hτ.measure_lt_top_le
  · exact h_set ▸ hτ.measure_lt_top_le

/-- **Waiting for `n` observations, and then applying to the next ones a sequential test chosen from
the first `n`.** Let `S₁` be a set of probability measures on `𝓧`, and `σ z`, for `z` in a countable
space with measurable singletons, a sequential test of level `a z` of the i.i.d. null of `S₁`. Let
`Z` be a function of the first `n` observations with values in this space. If the mean of `a (Z ω)`
is at most `α` under every law of the i.i.d. null, then `n + σ (Z ω) ((shift 𝓧)^[n] ω)` is a
sequential test of level `α` of the i.i.d. null. -/
theorem isLevelStoppingTime_natCast_add_shift_iterate_piLT {𝓧 ι : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {S₁ : Set (Measure 𝓧)}
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ℕ} {Z : (ℕ → 𝓧) → ι}
    (hZ : Measurable[Filtration.piLT n] Z) {σ : ι → (ℕ → 𝓧) → WithTop ℕ} {a : ι → ℝ≥0∞}
    (hσ : ∀ z, IsLevelStoppingTime (σ z) Filtration.piLT (iidNull S₁) (a z))
    (ha : ∀ μ ∈ iidNull S₁, ∫⁻ ω, a (Z ω) ∂μ ≤ α) :
    IsLevelStoppingTime (fun ω ↦ n + σ (Z ω) ((shift 𝓧)^[n] ω)) Filtration.piLT (iidNull S₁) α where
  isStoppingTime := isStoppingTime_natCast_add_shift_iterate_piLT hZ fun z ↦ (hσ z).isStoppingTime
  measure_lt_top_le := by
    refine forall_mem_iidNull.2 fun P hP ↦ ?_
    have := hS₁ P hP
    have hs : MeasurableSet {p : ι × (ℕ → 𝓧) | σ p.1 p.2 < ⊤} :=
      measurableSet_setOfPred.2 <| measurable_from_prod_countable_right fun z ↦
        measurableSet_setOfPred.1 ((hσ z).isStoppingTime.measurable' measurableSet_Iio)
    have h := infinitePi_inter_preimage_prodMk_comp_add_right (fun _ : ℕ ↦ P) .univ hZ hs
    simp only [univ_inter, setLIntegral_univ] at h
    calc Measure.infinitePi (fun _ : ℕ ↦ P) {ω | n + σ (Z ω) ((shift 𝓧)^[n] ω) < ⊤}
    _ = ∫⁻ ω, Measure.infinitePi (fun _ : ℕ ↦ P) {ω' | σ (Z ω) ω' < ⊤}
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
      rw [TauCeti.Probability.shift_iterate_eq_reindex]
      simpa [WithTop.add_lt_top] using h
    _ ≤ ∫⁻ ω, a (Z ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) :=
      lintegral_mono fun ω ↦ (hσ (Z ω)).measure_lt_top_le _ (infinitePi_mem_iidNull hP)
    _ ≤ α := ha _ (infinitePi_mem_iidNull hP)

/-! ### Stopping times and adapted sequential tests -/

/-- **A stopping time as an adapted sequential test.** A random time `τ : Ω → WithTop ℕ` is a
level-`α` sequential test exactly when the process `𝟙{τ ≤ n}`, which rejects from time `τ` on, is
a level-`α` sequential test in the sense of `ProbabilityTheory.IsSequentialTest`. -/
theorem isLevelStoppingTime_iff_isSequentialTest :
    IsLevelStoppingTime τ ℱ S α ↔
      IsSequentialTest (fun n ↦ {ω | τ ω ≤ n}.indicator 1) ℱ S α :=
  isLevelStoppingTime_iff_isTimeUniform.trans isSequentialTest_indicator_iff_isTimeUniform.symm

/-- A level-`α` sequential test `τ` gives the adapted level-`α` sequential test `𝟙{τ ≤ n}`. -/
theorem IsLevelStoppingTime.isSequentialTest (hτ : IsLevelStoppingTime τ ℱ S α) :
    IsSequentialTest (fun n ↦ {ω | τ ω ≤ n}.indicator 1) ℱ S α :=
  isLevelStoppingTime_iff_isSequentialTest.1 hτ

/-- **The first rejection time of a sequential test.** A `{0, 1}`-valued adapted process `φ` is a
level-`α` sequential test exactly when the first time `Function.hittingAfter (φ · ω) {1} 0` at which
it rejects is a level-`α` sequential test, as a stopping time: both reject on the same event. -/
theorem isSequentialTest_iff_isLevelStoppingTime_hittingAfter (hφ : Adapted ℱ φ)
    (h01 : ∀ n ω, φ n ω = 0 ∨ φ n ω = 1) :
    IsSequentialTest φ ℱ S α ↔ IsLevelStoppingTime (fun ω ↦ Function.hittingAfter (φ · ω) {1} 0) ℱ S
      α := by
  have h_lt_top : {ω | Function.hittingAfter (φ · ω) {1} 0 < ⊤} = {ω | ∃ n, φ n ω = 1} := by
    ext ω
    simp [lt_top_iff_ne_top, Function.hittingAfter_eq_top_iff]
  refine ⟨fun h ↦ ⟨hφ.isStoppingTime_hittingAfter (measurableSet_singleton 1), ?_⟩,
    fun h ↦ ⟨hφ, h01, ?_⟩⟩
  · simpa only [h_lt_top] using h.measure_exists_eq_one_le
  · simpa only [h_lt_top] using h.measure_lt_top_le

/-- The first time at which a level-`α` sequential test `φ` rejects is a level-`α` sequential
test, as a stopping time. -/
theorem IsSequentialTest.isLevelStoppingTime_hittingAfter (hφ : IsSequentialTest φ ℱ S α) :
    IsLevelStoppingTime (fun ω ↦ Function.hittingAfter (φ · ω) {1} 0) ℱ S α :=
  (isSequentialTest_iff_isLevelStoppingTime_hittingAfter hφ.adapted hφ.eq_zero_or_eq_one).1 hφ

/-! ### Sequential tests from e-variables, e-processes and p-processes -/

/-- **A sequential test that looks at the data once.** Let `X` be an e-variable known at the time
`n`. Rejecting at this time if `α⁻¹ ≤ X`, and never otherwise, is a level-`α` sequential test. -/
theorem IsEVar.isLevelStoppingTime_ite {X : Ω → ℝ≥0∞} (hX : IsEVar X S) {n : ℕ}
    (hXn : Measurable[ℱ n] X) (α : ℝ≥0∞) :
    IsLevelStoppingTime (fun ω ↦ if α⁻¹ ≤ X ω then (n : WithTop ℕ) else ⊤) ℱ S α where
  isStoppingTime := (isStoppingTime_const _ n).piecewise_of_le (fun _ ↦ by simp)
    (fun _ ↦ le_rfl) (fun _ ↦ le_top) (measurableSet_le measurable_const hXn)
  measure_lt_top_le P hP := by
    refine (measure_mono fun ω hω ↦ ?_).trans (hX.measure_inv_le_le hP α)
    refine of_not_not fun h : ¬ α⁻¹ ≤ X ω ↦ ?_
    simp [h] at hω

/-- **Thresholding an e-process** [RW, Fact 7.6]. The first time an e-process reaches `α⁻¹` is a
level-`α` sequential test, at every level `α`, `0` included: this is Ville's inequality for
e-processes, through the p-process `E⁻¹`. -/
theorem IsEProcess.isLevelStoppingTime_hittingAfter (hE : IsEProcess E ℱ S) (α : ℝ≥0∞) :
    IsLevelStoppingTime (fun ω ↦ Function.hittingAfter (E · ω) (Ici α⁻¹) 0) ℱ S α where
  isStoppingTime := hE.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  measure_lt_top_le P hP := by
    simpa [lt_top_iff_ne_top, Function.hittingAfter_eq_top_iff, ENNReal.inv_le_iff_inv_le] using
      hE.isPProcess_inv.measure_exists_le_le hP α

/-- **The e-process of a sequential test** [RW, Proposition 7.8]. A level-`α` sequential test `τ`
gives the e-process `α⁻¹ * 𝟙{τ ≤ n}`. -/
theorem IsLevelStoppingTime.isEProcess_inv_mul_indicator (hτ : IsLevelStoppingTime τ ℱ S α) :
    IsEProcess (fun n ω ↦ α⁻¹ * {ω | τ ω ≤ n}.indicator 1 ω) ℱ S :=
  hτ.isSequentialTest.isEProcess_inv_mul

/-- **Sequential tests are thresholded e-processes** [RW, Proposition 7.8 and Fact 7.6]. For a
level `α ≠ ∞`, a random time is a level-`α` sequential test exactly when it is the first time some
e-process reaches `α⁻¹`. -/
theorem isLevelStoppingTime_iff_exists_isEProcess (hα : α ≠ ∞) :
    IsLevelStoppingTime τ ℱ S α ↔ ∃ E, IsEProcess E ℱ S ∧ τ =
      (fun ω ↦ Function.hittingAfter (E · ω) (Ici α⁻¹) 0) := by
  refine ⟨fun hτ ↦ ⟨_, hτ.isEProcess_inv_mul_indicator, ?_⟩, fun ⟨E, hE, hτE⟩ ↦
    hτE ▸ hE.isLevelStoppingTime_hittingAfter α⟩
  -- `α⁻¹ * 𝟙{τ ≤ n}` reaches `α⁻¹` exactly from time `τ` on, since `α⁻¹ ≠ 0`
  exact funext fun ω ↦
    (hittingAfter_mul_indicator_setOf_le_apply (ENNReal.inv_ne_zero.2 hα) (by simp)).symm

/-- **Power one from an unbounded e-process.** For a level `α ≠ 0`, the first time an e-process
reaches `α⁻¹` is a level-`α` sequential test that is finite almost surely under every measure under
which the e-process is almost surely unbounded. -/
theorem IsEProcess.exists_isLevelStoppingTime_ae_lt_top (hE : IsEProcess E ℱ S) (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ ℱ S α ∧
      ∀ Q : Measure Ω, (∀ᵐ ω ∂Q, ⨆ n, E n ω = ∞) → ∀ᵐ ω ∂Q, τ ω < ⊤ := by
  refine ⟨_, hE.isLevelStoppingTime_hittingAfter α, fun Q hQ ↦ ?_⟩
  filter_upwards [hQ] with ω hω
  -- the threshold `α⁻¹` is finite, so it is exceeded by some value of the unbounded process
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hω ▸ ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hα))
  exact (Function.hittingAfter_le_of_mem n.zero_le (mem_Ici.2 hn.le)).trans_lt
    (WithTop.coe_lt_top n)

/-- **Thresholding a p-process** [RRLK, Proposition 11 (1)]. The first time a p-process is at
most `α` is a level-`α` sequential test. -/
theorem IsPProcess.isLevelStoppingTime_hittingAfter (hp : IsPProcess p ℱ S) (α : ℝ≥0∞) :
    IsLevelStoppingTime (fun ω ↦ Function.hittingAfter (p · ω) (Iic α) 0) ℱ S α where
  isStoppingTime := hp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  measure_lt_top_le P hP := by
    simpa [lt_top_iff_ne_top, Function.hittingAfter_eq_top_iff] using hp.measure_exists_le_le hP α

end ProbabilityTheory
