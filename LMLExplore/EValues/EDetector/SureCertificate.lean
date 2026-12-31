/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.EValues.EProcess.LevelStoppingTime
import LMLExplore.Analysis.PSeries
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.MeasureTheory.Integral.Pi.Basic
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.ProductMeasure.MarkovProperty
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Process.Stopping

/-!
# Sure certificates and bounded detection delays

Observations are i.i.d. on a measurable space `𝓧`, with a law in a null `S₁` before a change and in
a set `T₁` of alternatives after it. The pair `(S₁, T₁)` has a **sure certificate** when countably
many events of finitely many observations have probability zero under every law of the null, and
every alternative charges one of them. This file proves that a sure certificate is what is needed
for alarms whose delay is bounded over the scales of their average run lengths, and for sequential
tests of level zero [Ram26, Corollary 4.19; EVR26, Note 65, Section 1].

**From a certificate to alarms.** For countably many events `B i` of `n i` observations, let
`blockAlarm B` be the first time at which the last `n i` observations are in `B i`, for some `i`. It
is almost surely infinite under a law for which the events are null, and its robust Lorden delay
under `Q` is at most `n i / Q ^ n i (B i)` for every `i` with `n i ≠ 0`. The minimum of this alarm
and of a time `c ≠ 0` has mean `c` under the null
(`MeasureTheory.lintegral_toENNReal_min_natCast`), it is optional-horizon ARL-valid at the scale `c`
(`ProbabilityTheory.IsAlarm.isOptionallyARLValid_min_natCast`), and its delay is not larger.

**From alarms to a certificate.** Let the alarms `T k` be at most `n` with probabilities that tend
to `0` as `k → ∞`, uniformly over the null. Then one event `B` of `n` observations is null under
every law of the null and has probability at least `1 - C / (n + 1)` under every `Q`, where `C` is
the upper limit of the delays of the `T k`. The event does not depend on `Q`.

**Along a sequence of scales.** The delays need not be bounded over all scales. Let the alarms `T k`
satisfy the fixed-horizon bounds at scales `γ k` such that `∑ k, (γ k)⁻¹ ^ m` is finite for some
`m`. A finite lower limit of the delays of the `T k` under every alternative is then enough for a
sure certificate, with events of `m` blocks of `n` observations. The integer scales satisfy the
condition for `m = 2`.

**From the average run length alone.** Let the average run length of an alarm under `P` be at least
`γ`, with no other validity. Then, at some time `k` that is reached before the alarm with positive
probability, the alarm is raised within the next `n` observations with conditional probability at
most `(n + 1) / γ`. After a change at the time `k`, a bounded delay makes this event likely. Alarms
with large average run lengths and bounded delays thus give a sure certificate for the null `{P}`,
and for every null `S₁` whose laws are absolutely continuous with respect to one of finitely many
laws of `S₁`. For the countable null of
`LMLExplore/EValues/Examples/EDetector/OrdinaryAverageRunLength.lean`, such alarms exist and there
is no sure certificate.

## Main definitions

* `ProbabilityTheory.blockAlarm B`: the first block of observations in one of the events `B i`.
* `ProbabilityTheory.HasSureCertificate S₁ T₁`: the pair `(S₁, T₁)` has a sure certificate.

## Main statements

* `ProbabilityTheory.blockAlarm_le_natCast_iff`: the alarm `blockAlarm B` is raised by time `t`
  exactly when, at some time `1 ≤ s ≤ t`, the last observations are in one of the events `B i`.
* `ProbabilityTheory.infinitePi_blockAlarm_lt_top_eq_zero`,
  `ProbabilityTheory.lordenDelay_blockAlarm_le`: under the i.i.d. law of a probability measure for
  which the events are null, the alarm `blockAlarm B` is almost surely never raised; its robust
  Lorden delay under a probability measure `Q` is at most `n i / Q ^ n i (B i)` for every `i` with
  `n i ≠ 0`.
* `ProbabilityTheory.exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lordenDelay_div_le`: from
  stopping times with the fixed-horizon bound, at scales that tend to infinity, to one event of `n`
  observations for each `n`, for a null of probability measures.
* `ProbabilityTheory.exists_measurable_lintegral_pi_le_and_one_sub_lordenDelay_div_le`: from a
  stopping time of mean at least `c < ∞` under the i.i.d. law of `P ∈ S₁` to one function `φ ≤ 1` of
  `n` observations, with mean at most `(n + 1) / c` under `P ^ n` and at least `1 - J / (n + 1)`
  under `Q ^ n`, for every probability measure `Q`, with `J` the robust Lorden delay under `Q`.
* `ProbabilityTheory.HasSureCertificate.mono_ac`, `ProbabilityTheory.HasSureCertificate.union`,
  `ProbabilityTheory.hasSureCertificate_iff_forall_singleton`: for σ-finite laws, a sure certificate
  is one for all laws that are absolutely continuous with respect to a law of the null, two nulls
  with sure certificates have one for their union, and a finite null has one exactly when each of
  its laws has one.
* `ProbabilityTheory.HasSureCertificate.notMem_iidSaturation`: an alternative `Q ≠ 0` of a pair with
  a sure certificate is not in the i.i.d. saturation of the null.
* `ProbabilityTheory.hasSureCertificate_of_isFixedHorizonARLValid`,
  `ProbabilityTheory.hasSureCertificate_of_isFixedHorizonARLValid_natCast`: for a null and
  alternatives that are probability measures, fixed-horizon ARL-valid alarms with a finite lower
  limit of the delays, along scales with a finite `∑ k, (γ k)⁻¹ ^ m` or along the integers, give a
  sure certificate.
* `ProbabilityTheory.hasSureCertificate_of_le_robustARL`,
  `ProbabilityTheory.hasSureCertificate_of_natCast_le_robustARL`: the same for stopping times that
  only have robust average run lengths at least `γ k`, for a null whose laws are absolutely
  continuous with respect to one of finitely many laws of the null.
* `ProbabilityTheory.hasSureCertificate_iff_exists_le_robustARL`: for such a null, a sure
  certificate is equivalent to alarms with robust average run lengths at least `γ` and delays
  bounded over the scales `γ ≥ 2`.
* `ProbabilityTheory.hasSureCertificate_tfae`: for a null and alternatives that are probability
  measures, the equivalence of a sure certificate, of delays bounded over the scales for
  optional-horizon and for fixed-horizon ARL-valid alarms, of a test of level zero with finite
  expected numbers of observations under the alternatives, and of tests of all levels with bounded
  expected numbers of observations.

## Implementation notes

[Ram26, Corollary 4.19] and [EVR26, Note 65] use countably many events of any numbers of
observations. The union of the events with the same number `n` of observations is one event, so the
definition asks for one event for each `n`; `ProbabilityTheory.hasSureCertificate_of_countable` is
the form with countably many events.

`ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_pi_eq_zero` gives the alarms of a sure
certificate as threshold rules of one e-detector, with a delay at most `2 n i / Q ^ n i (B i)`. The
alarms of this file are defined directly, as the minimum of `blockAlarm B` and of a fixed time, and
the bound on their delays does not have the factor `2`.

The hypothesis on the null in the results from the average run length alone,
`∀ P ∈ S₁, ∃ P' ∈ D, P ≪ P'` for a finite `D ⊆ S₁`, holds for a finite null, with `D = S₁`. The
scales of these results are in `ℝ≥0`, since an alarm of infinite mean satisfies the hypothesis at
every finite scale.

The statements are adapted from `EValuesResearch/Results/DelayCertificates.lean` and the files
`FirstBlock.lean`, `IntegerScales.lean` and `AverageRunLength.lean` of
`EValuesResearch/Results/DelayCertificates/` in `RemyDegenne/evalues_research` at commit `6db2ef6`,
where the alarms can also use auxiliary variables.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2, Corollary 4.19.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 65, Section 1.
-/

public section

open MeasureTheory Filter Set
open TauCeti.Probability (shift)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓧 ι : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ S₁' T₁ T₁' : Set (Measure 𝓧)}

/-! ### The first block in one of countably many events -/

section BlockAlarm

variable {n : ι → ℕ} {B : (i : ι) → Set (Fin (n i) → 𝓧)}

/-- The **first block in one of the events `B i`** of `n i` observations: the first time `t ≥ 1` at
which, for some `i` with `n i ≤ t`, the last `n i` observations are in `B i`, and `⊤` if there is
none. -/
noncomputable def blockAlarm (B : (i : ι) → Set (Fin (n i) → 𝓧)) : (ℕ → 𝓧) → WithTop ℕ :=
  fun ω ↦ Function.hittingAfter
    (fun t ↦ {ω | ∃ i, n i ≤ t ∧ initSeg (n i) ((shift 𝓧)^[t - n i] ω) ∈ B i}.indicator
    (fun _ ↦ (1 : ℝ)) ω) {1} 1

/-- The alarm `blockAlarm B` is raised exactly when, at some time `t ≥ 1`, the last observations
are in one of the events `B i`. -/
theorem blockAlarm_lt_top_iff {ω : ℕ → 𝓧} :
    blockAlarm B ω < ⊤ ↔
      ∃ t ≥ 1, ∃ i, n i ≤ t ∧ initSeg (n i) ((shift 𝓧)^[t - n i] ω) ∈ B i :=
  hittingAfter_indicator_lt_top_iff _ 1 ω

/-- The alarm `blockAlarm B` is raised by time `t` exactly when, at some time `s` with
`1 ≤ s ≤ t`, the last observations are in one of the events `B i`. -/
theorem blockAlarm_le_natCast_iff {ω : ℕ → 𝓧} {t : ℕ} :
    blockAlarm B ω ≤ t ↔
      ∃ s, 1 ≤ s ∧ s ≤ t ∧ ∃ i, n i ≤ s ∧ initSeg (n i) ((shift 𝓧)^[s - n i] ω) ∈ B i := by
  rw [blockAlarm, Nat.cast_withTop, Function.hittingAfter_le_iff]
  simp [and_assoc]

/-- Whatever the first `k` observations `x`, the alarm `blockAlarm B` is raised at the latest at the
end of every block of `n i ≠ 0` of the next observations `y` that is in `B i`. -/
theorem blockAlarm_appendSeq_le {i : ι} (hn : n i ≠ 0) {k q : ℕ} {x : Fin k → 𝓧} {y : ℕ → 𝓧}
    (hy : seqBlock (n i) q y ∈ B i) :
    blockAlarm B (appendSeq x y) ≤ (k + (q + 1) * n i : ℕ) := by
  have hpos : 0 < (q + 1) * n i := by positivity
  have hle : n i ≤ (q + 1) * n i := Nat.le_mul_of_pos_left _ q.succ_pos
  refine blockAlarm_le_natCast_iff.2 ⟨k + (q + 1) * n i, by omega, le_rfl, i, by omega, ?_⟩
  -- the last `n i` observations at the time `k + (q + 1) * n i` are the block `q` of `y`
  rwa [show k + (q + 1) * n i - n i = k + q * n i by rw [add_one_mul]; omega,
    ← seqBlock_shift_iterate, shift_iterate_appendSeq]

/-- For countably many measurable events, `blockAlarm B` is an alarm of the observations. -/
theorem isAlarm_blockAlarm [Countable ι] (hB : ∀ i, MeasurableSet (B i)) :
    IsAlarm (blockAlarm B) Filtration.piLT := by
  refine isAlarm_hittingAfter (fun t ↦ measurable_const.indicator ?_) (measurableSet_singleton 1)
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun i ↦ ?_
  by_cases hi : n i ≤ t
  · exact (MeasurableSet.const _).inter (((Filtration.measurable_piLT_initSeg le_rfl).comp
      (measurable_piLT_shift_iterate (Nat.sub_add_cancel hi).le)) (hB i))
  · simp [hi]

/-- The alarm `blockAlarm B` is almost surely never raised under the i.i.d. law of every `P` for
which the events `B i` are null. -/
theorem infinitePi_blockAlarm_lt_top_eq_zero [Countable ι] {P : Measure 𝓧} [IsProbabilityMeasure P]
    (hP : ∀ i, Measure.pi (fun _ : Fin (n i) ↦ P) (B i) = 0) :
    Measure.infinitePi (fun _ : ℕ ↦ P) {ω | blockAlarm B ω < ⊤} = 0 := by
  simp only [blockAlarm_lt_top_iff, ofPred_exists, ofPred_and]
  refine measure_iUnion_null fun t ↦ measure_inter_null_of_null_right _
    (measure_iUnion_null fun i ↦ measure_inter_null_of_null_right _ ?_)
  -- under an i.i.d. law, the last `n i` observations have the law of the first ones
  exact ((measurePreserving_initSeg (fun _ ↦ P) (n i)).comp
    (measurePreserving_shift_iterate P (t - n i))).quasiMeasurePreserving.preimage_null (hP i)

/-- The robust Lorden delay of `blockAlarm B` under a probability measure `Q` is at most
`n i / Q ^ n i (B i)`, for every `i` such that `B i` is a measurable event of `n i ≠ 0`
observations. -/
theorem lordenDelay_blockAlarm_le {i : ι} (hn : n i ≠ 0) (hB : MeasurableSet (B i))
    (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    lordenDelay (blockAlarm B) S₁ Q ≤ n i / Measure.pi (fun _ : Fin (n i) ↦ Q) (B i) :=
  lordenDelay_le_iff.2 fun _ _ _ ↦ essSup_le_of_ae_le _ (ae_of_all _ fun _ ↦
    lintegral_toENNReal_appendSeq_sub_le_div Q hn hB fun _ _ ↦ blockAlarm_appendSeq_le hn)

end BlockAlarm

/-! ### Events of finitely many observations from alarms -/

/-- **The event that an alarm is raised by time `n`.** For a stopping time `T` of the observations,
some measurable function `φ ≤ 1` of `n` observations has mean `R^∞ {T ≤ n}` under `R ^ n`, for every
probability measure `R`, and this mean is at least `1 - C / (n + 1)`, with `C` the expectation of
`T` under the i.i.d. law of `R`. -/
private lemma exists_measurable_lintegral_pi_eq_measure_le {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime Filtration.piLT T) (n : ℕ) :
    ∃ φ : (Fin n → 𝓧) → ℝ≥0∞, Measurable φ ∧ φ ≤ 1 ∧
      ∀ (R : Measure 𝓧) [IsProbabilityMeasure R],
        ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) =
          Measure.infinitePi (fun _ : ℕ ↦ R) {ω | T ω ≤ n} ∧
        1 - (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi fun _ : ℕ ↦ R) / (n + 1) ≤
          ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ R := by
  obtain ⟨A, hAm, hA⟩ :=
    exists_measurableSet_pi_eq_infinitePi_of_piLT (hT.measurableSet_le_natCast n)
  have hAR (R : Measure 𝓧) [IsProbabilityMeasure R] :=
    (lintegral_indicator_one hAm).trans (hA fun _ ↦ R)
  refine ⟨A.indicator 1, measurable_one.indicator hAm, indicator_le_self' fun _ _ ↦ zero_le,
    fun R _ ↦ ⟨hAR R, ?_⟩⟩
  -- Markov's inequality for the time `T`
  rw [hAR R]
  simpa using measure_univ_sub_lintegral_toENNReal_div_le
    (μ := Measure.infinitePi fun _ : ℕ ↦ R) hT.measurable'.aemeasurable n

/-- **From alarms to one event.** Let the stopping times `T k` of the observations be at most `n`
with probability at most `a k` under the i.i.d. law of every `P ∈ S₁`, with `a k → 0`. Then there is
an event `B` of `n` observations, null under `P ^ n` for every `P ∈ S₁`, such that
`1 - C / (n + 1) ≤ Q ^ n (B)` for every probability measure `Q`, with `C` the upper limit of the
expectations of the `T k` under the i.i.d. law of `Q`. The event does not depend on `Q`. -/
theorem exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lintegral_div_le
    {T : ℕ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ k, IsStoppingTime Filtration.piLT (T k)) {n : ℕ}
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (hTa : ∀ k, ∀ P ∈ S₁, Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T k ω ≤ n} ≤ a k) :
    ∃ B : Set (Fin n → 𝓧), MeasurableSet B ∧
      (∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) B = 0) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        1 - limsup (fun k ↦ ∫⁻ ω, ENat.toENNReal (T k ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q) atTop /
          (n + 1) ≤ Measure.pi (fun _ : Fin n ↦ Q) B := by
  choose φ hφ hφ1 hφR using fun k ↦ exists_measurable_lintegral_pi_eq_measure_le (hT k) n
  obtain ⟨B, hB, hB0, hBlim⟩ := exists_measurableSet_measure_eq_zero_and_liminf_lintegral_le
    (S := sampleNull S₁ n) hφ hφ1 ha fun k ↦ forall_mem_sampleNull.2 fun P hP ↦ by
      have := hS₁ P hP
      exact (hφR k P).1.trans_le (hTa k P hP)
  refine ⟨B, hB, forall_mem_sampleNull.1 hB0, fun Q _ ↦ le_trans ?_ (hBlim _)⟩
  have hlim (c : ℕ → ℝ≥0∞) :
      1 - limsup c atTop / (n + 1) = liminf (fun k ↦ 1 - c k / (n + 1)) atTop := by
    simp only [div_eq_mul_inv]
    rw [ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top,
      ENNReal.limsup_mul_const_of_ne_top (by simp), mul_comm]
  rw [hlim]
  exact liminf_le_liminf (.of_forall fun k ↦ (hφR k Q).2)

/-- **From a bounded delay to one event** [EVR26, Note 65, Section 1]. Let the stopping times `T k`
of the observations satisfy the fixed-horizon bound `γ k * P {T k ≤ n} ≤ n` under the i.i.d. law of
every `P ∈ S₁`, for scales `γ k` that tend to infinity. Then there is an event `B` of `n`
observations, null under `P ^ n` for every `P ∈ S₁`, such that `1 - C / (n + 1) ≤ Q ^ n (B)` for
every probability measure `Q`, with `C` the upper limit of the robust Lorden delays of the `T k`
under `Q`. The event does not depend on `Q`. -/
theorem exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lordenDelay_div_le
    {T : ℕ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ k, IsStoppingTime Filtration.piLT (T k)) {n : ℕ}
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℕ → ℝ≥0∞} (hγ : Tendsto γ atTop (𝓝 ∞))
    (hTγ : ∀ k, ∀ P ∈ iidNull S₁, γ k * P {ω | T k ω ≤ n} ≤ n) :
    ∃ B : Set (Fin n → 𝓧), MeasurableSet B ∧
      (∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) B = 0) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        1 - limsup (fun k ↦ lordenDelay (T k) S₁ Q) atTop / (n + 1) ≤
          Measure.pi (fun _ : Fin n ↦ Q) B := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · exact ⟨univ, .univ, by simp, fun Q _ ↦ by simp⟩
  have ha : Tendsto (fun k ↦ (n + 1) / γ k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div (a := (n + 1 : ℝ≥0∞)) hγ (.inr (by simp))
  have hTa (k : ℕ) (P : Measure 𝓧) (hP : P ∈ S₁) :
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T k ω ≤ n} ≤ (n + 1) / γ k := by
    rw [ENNReal.le_div_iff_mul_le (.inr (by simp)) (.inr (by simp)), mul_comm]
    exact (hTγ k _ (infinitePi_mem_iidNull hP)).trans le_self_add
  obtain ⟨B, hB, hB0, hBQ⟩ := exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lintegral_div_le
    hT hS₁ ha hTa
  refine ⟨B, hB, hB0, fun Q _ ↦ le_trans ?_ (hBQ Q)⟩
  gcongr 1 - ?_ / _
  exact limsup_le_limsup (.of_forall fun k ↦ lintegral_le_lordenDelay hP₀)

/-! ### Functions of finitely many observations from the average run length -/

/-- **From a large average run length to one function of `n` observations** [EVR26, Note 65,
Section 1]. Let `T` be a stopping time of the observations whose expectation under the i.i.d. law of
a probability measure `P ∈ S₁` is at least `c < ∞`. Then some measurable function `φ ≤ 1` of `n`
observations has mean at most `(n + 1) / c` under `P ^ n`, and mean at least `1 - J / (n + 1)` under
`Q ^ n` for every probability measure `Q`, with `J` the robust Lorden delay of `T` under `Q`. The
function does not depend on `Q`. -/
theorem exists_measurable_lintegral_pi_le_and_one_sub_lordenDelay_div_le
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T) {P : Measure 𝓧}
    [IsProbabilityMeasure P] (hP : P ∈ S₁) (n : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hcT : c ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi fun _ : ℕ ↦ P) :
    ∃ φ : (Fin n → 𝓧) → ℝ≥0∞, Measurable φ ∧ φ ≤ 1 ∧
      ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ (n + 1) / c ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        1 - lordenDelay T S₁ Q / (n + 1) ≤ ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · -- a time of mean `0`: the constant function `1`
    refine ⟨1, measurable_one, le_rfl, ?_, fun Q _ ↦ by simp⟩
    rw [ENNReal.div_zero (by simp)]
    exact le_top
  -- Step 1: after some time `k`, given `{k < T}`, the time `T` is rarely at most `k + n`
  have hlt : n / ((n + 1) / c) * Measure.infinitePi (fun _ : ℕ ↦ P) univ <
      ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi fun _ : ℕ ↦ P := by
    rw [measure_univ, mul_one]
    refine (ENNReal.div_lt_of_lt_mul ?_).trans_le hcT
    rw [ENNReal.mul_div_cancel hc0 hc]
    exact ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero
  obtain ⟨k, hk0, hk⟩ := exists_measure_lt_ne_zero_and_cond_le hT.measurable'.aemeasurable hlt
  -- Step 2: the probability of `{T ≤ k + n}` given the next `n` observations, for a past that has
  -- its law given `{k < T}`
  set H := {ω | (k : WithTop ℕ) < T ω}
  have hH : MeasurableSet[Filtration.piLT k] H := hT.measurableSet_natCast_lt k
  set A := {p : (Fin k → 𝓧) × (ℕ → 𝓧) | T (appendSeq p.1 p.2) ≤ (k + n : ℕ)}
  have hA : MeasurableSet A := measurable_appendSeq k (hT.measurable' measurableSet_Iic)
  have := cond_isProbabilityMeasure hk0
  obtain ⟨φ, hφ, hφ1, -, hφint⟩ := exists_measurable_lintegral_pi_eq_prod_infinitePi
    ((Measure.infinitePi fun _ : ℕ ↦ P)[|H].map (initSeg k)) (A := A)
    (measurable_piLT_appendSeq k n (hT.measurableSet_le_natCast (k + n)))
  have hφR (R : Measure 𝓧) [IsProbabilityMeasure R] : ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) =
      ∫⁻ ω, Measure.infinitePi (fun _ : ℕ ↦ R) (Prod.mk (initSeg k ω) ⁻¹' A)
        ∂(Measure.infinitePi fun _ : ℕ ↦ P)[|H] := by
    rw [hφint fun _ ↦ R, Measure.prod_apply hA,
      lintegral_map (measurable_measure_prodMk_left hA) (measurable_initSeg k)]
  refine ⟨φ, hφ, hφ1, ?_, fun Q _ ↦ ?_⟩
  · -- without a change, this is the conditional probability of `{T ≤ k + n}` given `{k < T}`
    have hpre : (fun ω ↦ (initSeg k ω, fun i ↦ ω (i + k))) ⁻¹' A = {ω | T ω ≤ (k + n : ℕ)} := by
      ext ω
      simp only [A, mem_preimage, mem_ofPred_eq, Nat.add_comm _ k, appendSeq_initSeg]
    rwa [hφR P, lintegral_cond, ← infinitePi_inter_preimage_prodMk_comp_add_right (fun _ ↦ P) hH
      (Filtration.measurable_piLT_initSeg le_rfl) hA, hpre,
      ← cond_apply (Filtration.piLT.le k _ hH)]
  · -- after a change to `Q`, the delay bounds the probability of `{k + n < T}` given the past
    rw [hφR Q]
    calc 1 - lordenDelay T S₁ Q / (n + 1)
    _ = ∫⁻ _, (1 - lordenDelay T S₁ Q / (n + 1)) ∂(Measure.infinitePi fun _ : ℕ ↦ P)[|H] := by simp
    _ ≤ _ := lintegral_mono_ae (cond_absolutelyContinuous.ae_le
      ((measurePreserving_initSeg (fun _ ↦ P) k).quasiMeasurePreserving.ae
        (ae_one_sub_lordenDelay_div_le_measure_le hT.measurable' hP Q k n)))

/-! ### Sure certificates -/

/-- The pair of a null `S₁` and of a set `T₁` of alternatives has a **sure certificate**
[Ram26, Corollary 4.19]: there are measurable events `B n` of `n` observations, `n ∈ ℕ`, with
probability zero under `P ^ n` for every `P ∈ S₁`, such that every `Q ∈ T₁` gives a positive
probability to one of them. The events do not depend on `Q`. One event for each `n` is enough for
countably many events of finitely many observations, by
`ProbabilityTheory.hasSureCertificate_of_countable`. -/
def HasSureCertificate (S₁ T₁ : Set (Measure 𝓧)) : Prop :=
  ∃ B : (n : ℕ) → Set (Fin n → 𝓧), (∀ n, MeasurableSet (B n)) ∧
    (∀ n, ∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) (B n) = 0) ∧
    ∀ Q ∈ T₁, ∃ n, Measure.pi (fun _ : Fin n ↦ Q) (B n) ≠ 0

/-- A sure certificate is the existence of measurable events `B n` of `n` observations, null under
the null, one of which every alternative charges. -/
theorem hasSureCertificate_def : HasSureCertificate S₁ T₁ ↔
    ∃ B : (n : ℕ) → Set (Fin n → 𝓧), (∀ n, MeasurableSet (B n)) ∧
      (∀ n, ∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) (B n) = 0) ∧
      ∀ Q ∈ T₁, ∃ n, Measure.pi (fun _ : Fin n ↦ Q) (B n) ≠ 0 :=
  Iff.rfl

/-- **Countably many events give a sure certificate.** Let `B i` be countably many measurable events
of `n i` observations, null under `P ^ n i` for every `P ∈ S₁`, such that every `Q ∈ T₁` gives a
positive probability to one of them. Then the pair of `S₁` and `T₁` has a sure certificate. -/
theorem hasSureCertificate_of_countable [Countable ι] {n : ι → ℕ}
    {B : (i : ι) → Set (Fin (n i) → 𝓧)} (hB : ∀ i, MeasurableSet (B i))
    (hnull : ∀ i, ∀ P ∈ S₁, Measure.pi (fun _ : Fin (n i) ↦ P) (B i) = 0)
    (hpos : ∀ Q ∈ T₁, ∃ i, Measure.pi (fun _ : Fin (n i) ↦ Q) (B i) ≠ 0) :
    HasSureCertificate S₁ T₁ := by
  -- the union of the events of `m` observations
  refine ⟨fun m ↦ ⋃ (i : ι) (h : n i = m), (fun x j ↦ x (Fin.cast h j)) ⁻¹' B i, fun m ↦ ?_,
    fun m P hP ↦ measure_iUnion_null fun i ↦ measure_iUnion_null fun h ↦ ?_, fun Q hQ ↦ ?_⟩
  · exact .iUnion fun i ↦ .iUnion fun h ↦ (by fun_prop : Measurable _) (hB i)
  · subst h
    exact hnull i P hP
  · obtain ⟨i, hi⟩ := hpos Q hQ
    refine ⟨n i, fun h0 ↦ hi (measure_mono_null ?_ h0)⟩
    exact fun x hx ↦ mem_iUnion₂.2 ⟨i, rfl, hx⟩

namespace HasSureCertificate

/-- A sure certificate is one for a smaller null and fewer alternatives. -/
@[gcongr]
theorem mono (hS : S₁' ⊆ S₁) (hT : T₁' ⊆ T₁) (h : HasSureCertificate S₁ T₁) :
    HasSureCertificate S₁' T₁' := by
  obtain ⟨B, hB, hnull, hpos⟩ := h
  exact ⟨B, hB, fun n P hP ↦ hnull n P (hS hP), fun Q hQ ↦ hpos Q (hT hQ)⟩

/-- For σ-finite laws, a sure certificate is one for every null whose laws are absolutely continuous
with respect to a law of the first null. -/
theorem mono_ac (h : HasSureCertificate S₁ T₁) (hS₁ : ∀ P ∈ S₁, SigmaFinite P)
    (hS₁' : ∀ P ∈ S₁', SigmaFinite P) (hac : ∀ P ∈ S₁', ∃ P' ∈ S₁, P ≪ P') :
    HasSureCertificate S₁' T₁ := by
  obtain ⟨B, hB, hnull, hpos⟩ := h
  refine ⟨B, hB, fun n P hP ↦ ?_, hpos⟩
  obtain ⟨P', hP', hPP'⟩ := hac P hP
  have := hS₁' P hP
  have := hS₁ P' hP'
  exact Measure.AbsolutelyContinuous.pi (fun _ ↦ hPP') (hnull n P' hP')

/-- **Two nulls.** For σ-finite laws, if two nulls have a sure certificate for the same
alternatives, so does their union. -/
theorem union (h : HasSureCertificate S₁ T₁) (h' : HasSureCertificate S₁' T₁)
    (hS : ∀ P ∈ S₁ ∪ S₁', SigmaFinite P) (hT₁ : ∀ Q ∈ T₁, SigmaFinite Q) :
    HasSureCertificate (S₁ ∪ S₁') T₁ := by
  obtain ⟨B, hB, hnull, hpos⟩ := h
  obtain ⟨B', hB', hnull', hpos'⟩ := h'
  -- a block in `B n` followed by a block in `B' n'`
  refine hasSureCertificate_of_countable (ι := ℕ × ℕ) (n := fun i ↦ i.1 + i.2)
    (B := fun i ↦ MeasurableEquiv.piFinAppend 𝓧 i.1 i.2 '' (B i.1 ×ˢ B' i.2))
    (fun i ↦ (MeasurableEquiv.measurableSet_image _).2 ((hB _).prod (hB' _)))
    (fun i P hP ↦ ?_) fun Q hQ ↦ ?_
  · have := hS P hP
    rw [measure_piFinAppend_image_prod, mul_eq_zero]
    exact hP.imp (hnull _ P) (hnull' _ P)
  · have := hT₁ Q hQ
    obtain ⟨n, hn⟩ := hpos Q hQ
    obtain ⟨n', hn'⟩ := hpos' Q hQ
    exact ⟨(n, n'), by rw [measure_piFinAppend_image_prod]; exact mul_ne_zero hn hn'⟩

/-- An alternative of a pair with a sure certificate is not absolutely continuous with respect to a
law of the null. -/
theorem not_absolutelyContinuous (h : HasSureCertificate S₁ T₁) {P Q : Measure 𝓧} [SigmaFinite P]
    [SigmaFinite Q] (hP : P ∈ S₁) (hQ : Q ∈ T₁) : ¬ Q ≪ P := by
  obtain ⟨B, -, hnull, hpos⟩ := h
  obtain ⟨n, hn⟩ := hpos Q hQ
  exact fun hQP ↦ hn (Measure.AbsolutelyContinuous.pi (fun _ ↦ hQP) (hnull n P hP))

/-- **No sure certificate against the i.i.d. saturation.** A nonzero alternative of a pair with a
sure certificate is not in the i.i.d. saturation of the null. -/
theorem notMem_iidSaturation (h : HasSureCertificate S₁ T₁) {Q : Measure 𝓧} [NeZero Q]
    (hQ : Q ∈ T₁) : Q ∉ iidSaturation S₁ := by
  intro hsat
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁
  · exact NeZero.ne Q (by simpa using hsat)
  · obtain ⟨B, hB, hnull, hpos⟩ := h
    obtain ⟨n, hn⟩ := hpos Q hQ
    exact hn (nonpos_iff_eq_zero.1 ((measure_pi_le_iSup_of_mem_iidSaturation hS₁ hsat
      (hB n)).trans (iSup₂_le fun P hP ↦ (hnull n P hP).le)))

/-- The events of a sure certificate can be used from one observation on: every alternative charges
one of them with `n ≠ 0`. -/
theorem exists_ne_zero (h : HasSureCertificate S₁ T₁) (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) :
    ∃ B : (n : ℕ) → Set (Fin n → 𝓧), (∀ n, MeasurableSet (B n)) ∧
      (∀ n, ∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) (B n) = 0) ∧
      ∀ Q ∈ T₁, ∃ n ≠ 0, Measure.pi (fun _ : Fin n ↦ Q) (B n) ≠ 0 := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · refine ⟨fun _ ↦ univ, fun _ ↦ .univ, by simp, fun Q hQ ↦ ⟨1, one_ne_zero, ?_⟩⟩
    have := hT₁ Q hQ
    simp
  · obtain ⟨B, hB, hnull, hpos⟩ := h
    refine ⟨B, hB, hnull, fun Q hQ ↦ ?_⟩
    obtain ⟨n, hn⟩ := hpos Q hQ
    refine ⟨n, fun h0 ↦ hn ?_, hn⟩
    -- all the laws of an empty sample are equal
    subst h0
    rw [Measure.pi_of_empty, ← Measure.pi_of_empty (fun _ : Fin 0 ↦ P)]
    exact hnull 0 P hP

/-- **One alarm from a sure certificate** [EVR26, Note 65, Section 1]: an alarm of the observations
that is almost surely never raised under the null, and whose robust Lorden delay is finite under
every alternative, for all pre-change laws. -/
theorem exists_isAlarm (h : HasSureCertificate S₁ T₁) (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) :
    ∃ A : (ℕ → 𝓧) → WithTop ℕ, IsAlarm A Filtration.piLT ∧
      (∀ P ∈ iidNull S₁, P {ω | A ω < ⊤} = 0) ∧
      ∀ (S : Set (Measure 𝓧)), ∀ Q ∈ T₁, lordenDelay A S Q ≠ ∞ := by
  obtain ⟨B, hB, hnull, hpos⟩ := h.exists_ne_zero hT₁
  -- the first block in one of the events of at least one observation
  refine ⟨blockAlarm (ι := {n : ℕ // n ≠ 0}) (n := (↑)) fun i ↦ B i,
    isAlarm_blockAlarm fun i ↦ hB i, forall_mem_iidNull.2 fun P hP ↦ ?_, fun S Q hQ ↦ ?_⟩
  · have := hS₁ P hP
    exact infinitePi_blockAlarm_lt_top_eq_zero fun i ↦ hnull i P hP
  · have := hT₁ Q hQ
    obtain ⟨n, hn, hQn⟩ := hpos Q hQ
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top n) hQn)
      (lordenDelay_blockAlarm_le (ι := {n : ℕ // n ≠ 0}) (n := (↑)) (B := fun i ↦ B i)
        (i := ⟨n, hn⟩) hn (hB n) S Q)

end HasSureCertificate

/-- **Sure certificates for a finite null.** For a finite null and σ-finite laws, there is a sure
certificate exactly when there is one for each law of the null. -/
theorem hasSureCertificate_iff_forall_singleton (hfin : S₁.Finite)
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hT₁ : ∀ Q ∈ T₁, SigmaFinite Q) :
    HasSureCertificate S₁ T₁ ↔ ∀ P ∈ S₁, HasSureCertificate {P} T₁ := by
  refine ⟨fun h P hP ↦ h.mono (singleton_subset_iff.2 hP) subset_rfl, fun h ↦ ?_⟩
  induction S₁, hfin using Set.Finite.induction_on with
  | empty =>
    refine ⟨fun _ ↦ univ, fun _ ↦ .univ, by simp, fun Q hQ ↦ ⟨0, ?_⟩⟩
    have := hT₁ Q hQ
    simp
  | insert _ _ ih =>
    rw [← singleton_union] at hS₁ ⊢
    exact (h _ (mem_insert _ _)).union (ih (fun P hP ↦ hS₁ P (.inr hP)) fun P hP ↦ h P (.inr hP))
      hS₁ hT₁

/-! ### Sure certificates from alarms along a sequence of scales -/

/-- **From functions to a sure certificate.** For every number `n` of observations, let `φ k ≤ 1` be
measurable functions of `n` observations with means at most `(n + 1) / γ k` under the laws of the
null and at least `1 - C k Q / (n + 1)` under every probability measure `Q`. If `∑ k, (γ k)⁻¹ ^ m`
is finite for some `m` and the lower limit of `C k Q` is finite for every alternative `Q`, then
there is a sure certificate. -/
private lemma hasSureCertificate_of_lintegral_pi_le (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) {γ : ℕ → ℝ≥0∞} {m : ℕ}
    (hγ : ∑' k, (γ k)⁻¹ ^ m ≠ ∞) {C : ℕ → Measure 𝓧 → ℝ≥0∞}
    (hC : ∀ Q ∈ T₁, liminf (fun k ↦ C k Q) atTop ≠ ∞)
    (h : ∀ n k : ℕ, ∃ φ : (Fin n → 𝓧) → ℝ≥0∞, Measurable φ ∧ φ ≤ 1 ∧
      (∀ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ (n + 1) / γ k) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        1 - C k Q / (n + 1) ≤ ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q) :
    HasSureCertificate S₁ T₁ := by
  choose φ hφ hφ1 hφP hφQ using h
  choose B hB hB0 hBlim using fun n ↦
    exists_measurableSet_pi_eq_zero_and_limsup_lintegral_pow_le (hφ n) (hφ1 n) (Fin m)
  simp only [Fintype.card_fin] at hB0 hBlim
  -- `m` blocks of `n` observations are `m * n` observations
  have hpi (n : ℕ) (R : Measure 𝓧) [IsProbabilityMeasure R] :
      Measure.pi (fun _ : Fin (m * n) ↦ R) ((MeasurableEquiv.piFinProdFin 𝓧 m n).symm ⁻¹' B n) =
        Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ R) (B n) :=
    (measurePreserving_piFinProdFin R m n).symm.measure_preimage_equiv _
  refine hasSureCertificate_of_countable (n := fun n ↦ m * n)
    (fun n ↦ (MeasurableEquiv.piFinProdFin 𝓧 m n).symm.measurable (hB n)) (fun n P hP ↦ ?_)
    fun Q hQ ↦ ?_
  · have := hS₁ P hP
    rw [hpi]
    refine hB0 n _ (ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := ((n : ℝ≥0∞) + 1) ^ m)
      (by finiteness) hγ) ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    simp only [← mul_pow, ← div_eq_mul_inv]
    gcongr
    exact hφP n k P hP
  · have := hT₁ Q hQ
    obtain ⟨c, hc, hctop⟩ := exists_between (hC Q hQ).lt_top
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hctop.ne
    refine ⟨n, ((ENNReal.pow_pos (a := 1 - c / (n + 1)) (tsub_pos_of_lt
      (ENNReal.div_lt_of_lt_mul' ?_)) m).trans_le ?_).ne'⟩
    · rw [mul_one]
      exact hn.trans_le le_self_add
    · rw [hpi]
      refine le_trans (le_limsup_of_frequently_le ?_ (by isBoundedDefault)) (hBlim n _)
      refine (frequently_lt_of_liminf_lt (by isBoundedDefault) hc).mono fun k hk ↦ ?_
      gcongr
      exact (tsub_le_tsub_left (by gcongr) 1).trans (hφQ n k Q)

/-- If, for every `n`, some event of `n` observations is null under the null and has probability at
least `1 - C Q / (n + 1)` under every probability measure `Q`, with `C Q` finite for the
alternatives, then these events are a sure certificate. -/
private lemma hasSureCertificate_of_one_sub_div_le (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) {C : Measure 𝓧 → ℝ≥0∞} (hC : ∀ Q ∈ T₁, C Q ≠ ∞)
    (h : ∀ n : ℕ, ∃ B : Set (Fin n → 𝓧), MeasurableSet B ∧
      (∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) B = 0) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        1 - C Q / (n + 1) ≤ Measure.pi (fun _ : Fin n ↦ Q) B) :
    HasSureCertificate S₁ T₁ := by
  refine hasSureCertificate_of_lintegral_pi_le hS₁ hT₁ (γ := fun _ ↦ ∞) (m := 1) (by simp)
    (C := fun _ ↦ C) (by simpa using hC) fun n _ ↦ ?_
  obtain ⟨B, hB, hnull, hBQ⟩ := h n
  refine ⟨B.indicator 1, measurable_one.indicator hB, indicator_le_self' fun _ _ ↦ zero_le,
    fun P hP ↦ ?_, fun Q _ ↦ ?_⟩
  · rw [lintegral_indicator_one hB, hnull P hP]
    exact zero_le
  · rw [lintegral_indicator_one hB]
    exact hBQ Q

/-- **A finite lower limit of the delays along a sequence of scales.** Let `S₁` and `T₁` be sets of
probability measures, and let the alarms `T k` of the observations be fixed-horizon ARL-valid at
scales `γ k` such that `∑ k, (γ k)⁻¹ ^ m` is finite for some `m`. If the lower limit of the robust
Lorden delays of the `T k` is finite under every `Q ∈ T₁`, then the pair of `S₁` and `T₁` has a sure
certificate. -/
theorem hasSureCertificate_of_isFixedHorizonARLValid (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) {T : ℕ → (ℕ → 𝓧) → WithTop ℕ} {γ : ℕ → ℝ≥0∞}
    (hT : ∀ k, IsFixedHorizonARLValid (T k) Filtration.piLT (iidNull S₁) (γ k)) {m : ℕ}
    (hγ : ∑' k, (γ k)⁻¹ ^ m ≠ ∞)
    (hdelay : ∀ Q ∈ T₁, liminf (fun k ↦ lordenDelay (T k) S₁ Q) atTop ≠ ∞) :
    HasSureCertificate S₁ T₁ := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · exact (hasSureCertificate_iff_forall_singleton finite_empty (by simp) fun Q hQ ↦
      have := hT₁ Q hQ; inferInstance).2 (by simp)
  refine hasSureCertificate_of_lintegral_pi_le hS₁ hT₁ hγ hdelay fun n k ↦ ?_
  obtain ⟨φ, hφ, hφ1, hφR⟩ :=
    exists_measurable_lintegral_pi_eq_measure_le (hT k).isAlarm.isStoppingTime n
  refine ⟨φ, hφ, hφ1, fun P hP ↦ ?_, fun Q _ ↦ le_trans ?_ (hφR Q).2⟩
  · have := hS₁ P hP
    rw [(hφR P).1]
    exact ((hT k).measure_le_natCast_le_div (infinitePi_mem_iidNull hP) n).trans
      (by gcongr; exact le_self_add)
  · gcongr
    exact lintegral_le_lordenDelay hP₀

/-- **A finite lower limit of the delays along the integers** [EVR26, Note 65, Proposition 1.3 (i)],
for alarms of the observations. Let `S₁` and `T₁` be sets of probability measures, and let the
alarms `T k` of the observations be fixed-horizon ARL-valid at the scales `k = 1, 2, …`. If the
lower limit of the robust Lorden delays of the `T k` is finite under every `Q ∈ T₁`, then the pair
of `S₁` and `T₁` has a sure certificate. -/
theorem hasSureCertificate_of_isFixedHorizonARLValid_natCast
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q)
    {T : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ k ≥ 1, IsFixedHorizonARLValid (T k) Filtration.piLT (iidNull S₁) k)
    (hdelay : ∀ Q ∈ T₁, liminf (fun k ↦ lordenDelay (T k) S₁ Q) atTop ≠ ∞) :
    HasSureCertificate S₁ T₁ := by
  refine hasSureCertificate_of_isFixedHorizonARLValid hS₁ hT₁ (T := fun k ↦ T (k + 1))
    (fun k ↦ hT (k + 1) k.succ_pos) (m := 2) ?_ fun Q hQ ↦ ?_
  · simpa using ENNReal.tsum_inv_natCast_add_one_pow_ne_top one_lt_two
  · rw [liminf_nat_add fun k ↦ lordenDelay (T k) S₁ Q]
    exact hdelay Q hQ

/-- **The average run length alone, along a sequence of scales.** Let `S₁` and `T₁` be sets of
probability measures, such that every law of `S₁` is absolutely continuous with respect to a law of
a finite set `D ⊆ S₁`. Let the stopping times `T k` of the observations have robust average run
lengths at least `γ k`, for scales such that `∑ k, (γ k)⁻¹ ^ m` is finite for some `m`. If the lower
limit of the robust Lorden delays of the `T k` is finite under every `Q ∈ T₁`, then the pair of `S₁`
and `T₁` has a sure certificate. -/
theorem hasSureCertificate_of_le_robustARL (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) {D : Set (Measure 𝓧)} (hD : D.Finite) (hDS : D ⊆ S₁)
    (hac : ∀ P ∈ S₁, ∃ P' ∈ D, P ≪ P') {T : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ k, IsStoppingTime Filtration.piLT (T k)) {γ : ℕ → ℝ≥0}
    (hTγ : ∀ k, γ k ≤ robustARL (T k) (iidNull S₁)) {m : ℕ} (hγ : ∑' k, (γ k : ℝ≥0∞)⁻¹ ^ m ≠ ∞)
    (hdelay : ∀ Q ∈ T₁, liminf (fun k ↦ lordenDelay (T k) S₁ Q) atTop ≠ ∞) :
    HasSureCertificate S₁ T₁ := by
  have hσ {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
      ∀ P ∈ S, SigmaFinite P := fun P hP ↦ have := hS P hP; inferInstance
  have hσD : ∀ P ∈ D, SigmaFinite P := fun P hP ↦ hσ hS₁ P (hDS hP)
  refine ((hasSureCertificate_iff_forall_singleton hD hσD (hσ hT₁)).2 fun P hP ↦ ?_).mono_ac
    hσD (hσ hS₁) hac
  have := hS₁ P (hDS hP)
  refine hasSureCertificate_of_lintegral_pi_le (by simpa) hT₁ hγ hdelay fun n k ↦ ?_
  simpa using exists_measurable_lintegral_pi_le_and_one_sub_lordenDelay_div_le (hT k) (hDS hP) n
    ENNReal.coe_ne_top ((hTγ k).trans (robustARL_le (infinitePi_mem_iidNull (hDS hP))))

/-- **The average run length alone, along the integers.** Let `S₁` and `T₁` be sets of probability
measures, such that every law of `S₁` is absolutely continuous with respect to a law of a finite set
`D ⊆ S₁`. Let the stopping times `T k` of the observations have robust average run lengths at least
`k`, for `k ≥ 1`. If the lower limit of the robust Lorden delays of the `T k` is finite under every
`Q ∈ T₁`, then the pair of `S₁` and `T₁` has a sure certificate. -/
theorem hasSureCertificate_of_natCast_le_robustARL (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) {D : Set (Measure 𝓧)} (hD : D.Finite) (hDS : D ⊆ S₁)
    (hac : ∀ P ∈ S₁, ∃ P' ∈ D, P ≪ P') {T : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ k ≥ 1, IsStoppingTime Filtration.piLT (T k))
    (hTk : ∀ k ≥ 1, k ≤ robustARL (T k) (iidNull S₁))
    (hdelay : ∀ Q ∈ T₁, liminf (fun k ↦ lordenDelay (T k) S₁ Q) atTop ≠ ∞) :
    HasSureCertificate S₁ T₁ := by
  refine hasSureCertificate_of_le_robustARL hS₁ hT₁ hD hDS hac (T := fun k ↦ T (k + 1))
    (γ := fun k ↦ k + 1) (fun k ↦ hT (k + 1) k.succ_pos)
    (fun k ↦ by simpa using hTk (k + 1) k.succ_pos) (m := 2) ?_ fun Q hQ ↦ ?_
  · simpa using ENNReal.tsum_inv_natCast_add_one_pow_ne_top one_lt_two
  · rw [liminf_nat_add fun k ↦ lordenDelay (T k) S₁ Q]
    exact hdelay Q hQ

/-- The lower limit along the integers of the robust Lorden delays of a family of alarms is at most
their supremum over the scales `γ ≥ 2`. -/
private lemma liminf_lordenDelay_natCast_le_iSup (T : ℝ → (ℕ → 𝓧) → WithTop ℕ)
    (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) :
    liminf (fun k : ℕ ↦ lordenDelay (T k) S₁ Q) atTop ≤ ⨆ γ ≥ 2, lordenDelay (T γ) S₁ Q :=
  (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
    ((eventually_ge_atTop 2).mono fun k hk ↦
      le_iSup₂ (f := fun γ (_ : γ ≥ 2) ↦ lordenDelay (T γ) S₁ Q) (k : ℝ) (by exact_mod_cast hk)))

/-! ### Equivalent forms of a sure certificate -/

/-- **Sure certificates, bounded delays and tests of level zero** [EVR26, Note 65, Section 1]. For
sets `S₁` and `T₁` of probability measures, the following are equivalent:

1. the pair of `S₁` and `T₁` has a sure certificate;
2. there are alarms `T γ` of the observations, optional-horizon ARL-valid at every scale `γ ≥ 1`,
   whose robust Lorden delays are bounded over `γ ≥ 2` under every `Q ∈ T₁`;
3. there are such alarms that are fixed-horizon ARL-valid;
4. there is a sequential test of level zero with a finite expected number of observations under
   every `Q ∈ T₁`;
5. there are sequential tests of every level `α ∈ (0, 1)` whose expected numbers of observations are
   bounded over `α` under every `Q ∈ T₁`. -/
theorem hasSureCertificate_tfae (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) :
    List.TFAE [
      HasSureCertificate S₁ T₁,
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ, 1 ≤ γ →
          IsOptionallyARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
        ∀ Q ∈ T₁, (⨆ γ ≥ 2, lordenDelay (T γ) S₁ Q) ≠ ∞,
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ, 1 ≤ γ →
          IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
        ∀ Q ∈ T₁, (⨆ γ ≥ 2, lordenDelay (T γ) S₁ Q) ≠ ∞,
      ∃ τ : (ℕ → 𝓧) → WithTop ℕ, IsLevelStoppingTime τ Filtration.piLT (iidNull S₁) 0 ∧
        ∀ Q ∈ T₁, ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ∞,
      ∃ τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ α ∈ Ioo 0 1, IsLevelStoppingTime (τ α) Filtration.piLT (iidNull S₁) α) ∧
        ∀ Q ∈ T₁, (⨆ α ∈ Ioo 0 1,
          ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) ≠ ∞] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨A, hA, hA0, hdelay⟩ := h.exists_isAlarm hS₁ hT₁
    refine ⟨fun γ ω ↦ min (A ω) ⌈γ⌉₊, fun γ hγ ↦ hA.isOptionallyARLValid_min_natCast hA0
      (Nat.ceil_pos.2 (by linarith)).ne' (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil γ)),
      fun Q hQ ↦ ne_top_of_le_ne_top (hdelay S₁ Q hQ) (iSup₂_le fun γ _ ↦ ?_)⟩
    exact lordenDelay_mono fun ω ↦ min_le_left _ _
  tfae_have 2 → 3 := fun ⟨T, hT, hdelay⟩ ↦ ⟨T, fun γ hγ ↦ (hT γ hγ).isFixedHorizonARLValid
    (isProbabilityMeasure_of_mem_iidNull hS₁), hdelay⟩
  tfae_have 3 → 1 := fun ⟨T, hT, hdelay⟩ ↦ by
    -- the alarms at the integer scales
    exact hasSureCertificate_of_isFixedHorizonARLValid_natCast hS₁ hT₁ (T := fun k ↦ T k)
      (fun k hk ↦ by simpa using hT k (by exact_mod_cast hk))
      fun Q hQ ↦ ne_top_of_le_ne_top (hdelay Q hQ) (liminf_lordenDelay_natCast_le_iSup T S₁ Q)
  tfae_have 1 → 4 := fun h ↦ by
    obtain ⟨A, hA, hA0, hdelay⟩ := h.exists_isAlarm hS₁ hT₁
    exact ⟨A, ⟨hA.isStoppingTime, fun P hP ↦ (hA0 P hP).le⟩, fun Q hQ ↦
      ne_top_of_le_ne_top (hdelay {Q} Q hQ) (lintegral_le_lordenDelay (mem_singleton Q))⟩
  tfae_have 4 → 5 := fun ⟨τ, hτ, hτQ⟩ ↦ ⟨fun _ ↦ τ, fun α _ ↦ hτ.mono zero_le, fun Q hQ ↦
    ne_top_of_le_ne_top (hτQ Q hQ) (iSup₂_le fun _ _ ↦ le_rfl)⟩
  tfae_have 5 → 1 := fun ⟨τ, hτ, hτQ⟩ ↦ by
    -- the tests at the levels `2⁻¹ ^ (k + 1)`
    have hα (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ∈ Ioo 0 1 :=
      ⟨ENNReal.pow_pos (by simp) _, pow_lt_one₀ zero_le (by simp) k.succ_ne_zero⟩
    have ha : Tendsto (fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp))
    refine hasSureCertificate_of_one_sub_div_le hS₁ hT₁ (fun Q hQ ↦ ne_top_of_le_ne_top (hτQ Q hQ)
      ?_) fun n ↦ exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lintegral_div_le
        (fun k ↦ (hτ _ (hα k)).isStoppingTime) hS₁ ha fun k P hP ↦ ?_
    · exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun k ↦
        le_iSup₂ (f := fun α (_ : α ∈ Ioo 0 1) ↦
          ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) _ (hα k))
    · refine le_trans (measure_mono ?_)
        ((hτ _ (hα k)).measure_lt_top_le _ (infinitePi_mem_iidNull hP))
      exact ofPred_subset_ofPred.2 fun ω hω ↦ hω.trans_lt (WithTop.natCast_lt_top n)
  tfae_finish

/-- **The average run length alone** [EVR26, Note 65, Theorem 1.2 (i)], for alarms of the
observations. Let `S₁` and `T₁` be sets of probability measures, such that every law of `S₁` is
absolutely continuous with respect to a law of a finite set `D ⊆ S₁`; for a finite null, this holds
with `D = S₁`. The pair of `S₁` and `T₁` has a sure certificate exactly when there are alarms `T γ`
of the observations, with a robust average run length at least `γ` for every scale `γ ≥ 1`, whose
robust Lorden delays are bounded over `γ ≥ 2` under every `Q ∈ T₁`. -/
theorem hasSureCertificate_iff_exists_le_robustARL (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q) {D : Set (Measure 𝓧)} (hD : D.Finite) (hDS : D ⊆ S₁)
    (hac : ∀ P ∈ S₁, ∃ P' ∈ D, P ≪ P') :
    HasSureCertificate S₁ T₁ ↔ ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ γ ≥ 1, IsAlarm (T γ) Filtration.piLT ∧
        ENNReal.ofReal γ ≤ robustARL (T γ) (iidNull S₁)) ∧
      ∀ Q ∈ T₁, (⨆ γ ≥ 2, lordenDelay (T γ) S₁ Q) ≠ ∞ := by
  refine ⟨fun h ↦ ?_, fun ⟨T, hT, hdelay⟩ ↦ ?_⟩
  · obtain ⟨T, hT, hdelay⟩ := ((hasSureCertificate_tfae hS₁ hT₁).out 1 3).1 h
    exact ⟨T, fun γ hγ ↦ ⟨(hT γ hγ).isAlarm, (hT γ hγ).le_robustARL⟩, hdelay⟩
  · refine hasSureCertificate_of_natCast_le_robustARL hS₁ hT₁ hD hDS hac (T := fun k ↦ T k)
      (fun k hk ↦ (hT k (by exact_mod_cast hk)).1.isStoppingTime)
      (fun k hk ↦ by simpa using (hT k (by exact_mod_cast hk)).2)
      fun Q hQ ↦ ne_top_of_le_ne_top (hdelay Q hQ)
        (liminf_lordenDelay_natCast_le_iSup T S₁ Q)

end ProbabilityTheory
