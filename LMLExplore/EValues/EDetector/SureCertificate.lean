/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.EValues.EProcess.LevelStoppingTime
import LMLExplore.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.Process.HittingTime
import TauCeti.MeasureTheory.Measure.PiWithDensity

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
under `Q` is at most `n i / Q ^ n i (B i)` for every `i`. The minimum of this alarm and of a time
`c` has mean `c` under the null, it is optional-horizon ARL-valid at the scale `c`, and its delay is
not larger.

**From alarms to a certificate.** Let the alarms `T k` be at most `n` with probabilities that tend
to `0` as `k → ∞`, uniformly over the null. Then one event `B` of `n` observations is null under
every law of the null and has probability at least `1 - C / (n + 1)` under every `Q`, where `C` is
the upper limit of the delays of the `T k`. The event does not depend on `Q`.

## Main definitions

* `ProbabilityTheory.blockAlarm B`: the first block of observations in one of the events `B i`.
* `ProbabilityTheory.HasSureCertificate S₁ T₁`: the pair `(S₁, T₁)` has a sure certificate.

## Main statements

* `ProbabilityTheory.infinitePi_blockAlarm_lt_top_eq_zero`,
  `ProbabilityTheory.lordenDelay_blockAlarm_le`: under the i.i.d. law of a probability measure for
  which the events are null, the alarm `blockAlarm B` is almost surely never raised; its robust
  Lorden delay under a probability measure `Q` is at most `n i / Q ^ n i (B i)` for every `i` with
  `n i ≠ 0`.
* `ProbabilityTheory.IsAlarm.isOptionallyARLValid_min_natCast`,
  `ProbabilityTheory.lintegral_toENNReal_min_natCast`: for an alarm that is almost surely never
  raised under the null, its minimum with `c ≠ 0` is optional-horizon ARL-valid at every scale
  `γ ≤ c`, with mean exactly `c` under every probability measure of the null.
* `ProbabilityTheory.exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lordenDelay_div_le`: from
  stopping times with the fixed-horizon bound, at scales that tend to infinity, to one event of `n`
  observations for each `n`, for a null of probability measures.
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
alarms of this file are not of this form, and their delays do not have the factor `2`.

The statements are adapted from `EValuesResearch/Results/DelayCertificates.lean` and
`EValuesResearch/Results/DelayCertificates/FirstBlock.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the alarms can also use auxiliary variables.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2, Corollary 4.19.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 65, Section 1.
-/

public section

open MeasureTheory Filter Set
open TauCeti.Probability (shift shift_iterate_apply)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 ι : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ S₁' T₁ T₁' : Set (Measure 𝓧)}

/-! ### The first block in one of countably many events -/

section BlockAlarm

variable {n : ι → ℕ} {B : (i : ι) → Set (Fin (n i) → 𝓧)}

/-- The **first block in one of the events `B i`** of `n i` observations: the first time `t ≥ 1` at
which, for some `i` with `n i ≤ t`, the last `n i` observations are in `B i`, and `⊤` if there is
none. -/
noncomputable def blockAlarm (B : (i : ι) → Set (Fin (n i) → 𝓧)) : (ℕ → 𝓧) → WithTop ℕ :=
  hittingAfter (fun t ↦ {ω | ∃ i, n i ≤ t ∧ initSeg (n i) ((shift 𝓧)^[t - n i] ω) ∈ B i}.indicator
    fun _ ↦ (1 : ℝ)) {1} 1

/-- The alarm `blockAlarm B` is raised exactly when, at some time `t ≥ 1`, the last observations
are in one of the events `B i`. -/
theorem blockAlarm_lt_top_iff {ω : ℕ → 𝓧} :
    blockAlarm B ω < ⊤ ↔
      ∃ t ≥ 1, ∃ i, n i ≤ t ∧ initSeg (n i) ((shift 𝓧)^[t - n i] ω) ∈ B i :=
  hittingAfter_indicator_lt_top_iff _ 1 ω

/-- Whatever the first `k` observations `x`, the alarm `blockAlarm B` is raised at the latest at the
end of every block of `n i ≠ 0` of the next observations `y` that is in `B i`. -/
theorem blockAlarm_appendSeq_le {i : ι} (hn : n i ≠ 0) {k q : ℕ} {x : Fin k → 𝓧} {y : ℕ → 𝓧}
    (hy : seqBlock (n i) q y ∈ B i) :
    blockAlarm B (appendSeq x y) ≤ (k + (q + 1) * n i : ℕ) := by
  have hpos : 0 < (q + 1) * n i := by positivity
  have hle : n i ≤ (q + 1) * n i := Nat.le_mul_of_pos_left _ q.succ_pos
  -- the block of the last `n i` observations at the time `k + (q + 1) * n i`
  have hblock : initSeg (n i) ((shift 𝓧)^[k + (q + 1) * n i - n i] (appendSeq x y)) =
      seqBlock (n i) q y := by
    ext j
    rw [initSeg_apply, shift_iterate_apply, seqBlock_apply,
      show (j : ℕ) + (k + (q + 1) * n i - n i) = k + (q * n i + j) by rw [add_one_mul]; omega,
      appendSeq_add]
  refine (hittingAfter_le_of_mem (i := k + (q + 1) * n i) (by omega) ?_).trans_eq
    (Nat.cast_withTop _).symm
  refine mem_singleton_iff.2 (indicator_of_mem ?_ _)
  exact ⟨i, by omega, by rwa [hblock]⟩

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

/-! ### Alarms raised at a fixed time at the latest -/

section Min

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {T : Ω → WithTop ℕ}

/-- **The minimum of a time `c ≠ 0` and of an alarm that the null never raises** is optional-horizon
ARL-valid at every scale `γ ≤ c`. -/
theorem IsAlarm.isOptionallyARLValid_min_natCast (hT : IsAlarm T ℱ)
    (hnull : ∀ P ∈ S, P {ω | T ω < ⊤} = 0) {c : ℕ} (hc : c ≠ 0) {γ : ℝ≥0∞} (hγ : γ ≤ c) :
    IsOptionallyARLValid (fun ω ↦ min (T ω) c) ℱ S γ := by
  refine ⟨⟨hT.isStoppingTime.min (isStoppingTime_natCast c), fun ω ↦ le_min (hT.one_le ω) ?_⟩,
    fun σ hσ P hP ↦ ?_⟩
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
  · -- `T` is infinite almost surely, so the alarm is at most `σ` only if `c` is
    calc γ * P {ω | min (T ω) c ≤ σ ω ∧ min (T ω) c < ⊤}
    _ ≤ c * P {ω | (c : ℝ≥0∞) ≤ ENat.toENNReal (σ ω)} := by
      refine mul_le_mul' hγ (measure_mono_ae ?_)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hnull P hP)] with ω hω hmem
      have htop : T ω = ⊤ := not_lt_top_iff.1 hω
      have hle : (c : WithTop ℕ) ≤ σ ω := by simpa [htop] using hmem.1
      simpa using ENat.toENNReal_le.2 hle
    _ ≤ ∫⁻ ω, ENat.toENNReal (σ ω) ∂P :=
      mul_meas_ge_le_lintegral (Measurable.of_discrete.comp hσ.measurable') _

/-- The mean of the minimum of a time `c` and of an almost surely infinite time is `c` times the
mass of the measure. -/
theorem lintegral_toENNReal_min_natCast {P : Measure Ω} (hnull : P {ω | T ω < ⊤} = 0) (c : ℕ) :
    ∫⁻ ω, ENat.toENNReal (min (T ω) c : WithTop ℕ) ∂P = c * P univ := by
  rw [← lintegral_const]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  rw [not_lt_top_iff.1 hω, min_eq_right le_top, ENat.toENNReal_withTop_natCast]

end Min

/-! ### Events of finitely many observations from alarms -/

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
  -- the event `{T k ≤ n}` is an event `A k` of the first `n` observations
  have hA (k : ℕ) : ∃ A : Set (Fin n → 𝓧), MeasurableSet A ∧
      initSeg n ⁻¹' A = {ω | T k ω ≤ n} := by
    have h := (hT k).measurableSet_le_natCast n
    rwa [Filtration.piLT_eq_comap_initSeg, MeasurableSpace.measurableSet_comap] at h
  choose A hAm hA using hA
  have hAR (k : ℕ) (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫⁻ x, (A k).indicator 1 x ∂Measure.pi (fun _ : Fin n ↦ R) =
        Measure.infinitePi (fun _ : ℕ ↦ R) {ω | T k ω ≤ n} := by
    rw [lintegral_indicator_one (hAm k), ← hA, (measurePreserving_initSeg (fun _ ↦ R)
      n).measure_preimage (hAm k).nullMeasurableSet]
  obtain ⟨B, hB, hB0, hBlim⟩ := exists_measurableSet_measure_eq_zero_and_liminf_lintegral_le
    (φ := fun k ↦ (A k).indicator 1) (S := sampleNull S₁ n)
    (fun k ↦ measurable_one.indicator (hAm k)) (fun k ↦ indicator_le_self' fun _ _ ↦ zero_le) ha
    fun k ↦ forall_mem_sampleNull.2 fun P hP ↦ by
      have := hS₁ P hP
      exact (hAR k P).trans_le (hTa k P hP)
  refine ⟨B, hB, forall_mem_sampleNull.1 hB0, fun Q _ ↦ le_trans ?_ (hBlim _)⟩
  have hlim (c : ℕ → ℝ≥0∞) :
      1 - limsup c atTop / (n + 1) = liminf (fun k ↦ 1 - c k / (n + 1)) atTop := by
    simp only [div_eq_mul_inv]
    rw [ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top,
      ENNReal.limsup_mul_const_of_ne_top (by simp), mul_comm]
  rw [hlim]
  refine liminf_le_liminf (.of_forall fun k ↦ ?_)
  -- Markov's inequality for the time `T k`
  rw [hAR]
  simpa using measure_univ_sub_lintegral_toENNReal_div_le
    (μ := Measure.infinitePi fun _ : ℕ ↦ Q) (hT k).measurable'.aemeasurable n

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

/-- An alternative of a pair with a sure certificate is not absolutely continuous with respect to a
law of the null. -/
theorem not_absolutelyContinuous (h : HasSureCertificate S₁ T₁) {P Q : Measure 𝓧} [SigmaFinite P]
    [SigmaFinite Q] (hP : P ∈ S₁) (hQ : Q ∈ T₁) : ¬ Q ≪ P := by
  obtain ⟨B, -, hnull, hpos⟩ := h
  obtain ⟨n, hn⟩ := hpos Q hQ
  exact fun hQP ↦ hn (Measure.AbsolutelyContinuous.pi (fun _ ↦ hQP) (hnull n P hP))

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

/-- If, for every `n`, some event of `n` observations is null under the null and has probability at
least `1 - C Q / (n + 1)` under every probability measure `Q`, with `C Q` finite for the
alternatives, then these events are a sure certificate. -/
private lemma hasSureCertificate_of_one_sub_div_le (hT₁ : ∀ Q ∈ T₁, IsProbabilityMeasure Q)
    {C : Measure 𝓧 → ℝ≥0∞} (hC : ∀ Q ∈ T₁, C Q ≠ ∞)
    (h : ∀ n : ℕ, ∃ B : Set (Fin n → 𝓧), MeasurableSet B ∧
      (∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) B = 0) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        1 - C Q / (n + 1) ≤ Measure.pi (fun _ : Fin n ↦ Q) B) :
    HasSureCertificate S₁ T₁ := by
  choose B hB hnull hBQ using h
  refine ⟨B, hB, hnull, fun Q hQ ↦ ?_⟩
  have := hT₁ Q hQ
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hC Q hQ)
  refine ⟨n, ((tsub_pos_of_lt (ENNReal.div_lt_of_lt_mul' ?_)).trans_le (hBQ n Q)).ne'⟩
  rw [mul_one]
  exact hn.trans_le le_self_add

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
    -- the alarms at the integer scales `k + 2`
    have h2 (k : ℕ) : (2 : ℝ) ≤ k + 2 := by linarith [k.cast_nonneg (α := ℝ)]
    have hT' (k : ℕ) := hT (k + 2) (by linarith [h2 k])
    have hγ : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (k + 2)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    refine hasSureCertificate_of_one_sub_div_le hT₁ (fun Q hQ ↦ ne_top_of_le_ne_top (hdelay Q hQ)
      ?_) fun n ↦ exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lordenDelay_div_le
        (fun k ↦ (hT' k).isAlarm.isStoppingTime) hS₁ hγ fun k ↦ (hT' k).mul_measure_le n
    exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun k ↦
      le_iSup₂ (f := fun γ (_ : γ ≥ 2) ↦ lordenDelay (T γ) S₁ Q) (k + 2 : ℝ) (h2 k))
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
    refine hasSureCertificate_of_one_sub_div_le hT₁ (fun Q hQ ↦ ne_top_of_le_ne_top (hτQ Q hQ)
      ?_) fun n ↦ exists_measurableSet_pi_eq_zero_and_one_sub_limsup_lintegral_div_le
        (fun k ↦ (hτ _ (hα k)).isStoppingTime) hS₁ ha fun k P hP ↦ ?_
    · exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun k ↦
        le_iSup₂ (f := fun α (_ : α ∈ Ioo 0 1) ↦
          ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) _ (hα k))
    · refine le_trans (measure_mono ?_)
        ((hτ _ (hα k)).measure_lt_top_le _ (infinitePi_mem_iidNull hP))
      exact ofPred_subset_ofPred.2 fun ω hω ↦ hω.trans_lt (WithTop.natCast_lt_top n)
  tfae_finish

end ProbabilityTheory
