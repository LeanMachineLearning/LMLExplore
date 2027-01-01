/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.Basic
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.ProductMeasure.Blocks
public import Mathlib.MeasureTheory.Function.EssSup
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.Process.HittingTime
import TauCeti.Probability.Process.Stopping

/-!
# Average run lengths, ARL validity and the Lorden delay

In sequential change detection, an **alarm** is a stopping time `T ≥ 1` at which a change is
declared. Under a pre-change law the alarm is false, and it should come late: the **robust average
run length** `⨅ P ∈ S, 𝔼_P T` over a null `S` of pre-change laws should be large. [Ram26] asks for
more than a large average run length, in two forms, at a scale `γ`:

* **optional-horizon validity**: under every `P ∈ S`, the alarm comes no later than a stopping time
  `σ` with probability at most `𝔼_P σ / γ`, that is, `γ * P {T ≤ σ, T < ∞} ≤ 𝔼_P σ`
  [Ram26, Definition 4.3];
* **fixed-horizon validity**: the robust average run length is at least `γ`, and
  `γ * P {T ≤ n} ≤ n` at every deterministic horizon `n` and every `P ∈ S`
  [Ram26, Definition 4.4].

Optional-horizon validity implies fixed-horizon validity under a null of probability measures.
The optional-horizon valid alarms at scale `γ` are exactly the first times, from time `1` on, at
which e-detectors vanishing at time `0` reach `γ` [Ram26, Proposition 4.5]: the threshold rule of
an e-detector is valid, and every valid alarm `T` is the threshold rule of the canonical e-detector
`γ * 𝟙{T ≤ n}`. Thresholding e-detectors thus loses nothing among optional-horizon valid alarms.

A family of alarms indexed by the scales `γ ≥ 1` is **calibrated** with slack `η` when each alarm is
optional-horizon valid at its scale `γ` and has expectation at most `(1 + η) γ + 1` under the null
[Ram26, (4.7)]: its average run lengths are not only large, they are close to the scale. The
threshold rules of an e-detector mixed with the deterministic clock form such a family.

The delay of an alarm is measured, for i.i.d. observations on `ℕ → 𝓧` with pre-change laws in
`S₁` and post-change law `Q`, by the **robust Lorden delay** [Ram26, (4.6)]: the worst, over the
pre-change law `P ∈ S₁`, the number `k` of pre-change observations and (essentially) the
pre-change observations `x ∼ P^{⊗k}` themselves, of the expected number `𝔼 (T - k)⁺` of
observations the alarm takes after the change, the observations from time `k` on being i.i.d. of
law `Q`.

The filtration and the null of the validity notions are arbitrary: for i.i.d. observations they
are `Filtration.piLT` and `iidNull S₁`, for which `ProbabilityTheory.robustARL_iidNull` gives the
robust average run length of [Ram26, Definition 4.1].

An alarm may also read auxiliary variables that are independent of the data, with a law in `S₀`, and
that are revealed along a filtration `𝒢`. The null is then the product `image2 Measure.prod S₀ S`
and the filtration is `𝒢.prod ℱ`. When `S₀` is a nonempty set of probability measures, an alarm that
does not read the auxiliary variables keeps its robust average run length and its validity.

## Main definitions

* `ProbabilityTheory.IsAlarm T ℱ`: `T` is a stopping time with values in `[1, ∞]`.
* `ProbabilityTheory.robustARL T S`: the robust average run length `⨅ P ∈ S, 𝔼_P T`.
* `ProbabilityTheory.IsOptionallyARLValid T ℱ S γ`: optional-horizon validity at scale `γ`.
* `ProbabilityTheory.IsFixedHorizonARLValid T ℱ S γ`: fixed-horizon validity at scale `γ`.
* `ProbabilityTheory.IsCalibratedAlarmFamily T ℱ S η`: at every scale `γ ≥ 1`, `T γ` is
  optional-horizon valid with expectation at most `(1 + η) γ + 1` under the null [Ram26, (4.7)].
* `ProbabilityTheory.lordenDelay T S₁ Q`: the robust Lorden delay of `T` under the post-change law
  `Q`.

## Main statements

* `MeasureTheory.IsStoppingTime.isAlarm_max_one`: the maximum of a stopping time and of `1` is an
  alarm.
* `ProbabilityTheory.IsAlarm.isOptionallyARLValid_min_natCast`: for an alarm that is almost surely
  never raised under the null, its minimum with a time `c ≠ 0` is optional-horizon valid at every
  scale `γ ≤ c`.
* `ProbabilityTheory.IsOptionallyARLValid.mul_measure_univ_le_lintegral`: an optional-horizon valid
  alarm at scale `γ` has expectation at least `γ * P univ` under every member `P` of the null.
* `ProbabilityTheory.IsOptionallyARLValid.isFixedHorizonARLValid`: optional-horizon validity
  implies fixed-horizon validity, for a null of probability measures.
* `ProbabilityTheory.IsFixedHorizonARLValid.measure_le_natCast_le_div`: a fixed-horizon valid alarm
  at scale `γ` comes by time `n` with probability at most `n / γ` under the null.
* `ProbabilityTheory.IsEDetector.isOptionallyARLValid_hittingAfter`: the threshold rule of an
  e-detector is optional-horizon valid.
* `ProbabilityTheory.IsEDetector.isCalibratedAlarmFamily_hittingAfter`: the threshold rules of an
  e-detector calibrated by the deterministic clock, `(1 - ρ) M + ρ n` with `ρ = (1 + η)⁻¹`, form a
  calibrated family of alarms with slack `η`, for a null of measures of mass at most `1`.
* `ProbabilityTheory.IsCalibratedAlarmFamily.eventually_lt_robustARL`: a function of the scale that
  is `o(γ)` is eventually less than the robust average run length of a calibrated family, for a null
  of probability measures.
* `ProbabilityTheory.IsOptionallyARLValid.isEDetector_mul_indicator`: the canonical e-detector
  `γ * 𝟙{T ≤ n}` of an optional-horizon valid alarm.
* `ProbabilityTheory.isOptionallyARLValid_iff_exists_isEDetector`: an alarm is optional-horizon
  valid at a scale `γ ≠ 0` exactly when it is the first time an e-detector vanishing at time `0`
  reaches `γ` [Ram26, Proposition 4.5].
* `ProbabilityTheory.robustARL_comp_snd`, `ProbabilityTheory.IsOptionallyARLValid.comp_snd`,
  `ProbabilityTheory.IsFixedHorizonARLValid.comp_snd`: the average run length and the validity of an
  alarm that does not read the auxiliary variables.
* `ProbabilityTheory.robustARL_comp_fst`: the average run length of a time that reads only the
  auxiliary variables.
* `ProbabilityTheory.robustARL_comp_prodMap`: the average run length only depends on the laws of
  what the alarm reads of the auxiliary variables.
* `ProbabilityTheory.lordenDelay_le_lintegral`, `ProbabilityTheory.lintegral_le_lordenDelay`: a
  pathwise bound on the robust Lorden delay, and the bound of the delay below by the expected alarm
  time under `Q^∞`.
* `ProbabilityTheory.IsAlarm.one_le_lordenDelay`: for a nonempty null, the robust Lorden delay of an
  alarm under a probability measure is at least `1`.
* `ProbabilityTheory.lintegral_toENNReal_appendSeq_sub_le_div`: an alarm raised at the latest at the
  end of the first block of `m` post-change observations in `B` has conditional expected delay at
  most `m / Q ^ m (B)`.
* `ProbabilityTheory.ae_lintegral_appendSeq_sub_le_lordenDelay`,
  `ProbabilityTheory.ae_one_sub_lordenDelay_div_le_measure_le`: given almost every tuple of
  pre-change observations, the expected delay is at most the robust Lorden delay `J` and, for a
  measurable alarm and a probability measure `Q`, the alarm is raised at most `n` observations after
  the change with probability at least `1 - J / (n + 1)`.

## Implementation notes

[Ram26] writes the validity bounds as `P (·) ≤ 𝔼_P σ / γ` and `P (·) ≤ n / γ`; for `0 < γ < ∞` they
are the bounds `γ * P (·) ≤ 𝔼_P σ` and `γ * P (·) ≤ n` used here, which need no condition on `γ`.
The fixed-horizon bound is asked at every `n`, `0` included, where it holds for every alarm.

The definitions and [Ram26, Proposition 4.5] are adapted from
`Ramdas2026Complete/Ram2026/Defs.lean`, `Ramdas2026Complete/Ram2026/Proposition4_5.lean`,
`Ramdas2026Complete/Ram2026/Proposition4_7.lean` and `Ramdas2026Complete/Ram2026/Theorem4_6.lean`
in `RemyDegenne/Ramdas2026Complete` at commit `ed1af87c3ae391e09d9ada4de0975748bf890269`, where
the validity notions are stated for i.i.d. observations only. The calibrated families of alarms are
adapted from the same `Defs.lean` and `Theorem4_6.lean` at commit
`8021b21f454e6fbeca5799b3fe91e6641be177b9`, where the optional-horizon validity of the family and
the calibration of its average run lengths are separate.
`ProbabilityTheory.IsAlarm.isOptionallyARLValid_min_natCast` is adapted from
`EValuesResearch/Results/DelayCertificates/FirstBlock.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the scale is `c`, and
`ProbabilityTheory.ae_one_sub_lordenDelay_div_le_measure_le` from
`EValuesResearch/Results/DelayCertificates/AverageRunLength.lean` at the same commit, where it is a
step of a proof. The statements on auxiliary variables are adapted from
`EValuesResearch/ForLMLExplore/EValues/EDetector/Seeded.lean` in the same repository at the same
commit, where they are for i.i.d. observations.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2, §4.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S S' : Set (Measure Ω)}
  {P : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {T T' : Ω → WithTop ℕ} {γ c : ℝ≥0∞}

/-! ### Alarms and their average run lengths -/

/-- `T : Ω → WithTop ℕ` is an **alarm** for the filtration `ℱ`: a stopping time with values in
`[1, ∞]` [Ram26, Definition 4.3]. -/
structure IsAlarm (T : Ω → WithTop ℕ) (ℱ : Filtration ℕ mΩ) : Prop where
  isStoppingTime : IsStoppingTime ℱ T
  one_le : ∀ ω, 1 ≤ T ω

/-- The first time from time `1` on at which an adapted process enters a measurable set is an
alarm. -/
theorem isAlarm_hittingAfter {β : Type*} [MeasurableSpace β] {u : ℕ → Ω → β} (hu : Adapted ℱ u)
    {s : Set β} (hs : MeasurableSet s) : IsAlarm (fun ω ↦ Function.hittingAfter (u · ω) s 1) ℱ :=
  ⟨hu.isStoppingTime_hittingAfter hs, fun ω ↦ by
    exact_mod_cast Function.start_le_hittingAfter (u · ω) s 1⟩

/-- The maximum of a stopping time and of `1` is an alarm. -/
theorem _root_.MeasureTheory.IsStoppingTime.isAlarm_max_one (hT : IsStoppingTime ℱ T) :
    IsAlarm (fun ω ↦ max (T ω) 1) ℱ :=
  ⟨by simpa using hT.max (isStoppingTime_const _ 1), fun _ ↦ le_max_right _ _⟩

/-- An alarm composed with a map that is measurable between two filtrations at every time is an
alarm. -/
theorem IsAlarm.comp {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {𝒢 : Filtration ℕ mΩ'} {φ : Ω' → Ω}
    (hT : IsAlarm T ℱ) (hφ : ∀ n, Measurable[𝒢 n, ℱ n] φ) : IsAlarm (fun ω ↦ T (φ ω)) 𝒢 :=
  ⟨hT.isStoppingTime.comp hφ, fun ω ↦ hT.one_le (φ ω)⟩

/-- An alarm is never raised at time `0`. -/
theorem IsAlarm.setOf_le_zero (hT : IsAlarm T ℱ) : {ω | T ω ≤ (0 : ℕ)} = ∅ :=
  eq_empty_of_forall_notMem fun ω hω ↦
    (hT.one_le ω).not_gt (lt_of_le_of_lt hω (by exact_mod_cast zero_lt_one))

/-- The **robust average run length** of `T` over the null `S`: the smallest expectation
`⨅ P ∈ S, 𝔼_P T` of `T` under the members of the null [Ram26, Definition 4.1]. -/
noncomputable def robustARL (T : Ω → WithTop ℕ) (S : Set (Measure Ω)) : ℝ≥0∞ :=
  ⨅ P ∈ S, ∫⁻ ω, ENat.toENNReal (T ω) ∂P

/-- The robust average run length is the smallest expectation of `T` under the null. -/
theorem robustARL_def (T : Ω → WithTop ℕ) (S : Set (Measure Ω)) :
    robustARL T S = ⨅ P ∈ S, ∫⁻ ω, ENat.toENNReal (T ω) ∂P :=
  (rfl)

/-- The robust average run length is at least `c` exactly when the expectation of `T` is at least
`c` under every member of the null. -/
theorem le_robustARL_iff : c ≤ robustARL T S ↔ ∀ P ∈ S, c ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂P := by
  rw [robustARL_def, le_iInf₂_iff]

/-- The robust average run length is at most the expectation of `T` under each member of the
null. -/
theorem robustARL_le (hP : P ∈ S) : robustARL T S ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂P :=
  le_robustARL_iff.1 le_rfl P hP

/-- The robust average run length is antitone in the null. -/
@[gcongr]
theorem robustARL_anti_set (hSS' : S ⊆ S') : robustARL T S' ≤ robustARL T S :=
  le_robustARL_iff.2 fun _ hP ↦ robustARL_le (hSS' hP)

/-- The robust average run length is monotone in the alarm. -/
@[gcongr]
theorem robustARL_mono (hTT' : T ≤ T') : robustARL T S ≤ robustARL T' S :=
  le_robustARL_iff.2 fun _ hP ↦ (robustARL_le hP).trans
    (lintegral_mono fun ω ↦ ENat.toENNReal_le.2 (hTT' ω))

/-- For i.i.d. observations, the robust average run length over the null `iidNull S₁` is the
smallest expectation of `T` under the i.i.d. laws of the members of `S₁`. -/
theorem robustARL_iidNull {𝓧 : Type*} [MeasurableSpace 𝓧] (T : (ℕ → 𝓧) → WithTop ℕ)
    (S₁ : Set (Measure 𝓧)) :
    robustARL T (iidNull S₁) =
      ⨅ P ∈ S₁, ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi fun _ : ℕ ↦ P := by
  rw [robustARL_def, iidNull_def, iInf_image]

/-! ### Optional-horizon and fixed-horizon validity -/

/-- `T` is **optional-horizon ARL-valid** at scale `γ` for the filtration `ℱ` and the null `S`: it
is an alarm and, under every `P ∈ S`, it comes no later than a stopping time `σ` with probability
at most `𝔼_P σ / γ`, as `γ * P {T ≤ σ, T < ∞} ≤ 𝔼_P σ` [Ram26, Definition 4.3]. -/
structure IsOptionallyARLValid (T : Ω → WithTop ℕ) (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω))
    (γ : ℝ≥0∞) : Prop where
  isAlarm : IsAlarm T ℱ
  mul_measure_le : ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ → ∀ P ∈ S,
    γ * P {ω | T ω ≤ σ ω ∧ T ω < ⊤} ≤ ∫⁻ ω, ENat.toENNReal (σ ω) ∂P

/-- `T` is **fixed-horizon ARL-valid** at scale `γ` for the filtration `ℱ` and the null `S`: it is
an alarm, its robust average run length is at least `γ` and, under every `P ∈ S`, it comes no
later than a deterministic time `n` with probability at most `n / γ`, as `γ * P {T ≤ n} ≤ n`
[Ram26, Definition 4.4]. -/
structure IsFixedHorizonARLValid (T : Ω → WithTop ℕ) (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω))
    (γ : ℝ≥0∞) : Prop where
  isAlarm : IsAlarm T ℱ
  le_robustARL : γ ≤ robustARL T S
  mul_measure_le : ∀ (n : ℕ), ∀ P ∈ S, γ * P {ω | T ω ≤ n} ≤ n

/-- Optional-horizon validity for a null is optional-horizon validity for each of its subsets. -/
theorem IsOptionallyARLValid.anti_set (hSS' : S ⊆ S') (hT : IsOptionallyARLValid T ℱ S' γ) :
    IsOptionallyARLValid T ℱ S γ :=
  ⟨hT.isAlarm, fun σ hσ P hP ↦ hT.mul_measure_le σ hσ P (hSS' hP)⟩

/-- Fixed-horizon validity for a null is fixed-horizon validity for each of its subsets. -/
theorem IsFixedHorizonARLValid.anti_set (hSS' : S ⊆ S') (hT : IsFixedHorizonARLValid T ℱ S' γ) :
    IsFixedHorizonARLValid T ℱ S γ :=
  ⟨hT.isAlarm, hT.le_robustARL.trans (robustARL_anti_set hSS'), fun n P hP ↦
    hT.mul_measure_le n P (hSS' hP)⟩

/-- A fixed-horizon ARL-valid alarm at scale `γ` comes by time `n` with probability at most `n / γ`
under every member of the null, the form of the bound in [Ram26, Definition 4.4]. -/
theorem IsFixedHorizonARLValid.measure_le_natCast_le_div (hT : IsFixedHorizonARLValid T ℱ S γ)
    (hP : P ∈ S) (n : ℕ) : P {ω | T ω ≤ n} ≤ n / γ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hT.isAlarm.setOf_le_zero, measure_empty]
    exact zero_le
  · rw [ENNReal.le_div_iff_mul_le (.inr (by exact_mod_cast hn)) (.inr (ENNReal.natCast_ne_top n)),
      mul_comm]
    exact hT.mul_measure_le n P hP

/-- An optional-horizon ARL-valid alarm at scale `γ` has expectation at least `γ * P univ` under
every member `P` of the null. -/
theorem IsOptionallyARLValid.mul_measure_univ_le_lintegral (hT : IsOptionallyARLValid T ℱ S γ)
    (hP : P ∈ S) : γ * P univ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂P :=
  -- the validity bound at the horizon `σ = T`
  mul_measure_univ_le_lintegral_toENNReal_of_le_self
    hT.isAlarm.isStoppingTime.measurable'.aemeasurable
    (hT.mul_measure_le T hT.isAlarm.isStoppingTime P hP)

/-- An optional-horizon ARL-valid alarm at scale `γ` has robust average run length at least `γ`
over a null of probability measures. -/
theorem IsOptionallyARLValid.le_robustARL (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hT : IsOptionallyARLValid T ℱ S γ) : γ ≤ robustARL T S :=
  le_robustARL_iff.2 fun P hP ↦ by
    have := hS P hP
    simpa using hT.mul_measure_univ_le_lintegral hP

/-- **Optional-horizon validity implies fixed-horizon validity** [Ram26, §4.1], for a null of
probability measures. -/
theorem IsOptionallyARLValid.isFixedHorizonARLValid (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hT : IsOptionallyARLValid T ℱ S γ) : IsFixedHorizonARLValid T ℱ S γ := by
  refine ⟨hT.isAlarm, hT.le_robustARL hS, fun n P hP ↦ ?_⟩
  have := hS P hP
  -- the validity bound at the deterministic horizon `σ = n`, before which `T` is finite
  have hset : {ω | T ω ≤ n ∧ T ω < ⊤} = {ω | T ω ≤ n} :=
    ext fun ω ↦ and_iff_left_of_imp fun h ↦ h.trans_lt (WithTop.natCast_lt_top n)
  refine (le_of_eq_of_le (by rw [hset]) (hT.mul_measure_le (fun _ ↦ n)
    (isStoppingTime_const ℱ n) P hP)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one, ENat.toENNReal_withTop_natCast]

/-- **The minimum of a time `c ≠ 0` and of an alarm that the null never raises** is optional-horizon
ARL-valid at every scale `γ ≤ c`. -/
theorem IsAlarm.isOptionallyARLValid_min_natCast (hT : IsAlarm T ℱ)
    (hnull : ∀ P ∈ S, P {ω | T ω < ⊤} = 0) {c : ℕ} (hc : c ≠ 0) (hγ : γ ≤ c) :
    IsOptionallyARLValid (fun ω ↦ min (T ω) c) ℱ S γ := by
  refine ⟨⟨hT.isStoppingTime.min_const c, fun ω ↦ le_min (hT.one_le ω) ?_⟩,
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

/-! ### Independent auxiliary variables

The null of the pairs `(u, ω)` of auxiliary variables `u` with a law in `S₀` and of an independent
point `ω` with a law in `S` is the product `image2 Measure.prod S₀ S`, and the filtration `𝒢.prod ℱ`
has at time `n` what `𝒢 n` reveals of `u` and what `ℱ n` reveals of `ω`. -/

section AuxiliaryVariables

variable {𝓢 : Type*} {m𝓢 : MeasurableSpace 𝓢} {S₀ : Set (Measure 𝓢)}

/-- The robust average run length of a measurable time that does not read the auxiliary variables
does not change when they are added, for a nonempty set `S₀` of probability measures and a null of
s-finite measures. -/
theorem robustARL_comp_snd (hS₀ : ∀ π ∈ S₀, IsProbabilityMeasure π) (hS₀_ne : S₀.Nonempty)
    (hS : ∀ P ∈ S, SFinite P) (hT : Measurable T) :
    robustARL (fun ω : 𝓢 × Ω ↦ T ω.2) (image2 Measure.prod S₀ S) = robustARL T S := by
  have h {π : Measure 𝓢} (hπ : π ∈ S₀) {P : Measure Ω} (hP : P ∈ S) :
      ∫⁻ ω, ENat.toENNReal (T ω.2) ∂π.prod P = ∫⁻ ω, ENat.toENNReal (T ω) ∂P := by
    have := hS₀ π hπ
    have := hS P hP
    exact measurePreserving_snd.lintegral_comp (f := fun ω ↦ ENat.toENNReal (T ω)) (by fun_prop)
  obtain ⟨π, hπ⟩ := hS₀_ne
  refine le_antisymm (le_robustARL_iff.2 fun P hP ↦ ?_) (le_robustARL_iff.2 ?_)
  · exact (robustARL_le (mem_image2_of_mem hπ hP)).trans_eq (h hπ hP)
  · rintro _ ⟨π', hπ', P, hP, rfl⟩
    exact (robustARL_le hP).trans_eq (h hπ' hP).symm

/-- The robust average run length of a measurable time that reads only the auxiliary variables is
the one of this time under their laws, for a nonempty null `S` of probability measures and a set
`S₀` of s-finite measures. -/
theorem robustARL_comp_fst (hS₀ : ∀ π ∈ S₀, SFinite π) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hS_ne : S.Nonempty) {τ : 𝓢 → WithTop ℕ} (hτ : Measurable τ) :
    robustARL (fun ω : 𝓢 × Ω ↦ τ ω.1) (image2 Measure.prod S₀ S) = robustARL τ S₀ := by
  have h {π : Measure 𝓢} (hπ : π ∈ S₀) {P : Measure Ω} (hP : P ∈ S) :
      ∫⁻ ω, ENat.toENNReal (τ ω.1) ∂π.prod P = ∫⁻ u, ENat.toENNReal (τ u) ∂π := by
    have := hS₀ π hπ
    have := hS P hP
    exact measurePreserving_fst.lintegral_comp (f := fun u ↦ ENat.toENNReal (τ u)) (by fun_prop)
  obtain ⟨P, hP⟩ := hS_ne
  refine le_antisymm (le_robustARL_iff.2 fun π hπ ↦ ?_) (le_robustARL_iff.2 ?_)
  · exact (robustARL_le (mem_image2_of_mem hπ hP)).trans_eq (h hπ hP)
  · rintro _ ⟨π, hπ, P', hP', rfl⟩
    exact (robustARL_le hπ).trans_eq (h hπ hP').symm

/-- **The average run length depends only on the law of what the time reads.** If a measurable time
`T` reads the image `q u` of the auxiliary variables `u` by a measurable map `q`, its robust average
run length is that for auxiliary variables of the laws of `q u`, for sets of s-finite measures. -/
theorem robustARL_comp_prodMap {𝓢' : Type*} {m𝓢' : MeasurableSpace 𝓢'} {q : 𝓢 → 𝓢'}
    {T : 𝓢' × Ω → WithTop ℕ} (hS₀ : ∀ π ∈ S₀, SFinite π) (hS : ∀ P ∈ S, SFinite P)
    (hT : Measurable T) (hq : Measurable q) :
    robustARL (T ∘ Prod.map q id) (image2 Measure.prod S₀ S) =
      robustARL T (image2 Measure.prod (mapNull q S₀) S) := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  simp only [le_robustARL_iff, forall_mem_image2, mem_mapNull, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun π hπ ↦ forall₂_congr fun P hP ↦ ?_
  have := hS₀ π hπ
  have := hS P hP
  have h := (hq.measurePreserving π).prod (.id P)
  rw [← h.lintegral_comp (by fun_prop)]
  simp only [Function.comp_apply]

/-- **Auxiliary variables keep the optional-horizon validity.** An optional-horizon ARL-valid alarm
that does not read the auxiliary variables is optional-horizon ARL-valid at the same scale for the
horizons that may use them, for any set `S₀` of measures and a null of s-finite measures. -/
theorem IsOptionallyARLValid.comp_snd (hT : IsOptionallyARLValid T ℱ S γ)
    (hS : ∀ P ∈ S, SFinite P) (𝒢 : Filtration ℕ m𝓢) (S₀ : Set (Measure 𝓢)) :
    IsOptionallyARLValid (fun ω : 𝓢 × Ω ↦ T ω.2) (𝒢.prod ℱ) (image2 Measure.prod S₀ S) γ := by
  have hT' := hT.isAlarm.comp (𝒢.measurable_prod_snd ℱ)
  refine ⟨hT', ?_⟩
  rintro σ hσ _ ⟨π, -, P, hP, rfl⟩
  have := hS P hP
  have hs := hT'.isStoppingTime.measurableSet_le_and_lt_top hσ
  have hσm := hσ.measurable'
  rw [Measure.prod_apply hs, ← lintegral_const_mul _ (measurable_measure_prodMk_left hs),
    lintegral_prod _ (by fun_prop)]
  -- for fixed auxiliary variables `u`, the horizon is a stopping time of `ℱ`
  exact lintegral_mono fun u ↦ hT.mul_measure_le _
    (fun n ↦ 𝒢.measurable_prod_prodMk_left ℱ n u (hσ n)) P hP

/-- **Auxiliary variables keep the fixed-horizon validity.** A fixed-horizon ARL-valid alarm that
does not read the auxiliary variables is fixed-horizon ARL-valid at the same scale when they are
added, for a set `S₀` of probability measures and a null of s-finite measures. -/
theorem IsFixedHorizonARLValid.comp_snd (hT : IsFixedHorizonARLValid T ℱ S γ)
    (hS₀ : ∀ π ∈ S₀, IsProbabilityMeasure π) (hS : ∀ P ∈ S, SFinite P) (𝒢 : Filtration ℕ m𝓢) :
    IsFixedHorizonARLValid (fun ω : 𝓢 × Ω ↦ T ω.2) (𝒢.prod ℱ) (image2 Measure.prod S₀ S) γ := by
  have hTm : Measurable T := hT.isAlarm.isStoppingTime.measurable'
  refine ⟨hT.isAlarm.comp (𝒢.measurable_prod_snd ℱ), ?_, ?_⟩
  · rcases S₀.eq_empty_or_nonempty with rfl | hS₀_ne
    · simp [robustARL_def]
    · exact hT.le_robustARL.trans_eq (robustARL_comp_snd hS₀ hS₀_ne hS hTm).symm
  · rintro n _ ⟨π, hπ, P, hP, rfl⟩
    have := hS₀ π hπ
    have := hS P hP
    have hs : MeasurableSet {ω | T ω ≤ n} := hTm measurableSet_Iic
    exact (congrArg (γ * ·) (measurePreserving_snd.measure_preimage hs.nullMeasurableSet)).trans_le
      (hT.mul_measure_le n P hP)

end AuxiliaryVariables

/-! ### Calibrated families of alarms -/

/-- `T : ℝ → Ω → WithTop ℕ` is a **calibrated family of alarms** with slack `η` for the filtration
`ℱ` and the null `S`: at every scale `γ ≥ 1`, the alarm `T γ` is optional-horizon ARL-valid at
scale `γ`, and its expectation under every member of the null is at most `(1 + η) γ + 1`
[Ram26, (4.7)]. -/
structure IsCalibratedAlarmFamily (T : ℝ → Ω → WithTop ℕ) (ℱ : Filtration ℕ mΩ)
    (S : Set (Measure Ω)) (η : ℝ) : Prop where
  isOptionallyARLValid : ∀ γ, 1 ≤ γ → IsOptionallyARLValid (T γ) ℱ S (ENNReal.ofReal γ)
  lintegral_le : ∀ γ, 1 ≤ γ → ∀ P ∈ S,
    ∫⁻ ω, ENat.toENNReal (T γ ω) ∂P ≤ ENNReal.ofReal ((1 + η) * γ + 1)

namespace IsCalibratedAlarmFamily

variable {T : ℝ → Ω → WithTop ℕ} {η η' : ℝ}

/-- A calibrated family for a null is calibrated for each of its subsets. -/
theorem anti_set (hSS' : S ⊆ S') (hT : IsCalibratedAlarmFamily T ℱ S' η) :
    IsCalibratedAlarmFamily T ℱ S η :=
  ⟨fun γ hγ ↦ (hT.isOptionallyARLValid γ hγ).anti_set hSS', fun γ hγ P hP ↦
    hT.lintegral_le γ hγ P (hSS' hP)⟩

/-- A calibrated family with slack `η` is calibrated with every larger slack. -/
theorem mono (hηη' : η ≤ η') (hT : IsCalibratedAlarmFamily T ℱ S η) :
    IsCalibratedAlarmFamily T ℱ S η' :=
  ⟨hT.isOptionallyARLValid, fun γ hγ P hP ↦ (hT.lintegral_le γ hγ P hP).trans
    (ENNReal.ofReal_le_ofReal (by gcongr))⟩

/-- The alarm at scale `γ ≥ 1` of a calibrated family is fixed-horizon ARL-valid at scale `γ`, for
a null of probability measures. -/
theorem isFixedHorizonARLValid (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hT : IsCalibratedAlarmFamily T ℱ S η) {γ : ℝ} (hγ : 1 ≤ γ) :
    IsFixedHorizonARLValid (T γ) ℱ S (ENNReal.ofReal γ) :=
  (hT.isOptionallyARLValid γ hγ).isFixedHorizonARLValid hS

/-- For a null of probability measures, a function `f` of the scale with `f γ / γ → 0` is
eventually less than the robust average run length of the alarms of a calibrated family. -/
theorem eventually_lt_robustARL (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hT : IsCalibratedAlarmFamily T ℱ S η) {f : ℝ → ℝ≥0∞}
    (hf : Tendsto (fun γ ↦ f γ / ENNReal.ofReal γ) atTop (𝓝 0)) :
    ∀ᶠ γ in atTop, f γ < robustARL (T γ) S := by
  filter_upwards [hf.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with γ hlt hγ
  refine lt_of_lt_of_le ?_ (hT.isFixedHorizonARLValid hS hγ).le_robustARL
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rwa [ENNReal.div_lt_iff (.inl hγ0) (.inl ENNReal.ofReal_ne_top), one_mul] at hlt

end IsCalibratedAlarmFamily

/-! ### Optional-horizon validity is e-detector representability -/

/-- **The threshold rule of an e-detector is optional-horizon valid** [Ram26, proof of
Proposition 4.5]: the first time from time `1` on at which an e-detector reaches `γ` is
optional-horizon ARL-valid at scale `γ`. -/
theorem IsEDetector.isOptionallyARLValid_hittingAfter (hM : IsEDetector M ℱ S) (γ : ℝ≥0∞) :
    IsOptionallyARLValid (fun ω ↦ Function.hittingAfter (M · ω) (Ici γ) 1) ℱ S γ :=
  ⟨isAlarm_hittingAfter hM.adapted measurableSet_Ici, fun _ hσ _ hP ↦
    hM.mul_measure_hittingAfter_le_lintegral hP γ 1 hσ⟩

/-- **The threshold family of a calibrated e-detector is calibrated** [Ram26, Remark 4.13]: for an
e-detector `M`, a null of measures of mass at most `1` and a slack `η ≥ 0`, the first times from
time `1` on at which the e-detector `(1 - ρ) M + ρ n`, with `ρ = (1 + η)⁻¹`, reaches the
thresholds `γ` form a calibrated family of alarms with slack `η`. -/
theorem IsEDetector.isCalibratedAlarmFamily_hittingAfter (hS : ∀ P ∈ S, P univ ≤ 1)
    (hM : IsEDetector M ℱ S) {η : ℝ} (hη : 0 ≤ η) :
    IsCalibratedAlarmFamily
      (fun γ ↦ fun ω ↦ Function.hittingAfter
        (ProbabilityTheory.calibrateDetector (ENNReal.ofReal (1 + η))⁻¹ M · ω)
          (Ici (ENNReal.ofReal γ)) 1) ℱ S η where
  isOptionallyARLValid γ _ := (hM.calibrateDetector (ENNReal.inv_le_one.2
    (ENNReal.one_le_ofReal.2 (by linarith)))).isOptionallyARLValid_hittingAfter _
  lintegral_le γ hγ P hP := by
    -- the clock bounds the alarm at `γ` by `(1 + η) γ + 1`
    calc ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (ProbabilityTheory.calibrateDetector
          (ENNReal.ofReal (1 + η))⁻¹ M · ω) (Ici (ENNReal.ofReal γ)) 1) ∂P
    _ ≤ ∫⁻ _, (ENNReal.ofReal γ / (ENNReal.ofReal (1 + η))⁻¹ + (1 : ℕ)) ∂P :=
      lintegral_mono fun ω ↦ toENNReal_hittingAfter_calibrateDetector_le one_ne_zero _ _ ω
    _ ≤ ENNReal.ofReal γ / (ENNReal.ofReal (1 + η))⁻¹ + (1 : ℕ) := by
      rw [lintegral_const]
      exact mul_le_of_le_one_right' (hS P hP)
    _ = ENNReal.ofReal ((1 + η) * γ + 1) := by
      rw [ENNReal.div_eq_inv_mul, inv_inv, ← ENNReal.ofReal_mul (by linarith), Nat.cast_one,
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]

/-- **The canonical e-detector of a valid alarm** [Ram26, proof of Proposition 4.5]: for an
optional-horizon ARL-valid alarm `T` at scale `γ`, the process `γ * 𝟙{T ≤ n}` is an e-detector. -/
theorem IsOptionallyARLValid.isEDetector_mul_indicator (hT : IsOptionallyARLValid T ℱ S γ) :
    IsEDetector (fun n ω ↦ γ * {ω | T ω ≤ n}.indicator 1 ω) ℱ S := by
  refine ⟨fun n ↦ (measurable_const.indicator
    (hT.isAlarm.isStoppingTime.measurableSet_le_natCast n)).const_mul γ,
    fun τ' hτ' hτ_top P hP ↦ ?_⟩
  -- `τ'` is finite, so it is the cast of a time `τ` with values in `ℕ`
  obtain ⟨τ, rfl⟩ := WithTop.exists_eq_natCast_of_forall_ne_top hτ_top
  set A := {ω | T ω ≤ τ ω ∧ T ω < ⊤}
  -- at the finite time `τ`, the process is `γ` on `A` and `0` elsewhere
  have hval (ω : Ω) : γ * {ω' | T ω' ≤ τ ω}.indicator 1 ω = A.indicator (fun _ ↦ γ) ω := by
    by_cases hTτ : T ω ≤ τ ω
    · rw [indicator_of_mem hTτ, indicator_of_mem (s := A)
        ⟨hTτ, hTτ.trans_lt (WithTop.natCast_lt_top _)⟩, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hTτ, indicator_of_notMem (s := A) fun h ↦ hTτ h.1, mul_zero]
  simp only [stoppedValue_natCast, hval]
  rw [lintegral_indicator_const (hT.isAlarm.isStoppingTime.measurableSet_le_and_lt_top hτ')]
  exact hT.mul_measure_le _ hτ' P hP

/-- **Optional-horizon validity is e-detector representability** [Ram26, Proposition 4.5]. At a
scale `γ ≠ 0`, `T` is optional-horizon ARL-valid exactly when it is the first time from time `1`
on at which some e-detector vanishing at time `0` reaches `γ`; the canonical e-detector
`γ * 𝟙{T ≤ n}` is one
(`ProbabilityTheory.IsOptionallyARLValid.isEDetector_mul_indicator`). -/
theorem isOptionallyARLValid_iff_exists_isEDetector (hγ : γ ≠ 0) :
    IsOptionallyARLValid T ℱ S γ ↔
      ∃ M, IsEDetector M ℱ S ∧ (∀ ω, M 0 ω = 0) ∧ T =
        (fun ω ↦ Function.hittingAfter (M · ω) (Ici γ) 1) := by
  refine ⟨fun hT ↦ ⟨_, hT.isEDetector_mul_indicator, fun ω ↦ ?_, funext fun ω ↦ ?_⟩,
    fun ⟨M, hM, _, hTM⟩ ↦ hTM ▸ hM.isOptionallyARLValid_hittingAfter γ⟩
  · -- an alarm is not raised at time `0`
    rw [hT.isAlarm.setOf_le_zero, indicator_empty, mul_zero]
  · -- `γ * 𝟙{T ≤ n}` reaches `γ` exactly from time `T` on, since `γ ≠ 0`
    exact (hittingAfter_mul_indicator_setOf_le_apply hγ
      (by exact_mod_cast hT.isAlarm.one_le ω)).symm

/-! ### The robust Lorden delay -/

section Lorden

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {S₁ T₁ : Set (Measure 𝓧)} {P₁ Q : Measure 𝓧}
  {A A' : (ℕ → 𝓧) → WithTop ℕ}

/-- The **robust Lorden delay** of `A` for the pre-change laws `S₁` and the post-change law `Q`
[Ram26, (4.6)]: the supremum, over `P ∈ S₁` and the number `k` of pre-change observations, of the
essential supremum over the pre-change observations `x ∼ P^{⊗k}` of the expected number
`𝔼 (A (appendSeq x y) - k)⁺` of observations the alarm takes after the change, the post-change
observations `y` being i.i.d. of law `Q`. -/
noncomputable def lordenDelay (A : (ℕ → 𝓧) → WithTop ℕ) (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) :
    ℝ≥0∞ :=
  ⨆ P ∈ S₁, ⨆ k : ℕ, essSup (fun x : Fin k → 𝓧 ↦
    ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q)
    (Measure.pi fun _ : Fin k ↦ P)

/-- The robust Lorden delay is the worst essential supremum of the conditional expected delays
given the pre-change observations. -/
theorem lordenDelay_def (A : (ℕ → 𝓧) → WithTop ℕ) (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) :
    lordenDelay A S₁ Q = ⨆ P ∈ S₁, ⨆ k : ℕ, essSup (fun x : Fin k → 𝓧 ↦
      ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q)
      (Measure.pi fun _ : Fin k ↦ P) :=
  (rfl)

/-- The robust Lorden delay is at most `c` exactly when, for every pre-change law `P ∈ S₁` and
every number `k` of pre-change observations, the conditional expected delay is essentially at
most `c`. -/
theorem lordenDelay_le_iff : lordenDelay A S₁ Q ≤ c ↔ ∀ P ∈ S₁, ∀ k : ℕ,
    essSup (fun x : Fin k → 𝓧 ↦
      ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q)
      (Measure.pi fun _ : Fin k ↦ P) ≤ c := by
  simp only [lordenDelay_def, iSup_le_iff]

/-- **A pathwise bound on the robust Lorden delay.** If `(A (appendSeq x y) - k)⁺ ≤ F y` for every
number `k` of pre-change observations, all pre-change observations `x` and all post-change
observations `y`, then the robust Lorden delay is at most `𝔼_{Q^∞} F`. -/
theorem lordenDelay_le_lintegral {F : (ℕ → 𝓧) → ℝ≥0∞}
    (h : ∀ (k : ℕ) (x : Fin k → 𝓧) (y : ℕ → 𝓧), ENat.toENNReal (A (appendSeq x y)) - k ≤ F y) :
    lordenDelay A S₁ Q ≤ ∫⁻ y, F y ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  lordenDelay_le_iff.2 fun _ _ k ↦ essSup_le_of_ae_le _ (ae_of_all _ fun x ↦
    lintegral_mono (h k x))

/-- **The delay until a block falls in an event.** Let `B` be a measurable set of `m ≠ 0`
observations. If, after the `k` pre-change observations `x`, the alarm `A` is raised at the latest
at the end of every block of `m` post-change observations that is in `B`, then its conditional
expected delay given `x` is at most `m / Q ^ m (B)`. -/
theorem lintegral_toENNReal_appendSeq_sub_le_div (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    (hm : m ≠ 0) {B : Set (Fin m → 𝓧)} (hB : MeasurableSet B) {k : ℕ} {x : Fin k → 𝓧}
    (h : ∀ q y, seqBlock m q y ∈ B → A (appendSeq x y) ≤ (k + (q + 1) * m : ℕ)) :
    ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      m / Measure.pi (fun _ : Fin m ↦ Q) B := by
  refine le_of_eq_of_le (lintegral_congr fun y ↦ ?_)
    (lintegral_toENNReal_le_div_of_seqBlock_mem Q hm hB
      (τ := fun y ↦ A (appendSeq x y) - (k : WithTop ℕ)) fun q y hq ↦ ?_)
  · rw [ENat.toENNReal_withTop_sub, ENat.toENNReal_withTop_natCast]
  · exact tsub_le_iff_left.2 ((h q y hq).trans_eq (Nat.cast_add _ _))

/-- **The robust Lorden delay bounds the expected alarm time** under the post-change law: for a
nonempty null, `𝔼_{Q^∞} A` is at most the robust Lorden delay, of which it is the term of a change
before the first observation. -/
theorem lintegral_le_lordenDelay (hP₁ : P₁ ∈ S₁) :
    ∫⁻ ω, ENat.toENNReal (A ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ lordenDelay A S₁ Q := by
  -- the term `k = 0`: with no pre-change observation, the delay is the alarm time itself
  have h0 : (fun x : Fin 0 → 𝓧 ↦ ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - ((0 : ℕ) : ℝ≥0∞))
      ∂Measure.infinitePi fun _ : ℕ ↦ Q) =
      fun _ ↦ ∫⁻ ω, ENat.toENNReal (A ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
    funext fun x ↦ by simp
  refine le_of_eq_of_le ?_ (lordenDelay_le_iff.1 le_rfl P₁ hP₁ 0)
  rw [h0, Measure.pi_of_empty, essSup_const']

/-- The robust Lorden delay of an alarm under a probability measure `Q` is at least `1`, for a
nonempty null. -/
theorem IsAlarm.one_le_lordenDelay {𝒢 : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → 𝓧))}
    (hA : IsAlarm A 𝒢) (hS₁ : S₁.Nonempty) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    1 ≤ lordenDelay A S₁ Q := by
  obtain ⟨P, hP⟩ := hS₁
  exact (one_le_lintegral_toENNReal (ae_of_all _ hA.one_le)).trans (lintegral_le_lordenDelay hP)

/-- For a pre-change law `P ∈ S₁` and almost every tuple `x ∼ P^{⊗k}` of pre-change observations,
the conditional expected delay given `x` is at most the robust Lorden delay. -/
theorem ae_lintegral_appendSeq_sub_le_lordenDelay (hP₁ : P₁ ∈ S₁) (k : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin k ↦ P₁),
      ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
        lordenDelay A S₁ Q := by
  filter_upwards [ENNReal.ae_le_essSup fun x : Fin k → 𝓧 ↦
    ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q] with x hx
  exact hx.trans (lordenDelay_le_iff.1 le_rfl P₁ hP₁ k)

/-- **A bounded delay makes an alarm soon after the change likely.** For a measurable alarm time
`A`, a pre-change law `P ∈ S₁`, a probability measure `Q` and almost every tuple `x ∼ P^{⊗k}` of
pre-change observations, the probability that the alarm is raised at most `n` observations after the
change to `Q` is at least `1 - J / (n + 1)`, with `J` the robust Lorden delay. -/
theorem ae_one_sub_lordenDelay_div_le_measure_le (hA : Measurable A) (hP₁ : P₁ ∈ S₁)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (k n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin k ↦ P₁), 1 - lordenDelay A S₁ Q / (n + 1) ≤
      Measure.infinitePi (fun _ : ℕ ↦ Q) {y | A (appendSeq x y) ≤ (k + n : ℕ)} := by
  filter_upwards [ae_lintegral_appendSeq_sub_le_lordenDelay hP₁ k] with x hx
  have hm : Measurable fun y ↦ A (appendSeq x y) - (k : WithTop ℕ) :=
    (measurable_of_countable fun t : WithTop ℕ ↦ t - (k : WithTop ℕ)).comp
      (hA.comp ((measurable_appendSeq k).comp measurable_prodMk_left))
  calc 1 - lordenDelay A S₁ Q / (n + 1)
  _ ≤ 1 - (∫⁻ y, ENat.toENNReal (A (appendSeq x y) - (k : WithTop ℕ))
        ∂Measure.infinitePi fun _ : ℕ ↦ Q) / (n + 1) := by
    simp only [ENat.toENNReal_withTop_sub, ENat.toENNReal_withTop_natCast]
    gcongr
  _ ≤ Measure.infinitePi (fun _ : ℕ ↦ Q) {y | A (appendSeq x y) - (k : WithTop ℕ) ≤ n} := by
    simpa using measure_univ_sub_lintegral_toENNReal_div_le
      (μ := Measure.infinitePi fun _ : ℕ ↦ Q) hm.aemeasurable n
  _ = Measure.infinitePi (fun _ : ℕ ↦ Q) {y | A (appendSeq x y) ≤ (k + n : ℕ)} := by
    simp only [tsub_le_iff_left, Nat.cast_add]

/-- The robust Lorden delay is monotone in the null. -/
@[gcongr]
theorem lordenDelay_mono_set (hST : S₁ ⊆ T₁) : lordenDelay A S₁ Q ≤ lordenDelay A T₁ Q :=
  lordenDelay_le_iff.2 fun P hP k ↦ lordenDelay_le_iff.1 le_rfl P (hST hP) k

/-- The robust Lorden delay is monotone in the alarm. -/
@[gcongr]
theorem lordenDelay_mono (hAA' : A ≤ A') : lordenDelay A S₁ Q ≤ lordenDelay A' S₁ Q :=
  lordenDelay_le_iff.2 fun P hP k ↦ (essSup_mono_ae (ae_of_all _ fun x ↦ lintegral_mono fun y ↦
    tsub_le_tsub_right (ENat.toENNReal_le.2 (hAA' _)) _)).trans
    (lordenDelay_le_iff.1 le_rfl P hP k)

end Lorden

end ProbabilityTheory
