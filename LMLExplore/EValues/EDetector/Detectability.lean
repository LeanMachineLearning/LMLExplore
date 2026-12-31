/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.EValues.EDetector.DetectionDelay
import LMLExplore.EValues.PowerOne.BipolarRate
import LMLExplore.EValues.PowerOne.Uniform
import LMLExplore.EValues.PowerOne.FiniteBlock
import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Process.Stopping

/-!
# Change detectability in i.i.d. models

Observations are i.i.d. on a measurable space `𝓧`, the coordinates of `ℕ → 𝓧` with the filtration
`Filtration.piLT`. Before an unknown change time their law is in a null `S₁` of probability
measures, and after it the law is an alternative `Q` in a set `𝒬`. A family of alarms `T γ` indexed
by the scales `γ ≥ 1` detects the change when `T γ` has robust average run length at least `γ`
under the null and a robust Lorden delay (`ProbabilityTheory.lordenDelay`) that is small with
respect to `γ` under every alternative.

**Detecting a change is as hard as testing with power one** [Ram26, Theorem 4.6]: there are alarms
with delay `o(γ)` under every alternative exactly when countably many events of finitely many
observations separate the alternatives from the null, one of the conditions for power-one sequential
testing of [Ram26, Theorem 3.1]
(`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae`). The delay is then logarithmic in
`γ`, for the threshold rules of one e-detector. The same holds uniformly over the alternatives, with
one separating test of finitely many observations [Ram26, Corollary 4.15], and the delay is bounded
in `γ` when the events are not charged by the null [Ram26, Corollary 4.19].

From testing to detection, the bets that separate the alternatives from the null are restarted
after every observation (`ProbabilityTheory.blockRestartDetector`) and mixed with the deterministic
clock (`ProbabilityTheory.calibrateDetector`), and Wald's bound on first passage times gives the
delay (`ProbabilityTheory.lordenDelay_hittingAfter_calibrateDetector_le_log`). From detection to
testing, the proportion of the times `t < γ` at which the alarm `T γ` has been raised is a test of
the first `γ` observations: its mean is less than `1 / 2` under the null, and at least `1 / 2` under
an alternative with delay at most `γ / 2`.

## Main statements

* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_bets`: one e-detector from countably many
  bets `exp (g i)` with `g i ≤ C i`, whose threshold rules have delay at most
  `m i * (log γ + C i + log (1 + η⁻¹) + (i + 1) * log 2) / a` under every `Q` with
  `a ≤ ∫ g i ∂Q ^ m i`, for `a > 0` and a calibration slack `η > 0`.
* `ProbabilityTheory.IsFixedHorizonARLValid.exists_test`: from a fixed-horizon ARL-valid alarm at an
  integer scale `γ` to a test of `γ` observations [Ram26, (4.19)–(4.22)].
* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_scores`: one e-detector with delays at
  most `A + B Q * log γ`, eventually less than the robust average run length, under every `Q` under
  which one of countably many scores has a positive mean.
* `ProbabilityTheory.exists_isCalibratedAlarmFamily_lordenDelay_le_log_tfae`: the equivalence of
  finite-block events, logarithmic delays, delays `o(γ)` and delays less than `γ / 2` at one integer
  scale `γ ≥ 3` [Ram26, Theorem 4.6].
* `ProbabilityTheory.bipolarRate_pos_iff_exists_tendsto_lordenDelay_div`: fixed-horizon ARL-valid
  alarms with delays `o(γ)` under one alternative exist exactly when its bipolar rate is positive.
* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_add_le_integral`: one e-detector with
  delays at most `C * (1 + log γ)`, uniformly over the alternatives that a test separates from the
  null by a margin.
* `ProbabilityTheory.exists_isCalibratedAlarmFamily_iSup_lordenDelay_le_log_tfae`: the equivalence
  of a uniformly separating test, uniformly logarithmic delays, and delays uniformly `o(γ)`
  [Ram26, Corollary 4.15].
* `ProbabilityTheory.not_exists_tendsto_iSup_lordenDelay_div_of_tvDist_lt`: no such alarms have
  delays uniformly `o(γ)` over alternatives that approach a member of the null in total variation.
* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_pi_eq_zero`: for measurable events `B j`
  of `n j ≠ 0` observations that the null does not charge, one e-detector with delay at most
  `2 n j / Q ^ n j (B j)` at every threshold [Ram26, Corollary 4.19].

## Implementation notes

The alarms use no auxiliary randomization: the calibration of the average run lengths uses the
deterministic clock of [Ram26, Remark 4.13] instead of the exponential clock of
[Ram26, proof of Theorem 4.6]. The families of alarms are indexed by `ℝ`, and only their members at
scales `γ ≥ 1` matter; the logarithmic bounds are stated for `γ ≥ 1` instead of `γ ≥ 2`. The null
and the alternatives may be empty. The e-detectors built from given bets, or from events that the
null does not charge, do not need its members to be probability measures. Condition 1 of the uniform
equivalence is written with a level and a margin, as in
`ProbabilityTheory.exists_add_le_integral_tfae`.

The statements and proofs are adapted from `Ramdas2026Complete/Ram2026/Theorem4_6.lean`,
`Ramdas2026Complete/Ram2026/Corollary4_15.lean` and `Ramdas2026Complete/Ram2026/Corollary4_19.lean`
in `RemyDegenne/Ramdas2026Complete` at commit `8021b21f454e6fbeca5799b3fe91e6641be177b9`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒬 : Set (Measure 𝓧)}

/-! ### One e-detector from bets -/

/-- For `η > 0`, the weight `1 - (1 + η)⁻¹` of the e-detector in the calibrated mixture, times
`2⁻¹ ^ (i + 1)`, is the real number `η / (1 + η) * 2⁻¹ ^ (i + 1)`. -/
private lemma one_sub_inv_ofReal_mul_inv_two_pow {η : ℝ} (hη : 0 < η) (i : ℕ) :
    (1 - (ENNReal.ofReal (1 + η))⁻¹) * 2⁻¹ ^ (i + 1) =
      ENNReal.ofReal (η / (1 + η) * 2⁻¹ ^ (i + 1)) := by
  have h : η / (1 + η) = 1 - (1 + η)⁻¹ := by field_simp; ring
  rw [ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The restarted block-bet e-detector with the weights `2⁻¹ ^ (i + 1)`, mixed with the clock with
the weight `(1 + η)⁻¹`, is an e-detector vanishing at time `0`, and its threshold family is
calibrated with slack `η`. -/
private lemma isEDetector_and_isCalibratedAlarmFamily {m : ℕ → ℕ} (hm : ∀ i, m i ≠ 0)
    {G : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ≥0∞} (hG : ∀ i, IsEVar (G i) (sampleNull S₁ (m i)))
    {η : ℝ} (hη : 0 ≤ η) :
    let D := calibrateDetector (ENNReal.ofReal (1 + η))⁻¹
      (blockRestartDetector m G fun i ↦ 2⁻¹ ^ (i + 1))
    IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η := by
  have hR := isEDetector_blockRestartDetector hm hG ENNReal.tsum_geometric_two_add_one.le
  exact ⟨hR.calibrateDetector (ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 (by linarith))),
    fun ω ↦ by simp,
    hR.isCalibratedAlarmFamily_hittingAfter (measure_univ_le_one_of_mem_iidNull S₁) hη⟩

/-- **One e-detector from countably many bets** [Ram26, proof of Theorem 4.6]. Let `exp (g i)` be
e-variables for the `m i`-sample nulls of a null `S₁`, with `m i ≠ 0`, `g i` measurable and
`g i ≤ C i`. For every `η > 0`, there is an e-detector `D` for the i.i.d. null, vanishing at time
`0`, whose threshold family is calibrated with slack `η`, such that, for every `i` and `a > 0`, the
threshold rule at every `γ ≥ 1` has robust Lorden delay at most
`m i * (log γ + C i + log (1 + η⁻¹) + (i + 1) * log 2) / a` under every probability measure `Q` with
`a ≤ ∫ g i ∂Q ^ m i`. The bound on the delay holds after every past, so for every class `T₁` of
pre-change laws, contained in the null or not. -/
theorem exists_isEDetector_lordenDelay_le_of_bets {m : ℕ → ℕ} (hm : ∀ i, m i ≠ 0)
    {g : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ} (hg : ∀ i, Measurable (g i))
    {C : ℕ → ℝ} (hgC : ∀ i x, g i x ≤ C i)
    (hge : ∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (m i)))
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (i : ℕ) (a : ℝ), 0 < a → ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        a ≤ ∫ x, g i x ∂Measure.pi (fun _ : Fin (m i) ↦ Q) → ∀ γ : ℝ, 1 ≤ γ →
          ∀ T₁ : Set (Measure 𝓧),
            lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) T₁ Q ≤
              ENNReal.ofReal
                (m i * (Real.log γ + C i + Real.log (1 + η⁻¹) + (i + 1) * Real.log 2) / a) := by
  obtain ⟨hD, hD0, hcal⟩ := isEDetector_and_isCalibratedAlarmFamily hm hge hη.le
  refine ⟨_, hD, hD0, hcal, fun i a ha Q _ haQ γ hγ T₁ ↦ ?_⟩
  -- the threshold is reached when the product of the bets reaches `γ / κ`, with `κ < 1 ≤ γ`
  set κ : ℝ := η / (1 + η) * 2⁻¹ ^ (i + 1)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ < 1 := by
    refine (mul_le_of_le_one_right (by positivity) ?_).trans_lt
      ((div_lt_one (by positivity)).2 (by linarith))
    exact pow_le_one₀ (by norm_num) (by norm_num)
  refine (lordenDelay_hittingAfter_calibrateDetector_le_log (hm i) (hg i) (fun _ ↦ rfl) (hgC i) hκ
    (hκ1.trans_le hγ) (one_sub_inv_ofReal_mul_inv_two_pow hη i).ge T₁ Q ha haQ).trans_eq ?_
  have hlogκ : Real.log κ = -(Real.log (1 + η⁻¹) + (i + 1) * Real.log 2) := by
    have h : κ = ((1 + η⁻¹) * 2 ^ (i + 1))⁻¹ := by
      simp only [κ, inv_pow]
      field_simp
      ring
    rw [h, Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add,
      Nat.cast_one]
  rw [Real.log_div (by positivity) hκ.ne', hlogκ]
  congr 1
  ring

/-! ### From an alarm to a test -/

/-- For a stopping time `T` of the observations, the proportion of the times `t < n` with `T ≤ t` is
a test of the first `n` observations: there is a measurable function `φ` of `n` observations, with
values in `[0, 1]`, whose mean under `R ^ n` is `n⁻¹ * ∑ t < n, R ^ ℕ (T ≤ t)` for every probability
measure `R`. -/
private lemma exists_test_integral_eq_sum_measureReal {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime Filtration.piLT T) (n : ℕ) :
    ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ (R : Measure 𝓧) [IsProbabilityMeasure R], ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) =
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          (Measure.infinitePi fun _ : ℕ ↦ R).real {ω | T ω ≤ t} := by
  -- for `t < n`, the event `{T ≤ t}` is an event `B t` of the first `n` observations
  choose! B hB hRB using fun t (ht : t ∈ Finset.range n) ↦
    exists_measurableSet_pi_eq_infinitePi_of_piLT (n := n)
      (Filtration.piLT.mono (Finset.mem_range.1 ht).le _ (hT.measurableSet_le_natCast t))
  refine ⟨fun x ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (B t).indicator 1 x,
    (Finset.measurable_sum _ fun t ht ↦ measurable_one.indicator (hB t ht)).const_mul _,
    fun x ↦ ⟨?_, ?_⟩, fun R _ ↦ ?_⟩
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  · refine inv_mul_le_of_le_mul₀ n.cast_nonneg zero_le_one ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ ↦
      indicator_le_self' (fun _ _ ↦ zero_le_one) x).trans_eq (by simp)
  · rw [integral_const_mul,
      integral_finsetSum (f := fun t ↦ (B t).indicator (1 : (Fin n → 𝓧) → ℝ)) _
        fun t ht ↦ (integrable_const (1 : ℝ)).indicator (hB t ht)]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [integral_indicator_one (hB t ht), measureReal_def, hRB t ht fun _ ↦ R, measureReal_def]

/-- **From an alarm to a test** [Ram26, (4.19)–(4.22)]. Let `T` be an alarm that is fixed-horizon
ARL-valid for the i.i.d. null of a null `S₁` of probability measures at an integer scale `γ`.
There is a measurable test `φ` of `γ` observations with values in `[0, 1]`, of mean at most
`1 / 2 - 1 / (2 γ)` under `P ^ γ` for every `P ∈ S₁`, and of mean at least `1 / 2` under `Q ^ γ` for
every probability measure `Q` under whose i.i.d. law `T` has expectation at most `γ / 2`. -/
theorem IsFixedHorizonARLValid.exists_test (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℕ}
    {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsFixedHorizonARLValid T Filtration.piLT (iidNull S₁) γ) :
    ∃ φ : (Fin γ → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin γ ↦ P) ≤ 1 / 2 - 1 / (2 * γ)) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ γ / 2 →
          1 / 2 ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin γ ↦ Q) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · -- at the scale `0`, the constant test `1 / 2` has both properties
    refine ⟨fun _ ↦ 1 / 2, measurable_const, fun _ ↦ by norm_num, fun P hP ↦ ?_, fun Q _ _ ↦ ?_⟩
    · have := hS₁ P hP
      simp
    · simp
  have hγ0 : (0 : ℝ) < γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
  have hTm := hT.isAlarm.isStoppingTime
  -- the test is the proportion of the times `t < γ` at which the alarm has been raised
  obtain ⟨φ, hφm, hφ, hint⟩ := exists_test_integral_eq_sum_measureReal hTm γ
  refine ⟨φ, hφm, hφ, fun P hP ↦ ?_, fun Q _ hQ ↦ ?_⟩
  · -- under the null, `{T ≤ t}` has probability at most `t / γ`
    have := hS₁ P hP
    have hle (t : ℕ) : (Measure.infinitePi fun _ : ℕ ↦ P).real {ω | T ω ≤ t} ≤ t / γ := by
      have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top t)
        (hT.mul_measure_le t _ (infinitePi_mem_iidNull hP))
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
      rwa [measureReal_def, le_div_iff₀' hγ0]
    have hsum : (∑ t ∈ Finset.range γ, (t : ℝ)) * 2 = γ * (γ - 1) := by
      rw [← Nat.cast_pred (Nat.pos_of_ne_zero hγ), ← Nat.cast_mul,
        ← Finset.sum_range_id_mul_two γ, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
    rw [hint P]
    calc (γ : ℝ)⁻¹ * ∑ t ∈ Finset.range γ, (Measure.infinitePi fun _ : ℕ ↦ P).real {ω | T ω ≤ t}
    _ ≤ (γ : ℝ)⁻¹ * ∑ t ∈ Finset.range γ, (t : ℝ) / γ := by gcongr with t; exact hle t
    _ = 1 / 2 - 1 / (2 * γ) := by
      rw [← Finset.sum_div]
      field_simp
      linarith
  · -- `γ ≤ ∑ t < γ, Q ^ ℕ (T ≤ t) + 𝔼 T`, so that the sum is at least `γ / 2`
    have h : (γ : ℝ≥0∞) ≤
        ∑ t ∈ Finset.range γ, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | T ω ≤ t} + γ / 2 := by
      have h := natCast_mul_measure_univ_le_sum_measure_le_add
        (μ := Measure.infinitePi fun _ : ℕ ↦ Q) hTm.measurable'.aemeasurable γ
      rw [measure_univ, mul_one] at h
      exact h.trans (by gcongr)
    have hsum : ∑ t ∈ Finset.range γ, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | T ω ≤ t} ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _
    have hγ2 : (γ : ℝ≥0∞) / 2 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top γ) two_ne_zero
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hsum, hγ2⟩) h
    rw [ENNReal.toReal_add hsum hγ2, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at hreal
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ← measureReal_def] at hreal
    rw [hint Q, le_inv_mul_iff₀ hγ0]
    linarith

/-! ### Change detectability -/

/-- **One e-detector for countably many scores**, one direction of [Ram26, Theorem 4.6]. Let `h j`
be measurable bounded functions of `N j` observations with nonpositive means under `P ^ N j` for
every `P` of a null `S₁` of probability measures. There is a function `B` of the post-change law
such that, for every `η > 0`, there is an e-detector `D` for the i.i.d. null, vanishing at time `0`,
whose threshold family is calibrated with slack `η` and such that, for every probability measure `Q`
under which some `h j` has a positive mean:
* for some constant `A`, the threshold rule at every `γ ≥ 1` has robust Lorden delay at most
  `A + B Q * log γ` under `Q`;
* for all large enough `γ`, this delay is less than the robust average run length of the threshold
  rule. -/
theorem exists_isEDetector_lordenDelay_le_of_scores (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {N : ℕ → ℕ} {h : (j : ℕ) → (Fin (N j) → 𝓧) → ℝ} (hh : ∀ j, Measurable (h j))
    (hb : ∀ j, ∃ C, ∀ x, |h j x| ≤ C)
    (hnull : ∀ j, ∀ P ∈ S₁, ∫ x, h j x ∂Measure.pi (fun _ : Fin (N j) ↦ P) ≤ 0) :
    ∃ B : Measure 𝓧 → ℝ, ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        (∃ j, 0 < ∫ x, h j x ∂Measure.pi (fun _ : Fin (N j) ↦ Q)) →
          (∃ A : ℝ, ∀ γ : ℝ, 1 ≤ γ →
            lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
              ENNReal.ofReal (A + B Q * Real.log γ)) ∧
          ∀ᶠ γ in atTop, lordenDelay
            (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q <
            robustARL (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1)
              (iidNull S₁) := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hgpos⟩ := exists_bets_of_scores hS₁ hh hb hnull
  -- for each alternative, the index of a bet of positive mean
  have hi (Q : Measure 𝓧) : ∃ i, IsProbabilityMeasure Q →
      (∃ j, 0 < ∫ x, h j x ∂Measure.pi (fun _ : Fin (N j) ↦ Q)) →
        0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q) := by
    by_cases hQ : IsProbabilityMeasure Q ∧
      ∃ j, 0 < ∫ x, h j x ∂Measure.pi (fun _ : Fin (N j) ↦ Q)
    · obtain ⟨_, j, hj⟩ := hQ
      exact (hgpos Q j hj).imp fun _ hi _ _ ↦ hi
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hQ⟩
  choose i hi using hi
  refine ⟨fun Q ↦ len (i Q) / ∫ x, g (i Q) x ∂Measure.pi (fun _ : Fin (len (i Q)) ↦ Q),
    fun η hη ↦ ?_⟩
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_of_bets
    (fun i ↦ Nat.one_le_iff_ne_zero.1 (hlen i)) hgm (fun i x ↦ (le_abs_self _).trans (hgb i x)) hge
    hη
  refine ⟨D, hD, hD0, hcal, fun Q hQ hj ↦ ?_⟩
  set a := ∫ x, g (i Q) x ∂Measure.pi (fun _ : Fin (len (i Q)) ↦ Q)
  set K := Real.log 2 + Real.log (1 + η⁻¹) + (i Q + 1) * Real.log 2
  have hA (γ : ℝ) (hγ : 1 ≤ γ) :
      lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
        ENNReal.ofReal (len (i Q) * K / a + len (i Q) / a * Real.log γ) :=
    (hdelay (i Q) a (hi Q hQ hj) Q le_rfl γ hγ S₁).trans_eq (by congr 1; ring)
  exact ⟨⟨_, hA⟩, hcal.eventually_lt_robustARL (isProbabilityMeasure_of_mem_iidNull hS₁)
    (ENNReal.tendsto_div_ofReal_of_eventually_le_ofReal_add_mul_log
      ((eventually_ge_atTop 1).mono hA))⟩

/-- If `f γ / γ → 0` as `γ → ∞`, then `f γ < γ / 2` for some integer `γ ≥ 3`. -/
private lemma exists_natCast_lt_div_two {f : ℝ → ℝ≥0∞}
    (hf : Tendsto (fun γ ↦ f γ / ENNReal.ofReal γ) atTop (𝓝 0)) :
    ∃ γ : ℕ, 3 ≤ γ ∧ f γ < γ / 2 := by
  obtain ⟨γ, hγ, hγ3⟩ := (((hf.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top : (0 : ℝ≥0∞) < 2⁻¹))).and
      (eventually_ge_atTop 3)).exists
  refine ⟨γ, hγ3, ?_⟩
  rw [Function.comp_apply, ENNReal.ofReal_natCast, ENNReal.div_lt_iff
    (.inl (Nat.cast_ne_zero.2 (by omega))) (.inl (ENNReal.natCast_ne_top γ))] at hγ
  rwa [ENNReal.div_eq_inv_mul]

/-- **Power-one testing and change detectability** [Ram26, Theorem 4.6]. Let `S₁` be a null of
probability measures and `𝒬` a set of measures on a measurable space `𝓧`; the observations are
i.i.d. before and after the change, with the filtration `Filtration.piLT`, and the conditions bear
on the probability measures `Q ∈ 𝒬`. The following are equivalent:
1. countably many measurable events `B j` of `n j` observations have
   `⨆ P ∈ S₁, P ^ n j (B j) < Q ^ n j (B j)` for some `j`, for every `Q`, one of the equivalent
   conditions of `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae` for power-one
   testing;
2. for some function `B` of the post-change law and every `η > 0`, a calibrated family of alarms
   `T` with slack `η` has, for every `Q` and some constant `A`, robust Lorden delay at most
   `A + B Q * log γ` at every scale `γ ≥ 1`;
3. a family of alarms `T γ`, fixed-horizon ARL-valid at every scale `γ ≥ 1`, has robust Lorden
   delay `o(γ)` for every `Q`;
4. a family of alarms `T γ`, fixed-horizon ARL-valid at every scale `γ ≥ 1`, has, for every `Q`,
   robust Lorden delay less than `γ / 2` at some integer scale `γ ≥ 3`. -/
theorem exists_isCalibratedAlarmFamily_lordenDelay_le_log_tfae
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (𝒬 : Set (Measure 𝓧)) :
    List.TFAE [
      ∃ (n : ℕ → ℕ) (B : (j : ℕ) → Set (Fin (n j) → 𝓧)), (∀ j, MeasurableSet (B j)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∃ j, ⨆ P ∈ S₁, Measure.pi (fun _ : Fin (n j) ↦ P) (B j) <
            Measure.pi (fun _ : Fin (n j) ↦ Q) (B j),
      ∃ B : Measure 𝓧 → ℝ, ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        IsCalibratedAlarmFamily T Filtration.piLT (iidNull S₁) η ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → ∃ A : ℝ, ∀ γ : ℝ, 1 ≤ γ →
          lordenDelay (T γ) S₁ Q ≤ ENNReal.ofReal (A + B Q * Real.log γ),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ, 1 ≤ γ →
          IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          Tendsto (fun γ ↦ lordenDelay (T γ) S₁ Q / ENNReal.ofReal γ) atTop (𝓝 0),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ, 1 ≤ γ →
          IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∃ γ : ℕ, 3 ≤ γ ∧ lordenDelay (T γ) S₁ Q < γ / 2] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨N, h, hh, hb, hnull, hpos⟩ :=
      ((exists_isLevelStoppingTime_ae_lt_top_tfae hS₁ 𝒬).out 5 7).1 h
    obtain ⟨B, hB⟩ := exists_isEDetector_lordenDelay_le_of_scores hS₁ hh hb hnull
    refine ⟨B, fun η hη ↦ ?_⟩
    obtain ⟨D, -, -, hcal, hdelay⟩ := hB η hη
    exact ⟨_, hcal, fun Q _ hQ ↦ (hdelay Q (hpos Q hQ)).1⟩
  tfae_have 2 → 3 := fun ⟨_, hB⟩ ↦ by
    obtain ⟨T, hcal, hdelay⟩ := hB 1 one_pos
    refine ⟨T, fun γ hγ ↦ hcal.isFixedHorizonARLValid (isProbabilityMeasure_of_mem_iidNull hS₁) hγ,
      fun Q _ hQ ↦ ?_⟩
    obtain ⟨A, hA⟩ := hdelay Q hQ
    exact ENNReal.tendsto_div_ofReal_of_eventually_le_ofReal_add_mul_log
      ((eventually_ge_atTop 1).mono hA)
  tfae_have 3 → 4 := fun ⟨T, hT, hlim⟩ ↦
    ⟨T, hT, fun Q _ hQ ↦ exists_natCast_lt_div_two (hlim Q hQ)⟩
  tfae_have 4 → 1 := fun ⟨T, hT, hdelay⟩ ↦ by
    rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
    · -- the sure event separates every alternative from the empty null
      exact ⟨fun _ ↦ 0, fun _ ↦ univ, fun _ ↦ .univ, fun Q _ _ ↦ ⟨0, by simp⟩⟩
    -- the tests of the alarms at the integer scales `j + 1`, with the levels `1 / 2 - 1 / (2 γ)`
    refine ((exists_isLevelStoppingTime_ae_lt_top_tfae hS₁ 𝒬).out 6 5).1 ?_
    choose φ hφm hφ hφP hφQ using fun j : ℕ ↦
      IsFixedHorizonARLValid.exists_test (γ := j + 1) hS₁
        (by simpa only [ENNReal.ofReal_natCast] using hT (j + 1 : ℕ) (by simp))
    refine ⟨fun j ↦ j + 1, φ, _, hφm, hφ, hφP, fun Q _ hQ ↦ ?_⟩
    obtain ⟨γ, hγ3, hγ⟩ := hdelay Q hQ
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : γ ≠ 0)
    exact ⟨j, (sub_lt_self _ (by positivity)).trans_le
      (hφQ j Q ((lintegral_le_lordenDelay hP₀).trans hγ.le))⟩
  tfae_finish

/-- **A change to one alternative is detectable exactly when evidence against the null grows at a
positive rate** under it. For a null `S₁` of probability measures and a probability measure `Q`,
some family of alarms, fixed-horizon ARL-valid at every scale `γ ≥ 1`, has robust Lorden delay
`o(γ)` under `Q` exactly when the bipolar rate `bipolarRate Q S₁` is positive. -/
theorem bipolarRate_pos_iff_exists_tendsto_lordenDelay_div
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    0 < bipolarRate Q S₁ ↔ ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ γ, 1 ≤ γ →
        IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
      Tendsto (fun γ ↦ lordenDelay (T γ) S₁ Q / ENNReal.ofReal γ) atTop (𝓝 0) := by
  -- both are equivalent to power-one testing against `Q`, through separating finite-block events
  have hrate := (exists_isLevelStoppingTime_ae_lt_top_bipolarRate_tfae hS₁ Q).out 5 2
  have hevents := (exists_isLevelStoppingTime_ae_lt_top_tfae hS₁ {Q}).out 1 5
  have hdetect := (exists_isCalibratedAlarmFamily_lordenDelay_le_log_tfae hS₁ {Q}).out 1 3
  simp only [forall_isProbabilityMeasure_mem_singleton] at hevents hdetect
  rw [hrate, hevents, hdetect]

/-! ### Uniform change detectability -/

/-- **One e-detector for a uniformly separating test**, one direction of [Ram26, Corollary 4.15].
Let `φ` be a measurable test of `n ≠ 0` observations, with values in `[0, 1]` and `∫ φ ∂P ^ n ≤ q`
for every member `P` of a null `S₁` of probability measures, and let `δ > 0`. For every `η > 0`,
there is an e-detector `D` for the i.i.d. null, vanishing at time `0`, whose threshold family is
calibrated with slack `η`, such that, uniformly over the probability measures `Q` with
`q + δ ≤ ∫ φ ∂Q ^ n`:
* for some constant `C`, the threshold rule at every `γ ≥ 1` has robust Lorden delay at most
  `C * (1 + log γ)`;
* for all large enough `γ`, this delay is less than the robust average run length of the threshold
  rule. -/
theorem exists_isEDetector_lordenDelay_le_of_add_le_integral
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ℕ} (hn : n ≠ 0) {φ : (Fin n → 𝓧) → ℝ}
    (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {q δ : ℝ} (hδ : 0 < δ)
    (hφP : ∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      (∃ C : ℝ, ∀ γ : ℝ, 1 ≤ γ → ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) →
          lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
            ENNReal.ofReal (C * (1 + Real.log γ))) ∧
      ∀ᶠ γ in atTop, ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) →
          lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q <
            robustARL (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1)
              (iidNull S₁) := by
  obtain ⟨v, hv, hv1, hve, hvQ⟩ := exists_bet_of_add_le_integral hS₁ hφm hφ hδ hφP
  -- the e-detector of the constant family of bets `exp v`, of which only the first one is used
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_of_bets
    (m := fun _ ↦ n) (g := fun _ ↦ v) (fun _ ↦ hn) (fun _ ↦ hv) (fun _ ↦ hv1) (fun _ ↦ hve) hη
  set K := 1 + Real.log (1 + η⁻¹) + Real.log 2
  have hK0 : 0 ≤ K := by
    have := Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.2 hη.le) : 1 ≤ 1 + η⁻¹)
    positivity
  set a := min δ 1 ^ 2 / 4
  have ha : 0 < a := by
    have : 0 < min δ 1 := lt_min hδ one_pos
    positivity
  set C := n * (1 + K) / a
  have hC (γ : ℝ) (hγ : 1 ≤ γ) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
      (hQ : q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q)) :
      lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) S₁ Q ≤
        ENNReal.ofReal (C * (1 + Real.log γ)) := by
    refine (hdelay 0 a ha Q (hvQ Q hQ) γ hγ S₁).trans (ENNReal.ofReal_le_ofReal ?_)
    calc n * (Real.log γ + 1 + Real.log (1 + η⁻¹) + ((0 : ℕ) + 1) * Real.log 2) / a
    _ = n * (Real.log γ + K) / a := by simp only [K, Nat.cast_zero]; ring
    _ ≤ n * ((1 + K) * (1 + Real.log γ)) / a := by
      gcongr
      nlinarith [Real.log_nonneg hγ]
    _ = C * (1 + Real.log γ) := by ring
  refine ⟨D, hD, hD0, hcal, ⟨C, hC⟩, ?_⟩
  have hlim := ENNReal.tendsto_div_ofReal_of_eventually_le_ofReal_add_mul_log
    (f := fun γ ↦ ENNReal.ofReal (C * (1 + Real.log γ))) (A := C) (B := C)
    (.of_forall fun γ ↦ by rw [mul_add, mul_one])
  filter_upwards [hcal.eventually_lt_robustARL (isProbabilityMeasure_of_mem_iidNull hS₁) hlim,
    eventually_ge_atTop 1] with γ hlt hγ Q _ hQ
  exact (hC γ hγ Q hQ).trans_lt hlt

/-- **Uniform change detectability** [Ram26, Corollary 4.15]. For i.i.d. observations, a null `S₁`
and alternatives `𝒬` of probability measures, the following are equivalent:
1. for some `n ≠ 0`, a measurable test `φ` of `n` observations with values in `[0, 1]`, a level `q`
   and a margin `δ > 0` have `∫ φ ∂P ^ n ≤ q` for every `P ∈ S₁` and `q + δ ≤ ∫ φ ∂Q ^ n` for every
   `Q ∈ 𝒬`, one of the equivalent conditions of `ProbabilityTheory.exists_add_le_integral_tfae` for
   uniform sequential testing;
2. for every `η > 0`, a calibrated family of alarms with slack `η` has, for some constant `C`,
   robust Lorden delay at most `C * (1 + log γ)` at every scale `γ ≥ 1`, for every `Q ∈ 𝒬`;
3. a family of alarms, fixed-horizon ARL-valid at every scale `γ ≥ 1`, has robust Lorden delay
   `o(γ)` uniformly over `Q ∈ 𝒬`. -/
theorem exists_isCalibratedAlarmFamily_iSup_lordenDelay_le_log_tfae
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) :
    List.TFAE [
      ∃ n ≠ 0, ∃ (φ : (Fin n → 𝓧) → ℝ) (q δ : ℝ), Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        0 < δ ∧ (∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q) ∧
        ∀ Q ∈ 𝒬, q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q),
      ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        IsCalibratedAlarmFamily T Filtration.piLT (iidNull S₁) η ∧
        ∃ C : ℝ, ∀ γ : ℝ, 1 ≤ γ →
          ⨆ Q ∈ 𝒬, lordenDelay (T γ) S₁ Q ≤ ENNReal.ofReal (C * (1 + Real.log γ)),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ, 1 ≤ γ →
          IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
        Tendsto (fun γ ↦ (⨆ Q ∈ 𝒬, lordenDelay (T γ) S₁ Q) / ENNReal.ofReal γ) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := fun ⟨n, hn, φ, q, δ, hφm, hφ, hδ, hφP, hφQ⟩ η hη ↦ by
    obtain ⟨D, -, -, hcal, ⟨C, hC⟩, -⟩ :=
      exists_isEDetector_lordenDelay_le_of_add_le_integral hS₁ hn hφm hφ hδ hφP hη
    refine ⟨_, hcal, C, fun γ hγ ↦ iSup₂_le fun Q hQ ↦ ?_⟩
    have := h𝒬 Q hQ
    exact hC γ hγ Q (hφQ Q hQ)
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨T, hcal, C, hC⟩ := h 1 one_pos
    refine ⟨T, fun γ hγ ↦ hcal.isFixedHorizonARLValid (isProbabilityMeasure_of_mem_iidNull hS₁) hγ,
      ENNReal.tendsto_div_ofReal_of_eventually_le_ofReal_add_mul_log (A := C) (B := C) ?_⟩
    filter_upwards [eventually_ge_atTop 1] with γ hγ
    exact (hC γ hγ).trans_eq (by rw [mul_add, mul_one])
  tfae_have 3 → 1 := fun ⟨T, hT, hlim⟩ ↦ by
    rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
    · -- the constant test `1` separates the alternatives from the empty null
      refine ⟨1, one_ne_zero, fun _ ↦ 1, 0, 1, measurable_const, by simp, one_pos, by simp,
        fun Q hQ ↦ ?_⟩
      have := h𝒬 Q hQ
      simp
    obtain ⟨γ, hγ3, hγ⟩ := exists_natCast_lt_div_two hlim
    have hγ0 : γ ≠ 0 := by omega
    obtain ⟨φ, hφm, hφ, hφP, hφQ⟩ := IsFixedHorizonARLValid.exists_test hS₁
      (by simpa only [ENNReal.ofReal_natCast] using hT γ (by exact_mod_cast (by omega : 1 ≤ γ)))
    refine ⟨γ, hγ0, φ, _, 1 / (2 * γ), hφm, hφ, by positivity, hφP, fun Q hQ ↦ ?_⟩
    have := h𝒬 Q hQ
    rw [sub_add_cancel]
    exact hφQ Q ((lintegral_le_lordenDelay hP₀).trans
      ((le_iSup₂ (f := fun Q (_ : Q ∈ 𝒬) ↦ lordenDelay (T γ) S₁ Q) Q hQ).trans hγ.le))
  tfae_finish

/-- **No uniform detection of alternatives that approach the null.** If some member `P₀` of a null
`S₁` of probability measures is a limit in total variation of alternatives in a set `𝒬` of
probability measures, then no family of alarms, fixed-horizon ARL-valid at every scale `γ ≥ 1`, has
robust Lorden delay `o(γ)` uniformly over `Q ∈ 𝒬`. -/
theorem not_exists_tendsto_iSup_lordenDelay_div_of_tvDist_lt
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {P₀ : Measure 𝓧} (hP₀ : P₀ ∈ S₁) (h : ∀ ε : ℝ, 0 < ε → ∃ Q ∈ 𝒬, tvDist Q P₀ < ε) :
    ¬ ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ γ, 1 ≤ γ →
        IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
      Tendsto (fun γ ↦ (⨆ Q ∈ 𝒬, lordenDelay (T γ) S₁ Q) / ENNReal.ofReal γ) atTop (𝓝 0) := by
  intro hT
  -- a test of `n` observations separating the alternatives from the null by a margin `δ`
  obtain ⟨n, hn, φ, q, δ, hφm, hφ, hδ, hφP, hφQ⟩ :=
    ((exists_isCalibratedAlarmFamily_iSup_lordenDelay_le_log_tfae hS₁ h𝒬).out 1 3).2 hT
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  obtain ⟨Q, hQ, hQP₀⟩ := h (δ / n) (by positivity)
  have := hS₁ P₀ hP₀
  have := h𝒬 Q hQ
  -- its means under `Q ^ n` and `P₀ ^ n` differ by at most `n * tvDist Q P₀ < δ`
  have hle := norm_integral_pi_sub_integral_pi_le (fun _ : Fin n ↦ Q) (fun _ ↦ P₀)
    hφm.aestronglyMeasurable hφm.aestronglyMeasurable (C := 1) fun x ↦ by
      rw [Real.norm_of_nonneg (hφ x).1]
      exact (hφ x).2
  rw [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_mul] at hle
  rw [lt_div_iff₀' hn0] at hQP₀
  linarith [(abs_le.1 hle).2, hφP P₀ hP₀, hφQ Q hQ]

/-! ### Events that the null does not charge -/

/-- **Bounded delays from events that the null does not charge** [Ram26, Corollary 4.19]. Let `B j`
be measurable events of `n j ≠ 0` observations with `P ^ n j (B j) = 0` for every `P` of a null `S₁`
of measures of mass at most one. For every `η > 0`, there is an e-detector `D` for the i.i.d. null,
vanishing at time `0`, whose threshold family is calibrated with slack `η`, and whose threshold rule
at every threshold `c` has robust Lorden delay at most `2 n j / Q ^ n j (B j)` under every
probability measure `Q`, for every `j`. The delay under a `Q` that charges some `B j` is thus
bounded uniformly in the threshold. -/
theorem exists_isEDetector_lordenDelay_le_of_pi_eq_zero (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    {n : ℕ → ℕ} (hn : ∀ j, n j ≠ 0) {B : (j : ℕ) → Set (Fin (n j) → 𝓧)}
    (hB : ∀ j, MeasurableSet (B j))
    (hnull : ∀ j, ∀ P ∈ S₁, Measure.pi (fun _ : Fin (n j) ↦ P) (B j) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily
        (fun γ ↦ fun ω ↦ Function.hittingAfter (D · ω) (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (j : ℕ) (c : ℝ≥0∞),
        lordenDelay (fun ω ↦ Function.hittingAfter (D · ω) (Ici c) 1) S₁ Q ≤
          2 * n j / Measure.pi (fun _ : Fin (n j) ↦ Q) (B j) := by
  classical
  -- the bets equal to `∞` on `B j` and to `1` elsewhere
  set G : (j : ℕ) → (Fin (n j) → 𝓧) → ℝ≥0∞ := fun j ↦ (B j).piecewise (fun _ ↦ ∞) 1
  have hG (j : ℕ) : IsEVar (G j) (sampleNull S₁ (n j)) :=
    (isEVar_one (measure_univ_le_one_of_mem_sampleNull hS₁ _)).piecewise_top (hB j)
      (forall_mem_sampleNull.2 (hnull j))
  obtain ⟨hD, hD0, hcal⟩ := isEDetector_and_isCalibratedAlarmFamily hn hG hη.le
  refine ⟨_, hD, hD0, hcal, fun Q _ j c ↦ ?_⟩
  rcases eq_or_ne (Measure.pi (fun _ : Fin (n j) ↦ Q) (B j)) 0 with hQ | hQ
  · rw [hQ, ENNReal.div_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (hn j)))]
    exact le_top
  have hp : 0 < (Measure.pi fun _ : Fin (n j) ↦ Q).real (B j) :=
    ENNReal.toReal_pos hQ (measure_ne_top _ _)
  -- the threshold is reached at the end of the first post-change block in `B j`, and the number of
  -- blocks in `B j` among the first `q` is a random walk
  refine (lordenDelay_hittingAfter_calibrateDetector_le_mul_lintegral (hn j)
    (U := fun q y ↦ ∑ r ∈ Finset.range q,
      (B j).indicator (1 : (Fin (n j) → 𝓧) → ℝ) (seqBlock (n j) r y)) (s := Ici 1)
    (fun q y hq ↦ ?_) S₁ Q).trans ?_
  · obtain ⟨r, hr, hrB⟩ : ∃ r ∈ Finset.range q, seqBlock (n j) r y ∈ B j := by
      by_contra! h
      rw [Finset.sum_eq_zero fun r hr ↦ indicator_of_notMem (h r hr) _, mem_Ici] at hq
      exact absurd hq (by norm_num)
    have htop : seqBlockProd (n j) (G j) q y = ⊤ := by
      have h0 (x : Fin (n j) → 𝓧) : G j x ≠ 0 := by by_cases h : x ∈ B j <;> simp [G, h]
      rw [seqBlockProd_def]
      exact WithTop.prod_eq_top hr (piecewise_eq_of_mem _ _ _ hrB) fun _ _ ↦ h0 _
    refine ⟨fun hq0 ↦ by simp [hq0] at hr, ?_⟩
    rw [htop, ENNReal.mul_top (by simp), ENNReal.mul_top]
    · exact le_top
    · exact (tsub_pos_of_lt (ENNReal.inv_lt_one.2 (ENNReal.one_lt_ofReal.2 (by linarith)))).ne'
  · calc n j * ∫⁻ y, ENat.toENNReal (Function.hittingAfter (fun q ↦ ∑ r ∈ Finset.range q,
          (B j).indicator (1 : (Fin (n j) → 𝓧) → ℝ) (seqBlock (n j) r y)) (Ici 1) 0)
          ∂Measure.infinitePi fun _ : ℕ ↦ Q
    _ ≤ n j * ENNReal.ofReal ((1 + 1) / (Measure.pi fun _ : Fin (n j) ↦ Q).real (B j)) := by
      gcongr
      exact lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q) (measurable_one.indicator (hB j))
        (fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x) hp
        (fun _ ↦ (integral_indicator_one (hB j)).ge) 1
    _ = 2 * n j / Measure.pi (fun _ : Fin (n j) ↦ Q) (B j) := by
      rw [ENNReal.ofReal_div_of_pos hp, ofReal_measureReal, one_add_one_eq_two,
        ENNReal.ofReal_ofNat, ← mul_div_assoc, mul_comm (n j : ℝ≥0∞)]

end ProbabilityTheory
