/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.RateProfile
public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.Data.EReal.Basic
import LMLExplore.EValues.BipolarRate.AlarmTime
import LMLExplore.EValues.BipolarRate.RateRecovery
import LMLExplore.EValues.BipolarRate.RestartedTest
import LMLExplore.EValues.BipolarRate.SequentialTest
import LMLExplore.EValues.BipolarRate.WeakSemicontinuity
import LMLExplore.EValues.EDetector.Detectability
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.Order.Filter.ENNReal

/-!
# Optimal detection delays in i.i.d. models

Observations are i.i.d. on a measurable space `𝓧`, the coordinates of `ℕ → 𝓧` with the filtration
`Filtration.piLT`. Before an unknown change time their law is in a null `S₁` of probability
measures, and after it the law is an alternative `Q` in a set `𝒬`. No family of alarms `T γ`,
fixed-horizon ARL-valid at the scales `γ`, has a robust Lorden delay
(`ProbabilityTheory.lordenDelay`) asymptotically smaller than `log γ / bipolarRate Q S₁` as
`γ → ∞` [Ram26, Proposition 4.7]. This file shows that this bound is attained at every `Q ∈ 𝒬` by
one family of alarms, without knowledge of `Q`, exactly when one e-process attains the bipolar rate
on `𝒬` (`ProbabilityTheory.AttainsBipolarRate`) in sequential testing [Ram26, Theorem 4.8]. The
threshold rules of one e-detector, with average run lengths calibrated by a deterministic clock,
then attain it. The same equivalence holds for the delays `log γ / r Q` of any rate profile `r` in
place of the bipolar rate [Ram26, Corollary 4.9]: they are achievable exactly when `r` is attainable
in testing (`ProbabilityTheory.IsAttainableProfile`). The bound is attained on every class `𝒬`
separable in total variation, on every class on which the smallest relative entropy to the null is
weakly lower semicontinuous, and on every class against a weakly compact null
[Ram26, Corollary 4.10]. A class with one law is separable, so the bound is attained at one law `Q`
with no hypothesis on the null. For one law, a rate `c < bipolarRate Q S₁` is even attained at every
scale up to a constant: the delay is at most `log γ / c + C` [EVR26, Note 61].

The rates are extended reals: `1 / r Q` is `(r Q).toENNReal⁻¹`, which is `∞` if `r Q ≤ 0` and `0`
if `r Q = ∞`.

## Main statements

* `ProbabilityTheory.exists_isEDetector_limsup_lordenDelay_div_log_le`: one e-detector from
  countably many bets `exp (g i)` with each `g i` bounded above, whose threshold rules have
  `limsup_{γ → ∞} (delay at γ) / log γ ≤ 1 / sup_i (∫ g i ∂Q ^ m i / m i)` at every `Q`.
* `ProbabilityTheory.exists_isEDetector_lordenDelay_le_of_lt_bipolarRate`: for one law `Q` and
  `0 < c < bipolarRate Q S₁`, one e-detector whose threshold rules have delay at most
  `log γ / c + C` at every scale `γ ≥ 1` and after every past.
* `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_lordenDelay_div_log`: the lower bound
  `1 / bipolarRate Q S₁` on the `liminf` of the delays divided by `log γ` [Ram26, (4.25)].
* `ProbabilityTheory.exists_limsup_lordenDelay_div_log_le_tfae`: the equivalence of attainable
  rate profiles, dominating bets and detection delays [Ram26, Corollary 4.9].
* `ProbabilityTheory.exists_tendsto_lordenDelay_div_log_tfae`: the equivalence of the attainment of
  the bipolar rate in testing and in change detection [Ram26, Theorem 4.8].
* `ProbabilityTheory.exists_isEDetector_tendsto_lordenDelay_div_log_of_isTVSeparable`,
  `ProbabilityTheory.exists_isEDetector_tendsto_lordenDelay_div_log_of_lowerSemicontinuousAt`,
  `ProbabilityTheory.exists_isEDetector_tendsto_lordenDelay_div_log_of_isCompact`: three classes on
  which the bound is attained [Ram26, Corollary 4.10].
* `ProbabilityTheory.exists_isEDetector_tendsto_lordenDelay_div_log`: the bound is attained at every
  law, for every null.

## Implementation notes

[Ram26] assumes that the rates are positive on `𝒬`, and that the profile of Corollary 4.9 is at most
the bipolar rate. Neither is needed: a nonpositive rate asks nothing of the delays, and a profile
attainable on `𝒬` is at most the bipolar rate there. The parts of [Ram26, Corollary 4.10] on the
smallest relative entropy are stated there on a Polish space, and here on a separable
pseudo-metrizable one. The alarms use no auxiliary randomization, as in
`LMLExplore.EValues.EDetector.Detectability`.

The fixed-horizon valid alarms of the equivalences, condition 3 of Corollary 4.9 and condition 2 of
Theorem 4.8, are turned into bets by restarting them
(`ProbabilityTheory.exists_le_iSup_integral_div_of_measure_le_div_of_limsup_le`), which uses only
their expected values under the i.i.d. laws of the alternatives, at most their delays.

The statements and proofs are adapted from `Ramdas2026Complete/Ram2026/Theorem4_8.lean`,
`Ramdas2026Complete/Ram2026/Corollary4_9.lean` and `Ramdas2026Complete/Ram2026/Corollary4_10.lean`
in `RemyDegenne/Ramdas2026Complete` at commit `8021b21f454e6fbeca5799b3fe91e6641be177b9`. The delays
at every scale for one post-change law are adapted from
`EValuesResearch/Results/DetectionDelay/FixedHorizon.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒬 : Set (Measure 𝓧)}

/-! ### Delays of the e-detector of countably many bets -/

/-- **One e-detector with the delays of countably many bets** [Ram26, proof of Theorem 4.8]. Let
`exp (g i)` be e-variables for the `m i`-sample nulls of a null `S₁`, with `m i ≠ 0` and `g i`
measurable and bounded above. For every `η > 0`, there is an e-detector `D` for the i.i.d. null,
vanishing at time `0`, whose threshold family is calibrated with slack `η` and has robust Lorden
delays with
`limsup_{γ → ∞} (delay at γ) / log γ ≤ 1 / sup_i ((∫ g i ∂Q ^ m i) / m i)` for every probability
measure `Q`. -/
theorem exists_isEDetector_limsup_lordenDelay_div_log_le {m : ℕ → ℕ} (hm : ∀ i, m i ≠ 0)
    {g : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ} (hg : ∀ i, Measurable (g i))
    (hgb : ∀ i, ∃ C, ∀ x, g i x ≤ C)
    (hge : ∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (m i)))
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        limsup (fun γ : ℝ ↦ lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) S₁ Q /
            ENNReal.ofReal (Real.log γ)) atTop ≤
          (⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (m i) ↦ Q)) / m i : ℝ) :
            EReal)).toENNReal⁻¹ := by
  choose C hC using hgb
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ :=
    exists_isEDetector_lordenDelay_le_of_bets hm hg hC hge hη
  refine ⟨D, hD, hD0, hcal, fun Q _ ↦ EReal.le_inv_toENNReal_iff.2 fun c hc hcsup ↦ ?_⟩
  -- a bet with a normalized mean above `c` has delay at most `(log γ + K) / c` at the scale `γ`,
  -- with `K = C i + log (1 + η⁻¹) + (i + 1) * log 2`
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 hcsup
  have hm0 : (0 : ℝ) < m i := by exact_mod_cast Nat.pos_of_ne_zero (hm i)
  rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hm0] at hi
  refine ENNReal.limsup_div_le_of_eventually_le_add_mul
    (K := ENNReal.ofReal (c⁻¹ * (C i + Real.log (1 + η⁻¹) + (i + 1) * Real.log 2)))
    (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_log_atTop) ENNReal.ofReal_ne_top ?_
  filter_upwards [eventually_ge_atTop 1] with γ hγ
  rw [← ENNReal.ofReal_mul (Real.log_nonneg hγ)]
  refine (hdelay i (c * m i) (by positivity) Q hi.le γ hγ S₁).trans
    (le_of_eq_of_le (congrArg ENNReal.ofReal ?_) ENNReal.ofReal_add_le)
  field_simp
  ring

/-- **Delays at every scale, for one post-change law** [EVR26, Note 61]. Let `S₁` be a null of
probability measures and `0 < c < bipolarRate Q S₁`. For every `η > 0`, there are a constant `C` and
an e-detector `D` for the i.i.d. null, vanishing at time `0`, whose threshold family is calibrated
with slack `η` and has a delay of Lorden at most `log γ / c + C` under `Q` at every scale `γ ≥ 1`.
This bound holds after every past, so for every class `T₁` of pre-change laws, contained in the null
or not. -/
theorem exists_isEDetector_lordenDelay_le_of_lt_bipolarRate
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {Q : Measure 𝓧} [IsProbabilityMeasure Q] {c : ℝ}
    (hc : 0 < c) (hcQ : (c : EReal) < bipolarRate Q S₁) {η : ℝ} (hη : 0 < η) :
    ∃ (D : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (C : ℝ), IsEDetector D Filtration.piLT (iidNull S₁) ∧
      (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ γ : ℝ, 1 ≤ γ → ∀ T₁ : Set (Measure 𝓧),
        lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) T₁ Q ≤
          ENNReal.ofReal (Real.log γ / c + C) := by
  obtain ⟨m, hm, v, hv, ⟨K, hK⟩, hvS, hvQ⟩ := exists_bounded_bet Q hcQ
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  -- the e-detector of the constant family of bets `exp v`, of which only the first one is used
  obtain ⟨D, hD, hD0, hcal, hdelay⟩ := exists_isEDetector_lordenDelay_le_of_bets
    (m := fun _ ↦ m) (g := fun _ ↦ v) (fun _ ↦ hm) (fun _ ↦ hv)
    (fun _ x ↦ (le_abs_self _).trans (hK x)) (fun _ ↦ ⟨by fun_prop, by
      rw [forall_mem_sampleNull]
      exact fun P hP ↦ hvS P hP (hS₁ P hP)⟩) hη
  refine ⟨D, (K + Real.log (1 + η⁻¹) + Real.log 2) / c, hD, hD0, hcal, fun γ hγ T₁ ↦
    (hdelay 0 (m * c) (by positivity) Q hvQ.le γ hγ T₁).trans_eq (congrArg ENNReal.ofReal ?_)⟩
  push_cast
  field_simp
  ring

/-! ### The information lower bound -/

/-- **The sharp lower bound on detection delays** [Ram26, Proposition 4.7, (4.25)]. Let `T γ`, for
every large enough scale `γ`, be fixed-horizon ARL-valid at scale `γ` for the i.i.d. null of a null
`S₁` of probability measures. For every probability measure `Q`, the robust Lorden delays satisfy
`liminf_{γ → ∞} (delay of T γ) / log γ ≥ 1 / bipolarRate Q S₁`. -/
theorem inv_toENNReal_bipolarRate_le_liminf_lordenDelay_div_log (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ᶠ γ in atTop,
      IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) :
    (bipolarRate Q S₁).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦ lordenDelay (T γ) S₁ Q / ENNReal.ofReal (Real.log γ)) atTop := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp [bipolarRate_empty]
  refine (inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div Q hS₁
    (hT.mono fun γ h ↦ h.isAlarm.isStoppingTime) (hT.mono fun γ h P hP ↦
      h.measure_le_natCast_le_div (infinitePi_mem_iidNull hP))).trans (liminf_le_liminf ?_)
  exact .of_forall fun γ ↦ by
    gcongr
    exact lintegral_le_lordenDelay hP₀

/-! ### Optimal detection and optimal testing -/

/-- **Achievable detection delays are attainable testing rates** [Ram26, Corollary 4.9]. For a
null `S₁` of probability measures, a class `𝒬` and a profile `r`, the following are equivalent:
1. `r` is attainable on `𝒬`: some cash-hedged e-process has a lower rate
   `liminf (1/n) 𝔼_Q[log (E n)]` at least `r Q` at every probability measure `Q ∈ 𝒬`;
2. countably many bounded block bets `exp (g i)` of `len i ≥ 1` observations have
   `r Q ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` at every probability measure `Q ∈ 𝒬`;
3. some alarms `T γ`, fixed-horizon ARL-valid at every scale `γ ≥ 1`, have robust Lorden delays
   with `limsup_{γ → ∞} (delay of T γ) / log γ ≤ 1 / r Q` at every probability measure `Q ∈ 𝒬`;
4. for every `η > 0`, the threshold rules of one e-detector vanishing at time `0` form a calibrated
   family with slack `η` and have such delays. -/
theorem exists_limsup_lordenDelay_div_log_le_tfae (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (r : Measure 𝓧 → EReal) :
    List.TFAE [
      IsAttainableProfile r S₁ 𝒬,
      ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
        (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
        (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          r Q ≤ ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ, 1 ≤ γ →
          IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          limsup (fun γ : ℝ ↦ lordenDelay (T γ) S₁ Q / ENNReal.ofReal (Real.log γ)) atTop ≤
            (r Q).toENNReal⁻¹,
      ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧
        (∀ ω, D 0 ω = 0) ∧
        IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1)
          Filtration.piLT (iidNull S₁) η ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          limsup (fun γ : ℝ ↦ lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) S₁ Q /
            ENNReal.ofReal (Real.log γ)) atTop ≤ (r Q).toENNReal⁻¹] := by
  tfae_have 1 ↔ 2 := isAttainableProfile_iff_exists_le_iSup_integral_div hS₁
  tfae_have 2 → 4 := by
    rintro ⟨len, g, hlen, hgm, hgb, hge, hle⟩ η hη
    obtain ⟨D, hD, hD0, hcal, hlim⟩ := exists_isEDetector_limsup_lordenDelay_div_log_le
      (fun i ↦ Nat.one_le_iff_ne_zero.1 (hlen i)) hgm
      (fun i ↦ (hgb i).imp fun C hC x ↦ (le_abs_self _).trans (hC x)) hge hη
    refine ⟨D, hD, hD0, hcal, fun Q _ hQ ↦ (hlim Q).trans ?_⟩
    exact ENNReal.inv_le_inv.2 (EReal.toENNReal_le_toENNReal (hle Q hQ))
  tfae_have 4 → 3 := by
    intro h
    obtain ⟨D, -, -, hcal, hlim⟩ := h 1 one_pos
    exact ⟨_, fun γ hγ ↦
      hcal.isFixedHorizonARLValid (isProbabilityMeasure_of_mem_iidNull hS₁) hγ, hlim⟩
  tfae_have 3 → 2 := by
    rintro ⟨T, hT, hlim⟩
    rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
    · -- the bounds are vacuous for the empty null, and the time `0` has expectation `0`
      exact exists_le_iSup_integral_div_of_measure_le_div_of_limsup_le hS₁ (T := fun _ _ ↦ 0)
        (.of_forall fun _ ↦ isStoppingTime_const _ 0) (by simp) (by simp)
    refine exists_le_iSup_integral_div_of_measure_le_div_of_limsup_le hS₁ (T := T)
      ((eventually_ge_atTop 1).mono fun γ hγ ↦ (hT γ hγ).isAlarm.isStoppingTime)
      ((eventually_ge_atTop 1).mono fun γ hγ P hP ↦
        (hT γ hγ).measure_le_natCast_le_div (infinitePi_mem_iidNull hP)) fun Q _ hQ ↦ ?_
    -- the expected alarm time is at most the delay
    refine (limsup_le_limsup (.of_forall fun γ ↦ ?_)).trans (hlim Q hQ)
    gcongr
    exact lintegral_le_lordenDelay hP₀
  tfae_finish

/-- **Optimal detection is optimal testing** [Ram26, Theorem 4.8]. For a null `S₁` of probability
measures and a class `𝒬`, the following are equivalent:
1. one e-process for the i.i.d. null attains the bipolar rate on `𝒬`;
2. some alarms `T γ`, fixed-horizon ARL-valid at every scale `γ ≥ 1`, have robust Lorden delays
   with `limsup_{γ → ∞} (delay of T γ) / log γ ≤ 1 / bipolarRate Q S₁` at every probability measure
   `Q ∈ 𝒬`;
3. for every `η > 0`, the threshold rules of one e-detector vanishing at time `0` form a calibrated
   family with slack `η` and have robust Lorden delays with
   `(delay at γ) / log γ → 1 / bipolarRate Q S₁` as `γ → ∞`, at every probability measure
   `Q ∈ 𝒬`. -/
theorem exists_tendsto_lordenDelay_div_log_tfae (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    List.TFAE [
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
          AttainsBipolarRate E S₁ 𝒬,
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ, 1 ≤ γ →
          IsFixedHorizonARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          limsup (fun γ : ℝ ↦ lordenDelay (T γ) S₁ Q / ENNReal.ofReal (Real.log γ)) atTop ≤
            (bipolarRate Q S₁).toENNReal⁻¹,
      ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧
        (∀ ω, D 0 ω = 0) ∧
        IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1)
          Filtration.piLT (iidNull S₁) η ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          Tendsto (fun γ : ℝ ↦ lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) S₁ Q /
            ENNReal.ofReal (Real.log γ)) atTop (𝓝 (bipolarRate Q S₁).toENNReal⁻¹)] := by
  have h := exists_limsup_lordenDelay_div_log_le_tfae (𝒬 := 𝒬) hS₁ fun Q ↦ bipolarRate Q S₁
  tfae_have 1 → 3 := by
    rintro ⟨E, hE, hatt⟩ η hη
    have h14 := h.out 1 4
    obtain ⟨D, hD, hD0, hcal, hlim⟩ := h14.1 (hatt.isAttainableProfile hS₁ hE) η hη
    refine ⟨D, hD, hD0, hcal, fun Q _ hQ ↦ tendsto_of_le_liminf_of_limsup_le
      (inv_toENNReal_bipolarRate_le_liminf_lordenDelay_div_log Q hS₁ ?_) (hlim Q hQ)⟩
    exact (eventually_ge_atTop 1).mono fun γ hγ ↦
      hcal.isFixedHorizonARLValid (isProbabilityMeasure_of_mem_iidNull hS₁) hγ
  tfae_have 3 → 2 := fun h3 ↦ (h.out 4 3).1 fun η hη ↦ by
    obtain ⟨D, hD, hD0, hcal, hlim⟩ := h3 η hη
    exact ⟨D, hD, hD0, hcal, fun Q _ hQ ↦ (hlim Q hQ).limsup_eq.le⟩
  tfae_have 2 → 1 := fun h2 ↦ by
    obtain ⟨len, g, -, hgm, hgb, hge, hle⟩ := (h.out 3 2).1 h2
    obtain ⟨E, hE, -, -, hatt, -⟩ := exists_isEProcess_attainsBipolarRate_of_le_iSup (𝒬 := 𝒬) hS₁
      hge (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _) hle
    exact ⟨E, hE, hatt⟩
  tfae_finish

/-! ### Classes with optimal detection -/

/-- **Optimal detection on a class separable in total variation** [Ram26, Corollary 4.10]. For a
null `S₁` of probability measures on any measurable space, a class `𝒬` separable in total variation
and every `η > 0`, the threshold rules of one e-detector for the i.i.d. null, vanishing at time `0`,
form a calibrated family with slack `η` and have robust Lorden delays with
`(delay at γ) / log γ → 1 / bipolarRate Q S₁` as `γ → ∞`, at every probability measure `Q ∈ 𝒬`. -/
theorem exists_isEDetector_tendsto_lordenDelay_div_log_of_isTVSeparable
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h𝒬 : IsTVSeparable 𝒬) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        Tendsto (fun γ : ℝ ↦ lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) S₁ Q /
          ENNReal.ofReal (Real.log γ)) atTop (𝓝 (bipolarRate Q S₁).toENNReal⁻¹) := by
  have h := (exists_tendsto_lordenDelay_div_log_tfae (𝒬 := 𝒬) hS₁).out 1 3
  exact h.1 (exists_isEProcess_attainsBipolarRate_of_isTVSeparable hS₁ h𝒬) η hη

/-- **Optimal detection of a change to one law** [EVR26, Note 61]. For a null `S₁` of probability
measures on any measurable space, a probability measure `Q` and every `η > 0`, the threshold rules
of one e-detector for the i.i.d. null, vanishing at time `0`, form a calibrated family with slack
`η` and have robust Lorden delays with `(delay at γ) / log γ → 1 / bipolarRate Q S₁` as `γ → ∞`. No
alarms that are fixed-horizon ARL-valid at the scales `γ` have a smaller limit
(`ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_lordenDelay_div_log`). -/
theorem exists_isEDetector_tendsto_lordenDelay_div_log (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      Tendsto (fun γ : ℝ ↦ lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) S₁ Q /
        ENNReal.ofReal (Real.log γ)) atTop (𝓝 (bipolarRate Q S₁).toENNReal⁻¹) := by
  have hQ : IsTVSeparable {Q} := (countable_singleton Q).isTVSeparable fun R hR ↦ by
    rw [mem_singleton_iff.1 hR]
    infer_instance
  obtain ⟨D, hD, hD0, hcal, hlim⟩ :=
    exists_isEDetector_tendsto_lordenDelay_div_log_of_isTVSeparable hS₁ hQ hη
  exact ⟨D, hD, hD0, hcal, hlim Q rfl⟩

section Weak

variable [TopologicalSpace 𝓧] [TopologicalSpace.PseudoMetrizableSpace 𝓧]
  [TopologicalSpace.SeparableSpace 𝓧]

/-- **Optimal detection at the smallest relative entropy** [Ram26, Corollary 4.10]. On a separable
pseudo-metrizable space whose σ-algebra contains the open sets, let `S₁` be a null of probability
measures and `𝒬` a class such that `R ↦ klInf R S₁` is lower semicontinuous for the topology of
weak convergence at every probability measure of `𝒬`. For every `η > 0`, the threshold rules of one
e-detector for the i.i.d. null, vanishing at time `0`, form a calibrated family with slack `η` and
have robust Lorden delays with `(delay at γ) / log γ → 1 / klInf Q S₁` as `γ → ∞`, at every
probability measure `Q ∈ 𝒬`. -/
theorem exists_isEDetector_tendsto_lordenDelay_div_log_of_lowerSemicontinuousAt
    [OpensMeasurableSpace 𝓧] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒬 : ∀ Q : ProbabilityMeasure 𝓧, (Q : Measure 𝓧) ∈ 𝒬 →
      LowerSemicontinuousAt (fun R : ProbabilityMeasure 𝓧 ↦ klInf (R : Measure 𝓧) S₁) Q)
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        Tendsto (fun γ : ℝ ↦ lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) S₁ Q /
          ENNReal.ofReal (Real.log γ)) atTop (𝓝 (klInf Q S₁).toENNReal⁻¹) := by
  have h := (exists_tendsto_lordenDelay_div_log_tfae (𝒬 := 𝒬) hS₁).out 1 3
  obtain ⟨D, hD, hD0, hcal, hlim⟩ := h.1
    (exists_isEProcess_attainsBipolarRate_of_lowerSemicontinuousAt hS₁ h𝒬) η hη
  refine ⟨D, hD, hD0, hcal, fun Q hQP hQ ↦ ?_⟩
  -- the bipolar rate is the smallest relative entropy where the latter is lower semicontinuous
  have hrate : bipolarRate Q S₁ = klInf Q S₁ :=
    bipolarRate_eq_klInf_of_lowerSemicontinuousAt ⟨Q, hQP⟩ S₁ hS₁ (h𝒬 ⟨Q, hQP⟩ hQ)
  exact hrate ▸ hlim Q hQ

/-- **Optimal detection from a weakly compact null** [Ram26, Corollary 4.10]. On a separable
pseudo-metrizable space with its Borel σ-algebra, let the members of a null `S₁` of probability
measures form a compact set of `ProbabilityMeasure 𝓧`. For every `η > 0`, the threshold rules of one
e-detector for the i.i.d. null, vanishing at time `0`, form a calibrated family with slack `η` and
have robust Lorden delays with `(delay at γ) / log γ → 1 / klInf Q S₁` as `γ → ∞`, at every
probability measure `Q`. -/
theorem exists_isEDetector_tendsto_lordenDelay_div_log_of_isCompact [BorelSpace 𝓧]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hcpt : IsCompact {P : ProbabilityMeasure 𝓧 | (P : Measure 𝓧) ∈ S₁}) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D Filtration.piLT (iidNull S₁) ∧ (∀ ω, D 0 ω = 0) ∧
      IsCalibratedAlarmFamily (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) Filtration.piLT
        (iidNull S₁) η ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        Tendsto (fun γ : ℝ ↦ lordenDelay (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) S₁ Q /
          ENNReal.ofReal (Real.log γ)) atTop (𝓝 (klInf Q S₁).toENNReal⁻¹) := by
  obtain ⟨D, hD, hD0, hcal, hlim⟩ :=
    exists_isEDetector_tendsto_lordenDelay_div_log_of_lowerSemicontinuousAt (𝒬 := univ) hS₁
      (fun Q _ ↦ lowerSemicontinuous_klInf_of_isCompact S₁ hS₁ hcpt Q) hη
  exact ⟨D, hD, hD0, hcal, fun Q _ ↦ hlim Q (mem_univ Q)⟩

end Weak

end ProbabilityTheory
