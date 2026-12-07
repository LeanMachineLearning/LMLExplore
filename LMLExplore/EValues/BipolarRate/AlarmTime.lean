/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.StoppingTime
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.Process.Filtration

/-!
# The information lower bound for alarm times

Let `S₁` be a set of probability measures on `𝓧` (the null, or pre-change laws) and `Q₁` a
probability measure on `𝓧` (the alternative, or post-change law). The observations are the
coordinates of `ℕ → 𝓧`, with the i.i.d. laws `Measure.infinitePi fun _ ↦ P` and the filtration
`Filtration.piLT`; write `d = bipolarRate Q₁ S₁` for the intrinsic growth rate of `Q₁` against
`S₁`.

The alarm time `T` of a change detection procedure, a stopping time with the fixed-horizon
false-alarm bounds `P^ℕ (T ≤ n) ≤ n / γ` for every `P ∈ S₁` and every `n`, cannot raise an alarm
quickly under the i.i.d. law of `Q₁`: if `μ = 𝔼_{Q₁^ℕ} T` and `d` are finite, then
`d μ + μ log μ - (μ - 1) log (μ - 1) ≥ log γ`, and in particular `d μ + log μ + 1 ≥ log γ`
[Ram26, Proposition 4.7]. For alarm times `T γ` with these bounds at every large scale `γ`,
`liminf_{γ → ∞} 𝔼_{Q₁^ℕ} (T γ) / log γ ≥ 1 / d`.

The bound at `n = 0` says that `T ≥ 1`: an alarm needs at least one observation. [Ram26] asks for
the bounds at `n ≥ 1` of alarm times, which are at least `1`, and so satisfy the bound at `n = 0`.

## Main statements

* `ProbabilityTheory.log_add_log_add_mul_log_le_mul_bipolarRate`: for every `ρ ∈ (0, 1)`,
  `log γ + log ((1 - ρ) / ρ) + μ log ρ ≤ μ d` [Ram26, proof of Proposition 4.7].
* `ProbabilityTheory.log_le_mul_add_mul_log_sub_of_measure_le_div`:
  `log γ ≤ d μ + μ log μ - (μ - 1) log (μ - 1)` [Ram26, Proposition 4.7, (4.23)].
* `ProbabilityTheory.log_le_mul_add_log_add_one_of_measure_le_div`:
  `log γ ≤ d μ + log μ + 1` [Ram26, Proposition 4.7, (4.24)].
* `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div`:
  `liminf_{γ → ∞} 𝔼_{Q₁^ℕ} (T γ) / log γ ≥ 1 / d`, the bound (4.25) of
  [Ram26, Proposition 4.7] with the expected alarm time after a change at the first observation in
  place of the robust Lorden delay, which is at least that.

## Implementation notes

The proof is not that of [Ram26], which restarts the alarm after each false alarm, bounds the
probability that `k` runs end by time `n` under the null and applies the law of large numbers under
`Q₁`. Here, the false-alarm bounds give `𝔼_P[ρ ^ T 𝟙{T < ∞}] ≤ ρ / ((1 - ρ) γ)` for every
`P ∈ S₁` (`MeasureTheory.setLIntegral_pow_toNat_le_div`, by summation by parts), so that
`γ (1 - ρ) / ρ · ρ ^ T` is an e-variable at the stopping time `T`. The Wald inequality at the
bipolar rate (`ProbabilityTheory.eintegral_log_le_lintegral_mul_bipolarRate`) bounds its expected
logarithm under `Q₁` by `μ d`, which is the bound for `ρ`. With `ρ = e^{-λ}` this is the bound
`d μ ≥ log γ + log (e^λ - 1) - λ μ` of the proof of [Ram26, Proposition 4.7], and
`ρ = (μ - 1) / μ` optimizes it (`Real.le_add_mul_log_sub_mul_log_of_forall_le`).

This file is adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`, and its comparison with the alarm-time
form of [Ram26, Proposition 4.7] (the bounds at `n ≥ 1` of alarm times, which give the bound at
`n = 0`, and the expected alarm time in place of the robust Lorden delay) from
`Ramdas2026Complete/Ram2026/Proposition4_7.lean` in the same repository at the same commit.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- **The information bound for one bet** [Ram26, proof of Proposition 4.7]. Let `T` be a stopping
time of `Filtration.piLT` with `P^ℕ (T ≤ n) ≤ n / γ` for every `P` in a nonempty null `S₁` of
probability measures and every `n`, where `γ > 0`, and with a finite expectation `μ` under the
i.i.d. law of `Q₁`. For every `ρ ∈ (0, 1)`, `log γ + log ((1 - ρ) / ρ) + μ log ρ ≤ μ d` in
`EReal`, where `d` is the bipolar rate of `Q₁` against `S₁`. -/
theorem log_add_log_add_mul_log_le_mul_bipolarRate (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ne : S₁.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≠ ⊤)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ((Real.log γ + Real.log ((1 - ρ) / ρ) + (∫⁻ ω, ENat.toENNReal (T ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal * Real.log ρ : ℝ) : EReal) ≤
      ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) : ℝ≥0∞) : EReal) *
        bipolarRate Q₁ S₁ := by
  set Qi := Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  set c := γ * ((1 - ρ) / ρ) with hc_def
  have hc : 0 < c := mul_pos hγ (div_pos (by linarith) hρ0)
  -- Step 1: `c ρ ^ T` is an e-variable at `T` for the null
  set Y : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal c * ENNReal.ofReal ρ ^ ENat.toNat (T ω)
  have hTm := hT.measurable_enat
  have hTe : Measurable fun ω ↦ ENat.toENNReal (T ω) := measurable_from_top.comp hTm
  have hTQ : ∀ᵐ ω ∂Qi, T ω ≠ ⊤ := ae_ne_top_of_lintegral_toENNReal_ne_top hTm.aemeasurable hμ
  have hY : Measurable[hT.measurableSpace] Y :=
    (Measurable.of_discrete (f := fun t : WithTop ℕ ↦
      ENNReal.ofReal c * ENNReal.ofReal ρ ^ ENat.toNat t)).comp hT.measurable
  have hYS (P : Measure 𝓧) (hP : P ∈ S₁) :
      ∫⁻ ω in {ω | T ω ≠ ⊤}, Y ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1 := by
    have hρ1' : ENNReal.ofReal ρ < 1 := ENNReal.ofReal_lt_one.2 hρ1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal c * ∫⁻ ω in {ω | T ω ≠ ⊤}, ENNReal.ofReal ρ ^ ENat.toNat (T ω)
          ∂Measure.infinitePi (fun _ : ℕ ↦ P)
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal ρ / ((1 - ENNReal.ofReal ρ) * ENNReal.ofReal γ)) := by
      gcongr
      exact setLIntegral_pow_toNat_le_div hTm.aemeasurable hρ1' (hfix P hP)
    _ = 1 := by
      -- the real identity `c ρ / ((1 - ρ) γ) = 1`, transferred by `toReal`
      rw [← ENNReal.toReal_eq_one_iff]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal, hc.le, hρ0.le,
        hγ.le, ENNReal.toReal_sub_of_le, ENNReal.ofReal_le_one, hρ1.le, ne_eq, ENNReal.one_ne_top,
        not_false_eq_true, ENNReal.toReal_one]
      rw [hc_def]
      field_simp
  -- Step 2: the Wald inequality bounds its expected logarithm by `μ d`
  have h := eintegral_log_le_lintegral_mul_bipolarRate Q₁ hS₁ hS₁ne hT hY hYS hTQ
  -- Step 3: its expected logarithm is `log c + μ log ρ`
  have hlog (ω : ℕ → 𝓧) : ENNReal.log (Y ω) =
      ((Real.log c + (ENat.toENNReal (T ω)).toReal * Real.log ρ : ℝ) : EReal) := by
    simp only [Y]
    rw [← ENNReal.ofReal_pow hρ0.le, ← ENNReal.ofReal_mul hc.le,
      ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_pow]
    -- `T ω : WithTop ℕ` is read in `ℕ∞`, which is `WithTop ℕ`
    congr 3
    exact (ENat.toReal_toENNReal (T ω)).symm
  have hint : Integrable (fun ω ↦ (ENat.toENNReal (T ω)).toReal) Qi :=
    integrable_toReal_of_lintegral_ne_top hTe.aemeasurable hμ
  have hint' : Integrable
      (fun ω ↦ Real.log c + (ENat.toENNReal (T ω)).toReal * Real.log ρ) Qi :=
    (integrable_const _).add (hint.mul_const _)
  have hE : ∫ᵉ ω, ENNReal.log (Y ω) ∂Qi =
      ((Real.log c + (∫⁻ ω, ENat.toENNReal (T ω) ∂Qi).toReal * Real.log ρ : ℝ) : EReal) := by
    rw [eintegral_congr hlog, eintegral_eq_integral hint',
      integral_add (integrable_const _) (hint.mul_const _), integral_const, integral_mul_const,
      integral_toReal hTe.aemeasurable (by
        filter_upwards [hTQ] with ω hω
        exact lt_top_iff_ne_top.2 (ENat.toENNReal_ne_top.2 hω))]
    simp
  rw [hE] at h
  refine le_of_eq_of_le ?_ h
  rw [hc_def, Real.log_mul hγ.ne' (div_pos (by linarith) hρ0).ne']

/-- An alarm time with the false-alarm bound `P^ℕ (T ≤ 0) ≤ 0 / γ` for a member `P` of the null is
at least `1` everywhere, as `{T ≤ 0}` is known at time `0` of `Filtration.piLT`, and so has
expectation at least `1` under the i.i.d. law of `Q₁`. -/
private lemma one_le_toReal_lintegral_of_measure_le_div (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ne : S₁.Nonempty) {γ : ℝ}
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≠ ⊤) :
    1 ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal := by
  obtain ⟨P, hP⟩ := hS₁ne
  have := hS₁ P hP
  -- if `T` vanishes somewhere, it vanishes everywhere, against the bound at `n = 0`
  have hT1 (ω : ℕ → 𝓧) : (1 : ℝ≥0∞) ≤ ENat.toENNReal (T ω) := by
    have h : (1 : ℕ∞) ≤ T ω := by
      refine Order.one_le_iff_ne_zero.2 fun h0 ↦ ?_
      have hall (ω' : ℕ → 𝓧) : T ω' = 0 :=
        -- `h0` is stated in `ℕ∞`, which is `WithTop ℕ` with the same `0`
        hT.eq_of_forall_lt (n := 0) (by rw [Nat.cast_zero]; exact h0)
          (fun i hi ↦ absurd hi i.not_lt_zero)
      simpa [hall] using hfix P hP 0
    calc (1 : ℝ≥0∞) = ENat.toENNReal 1 := ENat.toENNReal_one.symm
    _ ≤ ENat.toENNReal (T ω) := ENat.toENNReal_mono h
  have h : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) := by
    simpa using lintegral_mono hT1 (μ := Measure.infinitePi (fun _ : ℕ ↦ Q₁))
  simpa using ENNReal.toReal_mono hμ h

/-- **The finite-scale information lower bound** [Ram26, Proposition 4.7, (4.23)]. Let `T` be a
stopping time of `Filtration.piLT` with `P^ℕ (T ≤ n) ≤ n / γ` for every `P` in a set `S₁` of
probability measures and every `n`, where `γ > 0`, with a finite expectation `μ` under the i.i.d.
law of `Q₁`, and let the bipolar rate `d` of `Q₁` against `S₁` be finite. Then
`log γ ≤ d μ + μ log μ - (μ - 1) log (μ - 1)`, with `0 log 0 = 0`. -/
theorem log_le_mul_add_mul_log_sub_of_measure_le_div (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℝ} (hγ : 0 < γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≠ ⊤)
    (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q₁ S₁).toReal * (∫⁻ ω, ENat.toENNReal (T ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal +
      ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal *
          Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal -
        ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal - 1) *
          Real.log ((∫⁻ ω, ENat.toENNReal (T ω)
            ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal - 1)) := by
  have hS₁ne := nonempty_of_bipolarRate_ne_top hd
  refine Real.le_add_mul_log_sub_mul_log_of_forall_le
    (one_le_toReal_lintegral_of_measure_le_div Q₁ hS₁ hS₁ne hT hfix hμ) fun ρ hρ0 hρ1 ↦ ?_
  have h := log_add_log_add_mul_log_le_mul_bipolarRate Q₁ hS₁ hS₁ne hγ hT hfix hμ hρ0 hρ1
  rw [← EReal.coe_ennreal_toReal hμ,
    ← coe_toReal_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) hd, ← EReal.coe_mul,
    EReal.coe_le_coe_iff] at h
  linarith

/-- **The simple information lower bound** [Ram26, Proposition 4.7, (4.24)]. Let `T` be a
stopping time of `Filtration.piLT` with `P^ℕ (T ≤ n) ≤ n / γ` for every `P` in a set `S₁` of
probability measures and every `n`, where `γ > 0`, with a finite expectation `μ` under the i.i.d.
law of `Q₁`, and let the bipolar rate `d` of `Q₁` against `S₁` be finite. Then
`log γ ≤ d μ + log μ + 1`. -/
theorem log_le_mul_add_log_add_one_of_measure_le_div (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℝ} (hγ : 0 < γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≠ ⊤)
    (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q₁ S₁).toReal * (∫⁻ ω, ENat.toENNReal (T ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal +
      Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal + 1 := by
  set m := (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal
  have hS₁ne := nonempty_of_bipolarRate_ne_top hd
  have hm : 1 ≤ m := one_le_toReal_lintegral_of_measure_le_div Q₁ hS₁ hS₁ne hT hfix hμ
  have h := log_le_mul_add_mul_log_sub_of_measure_le_div Q₁ hS₁ hγ hT hfix hμ hd
  -- `m log m - (m - 1) log (m - 1) ≤ log (m - 1 / 2) + 1 ≤ log m + 1`
  have h1 := Real.add_one_mul_log_sub_le_one (y := m - 1) (by linarith)
  have h2 : Real.log (m - 1 + 1 / 2) ≤ Real.log m := Real.log_le_log (by linarith) (by linarith)
  rw [sub_add_cancel] at h1
  linarith

/-- **The sharp lower bound on expected alarm times** [Ram26, Proposition 4.7, (4.25), with the
expected alarm time under the i.i.d. law of `Q₁` in place of the robust Lorden delay]. Let `T γ`,
for every large enough scale `γ`, be a stopping time of `Filtration.piLT` with
`P^ℕ (T γ ≤ n) ≤ n / γ` for every `P` in a set `S₁` of probability measures and every `n`. Then
`liminf_{γ → ∞} 𝔼_{Q₁^ℕ} (T γ) / log γ ≥ 1 / d`, where `d` is the bipolar rate of `Q₁` against
`S₁` (with `1 / 0 = ∞` and `1 / ∞ = 0`). -/
theorem inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div
    (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ᶠ γ in atTop, IsStoppingTime Filtration.piLT (T γ))
    (hfix : ∀ᶠ γ in atTop, ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T γ ω ≤ n} ≤ n / ENNReal.ofReal γ) :
    (bipolarRate Q₁ S₁).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦ (∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)) /
        ENNReal.ofReal (Real.log γ)) atTop := by
  by_cases hd : bipolarRate Q₁ S₁ = ⊤
  · simp [hd]
  have hS₁ne := nonempty_of_bipolarRate_ne_top hd
  set d := (bipolarRate Q₁ S₁).toReal
  have hd0 : 0 ≤ d :=
    EReal.toReal_nonneg (bipolarRate_nonneg Q₁ fun P hP ↦ (hS₁ P hP).measure_univ.le)
  have hdE : (bipolarRate Q₁ S₁).toENNReal = ENNReal.ofReal d := EReal.toENNReal_of_ne_top hd
  refine ENNReal.le_of_forall_nnreal_lt fun b hb ↦ ?_
  -- Step 1: `b d < 1`
  have hbd : (b : ℝ) * d < 1 := by
    rcases hd0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact one_pos
    · rw [hdE, ← ENNReal.ofReal_inv_of_pos h0, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 h0)] at hb
      calc (b : ℝ) * d < d⁻¹ * d := mul_lt_mul_of_pos_right hb h0
      _ = 1 := inv_mul_cancel₀ h0.ne'
  -- Step 2: some `ε > 0` with `b (d + ε) < 1`
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (b : ℝ) * (d + ε) < 1 ∧ 0 < ε := by
    have hlim : Tendsto (fun ε : ℝ ↦ (b : ℝ) * (d + ε)) (𝓝[>] 0) (𝓝 ((b : ℝ) * d)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (b : ℝ) * (d + ε)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hlim.eventually (gt_mem_nhds hbd)).and self_mem_nhdsWithin).exists
  have hgap : 0 < 1 - (b : ℝ) * (d + ε) := by linarith
  -- Step 3: for `γ` large, `b log γ ≤ 𝔼 (T γ)`, from `log γ ≤ d μ + log μ + 1` and
  -- `log μ ≤ ε μ - log ε - 1`
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hT, hfix, eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (-Real.log ε / (1 - b * (d + ε)))]
    with γ hTγ hfixγ hγ hK
  set μT := ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  by_cases hμ : μT = ⊤
  · rw [hμ, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hm1 : 1 ≤ μT.toReal :=
    one_le_toReal_lintegral_of_measure_le_div Q₁ hS₁ hS₁ne hTγ hfixγ hμ
  have h1 := log_le_mul_add_log_add_one_of_measure_le_div Q₁ hS₁ (by linarith) hTγ hfixγ hμ hd
  have h2 : Real.log (ε * μT.toReal) ≤ ε * μT.toReal - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul hε0.ne' (by linarith)] at h2
  rw [div_le_iff₀ hgap] at hK
  have hbm : (b : ℝ) * Real.log γ ≤ μT.toReal := by
    have : (d + ε) * ((b : ℝ) * Real.log γ) ≤ (d + ε) * μT.toReal := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hlog).ne') (.inl ENNReal.ofReal_ne_top)]
  simpa [ENNReal.ofReal_mul, hμ] using ENNReal.ofReal_le_ofReal hbm

end ProbabilityTheory
