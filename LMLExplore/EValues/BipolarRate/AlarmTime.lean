/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.StoppingTime
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Order.Filter.ENNReal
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
* `ProbabilityTheory.ofReal_div_exp_one_le_lintegral_of_bipolarRate_eq_zero`: `μ ≥ γ / e` if
  `d = 0`, in place of the bound `√γ - 1` of [EVR26, Note 61, Theorem 1].
* `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div`:
  `liminf_{γ → ∞} 𝔼_{Q₁^ℕ} (T γ) / log γ ≥ 1 / d`, the bound (4.25) of
  [Ram26, Proposition 4.7] with the expected alarm time after a change at the first observation in
  place of the robust Lorden delay, which is at least that.

## Implementation notes

The proof is not that of [Ram26], which restarts the alarm after each false alarm, bounds the
probability that `k` runs end by time `n` under the null and applies the law of large numbers under
`Q₁`. Here, the false-alarm bounds give `𝔼_P[ρ ^ T 𝟙{T < ∞}] ≤ ρ / ((1 - ρ) γ)` for every
`P ∈ S₁` (`MeasureTheory.setLIntegral_pow_toNat_le_div`, by summation by parts), so that
`γ (1 - ρ) / ρ · ρ ^ T` is an e-variable at the stopping time `T`
(`MeasureTheory.setLIntegral_ofReal_mul_pow_toNat_le_one`). The Wald inequality at the bipolar rate
(`ProbabilityTheory.eintegral_log_le_lintegral_mul_bipolarRate`) bounds its expected logarithm under
`Q₁` by `μ d`, which is the bound for `ρ`. With `ρ = e^{-λ}` this is the bound
`d μ ≥ log γ + log (e^λ - 1) - λ μ` of the proof of [Ram26, Proposition 4.7], and
`ρ = (μ - 1) / μ` optimizes it (`Real.le_add_mul_log_sub_mul_log_of_forall_le`). The
same proof, with the Wald inequality with a design, gives the bounds for alarms on the data that an
algorithm collects from several streams (`LMLExplore.EValues.BipolarRate.Design.AlarmTime`).

This file is adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`, and its comparison with the alarm-time
form of [Ram26, Proposition 4.7] (the bounds at `n ≥ 1` of alarm times, which give the bound at
`n = 0`, and the expected alarm time in place of the robust Lorden delay) from
`Ramdas2026Complete/Ram2026/Proposition4_7.lean` in the same repository at the same commit. The
statement at rate zero is adapted from `EValuesResearch/Results/DetectionDelay/FixedHorizon.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the bound is `√γ - 1` and the alarms may
use an auxiliary variable.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61.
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
  have hc : 0 < (1 - ρ) / ρ := div_pos (by linarith) hρ0
  have hTm := hT.measurable'
  -- the bet on the alarm time is an e-variable at `T` for the null, and the Wald inequality bounds
  -- its expected logarithm by `μ d`
  have hY : Measurable[hT.measurableSpace] fun ω ↦
      ENNReal.ofReal (γ * ((1 - ρ) / ρ)) * ENNReal.ofReal ρ ^ ENat.toNat (T ω) :=
    (Measurable.of_discrete (f := fun t : WithTop ℕ ↦
      ENNReal.ofReal (γ * ((1 - ρ) / ρ)) * ENNReal.ofReal ρ ^ ENat.toNat t)).comp hT.measurable
  have h := eintegral_log_le_lintegral_mul_bipolarRate Q₁ hS₁ hS₁ne hT hY
    (fun P hP ↦ setLIntegral_ofReal_mul_pow_toNat_le_one hTm.aemeasurable hγ hρ0 hρ1 (hfix P hP))
    (ae_ne_top_of_lintegral_toENNReal_ne_top hTm.aemeasurable hμ)
  rwa [eintegral_log_ofReal_mul_pow_toNat hTm.aemeasurable hμ (mul_pos hγ hc) hρ0,
    Real.log_mul hγ.ne' hc.ne'] at h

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
  have hT1 (ω : ℕ → 𝓧) : (1 : ℝ≥0∞) ≤ ENat.toENNReal (T ω) := by
    have h : 1 ≤ T ω := hT.one_le_of_measure_le_zero_lt Filtration.piLT_zero
      ((hfix P hP 0).trans_lt (by simp)) ω
    calc (1 : ℝ≥0∞) = ENat.toENNReal (1 : WithTop ℕ) := ENat.toENNReal_withTop_one.symm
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
  have h1 := Real.mul_log_sub_mul_log_le_log_add_one hm
  linarith

/-- **Alarms against a null at rate zero.** Let `T` be a stopping time of `Filtration.piLT` with
`P^ℕ (T ≤ n) ≤ n / γ` for every `P` in a set `S₁` of probability measures and every `n`. If the
bipolar rate of `Q₁` against `S₁` is `0`, the expected value of `T` under the i.i.d. law of `Q₁` is
at least `γ / e`, a lower bound that is linear in `γ` and not logarithmic. The bound of
[EVR26, Note 61, Theorem 1], for alarms that may use an auxiliary variable, is `√γ - 1`. -/
theorem ofReal_div_exp_one_le_lintegral_of_bipolarRate_eq_zero {Q₁ : Measure 𝓧}
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hd : bipolarRate Q₁ S₁ = 0) {γ : ℝ} {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime Filtration.piLT T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ) :
    ENNReal.ofReal (γ / Real.exp 1) ≤
      ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hγ (Real.exp_pos 1).le)]
  by_cases hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) = ⊤
  · simp [hμ]
  have hd' : bipolarRate Q₁ S₁ ≠ ⊤ := by simp [hd]
  have h1 := one_le_toReal_lintegral_of_measure_le_div Q₁ hS₁ (nonempty_of_bipolarRate_ne_top hd')
    hT hfix hμ
  have h := log_le_mul_add_log_add_one_of_measure_le_div Q₁ hS₁ hγ hT hfix hμ hd'
  rw [hd, EReal.toReal_zero, zero_mul, zero_add] at h
  refine ENNReal.ofReal_le_of_le_toReal ((div_le_iff₀ (Real.exp_pos 1)).2 ?_)
  rwa [← Real.log_le_log_iff hγ (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp]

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
  -- `log γ ≤ d μ + log μ + 1`, where `log μ + 1` is negligible with respect to `μ`
  refine ENNReal.inv_toENNReal_le_liminf_div_of_eventually_le_mul_add
    (g := fun x ↦ Real.log x + 1) (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_log_atTop)
    (.of_forall fun _ ↦ ENNReal.ofReal_ne_top) (fun ε hε ↦ ?_) ?_
  · obtain ⟨K, hK⟩ := Real.exists_forall_mul_log_one_add_le 1 hε
    refine ⟨K + 1, fun x hx ↦ ?_⟩
    have h : Real.log x ≤ Real.log (1 + x) := by
      rcases hx.eq_or_lt with rfl | hx0
      · simp
      · exact Real.log_le_log hx0 (by linarith)
    linarith [hK x hx]
  · filter_upwards [hT, hfix, eventually_ge_atTop 1] with γ hTγ hfixγ hγ hμ
    have h := log_le_mul_add_log_add_one_of_measure_le_div Q₁ hS₁ (by linarith) hTγ hfixγ hμ hd
    rw [← coe_toReal_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) hd,
      ← EReal.coe_ennreal_toReal hμ, EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg hγ)]
    exact_mod_cast h.trans_eq (add_assoc _ _ _)

end ProbabilityTheory
