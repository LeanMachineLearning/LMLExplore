/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EDetector.AuxiliaryVariables
public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.EValues.EProcess.LevelStoppingTime
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.BipolarRate.Alarm.Time
import LMLExplore.EValues.BipolarRate.StoppingTime
import LMLExplore.Probability.Process.AuxiliaryVariables
import LeanMachineLearning.ForMathlib.Probability.ConditionalProbability

/-!
# Lower bounds for alarms and sequential tests with auxiliary variables

Let `S₁` be a set of probability measures on `𝓧` (the null, or pre-change laws), `Q` a probability
measure on `𝓧` (the alternative, or post-change law) and `d = bipolarRate Q S₁`. Alarms and
sequential tests may read, next to the observations, a point of a measurable space `𝓢`, of law `π`,
that is independent of the observations and revealed along a filtration `𝓖` of `𝓢`: they are
stopping times of `𝓖.prod Filtration.piLT` on `𝓢 × (ℕ → 𝓧)`. The spaces `𝓢` and `𝓧` are arbitrary.
This file proves that the auxiliary variables do not improve the lower bounds of
`LMLExplore.EValues.BipolarRate.Alarm.Time`, `LMLExplore.EValues.EDetector.OptimalDelay` and
`LMLExplore.EValues.BipolarRate.StoppingTime` [EVR26, Note 61].

**Alarms.** Let `T` be a stopping time, such as an alarm, with `(π ⊗ P^ℕ) (T ≤ n) ≤ n / γ` for every
`P ∈ S₁` and every `n`, and let `μ` be its mean under `π ⊗ Q^ℕ`. If `μ` and `d` are finite, then
`log γ ≤ d μ + μ log μ - (μ - 1) log (μ - 1)`, hence `log γ ≤ d μ + log μ + 1`, and `μ ≥ γ / e` if
`d = 0`. No family of such alarms has a `liminf_{γ → ∞}` of its means, of its delays of Pollak or of
its delays of Lorden, divided by `log γ`, smaller than `1 / d`.

**Sequential tests.** A sequential test `τ` of level `α` with auxiliary variables has
`log (1/α) / d ≤ 𝔼[τ]` under `π ⊗ Q^ℕ`, the bound of the tests without auxiliary variables, although
it can stop at the time `0`, before the first observation, with a probability up to `α`. If `τ k`
has level `exp (-k)` for every `k`, then `liminf_k τ k / k ≥ 1 / d` almost surely.

## Main statements

* `ProbabilityTheory.log_le_mul_add_mul_log_sub_of_measure_prod_le_div`:
  `log γ ≤ d μ + μ log μ - (μ - 1) log (μ - 1)` for the alarms with auxiliary variables, and
  `ProbabilityTheory.log_le_mul_add_log_add_one_of_measure_prod_le_div`: `log γ ≤ d μ + log μ + 1`.
* `ProbabilityTheory.ofReal_div_exp_one_le_lintegral_prod_of_bipolarRate_eq_zero`: `μ ≥ γ / e` if
  `d = 0`.
* `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_prod_le_div`,
  `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_seededPollakDelay_div_log`,
  `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_seededLordenDelay_div_log`: the bound
  `1 / d` on the `liminf` of the means, of the delays of Pollak and of the delays of Lorden, divided
  by `log γ`.
* `ProbabilityTheory.IsLevelStoppingTime.max_one_comp_seedOfObs`: the maximum of `1` and of a
  sequential test with auxiliary variables is a sequential test of the same level, without auxiliary
  variables, for observations to which auxiliary variables are added.
* `ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral_prod`: a sequential test of
  level `α` with auxiliary variables has `log (1/α) / d ≤ 𝔼[τ]`.
* `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_lintegral_prod_div_log`: such tests `τ α`
  of level `α` have `liminf_{α → 0} 𝔼[τ α] / log (1/α) ≥ 1 / d`.
* `ProbabilityTheory.ae_prod_inv_toENNReal_bipolarRate_le_liminf_div`: such tests `τ k` of level
  `exp (-k)` have `liminf_k τ k / k ≥ 1 / d` almost surely.

## Implementation notes

An alarm with auxiliary variables is an alarm without auxiliary variables of the pairs `(U_i, X_i)`
of an independent variable of law `π` and of an observation, which reads its auxiliary variables in
the first pair (`ProbabilityTheory.IsAlarm.comp_seedOfObs`), and the bipolar rate of the pairs is
that of the observations (`ProbabilityTheory.bipolarRate_prod_left`). A stopping time `T` with the
false-alarm bounds is almost surely not `0`, by the bound at `n = 0`, so that it has the mean of the
alarm `max T 1` (`MeasureTheory.IsStoppingTime.isAlarm_max_one`).

A sequential test `τ` with auxiliary variables can stop at the time `0`, when nothing is known of
the pairs, and it is `max τ 1` that is a sequential test of the pairs. This gives
`log (1/α) / d ≤ 𝔼[max τ 1]`, which is weaker than the bound on `𝔼[τ]`. Whether `τ = 0` depends only
on the auxiliary variables: let `p ≤ α` be the probability of this event. Given that it does not
occur, `τ` is a sequential test of level `β = (α - p) / (1 - p)`, with `max τ 1 = τ`, so that
`𝔼[τ] ≥ (1 - p) log (1/β) / d`. This is at least `log (1/α) / d`, by convexity of `log (1/x)` at
`α = p * 1 + (1 - p) * β`.

The statements on alarms are adapted from `EValuesResearch/Results/DetectionDelay/FixedHorizon.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`, with better terms of lower order: the source
has `2 log (1 + μ)` in place of `log μ + 1`, and `√γ - 1` in place of `γ / e`. The statements on
sequential tests are not in that file.

## References

* [ARR26] S. Agrawal, A. Ram and A. Ramdas, *On stopping times of power-one sequential tests:
  tight lower and upper bounds*, arXiv:2504.19952v2.
* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 61.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {𝓖 : Filtration ℕ m𝓢}
  {π : Measure 𝓢} [IsProbabilityMeasure π] {S₁ : Set (Measure 𝓧)}

/-! ### Alarms -/

section Alarm

/-- Let `T` be a random time with auxiliary variables of law `π`, with the false-alarm bounds
`(π ⊗ P^ℕ) (T ≤ n) ≤ n / γ` for `P ∈ S₁`. Then `max T 1`, reading the auxiliary variables in the
first of i.i.d. pairs, has these false-alarm bounds for the laws `π.prod P` of the pairs. -/
private lemma measure_max_one_comp_seedOfObs_le_div (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} (hT : Measurable T) {γ : ℝ}
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ) :
    ∀ P ∈ image2 Measure.prod {π} S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | max (T (seedOfObs ω)) 1 ≤ n} ≤
        n / ENNReal.ofReal γ := by
  rintro _ ⟨π, rfl, P, hP, rfl⟩ n
  have := hS₁ P hP
  calc Measure.infinitePi (fun _ : ℕ ↦ π.prod P) {ω | max (T (seedOfObs ω)) 1 ≤ n}
    _ ≤ Measure.infinitePi (fun _ : ℕ ↦ π.prod P) (seedOfObs ⁻¹' {ω | T ω ≤ n}) :=
      measure_mono fun ω hω ↦ by
        rw [mem_ofPred_eq, max_le_iff] at hω
        exact hω.1
    _ = π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T ω ≤ n} :=
      (measurePreserving_seedOfObs π fun _ ↦ P).measure_preimage
        (hT measurableSet_Iic).nullMeasurableSet
    _ ≤ n / ENNReal.ofReal γ := hfix P hP n

/-- Let `T` be a stopping time with auxiliary variables of law `π`, with the false-alarm bounds
`(π ⊗ P^ℕ) (T ≤ n) ≤ n / γ` for the members `P` of a nonempty set `S₁`. For every law `Q` of the
observations, `T` has the same mean as `max T 1`, reading the auxiliary variables in the first of
i.i.d. pairs of law `π.prod Q`. -/
private lemma lintegral_max_one_comp_seedOfObs (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ne : S₁.Nonempty)
    {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) {γ : ℝ}
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ) :
    ∫⁻ ω, ENat.toENNReal (max (T (seedOfObs ω)) 1 : WithTop ℕ)
        ∂Measure.infinitePi (fun _ : ℕ ↦ π.prod Q) =
      ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  obtain ⟨P, hP⟩ := hS₁ne
  have := hS₁ P hP
  rw [lintegral_comp_seedOfObs (T := fun ω ↦ max (T ω) 1) π (fun _ ↦ Q)
    hT.isAlarm_max_one.isStoppingTime.measurable']
  -- whether `T = 0` depends only on the auxiliary variables, whose law is the same for `P` and `Q`
  obtain ⟨A, -, hA⟩ := hT.exists_setOf_le_zero_eq_prod_univ Filtration.piLT_zero
  have hP0 : π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T ω ≤ 0} = 0 := by
    simpa using hfix P hP 0
  have hQ : π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) {ω | T ω ≤ 0} = 0 := by
    rw [hA, Measure.prod_prod, measure_univ] at hP0 ⊢
    exact hP0
  refine lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hQ).mono fun ω hω ↦ ?_)
  exact congrArg ENat.toENNReal (max_eq_left (WithTop.one_le_iff_ne_zero.2 fun h ↦ hω h.le))

/-- **The finite-scale information lower bound with auxiliary variables** [EVR26, Note 61]. Let `T`
be a stopping time that reads auxiliary variables of law `π`, revealed along a filtration `𝓖`, with
`(π ⊗ P^ℕ) (T ≤ n) ≤ n / γ` for every `P` in a set `S₁` of probability measures and every `n`, where
`γ > 0`. Let its mean `μ` under `π ⊗ Q^ℕ` be finite, and let the bipolar rate `d` of `Q` against
`S₁` be finite. Then `log γ ≤ d μ + μ log μ - (μ - 1) log (μ - 1)`, with `0 log 0 = 0`. This is the
bound of `log_le_mul_add_mul_log_sub_of_measure_le_div`, for alarms without auxiliary variables
[Ram26, Proposition 4.7, (4.23)]. -/
theorem log_le_mul_add_mul_log_sub_of_measure_prod_le_div (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℝ} (hγ : 0 < γ) {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≠ ∞)
    (hd : bipolarRate Q S₁ ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q S₁).toReal * (∫⁻ ω, ENat.toENNReal (T ω)
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).toReal +
      ((∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).toReal *
          Real.log (∫⁻ ω, ENat.toENNReal (T ω)
            ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).toReal -
        ((∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).toReal - 1) *
          Real.log ((∫⁻ ω, ENat.toENNReal (T ω)
            ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).toReal - 1)) := by
  rw [← lintegral_max_one_comp_seedOfObs Q hS₁ (nonempty_of_bipolarRate_ne_top hd) hT hfix] at hμ ⊢
  rw [← bipolarRate_prod_left π Q fun P hP ↦ (hS₁ P hP).measure_univ.le] at hd ⊢
  exact log_le_mul_add_mul_log_sub_of_measure_le_div (π.prod Q)
    (isProbabilityMeasure_of_mem_image2_prod (by simpa) hS₁) hγ
    hT.isAlarm_max_one.comp_seedOfObs.isStoppingTime
    (measure_max_one_comp_seedOfObs_le_div hS₁ hT.measurable' hfix) hμ hd

/-- **The simple information lower bound with auxiliary variables** [EVR26, Note 61]. Let `T` be a
stopping time that reads auxiliary variables of law `π`, revealed along a filtration `𝓖`, with
`(π ⊗ P^ℕ) (T ≤ n) ≤ n / γ` for every `P` in a set `S₁` of probability measures and every `n`, where
`γ > 0`. Let its mean `μ` under `π ⊗ Q^ℕ` be finite, and let the bipolar rate `d` of `Q` against
`S₁` be finite. Then `log γ ≤ d μ + log μ + 1`. -/
theorem log_le_mul_add_log_add_one_of_measure_prod_le_div (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℝ} (hγ : 0 < γ) {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≠ ∞)
    (hd : bipolarRate Q S₁ ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q S₁).toReal * (∫⁻ ω, ENat.toENNReal (T ω)
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).toReal +
      Real.log (∫⁻ ω, ENat.toENNReal (T ω)
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).toReal + 1 := by
  rw [← lintegral_max_one_comp_seedOfObs Q hS₁ (nonempty_of_bipolarRate_ne_top hd) hT hfix] at hμ ⊢
  rw [← bipolarRate_prod_left π Q fun P hP ↦ (hS₁ P hP).measure_univ.le] at hd ⊢
  exact log_le_mul_add_log_add_one_of_measure_le_div (π.prod Q)
    (isProbabilityMeasure_of_mem_image2_prod (by simpa) hS₁) hγ
    hT.isAlarm_max_one.comp_seedOfObs.isStoppingTime
    (measure_max_one_comp_seedOfObs_le_div hS₁ hT.measurable' hfix) hμ hd

/-- **Alarms with auxiliary variables against a null at rate zero.** Let `T` be a stopping time that
reads auxiliary variables of law `π`, revealed along a filtration `𝓖`, with
`(π ⊗ P^ℕ) (T ≤ n) ≤ n / γ` for every `P` in a set `S₁` of probability measures and every `n`. If
the bipolar rate of `Q` against `S₁` is `0`, the mean of `T` under `π ⊗ Q^ℕ` is at least `γ / e`: it
is linear in `γ`, and not logarithmic. -/
theorem ofReal_div_exp_one_le_lintegral_prod_of_bipolarRate_eq_zero {Q : Measure 𝓧}
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hd : bipolarRate Q S₁ = 0)
    {γ : ℝ} {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ) :
    ENNReal.ofReal (γ / Real.exp 1) ≤
      ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  have hd' : bipolarRate Q S₁ ≠ ⊤ := by simp [hd]
  rw [← lintegral_max_one_comp_seedOfObs Q hS₁ (nonempty_of_bipolarRate_ne_top hd') hT hfix]
  rw [← bipolarRate_prod_left π Q fun P hP ↦ (hS₁ P hP).measure_univ.le] at hd
  exact ofReal_div_exp_one_le_lintegral_of_bipolarRate_eq_zero
    (isProbabilityMeasure_of_mem_image2_prod (by simpa) hS₁) hd
    hT.isAlarm_max_one.comp_seedOfObs.isStoppingTime
    (measure_max_one_comp_seedOfObs_le_div hS₁ hT.measurable' hfix)

/-- **The sharp lower bound on the means of alarms with auxiliary variables** [EVR26, Note 61]. Let
`T γ`, for every large enough scale `γ`, be a stopping time that reads auxiliary variables of law
`π`, revealed along a filtration `𝓖`, with `(π ⊗ P^ℕ) (T γ ≤ n) ≤ n / γ` for every `P` in a set
`S₁` of probability measures and every `n`. Then the means under `π ⊗ Q^ℕ` satisfy
`liminf_{γ → ∞} 𝔼[T γ] / log γ ≥ 1 / d`, where `d` is the bipolar rate of `Q` against `S₁` (with
`1 / 0 = ∞` and `1 / ∞ = 0`). -/
theorem inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_prod_le_div
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : ℝ → 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ᶠ γ in atTop, IsStoppingTime (𝓖.prod Filtration.piLT) (T γ))
    (hfix : ∀ᶠ γ in atTop, ∀ P ∈ S₁, ∀ n : ℕ,
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | T γ ω ≤ n} ≤ n / ENNReal.ofReal γ) :
    (bipolarRate Q S₁).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (T γ ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)) /
          ENNReal.ofReal (Real.log γ)) atTop := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁ne
  · simp [bipolarRate_empty]
  have h := inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div (π.prod Q)
    (T := fun γ ω ↦ max (T γ (seedOfObs ω)) 1)
    (isProbabilityMeasure_of_mem_image2_prod (by simpa) hS₁)
    (hT.mono fun γ hγ ↦ hγ.isAlarm_max_one.comp_seedOfObs.isStoppingTime)
    ((hT.and hfix).mono fun γ hγ ↦
      measure_max_one_comp_seedOfObs_le_div hS₁ hγ.1.measurable' hγ.2)
  rw [bipolarRate_prod_left π Q fun P hP ↦ (hS₁ P hP).measure_univ.le] at h
  refine h.trans_eq (liminf_congr ((hT.and hfix).mono fun γ hγ ↦ ?_))
  rw [lintegral_max_one_comp_seedOfObs Q hS₁ hS₁ne hγ.1 hγ.2]

/-- **The sharp lower bound on the delays of Pollak with auxiliary variables** [EVR26, Note 61]. Let
`T γ`, for every large enough scale `γ`, be an alarm that reads auxiliary variables of law `π`,
revealed along a filtration `𝓖`, and that is fixed-horizon ARL-valid at scale `γ` for the i.i.d.
laws of the members of a set `S₁` of probability measures. For every probability measure `Q`,
`liminf_{γ → ∞} (delay of Pollak of T γ) / log γ ≥ 1 / bipolarRate Q S₁`. -/
theorem inv_toENNReal_bipolarRate_le_liminf_seededPollakDelay_div_log
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : ℝ → 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ᶠ γ in atTop, IsFixedHorizonARLValid (T γ) (𝓖.prod Filtration.piLT)
      (image2 Measure.prod {π} (iidNull S₁)) (ENNReal.ofReal γ)) :
    (bipolarRate Q S₁).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦ seededPollakDelay (T γ) π S₁ Q / ENNReal.ofReal (Real.log γ)) atTop := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp [bipolarRate_empty]
  refine (inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_prod_le_div Q hS₁
    (hT.mono fun γ hγ ↦ hγ.isAlarm.isStoppingTime)
    (hT.mono fun γ hγ P hP ↦ hγ.measure_le_natCast_le_div
      (mem_image2_of_mem rfl (infinitePi_mem_iidNull hP)))).trans (liminf_le_liminf ?_)
  exact .of_forall fun γ ↦ by
    gcongr
    exact lintegral_le_seededPollakDelay hP₀

/-- **The sharp lower bound on the delays of Lorden with auxiliary variables** [EVR26, Note 61]. Let
`T γ`, for every large enough scale `γ`, be an alarm that reads auxiliary variables of law `π`,
revealed along a filtration `𝓖`, and that is fixed-horizon ARL-valid at scale `γ` for the i.i.d.
laws of the members of a set `S₁` of probability measures. For every probability measure `Q`,
`liminf_{γ → ∞} (delay of Lorden of T γ) / log γ ≥ 1 / bipolarRate Q S₁`. -/
theorem inv_toENNReal_bipolarRate_le_liminf_seededLordenDelay_div_log
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : ℝ → 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ᶠ γ in atTop, IsFixedHorizonARLValid (T γ) (𝓖.prod Filtration.piLT)
      (image2 Measure.prod {π} (iidNull S₁)) (ENNReal.ofReal γ)) :
    (bipolarRate Q S₁).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦ seededLordenDelay (T γ) 𝓖 π S₁ Q / ENNReal.ofReal (Real.log γ))
        atTop := by
  refine (inv_toENNReal_bipolarRate_le_liminf_seededPollakDelay_div_log Q hS₁ hT).trans
    (liminf_le_liminf (hT.mono fun γ hγ ↦ ?_))
  gcongr
  exact seededPollakDelay_le_seededLordenDelay hγ.isAlarm.isStoppingTime

end Alarm

/-! ### Sequential tests -/

section Test

variable {α : ℝ≥0∞}

/-- **A sequential test with auxiliary variables is, from the time `1` on, a sequential test of the
observations to which auxiliary variables are added.** Let `τ` be a sequential test of level `α`
that reads auxiliary variables of law `π`, revealed along a filtration `𝓖`, for the i.i.d. laws of
the members of a set `S₁` of probability measures. Then `max τ 1`, reading the auxiliary variables
in the first of the pairs `(U_i, X_i)`, is a sequential test of level `α` for the i.i.d. laws of the
pairs of law `π.prod P`, for `P ∈ S₁`. The maximum with `1` is needed: `τ` can stop at the time `0`,
when no pair has been seen. -/
theorem IsLevelStoppingTime.max_one_comp_seedOfObs (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (𝓖.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S₁)) α) :
    IsLevelStoppingTime (fun ω ↦ max (τ (seedOfObs ω)) 1) Filtration.piLT
      (iidNull (image2 Measure.prod {π} S₁)) α := by
  refine ⟨hτ.isStoppingTime.isAlarm_max_one.comp_seedOfObs.isStoppingTime, forall_mem_iidNull.2 ?_⟩
  rintro _ ⟨_, rfl, P, hP, rfl⟩
  have := hS₁ P hP
  have h1 : (1 : WithTop ℕ) < ⊤ := WithTop.coe_lt_top 1
  simp only [max_lt_iff, h1, and_true]
  exact ((measurePreserving_seedOfObs _ fun _ ↦ P).measure_preimage
    (hτ.isStoppingTime.measurable' measurableSet_Iio).nullMeasurableSet).trans_le
      (hτ.measure_lt_top_le _ (mem_image2_of_mem rfl (infinitePi_mem_iidNull hP)))

/-- A sequential test of level `α` with auxiliary variables has `log (1/α) / d ≤ 𝔼[max τ 1]`, where
`d` is the bipolar rate. -/
private lemma toENNReal_log_inv_div_bipolarRate_le_lintegral_max_one (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (𝓖.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S₁)) α) :
    (ENNReal.log α⁻¹).toENNReal / (bipolarRate Q S₁).toENNReal ≤
      ∫⁻ ω, ENat.toENNReal (max (τ ω) 1) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  have h := toENNReal_log_inv_div_bipolarRate_le_lintegral (π.prod Q)
    (isProbabilityMeasure_of_mem_image2_prod (by simpa) hS₁) (hτ.max_one_comp_seedOfObs hS₁)
  rw [bipolarRate_prod_left π Q fun P hP ↦ (hS₁ P hP).measure_univ.le] at h
  exact h.trans_eq (lintegral_comp_seedOfObs (T := fun ω ↦ max (τ ω) 1) π (fun _ ↦ Q)
    hτ.isStoppingTime.isAlarm_max_one.isStoppingTime.measurable')

/-- Let `A` be an event of the auxiliary variables on which a sequential test of level `α` rejects
the null. Given that `A` does not occur, the test has level `(α - π A) / π Aᶜ`. -/
private lemma IsLevelStoppingTime.cond_compl (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (𝓖.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S₁)) α)
    {A : Set 𝓢} (hA : MeasurableSet A) (hAτ : A ×ˢ univ ⊆ {ω | τ ω < ⊤}) :
    IsLevelStoppingTime τ (𝓖.prod Filtration.piLT) (image2 Measure.prod {π[|Aᶜ]} (iidNull S₁))
      ((π Aᶜ)⁻¹ * (α - π A)) := by
  refine ⟨hτ.isStoppingTime, ?_⟩
  rintro _ ⟨_, rfl, _, hμ, rfl⟩
  obtain ⟨P, hP, rfl⟩ := mem_iidNull.1 hμ
  have := hS₁ P hP
  have h : Aᶜ ×ˢ univ ∩ {ω | τ ω < ⊤} = {ω | τ ω < ⊤} \ A ×ˢ univ := by
    ext ω
    simp [and_comm]
  rw [← cond_prod_univ, cond_apply (hA.compl.prod .univ), h,
    measure_sdiff hAτ (hA.prod .univ).nullMeasurableSet (measure_ne_top _ _)]
  simp only [Measure.prod_prod, measure_univ, mul_one]
  gcongr
  exact hτ.measure_lt_top_le _ (mem_image2_of_mem rfl (infinitePi_mem_iidNull hP))

/-- **The lower bound on expected stopping times with auxiliary variables.** Let `τ` be a sequential
test of level `α` that reads auxiliary variables of law `π`, revealed along a filtration `𝓖`, for
the i.i.d. laws of the members of a set `S₁` of probability measures: a stopping time with
`(π ⊗ P^ℕ) (τ < ∞) ≤ α` for every `P ∈ S₁`. Then `log (1/α) / d ≤ 𝔼[τ]` under `π ⊗ Q^ℕ`, where `d`
is the bipolar rate of `Q` against `S₁`. This is the bound of
`toENNReal_log_inv_div_bipolarRate_le_lintegral`, for tests without auxiliary variables
[DS26, Corollary 3.4], with the same conventions: the left side is in `ℝ≥0∞`, with `log (1/α)`
replaced by `0` for `α ≥ 1`. It holds although `τ` can stop at the time `0`, before the first
observation, when the auxiliary variables say so. -/
theorem toENNReal_log_inv_div_bipolarRate_le_lintegral_prod (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (𝓖.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S₁)) α) :
    (ENNReal.log α⁻¹).toENNReal / (bipolarRate Q S₁).toENNReal ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · simp [bipolarRate_empty]
  -- the test stops at the time `0` on an event `A` of the auxiliary variables
  obtain ⟨A, hA, hAτ⟩ := hτ.isStoppingTime.exists_setOf_le_zero_eq_prod_univ Filtration.piLT_zero
  replace hA : MeasurableSet A := 𝓖.le 0 A hA
  have hAτ' : A ×ˢ univ ⊆ {ω | τ ω < ⊤} := by
    rw [← hAτ]
    exact fun ω hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top 0)
  have hAα : π A ≤ α := by
    have := hS₁ P hP
    simpa using (measure_mono hAτ').trans
      (hτ.measure_lt_top_le _ (mem_image2_of_mem rfl (infinitePi_mem_iidNull hP)))
  rcases eq_or_ne (π Aᶜ) 0 with hAc | hAc
  · rw [prob_compl_eq_zero_iff hA] at hAc
    simp [EReal.toENNReal_of_nonpos, hAc ▸ hAα]
  have := cond_isProbabilityMeasure hAc
  -- given that `A` does not occur, the level of the test is `β` and `max τ 1 = τ`
  set β := (π Aᶜ)⁻¹ * (α - π A)
  have hβ : π A + π Aᶜ * β = α := by
    rw [ENNReal.mul_inv_cancel_left hAc (measure_ne_top _ _), add_tsub_cancel_of_le hAα]
  have h := toENNReal_log_inv_div_bipolarRate_le_lintegral_max_one Q hS₁
    (hτ.cond_compl hS₁ hA hAτ')
  rw [← cond_prod_univ, lintegral_cond] at h
  simp only [Measure.prod_prod, measure_univ, mul_one] at h
  have hτ1 : ∫⁻ ω in Aᶜ ×ˢ univ, ENat.toENNReal (max (τ ω) 1)
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
    refine (setLIntegral_congr_fun (hA.compl.prod .univ) fun ω hω ↦ ?_).trans_le
      (setLIntegral_le_lintegral _ _)
    have h0 : ω ∉ {ω | τ ω ≤ 0} := hAτ ▸ fun h ↦ hω.1 h.1
    have h1 : 1 ≤ τ ω := WithTop.one_le_iff_ne_zero.2 fun h ↦ h0 h.le
    exact congrArg ENat.toENNReal (max_eq_left h1)
  calc (ENNReal.log α⁻¹).toENNReal / (bipolarRate Q S₁).toENNReal
    _ ≤ π Aᶜ * (ENNReal.log β⁻¹).toENNReal / (bipolarRate Q S₁).toENNReal := by
      gcongr
      simpa [hβ] using
        ENNReal.toENNReal_log_inv_mul_add_mul_le (prob_add_prob_compl (μ := π) hA) 1 β
    _ ≤ π Aᶜ * ((π Aᶜ)⁻¹ * ∫⁻ ω, ENat.toENNReal (τ ω)
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)) := by
      rw [mul_div_assoc]
      gcongr
      exact h.trans (by gcongr)
    _ = _ := ENNReal.mul_inv_cancel_left hAc (measure_ne_top _ _)

/-- **Tests of small levels with auxiliary variables make many observations in expectation.** Let
`τ α`, for every `α ∈ (0, a)`, be a sequential test of level `α` that reads auxiliary variables of
law `π`, revealed along a filtration `𝓖`, for the i.i.d. laws of the members of a set `S₁` of
probability measures. Under `π ⊗ Q^ℕ`, `liminf_{α → 0} 𝔼[τ α] / log (1/α) ≥ 1 / d`, where `d` is the
bipolar rate of `Q` against `S₁`. -/
theorem inv_toENNReal_bipolarRate_le_liminf_lintegral_prod_div_log (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {τ : ℝ≥0∞ → 𝓢 × (ℕ → 𝓧) → WithTop ℕ} {a : ℝ≥0∞} (ha : 0 < a)
    (hτ : ∀ α ∈ Ioo 0 a, IsLevelStoppingTime (τ α) (𝓖.prod Filtration.piLT)
      (image2 Measure.prod {π} (iidNull S₁)) α) :
    (bipolarRate Q S₁).toENNReal⁻¹ ≤
      liminf (fun α ↦
        (∫⁻ ω, ENat.toENNReal (τ α ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)) /
          (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) := by
  refine ENNReal.le_liminf_div_toENNReal_log_inv ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with α hα
  rw [← div_eq_mul_inv]
  exact toENNReal_log_inv_div_bipolarRate_le_lintegral_prod Q hS₁ (hτ α hα)

/-- **Tests of small levels with auxiliary variables stop late, almost surely.** Let `τ k`, for
every `k`, be a sequential test of level `exp (-k)` that reads auxiliary variables of law `π`,
revealed along a filtration `𝓖`, for the i.i.d. laws of the members of a set `S₁` of probability
measures. Almost surely under `π ⊗ Q^ℕ`, `liminf_k τ k / k ≥ 1 / d`, where `d` is the bipolar rate
of `Q` against `S₁`. The tests at different levels need not be related. Without auxiliary variables,
[ARR26, Theorem 3.1] states the bound with `KL_inf(Q, S₁)`, which is at least `d`. -/
theorem ae_prod_inv_toENNReal_bipolarRate_le_liminf_div (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {τ : ℕ → 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ k : ℕ, IsLevelStoppingTime (τ k) (𝓖.prod Filtration.piLT)
      (image2 Measure.prod {π} (iidNull S₁)) (ENNReal.ofReal (Real.exp (-k)))) :
    ∀ᵐ ω ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q),
      (bipolarRate Q S₁).toENNReal⁻¹ ≤ liminf (fun k : ℕ ↦ ENat.toENNReal (τ k ω) / k) atTop := by
  have hm (k : ℕ) : Measurable fun ω ↦ ENat.toENNReal (τ k ω) / k :=
    (Measurable.of_discrete (f := fun t : WithTop ℕ ↦ ENat.toENNReal t / k)).comp
      (hτ k).isStoppingTime.measurable'
  have h := ae_inv_toENNReal_bipolarRate_le_liminf_div (π.prod Q)
    (isProbabilityMeasure_of_mem_image2_prod (by simpa) hS₁) fun k ↦
      (hτ k).max_one_comp_seedOfObs hS₁
  rw [bipolarRate_prod_left π Q fun P hP ↦ (hS₁ P hP).measure_univ.le] at h
  rw [← (measurePreserving_seedOfObs π fun _ ↦ Q).map_eq,
    ae_map_iff measurable_seedOfObs.aemeasurable (measurableSet_le measurable_const (.liminf hm))]
  filter_upwards [h] with ω hω
  -- the maximum with `1` adds at most `1 / k`, which tends to `0`
  refine hω.trans ((liminf_le_liminf (.of_forall fun k ↦ ?_)).trans_eq
    (ENNReal.liminf_add_of_right_tendsto_zero ENNReal.tendsto_inv_nat_nhds_zero _))
  rw [Pi.add_apply, ← one_div, ← ENNReal.add_div]
  gcongr
  have h1 : max (τ k (seedOfObs ω)) 1 ≤ τ k (seedOfObs ω) + 1 := max_le le_self_add le_add_self
  exact (ENat.toENNReal_le.2 h1).trans_eq (by simp)

end Test

end ProbabilityTheory
