/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Design
public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Identification.Task.TransportationCost
import LMLExplore.Identification.DesignLearning.Classes
import LMLExplore.Identification.LowerBound
import LMLExplore.Identification.Task.DesignRate.Basic

/-!
# Identification tasks whose characteristic time is not attained

Let `Q` be a probability measure on `ℕ` that charges every point and, for `j : ℕ`, let
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`, so that `KL(Q, P_j) = ∞` for every `j` although the bipolar
rate of `Q` against the i.i.d. null of the laws `P_j` is `log 2`
(`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic` and
`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.PointwiseClosure`). Consider identification
tasks with countably many answers, and an admissible model `θ` with a single correct answer, such
that the laws of the arms at `θ` and at the alternatives to its answer are one of the following
[DS26, Examples 6.15 and 6.16]:

* one arm, of law `Q` at `θ`, and of the laws `P_j` at the alternatives. Then the characteristic
  time is `T*(θ) = 0`;
* two arms, of laws `(Q, R₁)` at `θ`, and of laws `(Q, R₂)` and `(P_j, R₁)`, `j : ℕ`, at the
  alternatives, for laws `R₁` and `R₂` on `ℕ`. Then `T*(θ) = 1 / KL(R₁, R₂)`.

The task whose admissible models are `θ` and these alternatives, and which asks whether the model is
`θ`, is an example. The rates of the designs are `D* = log 2` and
`D* = (1 / log 2 + 1 / KL(R₁, R₂))⁻¹`
(`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Design`), smaller than `1 / T*(θ)`, for two
arms if `R₁ ≠ R₂`. So no algorithms `δ`-correct when they stop attain the characteristic time, and
some attain `1 / D*`, which is `1 / log 2` for one arm and `1 / log 2 + 1 / KL(R₁, R₂)` for two.

## Main statements

In the namespace `LMLExplore.Identification.IdentTask`, for `Q` that charges every point and for `θ`
as above:

* `charTime_eq_zero_of_cond_dirac_mixtures`, `charTime_eq_inv_klDiv_of_closedNullTwoSources`: the
  characteristic times.
* `charTime_lt_liminf_of_cond_dirac_mixtures`, `charTime_lt_liminf_of_closedNullTwoSources`: for
  algorithms `δ`-correct when they stop, `T*(θ) < liminf_{δ → 0} E_θ[τ_δ] / log (1/δ)`, for two
  arms if `R₁ ≠ R₂`.
* `exists_identAlg_tendsto_of_cond_dirac_mixtures`,
  `exists_identAlg_tendsto_of_closedNullTwoSources`: for some algorithms `δ`-correct when they stop,
  `E_θ[τ_δ] / log (1/δ)` tends to `1 / log 2` and to `1 / log 2 + 1 / KL(R₁, R₂)`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 41, *The lower bound at the bipolar rate, with several arms*,
  Examples 6 and 6′, and Note 55, *Classes that are not dominated: attaining the rate and `D*` with
  one procedure*, Section 2.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Filter Set
open scoped ENNReal Topology

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ : Type*} [MeasurableSpace α] [MeasurableSpace ℐ] [MeasurableSingletonClass ℐ]
  {Q R₁ R₂ : Measure ℕ} {θ : Θ} {i : ℐ}

/-! ### One arm -/

section OneArm

variable [Unique α] {task : IdentTask α Θ ℐ ℕ}

omit [MeasurableSpace ℐ] [MeasurableSingletonClass ℐ] in
/-- The law `Q` of the arm is a probability measure. -/
private lemma isProbabilityMeasure_of_eq_const (hν : (fun a ↦ task.ν θ a) = fun _ ↦ Q) :
    IsProbabilityMeasure Q := by
  have h : task.ν θ default = Q := congr_fun hν default
  rw [← h]
  infer_instance

omit [MeasurableSpace ℐ] [MeasurableSingletonClass ℐ] in
/-- **The characteristic time is zero** [DS26, Example 6.15]. In a task with one arm, let `θ`
be a model with the single correct answer `i`, at which the law of the arm is `Q`, which charges
every point, and let the laws of the arm at the alternatives to `i` be the laws `P_j`, `j : ℕ`. Then
`T*(θ) = 0`. -/
theorem charTime_eq_zero_of_cond_dirac_mixtures (hi : task.correct θ = {i}) (hQ : ∀ x, Q {x} ≠ 0)
    (hν : (fun a ↦ task.ν θ a) = fun _ ↦ Q)
    (h_alt : (fun θ' a ↦ task.ν θ' a) '' task.alt i = range fun (j : ℕ) (_ : α) ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) :
    task.charTime θ = 0 := by
  rw [task.charTime_eq_inv_answerValue hi, ← task.iSup_weightedKLInf_eq_answerValue, hν, h_alt,
    iSup_weightedKLInf_cond_dirac_mixtures hQ, ENNReal.inv_top]

/-- **No algorithms attain the characteristic time of one arm** [DS26, Example 6.15]. In a
task with one arm, let `θ` be an admissible model with the single correct answer `i`, at which the
law of the arm is `Q`, which charges every point, and let the laws of the arm at the alternatives to
`i` be the laws `P_j`, `j : ℕ`. For algorithms `A δ` that are `δ`-correct when they stop for all
small enough `δ > 0`, `T*(θ) < liminf_{δ → 0} E_θ[τ_δ] / log (1/δ)`. -/
theorem charTime_lt_liminf_of_cond_dirac_mixtures (hθ : θ ∈ task.M) (hi : task.correct θ = {i})
    (hQ : ∀ x, Q {x} ≠ 0) (hν : (fun a ↦ task.ν θ a) = fun _ ↦ Q)
    (h_alt : (fun θ' a ↦ task.ν θ' a) '' task.alt i = range fun (j : ℕ) (_ : α) ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1))
    {A : ℝ → IdentAlg Unit α ℕ ℐ} (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ) :
    task.charTime θ < liminf (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
      ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
  refine charTime_lt_liminf_expectedStoppingTime_div_log_of_designRate_lt hA hθ hi ?_
  have := isProbabilityMeasure_of_eq_const hν
  rw [charTime_eq_zero_of_cond_dirac_mixtures hi hQ hν h_alt, hν, h_alt,
    designRate_cond_dirac_mixtures hQ]
  simp

/-- **Some algorithms attain `1 / log 2` with one arm** [EVR26, Note 55, Section 2]. In a task with
one arm and countably many answers, let `θ` be an admissible model with the single correct answer
`i`, at which the law of the arm is `Q`, which charges every point, and let the laws of the arm at
the alternatives to `i` be the laws `P_j`, `j : ℕ`. There are algorithms `A δ`, `δ`-correct when
they stop for every `δ ≥ 0`, with `E_θ[τ_δ] / log (1/δ) → 1 / log 2` as `δ → 0⁺`. -/
theorem exists_identAlg_tendsto_of_cond_dirac_mixtures [Countable ℐ]
    (hθ : θ ∈ task.M) (hi : task.correct θ = {i}) (hQ : ∀ x, Q {x} ≠ 0)
    (hν : (fun a ↦ task.ν θ a) = fun _ ↦ Q)
    (h_alt : (fun θ' a ↦ task.ν θ' a) '' task.alt i = range fun (j : ℕ) (_ : α) ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) :
    ∃ A : ℝ → IdentAlg Unit α ℕ ℐ, (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      Tendsto (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
        ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.log 2))⁻¹) := by
  have : Nonempty ℐ := ⟨i⟩
  have := isProbabilityMeasure_of_eq_const hν
  obtain ⟨-, A, -, hA, h⟩ :=
    task.exists_identAlg_attainsDesignRate_of_countable (countable_singleton (θ, i))
  refine ⟨A, hA, ?_⟩
  have ht := (h (θ, i) rfl hθ hi).tendsto
  rwa [hν, h_alt, designRate_cond_dirac_mixtures hQ, EReal.real_coe_toENNReal] at ht

end OneArm

/-! ### Two arms -/

section TwoArms

variable {task : IdentTask (Fin 2) Θ ℐ ℕ}

omit [MeasurableSpace ℐ] [MeasurableSingletonClass ℐ] in
/-- The laws `P` and `R` of the two arms are probability measures. -/
private lemma isProbabilityMeasure_of_eq_pair {P R : Measure ℕ}
    (hν : (fun a ↦ task.ν θ a) = ![P, R]) :
    IsProbabilityMeasure P ∧ IsProbabilityMeasure R := by
  have hP : task.ν θ 0 = P := congr_fun hν 0
  have hR : task.ν θ 1 = R := congr_fun hν 1
  rw [← hP, ← hR]
  exact ⟨inferInstance, inferInstance⟩

omit [MeasurableSpace ℐ] [MeasurableSingletonClass ℐ] in
/-- The law `R₂` of the second arm at an alternative is a probability measure. -/
private lemma isProbabilityMeasure_right_of_image_alt_eq
    (h_alt : (fun θ' a ↦ task.ν θ' a) '' task.alt i = closedNullTwoSources Q R₁ R₂) :
    IsProbabilityMeasure R₂ := by
  obtain ⟨θ', -, h⟩ : ![Q, R₂] ∈ (fun θ' a ↦ task.ν θ' a) '' task.alt i := by simp [h_alt]
  exact (isProbabilityMeasure_of_eq_pair h).2

omit [MeasurableSpace ℐ] [MeasurableSingletonClass ℐ] in
/-- **The characteristic time of the two arms** [DS26, Example 6.16]. In a task with two
arms, let `θ` be a model with the single correct answer `i`, at which the laws of the arms are
`(Q, R₁)`, where `Q` charges every point, and let the laws of the arms at the alternatives to `i` be
`{(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}`. Then `T*(θ) = 1 / KL(R₁, R₂)`. -/
theorem charTime_eq_inv_klDiv_of_closedNullTwoSources (hi : task.correct θ = {i})
    (hQ : ∀ x, Q {x} ≠ 0) (hν : (fun a ↦ task.ν θ a) = ![Q, R₁])
    (h_alt : (fun θ' a ↦ task.ν θ' a) '' task.alt i = closedNullTwoSources Q R₁ R₂) :
    task.charTime θ = (klDiv R₁ R₂)⁻¹ := by
  have ⟨_, _⟩ := isProbabilityMeasure_of_eq_pair hν
  rw [task.charTime_eq_inv_answerValue hi, ← task.iSup_weightedKLInf_eq_answerValue, hν, h_alt,
    iSup_weightedKLInf_closedNullTwoSources hQ]

/-- **No algorithms attain the characteristic time of the two arms** [DS26, Example 6.16].
In a task with two arms, let `θ` be an admissible model with the single correct answer `i`, at which
the laws of the arms are `(Q, R₁)`, where `Q` charges every point, and let the laws of the arms at
the alternatives to `i` be `{(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}`, for a measure `R₂ ≠ R₁`. For
algorithms `A δ` that are `δ`-correct when they stop for all small enough `δ > 0`,
`T*(θ) < liminf_{δ → 0} E_θ[τ_δ] / log (1/δ)`. -/
theorem charTime_lt_liminf_of_closedNullTwoSources (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hQ : ∀ x, Q {x} ≠ 0) (hR : R₁ ≠ R₂)
    (hν : (fun a ↦ task.ν θ a) = ![Q, R₁])
    (h_alt : (fun θ' a ↦ task.ν θ' a) '' task.alt i = closedNullTwoSources Q R₁ R₂)
    {A : ℝ → IdentAlg Unit (Fin 2) ℕ ℐ} (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ) :
    task.charTime θ < liminf (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
      ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
  have ⟨_, _⟩ := isProbabilityMeasure_of_eq_pair hν
  have := isProbabilityMeasure_right_of_image_alt_eq h_alt
  refine charTime_lt_liminf_expectedStoppingTime_div_log_of_designRate_lt hA hθ hi ?_
  rw [task.charTime_eq_inv_answerValue hi, inv_inv, ← task.iSup_weightedKLInf_eq_answerValue, hν,
    h_alt]
  exact designRate_closedNullTwoSources_lt_iSup_weightedKLInf hQ hR

/-- **Some algorithms attain `1 / log 2 + 1 / KL(R₁, R₂)` with the two arms** [EVR26, Note 55,
Section 2]. In a task with two arms and countably many answers, let `θ` be an admissible model with
the single correct answer `i`, at which the laws of the arms are `(Q, R₁)`, where `Q` charges every
point, and let the laws of the arms at the alternatives to `i` be
`{(Q, R₂)} ∪ {(P_j, R₁) | j : ℕ}`. There are algorithms `A δ`, `δ`-correct when they stop for every
`δ ≥ 0`, with `E_θ[τ_δ] / log (1/δ) → 1 / log 2 + 1 / KL(R₁, R₂)` as `δ → 0⁺`. -/
theorem exists_identAlg_tendsto_of_closedNullTwoSources [Countable ℐ] (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hQ : ∀ x, Q {x} ≠ 0) (hν : (fun a ↦ task.ν θ a) = ![Q, R₁])
    (h_alt : (fun θ' a ↦ task.ν θ' a) '' task.alt i = closedNullTwoSources Q R₁ R₂) :
    ∃ A : ℝ → IdentAlg Unit (Fin 2) ℕ ℐ, (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      Tendsto (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
          ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0)
        (𝓝 ((ENNReal.ofReal (Real.log 2))⁻¹ + (klDiv R₁ R₂)⁻¹)) := by
  have : Nonempty ℐ := ⟨i⟩
  have ⟨_, _⟩ := isProbabilityMeasure_of_eq_pair hν
  have := isProbabilityMeasure_right_of_image_alt_eq h_alt
  obtain ⟨-, A, -, hA, h⟩ :=
    task.exists_identAlg_attainsDesignRate_of_countable (countable_singleton (θ, i))
  refine ⟨A, hA, ?_⟩
  have ht := (h (θ, i) rfl hθ hi).tendsto
  rwa [hν, h_alt, designRate_closedNullTwoSources hQ, EReal.toENNReal_coe, inv_inv] at ht

end TwoArms

end LMLExplore.Identification.IdentTask
