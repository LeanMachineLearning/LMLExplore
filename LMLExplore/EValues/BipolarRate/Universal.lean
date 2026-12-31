/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure
import LMLExplore.EValues.BipolarRate.RateRecovery
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable

/-!
# One e-process at the bipolar rate for every dominated alternative

Let `S₁` be a set of probability measures on a countably generated measurable space `𝓧` (the
null), and `ρ` an s-finite measure on `𝓧`. The observations are the coordinates of `ℕ → 𝓧`, with
the i.i.d. laws `Measure.infinitePi fun _ ↦ P` and the filtration `Filtration.piLT` of the
observations, whose time `n` has seen `n` observations. There is a single e-process `E` for the
i.i.d. null, nondecreasing in time, such
that for every probability measure `Q₁ ≪ ρ`, almost surely under the i.i.d. law of `Q₁`,
`(1/n) log (E n)` tends to the bipolar rate `bipolarRate Q₁ S₁` of Ram and Ramdas [RR26], the
optimal growth rate of e-processes against the i.i.d. null. No e-process grows faster
(`ProbabilityTheory.IsEProcess.ae_limsup_log_div_le_bipolarRate`), so this one is asymptotically
optimal against all the alternatives dominated by `ρ` at once: a countable family of laws, the
laws with a density with respect to a given σ-finite measure, or all laws on a countable space.
Nothing is assumed on the null beyond its members being probability measures.

The tests that threshold such an e-process are at the rate too. The first time `τ α` at which
it reaches `α⁻¹` is a sequential test of level `α`
(`ProbabilityTheory.IsEProcess.isLevelStoppingTime_hittingAfter`), and for every probability
measure `Q₁ ≪ ρ`, under the i.i.d. law of `Q₁`, `τ α / log (1/α)` tends to
`1 / bipolarRate Q₁ S₁` as `α → 0`, almost surely and in expectation. No sequential test of level
`α` makes fewer than `log (1/α) / bipolarRate Q₁ S₁` observations in expectation
(`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`), so these tests are
first-order optimal at every alternative dominated by `ρ` at once. The limits are in `ℝ≥0∞`, with
`1 / 0 = ∞` and `1 / ∞ = 0`, so they hold also where the bipolar rate is `0` or `∞`.

The first step is a statement of its own: countably many bounded functions `g i` of blocks of
`len i` observations, each the logarithm of an e-variable for the `len i`-sample null, determine
the bipolar rate of every probability measure `Q ≪ ρ` as the supremum of their normalized means
`(∫ g i ∂Q ^ len i) / len i`. It holds for every null of measures of mass at most one.

## Main statements

* `ProbabilityTheory.exists_iSup_integral_div_eq_bipolarRate`: countably many bounded block bets
  whose normalized means have supremum the bipolar rate of every alternative `Q ≪ ρ`.
* `ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_bipolarRate`: one nondecreasing
  e-process for the i.i.d. null grows at the bipolar rate of every alternative `Q₁ ≪ ρ`, almost
  surely.
* `ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log`: one nondecreasing e-process
  for the i.i.d. null whose tests `τ α` have `τ α / log (1/α)` tending to `1 / bipolarRate Q₁ S₁`,
  almost surely and in expectation, for every alternative `Q₁ ≪ ρ`.

## Implementation notes

The growth and the tests share the first step.

* **A countable family that determines the bipolar rate.** On a countably generated space, the
  finite measures dominated by `ρ` form a class separable in total variation
  (`MeasureTheory.isTVSeparable_setOf_absolutelyContinuous`): their densities lie in `L¹` of a
  finite measure equivalent to `ρ`, which is separable. The first step
  (`ProbabilityTheory.exists_iSup_integral_div_eq_bipolarRate`) is the special case of that class
  of the rate recovery on the classes separable in total variation [Ram26, Proposition 3.25 (a)]
  (`ProbabilityTheory.exists_iSup_integral_div_eq_bipolarRate_of_isTVSeparable`).
* **The growth and the tests.** The time mixture built from such a family in
  `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup` attains the rate on the
  class of the probability measures `Q₁ ≪ ρ`, and its tests are at the rate on that class
  (`ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup`).

The statements on the e-process are the theorem of [EVR26, Note 13]
(`results/13-universal-eprocess.md` there), which states the limits of the tests when
`0 < bipolarRate Q₁ S₁ < ∞`. The note builds the e-process from the running maxima of the block
products, passed through an adjuster, and Ville's inequality; the proofs here use the time
mixture instead, which needs neither. The statement of the growth is adapted from
`EValuesResearch/Results/UniversalEProcess.lean` (commit `a1002bc`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The statement of the
first step, with the supremum and for nulls of measures of mass at most one, and the statement of
the tests, are adapted from `EValuesResearch/Results/UniversalTests.lean` (commit `83205cb`) in
the same project, rewritten on the API of LMLExplore.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 13, *One e-process at the bipolar rate for every dominated
  alternative*, Theorem and the first step of its proof.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### Block bets that determine the bipolar rate -/

/-- **Block bets that determine the bipolar rate.** On a countably generated space, for a null
`S₁` of measures of mass at most one and an s-finite measure `ρ`, there are bounded measurable
functions `g i` of blocks of `len i ≥ 1` observations, with `∫ exp (g i) ∂P ^ len i ≤ 1` for every
`P ∈ S₁` (that is, `exp (g i)` is an e-variable for the `len i`-sample null), such that for every
probability measure `Q ≪ ρ` the supremum over `i` of the normalized means
`(∫ g i ∂Q ^ len i) / len i` is the bipolar rate `bipolarRate Q S₁`: the family, chosen without
`Q`, reaches the rate at every `Q ≪ ρ` at once. This is [DS26, Lemma 5.3]. -/
theorem exists_iSup_integral_div_eq_bipolarRate [MeasurableSpace.CountablyGenerated 𝓧]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (ρ : Measure 𝓧) [SFinite ρ] :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
      (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ≪ ρ →
        ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) =
          bipolarRate Q S₁ := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hsup⟩ :=
    exists_iSup_integral_div_eq_bipolarRate_of_isTVSeparable hS₁
      (isTVSeparable_setOf_absolutelyContinuous ρ)
  exact ⟨len, g, hlen, hgm, hgb, hge, fun Q _ hQρ ↦ hsup Q ⟨inferInstance, hQρ⟩⟩

/-! ### The universal e-process -/

/-- **One e-process at the bipolar rate for every dominated alternative.** For a countably
generated space, a null `S₁` of probability measures and an s-finite measure `ρ`, there is one
e-process `E` for the i.i.d. laws of the members of `S₁`, in the filtration `Filtration.piLT` of
the observations, nondecreasing in time, such that for every probability measure `Q₁ ≪ ρ`,
almost surely under the i.i.d. law of `Q₁`, `(1/n) log (E n)` tends to the bipolar rate
`bipolarRate Q₁ S₁`; at time `n`, `E n` is a function of the first `n` observations. This is [DS26,
Theorem 5.5]. -/ theorem exists_isEProcess_ae_tendsto_log_div_bipolarRate
[MeasurableSpace.CountablyGenerated 𝓧]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (ρ : Measure 𝓧) [SFinite ρ] :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧ Monotone E ∧
      ∀ (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁], Q₁ ≪ ρ →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁),
          Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop
            (𝓝 (bipolarRate Q₁ S₁)) := by
  obtain ⟨len, g, -, hgm, hgb, hge, hsup⟩ :=
    exists_iSup_integral_div_eq_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) ρ
  obtain ⟨E, hE, hmono, -, hatt, -⟩ :=
    exists_isEProcess_attainsBipolarRate_of_le_iSup (𝒬 := {Q | Q ≪ ρ}) hS₁ hge
      (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _)
      fun Q _ hQ ↦ (hsup Q hQ).ge
  exact ⟨E, hE, hmono, fun Q₁ _ hQ₁ρ ↦ hatt.ae_tendsto Q₁ hQ₁ρ⟩

/-! ### The tests at the bipolar rate -/

/-- **Tests at the bipolar rate for every dominated alternative.** For a countably generated
space, a null `S₁` of probability measures and an s-finite measure `ρ`, there is one e-process
`E` for the i.i.d. laws of the members of `S₁`, in the filtration `Filtration.piLT` of the
observations, nondecreasing in time, whose tests are at the rate of every alternative dominated by
`ρ`. The first time `τ α ω = Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0` at which `E` reaches
`α⁻¹` is a
sequential test of level `α` (`IsEProcess.isLevelStoppingTime_hittingAfter`), and for every
probability measure `Q₁ ≪ ρ`, under the i.i.d. law of `Q₁`, `τ α / log (1/α)` tends to
`1 / bipolarRate Q₁ S₁` as `α → 0`, almost surely and in expectation. No sequential test of level
`α` makes fewer than `log (1/α) / bipolarRate Q₁ S₁` observations in expectation
(`toENNReal_log_inv_div_bipolarRate_le_lintegral`), so these tests are first-order optimal at
every `Q₁ ≪ ρ` at once. This is [DS26, Theorem 5.7], which states the limits when
`0 < bipolarRate Q₁ S₁ < ∞`; in `ℝ≥0∞`, with `1 / 0 = ∞` and `1 / ∞ = 0`, they hold at every
`Q₁ ≪ ρ`. -/
theorem exists_isEProcess_tendsto_hittingAfter_div_log [MeasurableSpace.CountablyGenerated 𝓧]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (ρ : Measure 𝓧) [SFinite ρ] :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧ Monotone E ∧
      ∀ (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁], Q₁ ≪ ρ →
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁),
          Tendsto (fun α : ℝ≥0∞ ↦ ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) /
              (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
            (𝓝 (bipolarRate Q₁ S₁).toENNReal⁻¹)) ∧
        Tendsto (fun α : ℝ≥0∞ ↦
            (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0)
              ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)) / (ENNReal.log α⁻¹).toENNReal)
          (𝓝[>] 0) (𝓝 (bipolarRate Q₁ S₁).toENNReal⁻¹) := by
  obtain ⟨len, g, -, hgm, hgb, hge, hsup⟩ :=
    exists_iSup_integral_div_eq_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) ρ
  obtain ⟨E, hE, hmono, htest⟩ :=
    exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup (𝒬 := {Q | Q ≪ ρ}) hS₁ hge
      (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _)
      fun Q _ hQ ↦ (hsup Q hQ).ge
  exact ⟨E, hE, hmono, fun Q₁ _ hQ₁ρ ↦ htest Q₁ hQ₁ρ⟩

end ProbabilityTheory
