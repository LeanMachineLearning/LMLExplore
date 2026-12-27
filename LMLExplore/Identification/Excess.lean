/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.TransportationCost
public import Mathlib.Data.EReal.Operations

/-!
# The excess of an identification algorithm

For a task and a model `θ` with value `D(θ) = 1 / T*(θ)` and a single correct answer, the expected
number of observations of a `δ`-correct algorithm is at least `log (1 / (2.4 δ)) / D(θ)`, by
`IdentTask.IsDeltaCorrect.charTime_mul_ofReal_log_le_expectedStoppingTime`.
The *excess* `D(θ) E_θ[τ] - log (1 / δ)` of an algorithm measures what it loses beyond this first
order. The second-order analysis of identification asks for the smallest possible excess, at one
model or in the worst case over a set of models [EVR26, Note 67].

The excess is an extended real number, `⊤` if the value is not zero and the expected number of
observations is infinite.

## Main definitions

* `LMLExplore.Identification.IdentTask.excess task A δ θ`: the excess of the algorithm `A` at the
  model `θ`, for the risk `δ`.

## Main statements

* `LMLExplore.Identification.IdentTask.excess_eq_coe`: the excess as a real number, if the value is
  a real number `D ≥ 0` and the expected stopping time is finite.
* `LMLExplore.Identification.IdentTask.excess_eq_top`: the excess is `⊤` if the value is not zero
  and the expected stopping time is infinite.
* `LMLExplore.Identification.IdentTask.coe_le_excess_iff`,
  `LMLExplore.Identification.IdentTask.excess_le_coe_iff`: a real number `x` is a lower bound of the
  excess if and only if `log (1 / δ) + x ≤ D(θ) E_θ[τ]`, and an upper bound if and only if the
  opposite inequality holds, when `log (1 / δ) + x ≥ 0`.

## Implementation notes

The value is LMLExplore's `IdentTask.gameValue`. For the best arm among Gaussian arms, the
hypothesis of `excess_eq_coe` on the value is `gameValue_baiTask_gaussianReal`, with
`D = gaussianBaiValue v μ a`.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/Basic.lean` and
`EValuesResearch/Results/SecondOrderIdentification/Lemmas.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*.
-/

public section

open Learning

open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} [Fintype α] {m𝓨 : MeasurableSpace 𝓨}
  [MeasurableSpace ℐ] {task : IdentTask α Θ ℐ 𝓨} {A : IdentAlg Unit α 𝓨 ℐ} {δ D x : ℝ} {θ : Θ}

/-- The **excess** `D(θ) E_θ[τ] - log (1 / δ)` of the identification algorithm `A` at the model `θ`,
for the risk `δ`, where `D(θ) = 1 / T*(θ)` is the value `gameValue` of the task at `θ` and `τ` the
number of observations of `A`. It is an extended real number. -/
noncomputable def excess (task : IdentTask α Θ ℐ 𝓨) (A : IdentAlg Unit α 𝓨 ℐ) (δ : ℝ) (θ : Θ) :
    EReal :=
  ((task.gameValue θ * expectedStoppingTime A (Environment.bandit (task.ν θ)) : ℝ≥0∞) : EReal) -
    (Real.log (1 / δ) : ℝ)

/-- The defining formula of `excess`. -/
lemma excess_def (task : IdentTask α Θ ℐ 𝓨) (A : IdentAlg Unit α 𝓨 ℐ) (δ : ℝ) (θ : Θ) :
    task.excess A δ θ =
      ((task.gameValue θ * expectedStoppingTime A (Environment.bandit (task.ν θ)) : ℝ≥0∞) : EReal) -
        (Real.log (1 / δ) : ℝ) := (rfl)

/-- At a model whose value is a real number `D ≥ 0`, the excess of an algorithm with a finite
expected stopping time is the real number `D E_θ[τ] - log (1 / δ)`. -/
lemma excess_eq_coe (hD : task.gameValue θ = ENNReal.ofReal D) (hD0 : 0 ≤ D)
    (hτ : expectedStoppingTime A (Environment.bandit (task.ν θ)) ≠ ∞) :
    task.excess A δ θ = ((D * (expectedStoppingTime A (Environment.bandit (task.ν θ))).toReal -
      Real.log (1 / δ) : ℝ) : EReal) := by
  rw [excess_def, hD, EReal.coe_sub,
    ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hτ), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hD0]

/-- At a model whose value is not zero, the excess of an algorithm with an infinite expected
stopping time is `⊤`. -/
lemma excess_eq_top (hD : task.gameValue θ ≠ 0)
    (hτ : expectedStoppingTime A (Environment.bandit (task.ν θ)) = ∞) :
    task.excess A δ θ = ⊤ := by
  rw [excess_def, hτ, ENNReal.mul_top hD, EReal.coe_ennreal_top, EReal.top_sub_coe]

/-- A real number `x` is at most the excess if and only if
`log (1 / δ) + x ≤ D(θ) E_θ[τ]`. -/
lemma coe_le_excess_iff : (x : EReal) ≤ task.excess A δ θ ↔ ENNReal.ofReal (Real.log (1 / δ) + x) ≤
    task.gameValue θ * expectedStoppingTime A (Environment.bandit (task.ν θ)) := by
  rw [excess_def, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add, add_comm x]
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
    EReal.coe_strictMono.monotone.map_max, max_le_iff, EReal.coe_zero,
    and_iff_left (EReal.coe_ennreal_nonneg _)]

/-- For `log (1 / δ) + x ≥ 0`, the excess is at most the real number `x` if and only if
`D(θ) E_θ[τ] ≤ log (1 / δ) + x`. -/
lemma excess_le_coe_iff (hx : 0 ≤ Real.log (1 / δ) + x) : task.excess A δ θ ≤ (x : EReal) ↔
    task.gameValue θ * expectedStoppingTime A (Environment.bandit (task.ν θ)) ≤
      ENNReal.ofReal (Real.log (1 / δ) + x) := by
  rw [excess_def, EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    ← EReal.coe_add, add_comm x, ← EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal, max_eq_left hx]

end LMLExplore.Identification.IdentTask
