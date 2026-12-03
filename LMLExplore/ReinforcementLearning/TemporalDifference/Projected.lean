/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.ReinforcementLearning.TemporalDifference.TDUpdate
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import LMLExplore.Analysis.Normed.Module.Ball.Retraction

/-!
# Projected TD(0) along a sequence of states

Projected TD(0) with linear features `φ : 𝓢 → E` runs along a sequence of states `x 0, x 1, …`,
the trajectory of a Markov reward process, and updates its parameter along the transition
`(x t, x (t + 1))` observed at time `t`: it takes the TD(0) step of
`LMLExplore.ReinforcementLearning.tdUpdate` and projects the result on the closed ball of radius
`B` around the origin,
`θ (t + 1) = Π_B (θ t + α t d (θ t) (x t, x (t + 1)))`.
The projection `Π_B` is the radial retraction `TauCeti.radialRetraction B`, the metric
projection on the ball. It keeps the iterates bounded, so that the TD(0) directions along the
trajectory are bounded by `c + 2 B` for rewards bounded by `c`, and the iterates move by at most
`α t (c + 2 B)` per step. This is the algorithm whose analysis with Markovian observations
[BRS18, §8] controls the dependence between the iterate and the next observation through the
slow motion of the iterates.

This file defines the iterates as a function of the sequence of states and proves their
deterministic properties: they stay in the ball, depend only on the states observed so far, are
measurable in the sequence, move slowly, and satisfy the one-step expansion
`‖θ* - θ (t + 1)‖² ≤ ‖θ* - θ t‖² - 2 α t ⟪θ* - θ t, d⟫ + α t² ‖d‖²` towards every `θ*` in the
ball.

## Main definitions

* `LMLExplore.ReinforcementLearning.projTD φ R γ B α θ₀ x t`: the `t`-th iterate of projected
  TD(0) with features `φ`, rewards `R`, discount `γ`, radius `B` and steps `α`, from `θ₀`, along
  the states `x`.

## Main statements

* `LMLExplore.ReinforcementLearning.norm_projTD_le`: the iterates stay in the ball.
* `LMLExplore.ReinforcementLearning.projTD_congr`: the `t`-th iterate depends only on
  `x 0, …, x t`.
* `LMLExplore.ReinforcementLearning.measurable_projTD`: it is measurable in the sequence of
  states.
* `LMLExplore.ReinforcementLearning.norm_projTD_sub_projTD_le`: for `s ≤ t`,
  `‖θ t - θ s‖ ≤ (c + 2 B) ∑_{s ≤ i < t} |α i|`.
* `LMLExplore.ReinforcementLearning.norm_sub_projTD_succ_sq_le`: the one-step expansion of the
  squared distance to a point of the ball [BRS18, (26)].

## References

* [J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning
  with linear function approximation*, 2018][BRS18], §8 and Appendix A
-/

public section

open Finset
open scoped NNReal InnerProductSpace

namespace LMLExplore.ReinforcementLearning

variable {𝓢 E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : 𝓢 → E}
  {R : 𝓢 × 𝓢 → ℝ} {γ : ℝ≥0} {B c : ℝ} {α : ℕ → ℝ} {θ₀ θ' : E} {x y : ℕ → 𝓢}

/-- The iterates of **projected TD(0)** with features `φ`, rewards `R`, discount `γ`, projection
radius `B` and steps `α`, from `θ₀`, along the sequence of states `x`:
`θ 0 = θ₀` and `θ (t + 1) = Π_B (θ t + α t d (θ t) (x t, x (t + 1)))`, with `d` the TD(0)
direction `LMLExplore.ReinforcementLearning.tdUpdate` and `Π_B` the radial retraction on the
closed ball of radius `B` around the origin. -/
noncomputable def projTD (φ : 𝓢 → E) (R : 𝓢 × 𝓢 → ℝ) (γ : ℝ≥0) (B : ℝ) (α : ℕ → ℝ) (θ₀ : E)
    (x : ℕ → 𝓢) : ℕ → E
  | 0 => θ₀
  | t + 1 => TauCeti.radialRetraction B (projTD φ R γ B α θ₀ x t +
      α t • tdUpdate φ R γ (projTD φ R γ B α θ₀ x t) (x t, x (t + 1)))

@[simp]
theorem projTD_zero : projTD φ R γ B α θ₀ x 0 = θ₀ := (rfl)

@[simp]
theorem projTD_succ (t : ℕ) :
    projTD φ R γ B α θ₀ x (t + 1) = TauCeti.radialRetraction B (projTD φ R γ B α θ₀ x t +
      α t • tdUpdate φ R γ (projTD φ R γ B α θ₀ x t) (x t, x (t + 1))) := (rfl)

/-- From an initial parameter in the closed ball of radius `B`, the iterates of projected TD(0)
stay in it. -/
theorem norm_projTD_le (hθ₀ : ‖θ₀‖ ≤ B) (t : ℕ) : ‖projTD φ R γ B α θ₀ x t‖ ≤ B := by
  cases t with
  | zero => exact hθ₀
  | succ t =>
    rw [projTD_succ, TauCeti.norm_radialRetraction ((norm_nonneg _).trans hθ₀)]
    exact min_le_right _ _

/-- The `t`-th iterate of projected TD(0) depends only on the states `x 0, …, x t`. -/
theorem projTD_congr {t : ℕ} (h : ∀ i ≤ t, x i = y i) :
    projTD φ R γ B α θ₀ x t = projTD φ R γ B α θ₀ y t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [projTD_succ, projTD_succ, ih fun i hi ↦ h i (hi.trans t.le_succ), h t t.le_succ,
      h (t + 1) le_rfl]

/-- The `t`-th iterate of projected TD(0) is a measurable function of the sequence of states. -/
@[fun_prop]
theorem measurable_projTD [MeasurableSpace 𝓢] [Countable 𝓢] [MeasurableSingletonClass 𝓢]
    [MeasurableSpace E] [BorelSpace E] (t : ℕ) :
    Measurable fun x : ℕ → 𝓢 ↦ projTD φ R γ B α θ₀ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [projTD_succ, TauCeti.radialRetraction_def]
    have hstep := (measurable_add_smul_tdUpdate (φ := φ) (R := R) (γ := γ) (α t)).comp
      (ih.prodMk ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))))
    exact (measurable_const.min (measurable_const.div hstep.norm)).smul hstep

/-- **One step of projected TD(0) moves the iterate by at most the step**: from an initial
parameter in the closed ball of radius `B`,
`‖θ t - θ (t + 1)‖ ≤ |α t| ‖d (θ t) (x t, x (t + 1))‖`. -/
theorem norm_projTD_sub_projTD_succ_le (hθ₀ : ‖θ₀‖ ≤ B) (t : ℕ) :
    ‖projTD φ R γ B α θ₀ x t - projTD φ R γ B α θ₀ x (t + 1)‖ ≤
      |α t| * ‖tdUpdate φ R γ (projTD φ R γ B α θ₀ x t) (x t, x (t + 1))‖ := by
  rw [projTD_succ]
  refine (TauCeti.norm_sub_radialRetraction_le_norm_sub (norm_projTD_le hθ₀ t) _).trans_eq ?_
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

/-- **The iterates of projected TD(0) move slowly**: for features with `‖φ s‖ ≤ 1`, rewards
with `|R o| ≤ c`, `γ ≤ 1` and an initial parameter in the closed ball of radius `B`, for `s ≤ t`,
`‖θ t - θ s‖ ≤ (c + 2 B) ∑_{s ≤ i < t} |α i|`. -/
theorem norm_projTD_sub_projTD_le (hφ : ∀ s, ‖φ s‖ ≤ 1) (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1)
    (hθ₀ : ‖θ₀‖ ≤ B) {s t : ℕ} (hst : s ≤ t) :
    ‖projTD φ R γ B α θ₀ x t - projTD φ R γ B α θ₀ x s‖ ≤
      (c + 2 * B) * ∑ i ∈ Ico s t, |α i| := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have hstep := (norm_projTD_sub_projTD_succ_le (φ := φ) (R := R) (γ := γ) (α := α)
      (x := x) hθ₀ t).trans (mul_le_mul_of_nonneg_left
        (norm_tdUpdate_le_add_two_mul hφ hR hγ (norm_projTD_le hθ₀ t) _) (abs_nonneg _))
    rw [sum_Ico_succ_top hst, mul_add]
    calc ‖projTD φ R γ B α θ₀ x (t + 1) - projTD φ R γ B α θ₀ x s‖
        ≤ ‖projTD φ R γ B α θ₀ x t - projTD φ R γ B α θ₀ x (t + 1)‖ +
            ‖projTD φ R γ B α θ₀ x t - projTD φ R γ B α θ₀ x s‖ := by
          rw [← norm_neg (_ - projTD φ R γ B α θ₀ x (t + 1))]
          exact (norm_add_le _ _).trans_eq' (by rw [neg_sub]; abel_nf)
      _ ≤ _ := by linarith

/-- **One step of projected TD(0) towards a point of the ball** [BRS18, (26)]: for `θ*` in the
closed ball of radius `B`, with `d = d (θ t) (x t, x (t + 1))`,
`‖θ* - θ (t + 1)‖² ≤ ‖θ* - θ t‖² - 2 α t ⟪θ* - θ t, d⟫ + α t² ‖d‖²`. -/
theorem norm_sub_projTD_succ_sq_le (hθ' : ‖θ'‖ ≤ B) (t : ℕ) :
    ‖θ' - projTD φ R γ B α θ₀ x (t + 1)‖ ^ 2 ≤ ‖θ' - projTD φ R γ B α θ₀ x t‖ ^ 2 -
      2 * α t * ⟪θ' - projTD φ R γ B α θ₀ x t,
        tdUpdate φ R γ (projTD φ R γ B α θ₀ x t) (x t, x (t + 1))⟫_ℝ +
      α t ^ 2 * ‖tdUpdate φ R γ (projTD φ R γ B α θ₀ x t) (x t, x (t + 1))‖ ^ 2 := by
  rw [projTD_succ]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (TauCeti.norm_sub_radialRetraction_le_norm_sub hθ' _) 2).trans_eq ?_
  rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

end LMLExplore.ReinforcementLearning
