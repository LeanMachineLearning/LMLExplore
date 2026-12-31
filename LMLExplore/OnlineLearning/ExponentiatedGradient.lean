/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.NegEntropy
public import LMLExplore.OnlineLearning.ExponentialWeights
public import LMLExplore.OnlineLearning.MirrorDescent.Basic

/-!
# Exponentiated gradient: mirror descent with the negative entropy on the simplex

On the simplex `simplex α` of `α → ℝ`, the step of mirror descent with the negative entropy
`negEntropy`, from a point `w` with positive coordinates, with learning rate `η` and the linear loss
`b ↦ ∑ a, ℓ a * b a`, is the multiplicative weights update
`a ↦ w a * exp (-(η * ℓ a)) / ∑ b, w b * exp (-(η * ℓ b))`, which is
`softmax (log w - η ℓ)` [Ora, Section 6.6, (6.12)]. The derivative of the negative entropy at `w`
is `∑ a, log (w a) • ContinuousLinearMap.proj a` (`LMLExplore.hasFDerivAt_negEntropy_pi`).

More generally, with the weighted negative entropy `weightedNegEntropy c`, for scales `c a > 0`, the
steps are the points of the simplex of the form `a ↦ w a * exp (-((η * ℓ a + m) / c a))`, where the
number `m` normalizes the weights [Ora, Section 6.9]. The step with the negative entropy is the case
of scales `1`, in which `m` has a closed form. In particular every step stays in the interior of the
simplex.

For `w` in the simplex, the Gibbs variational principle gives the value of the objective
`b ↦ η ⟨ℓ, b⟩ + D(b, w)` of the step with the negative entropy: on the simplex, it is the relative
entropy of `b` to the update, minus the log-partition function `log ∑ a, w a * exp (-(η * ℓ a))`. So
its minimum value is `-log ∑ a, w a * exp (-(η * ℓ a))`.

The steps with the negative entropy do not change when a constant is added to the loss, and from the
uniform point with a constant learning rate the exact trajectory is the sequence of exponential
weights `softmax (-(η • ∑ s < t, ℓ s))`, to which the regret bounds of
`LMLExplore.OnlineLearning.ExponentialWeights` apply (for instance `softmax_regret_le`). The
analysis of mirror descent with the negative entropy and approximate steps [SSKM26, Section 5.3,
Appendix D] uses the step in this form, with the minimum value of its objective.

## Main statements

* `LMLExplore.OnlineLearning.isMirrorDescentStep_weightedNegEntropy_iff`: for positive scales, the
  steps of mirror descent with the weighted negative entropy, from a point with positive
  coordinates, are the points `a ↦ w a * exp (-((η * ℓ a + m) / c a))` of the simplex.
* `LMLExplore.OnlineLearning.exists_isMirrorDescentStep_weightedNegEntropy`: these steps exist, for
  a nonempty index type.
* `LMLExplore.OnlineLearning.IsMirrorDescentStep.pos_of_weightedNegEntropy`: these steps have
  positive coordinates.
* `LMLExplore.OnlineLearning.mul_apply_add_bregDiv_negEntropy_eq`: the objective of a step is the
  relative entropy to the multiplicative weights update, minus `log ∑ a, w a * exp (-(η * ℓ a))`.
* `LMLExplore.OnlineLearning.isLeast_mul_apply_add_bregDiv_negEntropy`: the minimum value of the
  objective over the simplex is `-log ∑ a, w a * exp (-(η * ℓ a))`, attained at the update.
* `LMLExplore.OnlineLearning.isMirrorDescentStep_negEntropy_iff`: the step of mirror descent with
  the negative entropy is unique, and it is the multiplicative weights update.
* `LMLExplore.OnlineLearning.IsMirrorDescentStep.pos_of_negEntropy`: the steps have positive
  coordinates.
* `LMLExplore.OnlineLearning.isMirrorDescentStep_negEntropy_add_const_iff`: adding a constant to
  the loss changes no step.
* `LMLExplore.OnlineLearning.isMirrorDescentStep_negEntropy_softmax`,
  `LMLExplore.OnlineLearning.eq_softmax_of_isMirrorDescentStep_negEntropy`: from the uniform point
  with a constant learning rate, exponential weights are the exact trajectory, and the only one.

## Implementation notes

This file is adapted from `ForLMLExplore/OnlineLearning/ExponentiatedGradient.lean` in the
formalization of [SSKM26] in the paper project `RemyDegenne/Schlisselberg2026Hidden`
(same author), except for the steps with the weighted negative entropy. The minimum value of the
objective is obtained here from the Gibbs variational principle
`LMLExplore.isGreatest_sum_mul_sub_sum_mul_log_div`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* [SSKM26] O. Schlisselberg, U. Sherman, T. Koren and Y. Mansour, *The hidden cost of
  approximation in online mirror descent*, arXiv:2511.22283v2, 2026.
-/

public section

open Finset Real
open TauCeti (softmax softmax_pos softmax_add_const)

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α] {w b x : α → ℝ} {ℓ : α → ℝ} {η : ℝ}

/-! ### Mirror descent steps with the weighted negative entropy -/

section Weighted

variable {c z : α → ℝ} {m : ℝ}

/-- For scales `c a > 0` and weights `w a > 0`, some `m` normalizes the vector
`a ↦ w a * exp (-((v a + m) / c a))`, by the intermediate value theorem. -/
private lemma exists_sum_mul_exp_neg_add_div_eq_one [Nonempty α] (hc : ∀ a, 0 < c a)
    (hw : ∀ a, 0 < w a) (v : α → ℝ) : ∃ m, ∑ a, w a * exp (-((v a + m) / c a)) = 1 := by
  have h_cont : Continuous fun m ↦ ∑ a, w a * exp (-((v a + m) / c a)) := by fun_prop
  -- the sum tends to `0` as `m → ∞`
  have h_lim : Filter.Tendsto (fun m ↦ ∑ a, w a * exp (-((v a + m) / c a))) Filter.atTop
      (nhds (∑ _a : α, 0)) := by
    refine tendsto_finsetSum _ fun a _ ↦ ?_
    have h := (Filter.tendsto_atTop_add_const_left _ (v a) Filter.tendsto_id).atTop_div_const (hc a)
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (w a)
  rw [sum_const_zero] at h_lim
  obtain ⟨m₁, hm₁⟩ := (h_lim.eventually_le_const zero_lt_one).exists
  -- at `m = c a * log (w a) - v a` the term of `a` is `1`
  obtain ⟨a⟩ := ‹Nonempty α›
  have h_term : w a * exp (-((v a + (c a * log (w a) - v a)) / c a)) = 1 := by
    rw [add_sub_cancel, mul_div_cancel_left₀ _ (hc a).ne', exp_neg, exp_log (hw a),
      mul_inv_cancel₀ (hw a).ne']
  have hm₀ : 1 ≤ ∑ b, w b * exp (-((v b + (c a * log (w a) - v a)) / c b)) :=
    h_term.symm.trans_le (single_le_sum
      (f := fun b ↦ w b * exp (-((v b + (c a * log (w a) - v a)) / c b)))
      (fun b _ ↦ (mul_pos (hw b) (exp_pos _)).le) (mem_univ a))
  exact mem_range_of_exists_le_of_exists_ge h_cont ⟨m₁, hm₁⟩ ⟨_, hm₀⟩

/-- **The objective of a step of mirror descent with the weighted negative entropy.** If `x` is the
point `a ↦ w a * exp (-((η * ℓ a + m) / c a))` of the simplex, the objective `η ⟨ℓ, z⟩ + D(z, w)` at
a point `z` of the simplex is its value at `x` plus `D(z, x)`. -/
theorem mul_apply_add_bregDiv_weightedNegEntropy_eq (hc : ∀ a, c a ≠ 0) (hw : ∀ a, 0 < w a)
    (hx : x ∈ simplex α) (hxm : ∀ a, x a = w a * exp (-((η * ℓ a + m) / c a)))
    (hz : z ∈ simplex α) :
    η * (∑ a, ℓ a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) z +
        bregDiv (weightedNegEntropy c) z w (weightedNegEntropyDeriv c w) =
      η * (∑ a, ℓ a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) x +
        bregDiv (weightedNegEntropy c) x w (weightedNegEntropyDeriv c w) +
        bregDiv (weightedNegEntropy c) z x (weightedNegEntropyDeriv c x) := by
  -- the derivatives at `w` and `x` differ by the linear form of coefficients `η * ℓ a + m`, which
  -- is `η ⟨ℓ, ·⟩ + m` on the simplex
  have hG : weightedNegEntropyDeriv c x = weightedNegEntropyDeriv c w -
      (1 : ℝ) • ∑ a, (η * ℓ a + m) • ContinuousLinearMap.proj a := by
    rw [funext hxm, one_smul]
    exact weightedNegEntropyDeriv_mul_exp hc (fun a ↦ (hw a).ne') _
  have h_apply {y : α → ℝ} (hy : y ∈ simplex α) :
      (∑ a, (η * ℓ a + m) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) y =
        η * (∑ a, ℓ a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) y + m := by
    simp [add_mul, sum_add_distrib, mul_sum, mul_assoc, ← mul_sum _ _ m, (mem_simplex_iff.1 hy).2]
  have h := mul_apply_add_bregDiv_eq (F := weightedNegEntropy c) hG w x z
  rw [h_apply hz, h_apply hx] at h
  linarith

/-- **Mirror descent steps with the weighted negative entropy** [Ora, Section 6.9]. For scales
`c a > 0`, the steps of mirror descent on the simplex with the weighted negative entropy, from a
point `w` with positive coordinates, with learning rate `η` and loss `ℓ`, are the points of the
simplex of the form `a ↦ w a * exp (-((η * ℓ a + m) / c a))` for some `m`. -/
theorem isMirrorDescentStep_weightedNegEntropy_iff (hc : ∀ a, 0 < c a) (hw : ∀ a, 0 < w a) :
    IsMirrorDescentStep (simplex α) (weightedNegEntropy c) η
        (∑ a, ℓ a • ContinuousLinearMap.proj a) w (weightedNegEntropyDeriv c w) x ↔
      x ∈ simplex α ∧ ∃ m, ∀ a, x a = w a * exp (-((η * ℓ a + m) / c a)) := by
  have hc' (a : α) : c a ≠ 0 := (hc a).ne'
  constructor
  · intro h
    have := nonempty_of_mem_simplex h.mem
    obtain ⟨m, hm⟩ := exists_sum_mul_exp_neg_add_div_eq_one hc hw fun a ↦ η * ℓ a
    set p : α → ℝ := fun a ↦ w a * exp (-((η * ℓ a + m) / c a))
    have hp_pos (a : α) : 0 < p a := mul_pos (hw a) (exp_pos _)
    have hp : p ∈ simplex α := mem_simplex_iff.2 ⟨fun a ↦ (hp_pos a).le, hm⟩
    -- the objective at `x` exceeds its value at `p` by the divergence of `x` from `p`
    have h_le := isMinOn_iff.1 h.isMinOn p hp
    rw [mul_apply_add_bregDiv_weightedNegEntropy_eq hc' hw hp (fun _ ↦ rfl) h.mem] at h_le
    have hx0 := (mem_simplex_iff.1 h.mem).1
    have h_eq := (bregDiv_weightedNegEntropy_eq_zero_iff hc hx0 hp_pos).1
      (le_antisymm (by linarith)
        (bregDiv_weightedNegEntropy_nonneg (fun a ↦ (hc a).le) hx0 hp_pos))
    exact ⟨h.mem, m, fun a ↦ congrFun h_eq a⟩
  · rintro ⟨hx, m, hm⟩
    refine ⟨hx, isMinOn_iff.2 fun z hz ↦ ?_⟩
    rw [mul_apply_add_bregDiv_weightedNegEntropy_eq hc' hw hx hm hz]
    exact le_add_of_nonneg_right (bregDiv_weightedNegEntropy_nonneg (fun a ↦ (hc a).le)
      (mem_simplex_iff.1 hz).1 fun a ↦ hm a ▸ mul_pos (hw a) (exp_pos _))

/-- Steps of mirror descent on the simplex with the weighted negative entropy exist from every
point with positive coordinates. -/
theorem exists_isMirrorDescentStep_weightedNegEntropy [Nonempty α] (hc : ∀ a, 0 < c a)
    (hw : ∀ a, 0 < w a) (η : ℝ) (ℓ : α → ℝ) :
    ∃ x, IsMirrorDescentStep (simplex α) (weightedNegEntropy c) η
      (∑ a, ℓ a • ContinuousLinearMap.proj a) w (weightedNegEntropyDeriv c w) x := by
  obtain ⟨m, hm⟩ := exists_sum_mul_exp_neg_add_div_eq_one hc hw fun a ↦ η * ℓ a
  exact ⟨_, (isMirrorDescentStep_weightedNegEntropy_iff hc hw).2
    ⟨mem_simplex_iff.2 ⟨fun a ↦ (mul_pos (hw a) (exp_pos _)).le, hm⟩, m, fun _ ↦ rfl⟩⟩

/-- The steps of mirror descent on the simplex with the weighted negative entropy, from a point
with positive coordinates, have positive coordinates. -/
theorem IsMirrorDescentStep.pos_of_weightedNegEntropy (hc : ∀ a, 0 < c a) (hw : ∀ a, 0 < w a)
    (h : IsMirrorDescentStep (simplex α) (weightedNegEntropy c) η
      (∑ a, ℓ a • ContinuousLinearMap.proj a) w (weightedNegEntropyDeriv c w) x)
    (a : α) : 0 < x a := by
  obtain ⟨-, m, hm⟩ := (isMirrorDescentStep_weightedNegEntropy_iff hc hw).1 h
  rw [hm]
  exact mul_pos (hw a) (exp_pos _)

end Weighted

/-! ### Mirror descent steps with the negative entropy -/

/-- The objective `η ⟨ℓ, b⟩ + D(b, w)` of a step of mirror descent with the negative entropy, at
`b ∈ simplex α`, written out as `∑ a, b a * (η * ℓ a) + ∑ a, b a * log (b a / w a)`. -/
private lemma mul_apply_add_bregDiv_negEntropy_eq_sum (hw : w ∈ simplex α)
    (hpos : ∀ a, 0 < w a) (ℓ : α → ℝ) (η : ℝ) (hb : b ∈ simplex α) :
    η * (∑ a, ℓ a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) b +
        bregDiv negEntropy b w
          (∑ a, log (w a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) =
      ∑ a, b a * (η * ℓ a) + ∑ a, b a * log (b a / w a) := by
  rw [bregDiv_negEntropy_pi hb hw fun a h ↦ absurd h (hpos a).ne']
  simp [mul_sum, mul_left_comm, mul_comm]

/-- **The objective of a step of mirror descent with the negative entropy.** From `w ∈ simplex α`
with positive coordinates, with learning rate `η` and loss `ℓ`, the objective
`η ⟨ℓ, b⟩ + D(b, w)` at `b ∈ simplex α` is the relative entropy of `b` to the multiplicative
weights update `softmax (log w - η ℓ)`, minus `log ∑ a, w a * exp (-(η * ℓ a))`. -/
theorem mul_apply_add_bregDiv_negEntropy_eq (hw : w ∈ simplex α) (hpos : ∀ a, 0 < w a)
    (ℓ : α → ℝ) (η : ℝ) (hb : b ∈ simplex α) :
    η * (∑ a, ℓ a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) b +
        bregDiv negEntropy b w
          (∑ a, log (w a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) =
      ∑ a, b a * log (b a / softmax (fun a ↦ log (w a) - η * ℓ a) a) -
        log (∑ a, w a * exp (-(η * ℓ a))) := by
  have := nonempty_of_mem_simplex hw
  have hZ : ∑ a, w a * exp (-(η * ℓ a)) ≠ 0 :=
    (sum_pos (fun a _ ↦ mul_pos (hpos a) (exp_pos _)) univ_nonempty).ne'
  have hm : softmax (fun a ↦ log (w a) - η * ℓ a) =
      fun a ↦ w a * exp (-(η * ℓ a)) / ∑ b, w b * exp (-(η * ℓ b)) := by
    funext a
    simp_rw [sub_eq_add_neg]
    exact softmax_log_add_apply hpos _ a
  have hwb (a : α) : w a = 0 → b a = 0 := fun h ↦ absurd h (hpos a).ne'
  rw [mul_apply_add_bregDiv_negEntropy_eq_sum hw hpos ℓ η hb, hm,
    sum_mul_log_div_mul_exp_div_eq (mem_simplex_iff.1 hb).2 hwb hZ]
  simp only [mul_neg, sum_neg_distrib]
  ring

/-- **The minimum of the objective of a step of mirror descent with the negative entropy** (the
Gibbs variational principle). From `w ∈ simplex α` with positive coordinates, the minimum over the
simplex of the objective `b ↦ η ⟨ℓ, b⟩ + D(b, w)` is `-log ∑ a, w a * exp (-(η * ℓ a))`, attained
at the multiplicative weights update `softmax (log w - η ℓ)`. -/
theorem isLeast_mul_apply_add_bregDiv_negEntropy (hw : w ∈ simplex α) (hpos : ∀ a, 0 < w a)
    (ℓ : α → ℝ) (η : ℝ) :
    IsLeast ((fun b ↦ η * (∑ a, ℓ a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) b +
        bregDiv negEntropy b w
          (∑ a, log (w a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ)) '' simplex α)
      (-log (∑ a, w a * exp (-(η * ℓ a)))) := by
  -- the objective is the negative of the Gibbs variational objective for `-(η • ℓ)`
  have hobj (b : α → ℝ) (hb : b ∈ simplex α) :
      η * (∑ a, ℓ a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) b +
          bregDiv negEntropy b w
            (∑ a, log (w a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) =
        -(∑ a, b a * -(η * ℓ a) - ∑ a, b a * log (b a / w a)) := by
    rw [mul_apply_add_bregDiv_negEntropy_eq_sum hw hpos ℓ η hb]
    simp only [mul_neg, sum_neg_distrib]
    ring
  obtain ⟨⟨q, hq, hq_eq⟩, h_le⟩ :=
    isGreatest_sum_mul_sub_sum_mul_log_div hw hpos fun a ↦ -(η * ℓ a)
  refine ⟨⟨q, hq, ?_⟩, ?_⟩
  · simp only at hq_eq ⊢
    rw [hobj q hq, hq_eq]
  · rintro _ ⟨b, hb, rfl⟩
    simp only
    rw [hobj b hb]
    exact neg_le_neg (h_le ⟨b, hb, rfl⟩)

/-- **Mirror descent with the negative entropy is multiplicative weights** [Ora, Section 6.6,
(6.12)]. From a point `w` with positive coordinates, the step of mirror descent on the simplex with
the negative entropy, learning rate `η` and loss `ℓ` is unique, and it is `softmax (log w - η ℓ)`,
the vector `a ↦ w a * exp (-(η * ℓ a))` normalized (`softmax_log_add_apply`). -/
theorem isMirrorDescentStep_negEntropy_iff [Nonempty α] (hpos : ∀ a, 0 < w a) :
    IsMirrorDescentStep (simplex α) negEntropy η (∑ a, ℓ a • ContinuousLinearMap.proj a) w
        (∑ a, log (w a) • ContinuousLinearMap.proj a) x ↔
      x = softmax (fun a ↦ log (w a) - η * ℓ a) := by
  have h_iff (y : α → ℝ) := isMirrorDescentStep_weightedNegEntropy_iff (c := 1) (η := η) (ℓ := ℓ)
    (x := y) (fun _ ↦ one_pos) hpos
  have h_exists := exists_isMirrorDescentStep_weightedNegEntropy (c := 1) (fun _ ↦ one_pos) hpos η ℓ
  simp only [weightedNegEntropy_one, weightedNegEntropyDeriv_one, Pi.one_apply, div_one]
    at h_iff h_exists
  -- a step `y` is `a ↦ w a * exp (-(η * ℓ a + m))`, so `log y` is `log w - η ℓ` up to a constant
  have h_eq {y : α → ℝ} (hy : IsMirrorDescentStep (simplex α) negEntropy η
      (∑ a, ℓ a • ContinuousLinearMap.proj a) w (∑ a, log (w a) • ContinuousLinearMap.proj a) y) :
      y = softmax (fun a ↦ log (w a) - η * ℓ a) := by
    obtain ⟨hy_mem, m, hm⟩ := (h_iff y).1 hy
    have hy_pos (a : α) : 0 < y a := hm a ▸ mul_pos (hpos a) (exp_pos _)
    have h_log (a : α) : log (y a) = log (w a) - η * ℓ a + -m := by
      rw [hm, log_mul (hpos a).ne' (exp_pos _).ne', log_exp]
      ring
    rw [← softmax_add_const _ (-m), ← funext h_log]
    funext a
    simpa [(mem_simplex_iff.1 hy_mem).2] using (softmax_log_add_apply hy_pos 0 a).symm
  refine ⟨h_eq, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := h_exists
  rwa [← h_eq hy]

/-- The multiplicative weights update `softmax (log w - η ℓ)` is a step of mirror descent with the
negative entropy on the simplex from a point `w` with positive coordinates. -/
theorem isMirrorDescentStep_negEntropy [Nonempty α] (hpos : ∀ a, 0 < w a)
    (ℓ : α → ℝ) (η : ℝ) :
    IsMirrorDescentStep (simplex α) negEntropy η (∑ a, ℓ a • ContinuousLinearMap.proj a) w
      (∑ a, log (w a) • ContinuousLinearMap.proj a) (softmax fun a ↦ log (w a) - η * ℓ a) :=
  (isMirrorDescentStep_negEntropy_iff hpos).2 rfl

/-- **The steps of mirror descent with the negative entropy stay in the interior of the simplex**:
from a point with positive coordinates, a step on the simplex has positive coordinates. -/
theorem IsMirrorDescentStep.pos_of_negEntropy (hpos : ∀ a, 0 < w a)
    (h : IsMirrorDescentStep (simplex α) negEntropy η (∑ a, ℓ a • ContinuousLinearMap.proj a) w
      (∑ a, log (w a) • ContinuousLinearMap.proj a) x) (a : α) : 0 < x a := by
  rw [← weightedNegEntropy_one, ← weightedNegEntropyDeriv_one] at h
  exact h.pos_of_weightedNegEntropy (fun _ ↦ one_pos) hpos a

/-- Adding a constant to every coordinate of the loss changes no step of mirror descent with the
negative entropy on the simplex, from a point with positive coordinates. -/
theorem isMirrorDescentStep_negEntropy_add_const_iff (hpos : ∀ a, 0 < w a) (c : ℝ) :
    IsMirrorDescentStep (simplex α) negEntropy η (∑ a, (ℓ a + c) • ContinuousLinearMap.proj a) w
        (∑ a, log (w a) • ContinuousLinearMap.proj a) x ↔
      IsMirrorDescentStep (simplex α) negEntropy η (∑ a, ℓ a • ContinuousLinearMap.proj a) w
        (∑ a, log (w a) • ContinuousLinearMap.proj a) x := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  rw [isMirrorDescentStep_negEntropy_iff (ℓ := fun a ↦ ℓ a + c) hpos,
    isMirrorDescentStep_negEntropy_iff hpos]
  have h : (fun a ↦ log (w a) - η * (ℓ a + c)) = fun a ↦ (log (w a) - η * ℓ a) + -(η * c) := by
    funext a
    ring
  rw [h, softmax_add_const]

/-- **Exponential weights are a trajectory of mirror descent with the negative entropy**: with a
constant learning rate `η`, the step of round `t` from `softmax (-(η • ∑ s < t, ℓ s))`, with the
loss `ℓ t`, is `softmax (-(η • ∑ s < t + 1, ℓ s))`. -/
theorem isMirrorDescentStep_negEntropy_softmax [Nonempty α] (ℓ : ℕ → α → ℝ) (η : ℝ) (t : ℕ) :
    IsMirrorDescentStep (simplex α) negEntropy η (∑ a, ℓ t a • ContinuousLinearMap.proj a)
      (softmax (-(η • ∑ s ∈ range t, ℓ s)))
      (∑ a, log (softmax (-(η • ∑ s ∈ range t, ℓ s)) a) • ContinuousLinearMap.proj a)
      (softmax (-(η • ∑ s ∈ range (t + 1), ℓ s))) := by
  rw [isMirrorDescentStep_negEntropy_iff (softmax_pos _)]
  simp_rw [sub_eq_add_neg, softmax_log_softmax_add]
  congr 1
  funext a
  simp only [sum_range_succ, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul]
  ring

/-- **The trajectory of mirror descent with the negative entropy from the uniform point**: a
sequence started at the uniform point whose terms, up to round `n`, are steps of mirror descent on
the simplex with the negative entropy, a constant learning rate `η` and the losses `ℓ t`, is the
sequence of exponential weights `b t = softmax (-(η • ∑ s < t, ℓ s))` for `t ≤ n`. -/
theorem eq_softmax_of_isMirrorDescentStep_negEntropy [Nonempty α] {ℓ : ℕ → α → ℝ}
    {b : ℕ → α → ℝ} {n : ℕ} (h0 : b 0 = fun _ ↦ (Fintype.card α : ℝ)⁻¹)
    (hstep : ∀ t < n, IsMirrorDescentStep (simplex α) negEntropy η
      (∑ a, ℓ t a • ContinuousLinearMap.proj a) (b t)
      (∑ a, log (b t a) • ContinuousLinearMap.proj a) (b (t + 1))) :
    ∀ t ≤ n, b t = softmax (-(η • ∑ s ∈ range t, ℓ s)) := by
  intro t ht
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    have h := hstep t (by omega)
    rw [ih (by omega)] at h
    have h' := isMirrorDescentStep_negEntropy_softmax ℓ η t
    rw [isMirrorDescentStep_negEntropy_iff (softmax_pos _)] at h h'
    rw [h, h']

end LMLExplore.OnlineLearning
