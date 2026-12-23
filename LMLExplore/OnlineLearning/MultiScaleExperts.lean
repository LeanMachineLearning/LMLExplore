/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.NegEntropy
public import LMLExplore.OnlineLearning.MirrorDescent.Learner
import LMLExplore.Analysis.SpecialFunctions.Log.Basic

/-!
# Multi-scale experts

In prediction with expert advice, the losses of the experts may have very different ranges: the
loss of expert `a` at each round lies in `[-c a, c a]`, for known scales `c a > 0`. Exponential
weights have a regret of the order of the largest scale, whatever the comparator. The **multi-scale
experts algorithm** [Ora, Section 6.9, Algorithm 6.4] has a regret against expert `a` of the order
of its own scale `c a`, up to a factor logarithmic in `(∑ b, c b) / min c`.

The algorithm is mirror descent on the simplex with the weighted negative entropy
`weightedNegEntropy c`, whose curvature in the coordinate `a` is proportional to `c a`, run on the
corrected losses `ℓ a + η * ℓ a ^ 2 / c a` instead of the losses `ℓ`. Its step multiplies the weight
of expert `a` by `exp (-((η * ℓ a + m) / c a))`, where the number `m` normalizes the weights. As the
scales differ, `m` has no closed form in general. For scales equal to `1`, the step is that of
exponentiated gradient (`LMLExplore.OnlineLearning.isMirrorDescentStep_negEntropy_iff`), for the
corrected losses.

With `v = η * ℓ a / c a ≤ 1 / 2`, the stability term of coordinate `a` for the corrected loss is
`c a * x a * (exp (-(v + v ^ 2)) - 1 + (v + v ^ 2)) ≤ c a * x a * v ^ 2`, since
`exp (-(v + v ^ 2)) ≤ 1 - v` there. The sum of these bounds, divided by `η`, is exactly what the
corrections add to the loss of the algorithm. So only the corrections of the comparator remain in
the regret bound, `η * ∑ a, u a * ℓ a ^ 2 / c a` per round, with no dependence on the plays.

## Main definitions

* `LMLExplore.OnlineLearning.multiScaleLoss c η ℓ`: the corrected losses.
* `LMLExplore.OnlineLearning.multiScalePrior c i`: the initial weights `c i / ∑ b, c b` for each
  expert, with the remaining mass on `i`, an expert of smallest scale.
* `LMLExplore.OnlineLearning.OnlineLearner.multiScaleExperts c η w`: the multi-scale experts
  learner, with initial weights `w`.

## Main statements

* `isMirrorDescentStep_weightedNegEntropy_iff`: the steps of mirror descent on the simplex with
  the weighted negative entropy, and `exists_isMirrorDescentStep_weightedNegEntropy`: they exist.
* `multiScaleExperts_regret_le`: the regret bound [Ora, Theorem 6.36], for sequences of plays.
* `bregDiv_weightedNegEntropy_multiScalePrior_le`: the divergence of any point `u` of the simplex
  from the prior is at most `(∑ a, u a * c a) * (1 + log ((∑ b, c b) / c i))`.
* `OnlineLearner.hasRegretBound_multiScaleExperts`: the regret bound of the learner.
* `OnlineLearner.regret_run_multiScaleExperts_le_sqrt`: with the prior and a learning rate tuned
  to the horizon `n`, the regret is at most `2 * (∑ a, u a * c a) * (√(n * M) + M)`, with
  `M = 1 + log ((∑ b, c b) / c i)`.

## Implementation notes

[Ora, Theorem 6.36] assumes `|ℓ a| ≤ c a` and `η ≤ 1 / 5`, and goes through a local-norm bound. The
exact value of the stability term only needs `η * ℓ a ≤ c a / 2`: large negative losses are allowed,
and `η ≤ 1 / 2` suffices when `|ℓ a| ≤ c a`. This also improves the constant of the second term of
the tuned bound of [Ora, Section 6.9] from `5` to `2`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset Real

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α] {c w x z ℓ : α → ℝ} {η m : ℝ}

/-! ### Mirror descent steps with the weighted negative entropy -/

section Step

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

/-- The derivative of the weighted negative entropy at `a ↦ w a * exp (-(v a / c a))` is its
derivative at `w` minus the linear form of coefficients `v`. -/
private lemma weightedNegEntropyDeriv_mul_exp (hc : ∀ a, c a ≠ 0) (hw : ∀ a, 0 < w a)
    (v : α → ℝ) :
    weightedNegEntropyDeriv c (fun a ↦ w a * exp (-(v a / c a))) =
      weightedNegEntropyDeriv c w - ∑ a, v a • ContinuousLinearMap.proj a := by
  have h_log (a : α) : c a * log (w a * exp (-(v a / c a))) = c a * log (w a) - v a := by
    rw [log_mul (hw a).ne' (exp_pos _).ne', log_exp, mul_add, mul_neg, mul_div_cancel₀ _ (hc a),
      sub_eq_add_neg]
  ext1 z
  simp only [weightedNegEntropyDeriv_apply, h_log, sub_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, sub_mul, sum_sub_distrib]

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
    exact weightedNegEntropyDeriv_mul_exp hc hw _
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

end Step

/-! ### The regret bound -/

/-- The **corrected losses** `ℓ a + η * ℓ a ^ 2 / c a` of the multi-scale experts algorithm
[Ora, Algorithm 6.4], for the losses `ℓ`, the scales `c` and the learning rate `η`. -/
noncomputable def multiScaleLoss (c : α → ℝ) (η : ℝ) (ℓ : α → ℝ) : α → ℝ :=
  fun a ↦ ℓ a + η * ℓ a ^ 2 / c a

omit [Fintype α] in
@[simp]
lemma multiScaleLoss_apply (c : α → ℝ) (η : ℝ) (ℓ : α → ℝ) (a : α) :
    multiScaleLoss c η ℓ a = ℓ a + η * ℓ a ^ 2 / c a := (rfl)

/-- **The stability term of the multi-scale experts algorithm.** Let `x` have positive coordinates,
let `c a > 0`, and let `η * ℓ a ≤ c a / 2`. The divergence of `x` from the unconstrained step
`a ↦ x a * exp (-(η * multiScaleLoss c η ℓ a / c a))` is at most
`η ^ 2 * ∑ a, x a * ℓ a ^ 2 / c a`. -/
theorem bregDiv_weightedNegEntropy_mul_exp_multiScaleLoss_le (hc : ∀ a, 0 < c a)
    (hx : ∀ a, 0 < x a) (hℓ : ∀ a, η * ℓ a ≤ c a / 2) :
    bregDiv (weightedNegEntropy c) x (fun a ↦ x a * exp (-(η * multiScaleLoss c η ℓ a / c a)))
        (weightedNegEntropyDeriv c fun a ↦ x a * exp (-(η * multiScaleLoss c η ℓ a / c a))) ≤
      η ^ 2 * ∑ a, x a * ℓ a ^ 2 / c a := by
  rw [bregDiv_weightedNegEntropy c fun a h ↦ absurd h (mul_pos (hx a) (exp_pos _)).ne', mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have hca := hc a
  -- in terms of `v = η * ℓ a / c a ≤ 1 / 2`, the exponent is `-(v + v ^ 2)`
  set v := η * ℓ a / c a with hv
  have hv2 : v ≤ 1 / 2 := (div_le_iff₀ hca).2 (by linarith [hℓ a])
  have h_arg : η * multiScaleLoss c η ℓ a / c a = v + v ^ 2 := by
    rw [multiScaleLoss_apply, hv]
    field_simp
  have h_exp : exp (-(v + v ^ 2)) ≤ 1 - v := by
    rw [← le_log_iff_exp_le (by linarith), sub_eq_add_neg]
    refine le_trans (le_of_eq ?_) (sub_sq_le_log_one_add (by linarith : -1 / 2 ≤ -v))
    ring
  have h_log : log (x a / (x a * exp (-(v + v ^ 2)))) = v + v ^ 2 := by
    rw [div_mul_cancel_left₀ (hx a).ne', ← exp_neg, neg_neg, log_exp]
  calc c a * (x a * log (x a / (x a * exp (-(η * multiScaleLoss c η ℓ a / c a)))) - x a +
        x a * exp (-(η * multiScaleLoss c η ℓ a / c a)))
    _ = c a * x a * (v + v ^ 2 - 1 + exp (-(v + v ^ 2))) := by
      rw [h_arg, h_log]
      ring
    _ ≤ c a * x a * v ^ 2 := by
      have := (mul_pos hca (hx a)).le
      gcongr
      linarith
    _ = η ^ 2 * (x a * ℓ a ^ 2 / c a) := by
      rw [hv]
      field_simp

/-- **Regret of the multi-scale experts algorithm** [Ora, Theorem 6.36]. Let `c a > 0` and
`η > 0`, and let the losses satisfy `η * ℓ t a ≤ c a / 2` for `t < n`; this holds for
`|ℓ t a| ≤ c a` and `η ≤ 1 / 2`. Let `x 0` be a point of the simplex with positive coordinates, and
let each `x (t + 1)`, for `t < n`, be a step from `x t` of mirror descent on the simplex with the
potential `weightedNegEntropy c`, the learning rate `η` and the corrected losses
`ℓ t a + η * ℓ t a ^ 2 / c a`. Then for every `u` in the simplex,
`∑ t < n, (⟨x t, ℓ t⟩ - ⟨u, ℓ t⟩) ≤ D(u, x 0) / η + η * ∑ t < n, ∑ a, u a * ℓ t a ^ 2 / c a`,
where `D` is the Bregman divergence of the potential. -/
theorem multiScaleExperts_regret_le (hc : ∀ a, 0 < c a) (hη : 0 < η) {ℓ x : ℕ → α → ℝ} {n : ℕ}
    (hℓ : ∀ t < n, ∀ a, η * ℓ t a ≤ c a / 2) (hx0 : x 0 ∈ simplex α) (hx0_pos : ∀ a, 0 < x 0 a)
    (hx : ∀ t < n, IsMirrorDescentStep (simplex α) (weightedNegEntropy c) η
      (∑ a, multiScaleLoss c η (ℓ t) a • ContinuousLinearMap.proj a) (x t)
      (weightedNegEntropyDeriv c (x t)) (x (t + 1)))
    {u : α → ℝ} (hu : u ∈ simplex α) :
    ∑ t ∈ range n, (∑ a, x t a * ℓ t a - ∑ a, u a * ℓ t a) ≤
      bregDiv (weightedNegEntropy c) u (x 0) (weightedNegEntropyDeriv c (x 0)) / η +
        η * ∑ t ∈ range n, ∑ a, u a * ℓ t a ^ 2 / c a := by
  have h_pos : ∀ t ≤ n, ∀ a, 0 < x t a := by
    intro t ht
    induction t with
    | zero => exact hx0_pos
    | succ t ih => exact (hx t ht).pos_of_weightedNegEntropy hc (ih (by omega))
  -- Step 1: the regret bound of mirror descent through the unconstrained steps `b (t + 1)`.
  let b (s : ℕ) (a : α) : ℝ :=
    x (s - 1) a * exp (-(η * multiScaleLoss c η (ℓ (s - 1)) a / c a))
  have hb (t : ℕ) (ht : t < n) (a : α) : 0 < b (t + 1) a := mul_pos (h_pos t ht.le a) (exp_pos _)
  have h_md := mirrorDescent_regret_le_bregDiv_add_sum_bregDiv
    (convexOn_weightedNegEntropy fun a ↦ (hc a).le) simplex_subset_nonneg (convex_simplex α) hη
    _ x (fun t ↦ weightedNegEntropyDeriv c (x t)) hx0 hx
    (fun t ht ↦ (hasFDerivAt_weightedNegEntropy c fun a ↦ (h_pos t ht a).ne').hasFDerivWithinAt) b
    (fun t ↦ weightedNegEntropyDeriv c (b (t + 1)))
    (fun t ht ↦ by
      simp only [b, Nat.add_sub_cancel, smul_sum, smul_smul]
      exact weightedNegEntropyDeriv_mul_exp (fun a ↦ (hc a).ne') (h_pos t ht.le) _)
    (fun t ht a ↦ (hb t ht a).le)
    (fun t ht ↦ (hasFDerivAt_weightedNegEntropy c fun a ↦ (hb t ht a).ne').hasFDerivWithinAt) hu
  -- Step 2: the stability terms are at most the corrections paid by the algorithm.
  have h_stab : (∑ t ∈ range n, bregDiv (weightedNegEntropy c) (x t) (b (t + 1))
      (weightedNegEntropyDeriv c (b (t + 1)))) / η ≤
        η * ∑ t ∈ range n, ∑ a, x t a * ℓ t a ^ 2 / c a := by
    rw [div_le_iff₀ hη, mul_right_comm, ← sq, mul_sum]
    exact sum_le_sum fun t ht ↦ bregDiv_weightedNegEntropy_mul_exp_multiScaleLoss_le hc
      (h_pos t (mem_range.1 ht).le) (hℓ t (mem_range.1 ht))
  -- Step 3: the corrections of the algorithm cancel.
  have h_split (t : ℕ) :
      (∑ a, multiScaleLoss c η (ℓ t) a • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) (x t - u) =
        (∑ a, x t a * ℓ t a - ∑ a, u a * ℓ t a) +
          (η * ∑ a, x t a * ℓ t a ^ 2 / c a - η * ∑ a, u a * ℓ t a ^ 2 / c a) := by
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul,
      multiScaleLoss_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  simp only [h_split, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div] at h_md ⊢
  linarith

/-! ### The initial weights -/

section Prior

variable {i : α}

/-- If `i` has the smallest scale, the mass `1 - k * (c i / ∑ b, c b)` that remains when each of the
`k` experts gets the weight `c i / ∑ b, c b` is nonnegative. -/
private lemma card_mul_div_sum_le_one (hc : ∀ a, 0 < c a) (hi : ∀ a, c i ≤ c a) :
    Fintype.card α * (c i / ∑ b, c b) ≤ 1 := by
  rw [← mul_div_assoc, div_le_one (sum_pos (fun a _ ↦ hc a) ⟨i, mem_univ i⟩)]
  simpa using card_nsmul_le_sum univ c (c i) fun a _ ↦ hi a

variable [DecidableEq α]

/-- The **initial weights of the multi-scale experts algorithm** [Ora, Section 6.9]: each expert has
weight `c i / ∑ b, c b`, and the remaining mass is added to the expert `i`, intended to be one of
smallest scale. -/
noncomputable def multiScalePrior (c : α → ℝ) (i : α) : α → ℝ :=
  fun a ↦ c i / ∑ b, c b + if a = i then 1 - Fintype.card α * (c i / ∑ b, c b) else 0

lemma multiScalePrior_apply (c : α → ℝ) (i a : α) :
    multiScalePrior c i a =
      c i / ∑ b, c b + if a = i then 1 - Fintype.card α * (c i / ∑ b, c b) else 0 := (rfl)

lemma multiScalePrior_of_ne {a : α} (h : a ≠ i) (c : α → ℝ) :
    multiScalePrior c i a = c i / ∑ b, c b := by
  simp [multiScalePrior_apply, h]

@[simp]
lemma multiScalePrior_self (c : α → ℝ) (i : α) :
    multiScalePrior c i i = 1 - (Fintype.card α - 1) * (c i / ∑ b, c b) := by
  simp only [multiScalePrior_apply, ite_true]
  ring

/-- If `i` has the smallest scale, each initial weight is at least `c i / ∑ b, c b`. -/
lemma div_sum_le_multiScalePrior (hc : ∀ a, 0 < c a) (hi : ∀ a, c i ≤ c a) (a : α) :
    c i / ∑ b, c b ≤ multiScalePrior c i a := by
  rw [multiScalePrior_apply, le_add_iff_nonneg_right]
  split_ifs
  · exact sub_nonneg.2 (card_mul_div_sum_le_one hc hi)
  · exact le_rfl

/-- If `i` has the smallest scale, the initial weights are positive. -/
lemma multiScalePrior_pos (hc : ∀ a, 0 < c a) (hi : ∀ a, c i ≤ c a) (a : α) :
    0 < multiScalePrior c i a :=
  (div_pos (hc i) (sum_pos (fun a _ ↦ hc a) ⟨i, mem_univ i⟩)).trans_le
    (div_sum_le_multiScalePrior hc hi a)

/-- If `i` has the smallest scale, the initial weights are a point of the simplex. -/
lemma multiScalePrior_mem_simplex (hc : ∀ a, 0 < c a) (hi : ∀ a, c i ≤ c a) :
    multiScalePrior c i ∈ simplex α := by
  refine mem_simplex_iff.2 ⟨fun a ↦ (multiScalePrior_pos hc hi a).le, ?_⟩
  simp [multiScalePrior_apply, sum_add_distrib]

/-- **The divergence from the initial weights** [Ora, Section 6.9]. Let `c a > 0` and let `i` have
the smallest scale. For every `u` in the simplex, the Bregman divergence of `weightedNegEntropy c`
from `multiScalePrior c i` to `u` is at most
`(∑ a, u a * c a) * (1 + log ((∑ b, c b) / c i))`: against the expert `a`, it is of the order of
`c a`. -/
theorem bregDiv_weightedNegEntropy_multiScalePrior_le (hc : ∀ a, 0 < c a) (hi : ∀ a, c i ≤ c a)
    {u : α → ℝ} (hu : u ∈ simplex α) :
    bregDiv (weightedNegEntropy c) u (multiScalePrior c i)
        (weightedNegEntropyDeriv c (multiScalePrior c i)) ≤
      (∑ a, u a * c a) * (1 + log ((∑ b, c b) / c i)) := by
  have hu0 := (mem_simplex_iff.1 hu).1
  have hS : 0 < ∑ b, c b := sum_pos (fun a _ ↦ hc a) ⟨i, mem_univ i⟩
  have hp := multiScalePrior_pos hc hi
  rw [bregDiv_weightedNegEntropy c fun a h ↦ absurd h (hp a).ne']
  -- the relative entropy terms, as `u a ≤ 1` and the weights are at least `c i / ∑ b, c b`
  have h_log (a : α) : u a * log (u a / multiScalePrior c i a) ≤
      u a * log ((∑ b, c b) / c i) := by
    rcases (hu0 a).eq_or_lt with h0 | h0
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left (log_le_log (div_pos h0 (hp a)) ?_) h0.le
    calc u a / multiScalePrior c i a
      _ ≤ 1 / (c i / ∑ b, c b) := div_le_div₀ zero_le_one ((simplex_subset_Icc hu).2 a)
        (div_pos (hc i) hS) (div_sum_le_multiScalePrior hc hi a)
      _ = (∑ b, c b) / c i := one_div_div _ _
  -- the mean scale of the initial weights is at most `2 * c i`, hence at most twice that of `u`
  have h_prior : ∑ a, c a * multiScalePrior c i a ≤ 2 * c i := by
    have h_eq : ∑ a, c a * multiScalePrior c i a =
        c i + c i * (1 - Fintype.card α * (c i / ∑ b, c b)) := by
      simp [multiScalePrior_apply, mul_add, sum_add_distrib, ← sum_mul, mul_div_cancel₀ _ hS.ne']
    have : 0 ≤ c i * (Fintype.card α * (c i / ∑ b, c b)) := by
      have := hc i
      positivity
    linarith
  have h_ci : c i ≤ ∑ a, u a * c a := le_dotProduct_of_mem_simplex hu hi
  calc ∑ a, c a * (u a * log (u a / multiScalePrior c i a) - u a + multiScalePrior c i a)
    _ ≤ ∑ a, c a * (u a * log ((∑ b, c b) / c i) - u a + multiScalePrior c i a) := by
      refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hc a).le
      linarith [h_log a]
    _ = (∑ a, u a * c a) * (log ((∑ b, c b) / c i) - 1) + ∑ a, c a * multiScalePrior c i a := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    _ ≤ (∑ a, u a * c a) * (1 + log ((∑ b, c b) / c i)) := by linarith

end Prior

/-! ### The learner -/

namespace OnlineLearner

variable {C : Type*}

/-- The **multi-scale experts learner** [Ora, Algorithm 6.4] with scales `c`, learning rate `η` and
initial weights `w`. Its feedback at each round is the vector `ℓ` of the losses of the experts, and
its next play is the chosen step (`mirrorDescentStep`) of mirror descent on the simplex from its
play `x`, with the potential `weightedNegEntropy c`, for the corrected losses
`multiScaleLoss c η ℓ`. It ignores the contexts. -/
noncomputable def multiScaleExperts (c : α → ℝ) (η : ℝ) (w : α → ℝ) :
    OnlineLearner C (α → ℝ) (α → ℝ) :=
  ofUpdate w fun _ ℓ x ↦ mirrorDescentStep (simplex α) (weightedNegEntropy c) η
    (∑ a, multiScaleLoss c η ℓ a • ContinuousLinearMap.proj a) x (weightedNegEntropyDeriv c x)

/-- The first play of the multi-scale experts learner is its vector of initial weights. -/
@[simp]
lemma run_multiScaleExperts_zero (ctx : ℕ → C) (ℓ : ℕ → α → ℝ) :
    (multiScaleExperts c η w).run ctx ℓ 0 = w :=
  run_ofUpdate_zero ctx ℓ

/-- The play of round `t + 1` of the multi-scale experts learner is the chosen mirror descent step
from its play of round `t`, for the corrected losses of round `t`. -/
@[simp]
lemma run_multiScaleExperts_succ (ctx : ℕ → C) (ℓ : ℕ → α → ℝ) (t : ℕ) :
    (multiScaleExperts c η w).run ctx ℓ (t + 1) =
      mirrorDescentStep (simplex α) (weightedNegEntropy c) η
        (∑ a, multiScaleLoss c η (ℓ t) a • ContinuousLinearMap.proj a)
        ((multiScaleExperts c η w).run ctx ℓ t)
        (weightedNegEntropyDeriv c ((multiScaleExperts c η w).run ctx ℓ t)) :=
  run_ofUpdate_succ ctx ℓ t

/-- The plays of the multi-scale experts learner lie in the simplex, if its initial weights do. -/
lemma run_multiScaleExperts_mem (hw : w ∈ simplex α) (ctx : ℕ → C) (ℓ : ℕ → α → ℝ) (t : ℕ) :
    (multiScaleExperts c η w).run ctx ℓ t ∈ simplex α :=
  run_ofUpdate_mem hw (fun _ _ _ ↦ mirrorDescentStep_mem) ctx ℓ t

/-- With positive scales and initial weights, the plays of the multi-scale experts learner have
positive coordinates. -/
lemma run_multiScaleExperts_pos (hc : ∀ a, 0 < c a) (hw : ∀ a, 0 < w a) (ctx : ℕ → C)
    (ℓ : ℕ → α → ℝ) (t : ℕ) (a : α) : 0 < (multiScaleExperts c η w).run ctx ℓ t a := by
  have : Nonempty α := ⟨a⟩
  induction t generalizing a with
  | zero => simpa using hw a
  | succ t ih =>
    rw [run_multiScaleExperts_succ]
    exact (isMirrorDescentStep_mirrorDescentStep
      (exists_isMirrorDescentStep_weightedNegEntropy hc ih η _)).pos_of_weightedNegEntropy hc ih a

/-- **The multi-scale experts learner plays mirror descent.** With positive scales and initial
weights, each play of the learner is a mirror descent step on the simplex from the previous one,
with the potential `weightedNegEntropy c`, for the corrected losses. -/
theorem isMirrorDescentStep_run_multiScaleExperts [Nonempty α] (hc : ∀ a, 0 < c a)
    (hw : ∀ a, 0 < w a) (ctx : ℕ → C) (ℓ : ℕ → α → ℝ) (t : ℕ) :
    IsMirrorDescentStep (simplex α) (weightedNegEntropy c) η
      (∑ a, multiScaleLoss c η (ℓ t) a • ContinuousLinearMap.proj a)
      ((multiScaleExperts c η w).run ctx ℓ t)
      (weightedNegEntropyDeriv c ((multiScaleExperts c η w).run ctx ℓ t))
      ((multiScaleExperts c η w).run ctx ℓ (t + 1)) := by
  rw [run_multiScaleExperts_succ]
  exact isMirrorDescentStep_mirrorDescentStep (exists_isMirrorDescentStep_weightedNegEntropy hc
    (run_multiScaleExperts_pos hc hw ctx ℓ t) η _)

/-- **Regret guarantee of the multi-scale experts learner** [Ora, Theorem 6.36]. Let `c a > 0` and
`η > 0`, and let the initial weights `w` be a point of the simplex with positive coordinates. For
every sequence of losses with `η * ℓ t a ≤ c a / 2`, which holds for `|ℓ t a| ≤ c a` and
`η ≤ 1 / 2`, every horizon `n` and every `u` in the simplex, the regret of the learner is at most
`D(u, w) / η + η * ∑ t < n, ∑ a, u a * ℓ t a ^ 2 / c a`, where `D` is the Bregman divergence of
`weightedNegEntropy c`. -/
theorem hasRegretBound_multiScaleExperts (hc : ∀ a, 0 < c a) (hη : 0 < η) (hw : w ∈ simplex α)
    (hw_pos : ∀ a, 0 < w a) :
    (multiScaleExperts (C := C) c η w).HasRegretBound (fun ℓ x ↦ ∑ a, x a * ℓ a)
      (fun _ ℓ ↦ ∀ a, η * ℓ a ≤ c a / 2) (simplex α)
      (fun n _ ℓ u ↦ bregDiv (weightedNegEntropy c) u w (weightedNegEntropyDeriv c w) / η +
        η * ∑ t ∈ range n, ∑ a, u a * ℓ t a ^ 2 / c a) := by
  refine hasRegretBound_iff.mpr fun ctx ℓ n hℓ u hu ↦ ?_
  have := nonempty_of_mem_simplex hw
  have h := multiScaleExperts_regret_le hc hη hℓ (run_multiScaleExperts_mem hw ctx ℓ 0)
    (run_multiScaleExperts_pos hc hw_pos ctx ℓ 0)
    (fun t _ ↦ isMirrorDescentStep_run_multiScaleExperts hc hw_pos ctx ℓ t) hu
  simpa only [run_multiScaleExperts_zero, regret_def] using h

/-- For losses `|ℓ a| ≤ c a` and nonnegative weights `u`, the second-order term
`∑ a, u a * ℓ a ^ 2 / c a` of the regret bound is at most the mean scale `∑ a, u a * c a`. -/
private lemma sum_mul_sq_div_le_sum_mul {u : α → ℝ} (hc : ∀ a, 0 < c a) (hu : ∀ a, 0 ≤ u a)
    (hℓ : ∀ a, |ℓ a| ≤ c a) : ∑ a, u a * ℓ a ^ 2 / c a ≤ ∑ a, u a * c a := by
  refine sum_le_sum fun a _ ↦ (div_le_iff₀ (hc a)).2 ?_
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.2 ((hℓ a).trans (le_abs_self _))) (hu a)

/-- The learning rate `η = 1 / (2 + √(x / M))`, which is at most `1 / 2`, balances the two terms of
`M / η + η * x`. -/
private lemma div_add_mul_le_two_mul_sqrt_add {M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    M / (1 / (2 + √(x / M))) + 1 / (2 + √(x / M)) * x ≤ 2 * (√(x * M) + M) := by
  set s := √(x / M)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs : x = s ^ 2 * M := by rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hM.ne']
  have hsM : √(x * M) = s * M := by
    rw [hs, show s ^ 2 * M * M = (s * M) ^ 2 by ring, sqrt_sq (by positivity)]
  have h : 1 / (2 + s) * x ≤ s * M := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), hs]
    nlinarith [mul_nonneg hs0 hM.le]
  rw [hsM, div_div_eq_mul_div, div_one]
  linarith

/-- **Regret of the multi-scale experts learner for a known horizon** [Ora, Section 6.9]. Let
`c a > 0`, let `i` have the smallest scale, and let `M = 1 + log ((∑ b, c b) / c i)`. With the
initial weights `multiScalePrior c i` and the learning rate `1 / (2 + √(n / M))`, for every sequence
of losses with `|ℓ t a| ≤ c a` for `t < n` and every `u` in the simplex, the regret after `n` rounds
is at most `2 * (∑ a, u a * c a) * (√(n * M) + M)`. Against the expert `a`, this is
`2 * c a * (√(n * M) + M)`: the largest scale only enters through the logarithm in `M`. -/
theorem regret_run_multiScaleExperts_le_sqrt [DecidableEq α] {i : α} (hc : ∀ a, 0 < c a)
    (hi : ∀ a, c i ≤ c a) {n : ℕ} (ctx : ℕ → C) {ℓ : ℕ → α → ℝ}
    (hℓ : ∀ t < n, ∀ a, |ℓ t a| ≤ c a) {u : α → ℝ} (hu : u ∈ simplex α) :
    regret (fun t x ↦ ∑ a, x a * ℓ t a)
      ((multiScaleExperts c (1 / (2 + √(n / (1 + log ((∑ b, c b) / c i)))))
        (multiScalePrior c i)).run ctx ℓ) u n ≤
      2 * (∑ a, u a * c a) *
        (√(n * (1 + log ((∑ b, c b) / c i))) + (1 + log ((∑ b, c b) / c i))) := by
  set M := 1 + log ((∑ b, c b) / c i)
  have hM : 0 < M := by
    have : 0 ≤ log ((∑ b, c b) / c i) := log_nonneg <| (one_le_div (hc i)).2 <|
      single_le_sum (fun a _ ↦ (hc a).le) (mem_univ i)
    positivity
  set U := ∑ a, u a * c a
  have hU : 0 ≤ U := (sum_mul_pos_of_mem_simplex hu hc).le
  set η := 1 / (2 + √(n / M))
  have hη : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_add_of_nonneg_right (sqrt_nonneg _))
  have hℓ' : ∀ t < n, ∀ a, η * ℓ t a ≤ c a / 2 := fun t ht a ↦ by
    calc η * ℓ t a ≤ η * c a := by
          gcongr
          exact le_of_abs_le (hℓ t ht a)
      _ ≤ 1 / 2 * c a := by
          gcongr
          exact (hc a).le
      _ = c a / 2 := by ring
  -- the losses of the comparator contribute at most `U` per round
  have h_sum : ∑ t ∈ range n, ∑ a, u a * ℓ t a ^ 2 / c a ≤ n * U := by
    simpa using sum_le_card_nsmul _ _ _ fun t ht ↦
      sum_mul_sq_div_le_sum_mul hc (mem_simplex_iff.1 hu).1 (hℓ t (mem_range.1 ht))
  calc regret (fun t x ↦ ∑ a, x a * ℓ t a)
        ((multiScaleExperts c η (multiScalePrior c i)).run ctx ℓ) u n
    _ ≤ bregDiv (weightedNegEntropy c) u (multiScalePrior c i)
          (weightedNegEntropyDeriv c (multiScalePrior c i)) / η +
        η * ∑ t ∈ range n, ∑ a, u a * ℓ t a ^ 2 / c a :=
      (hasRegretBound_multiScaleExperts hc hη (multiScalePrior_mem_simplex hc hi)
        (multiScalePrior_pos hc hi)).regret_le hℓ' hu
    _ ≤ U * M / η + η * (n * U) := by
      gcongr
      exact bregDiv_weightedNegEntropy_multiScalePrior_le hc hi hu
    _ = U * (M / η + η * n) := by ring
    _ ≤ U * (2 * (√(n * M) + M)) := by
      gcongr
      exact div_add_mul_le_two_mul_sqrt_add hM n.cast_nonneg
    _ = 2 * U * (√(n * M) + M) := by ring

end OnlineLearner

end LMLExplore.OnlineLearning
