/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ShiftedMaximum
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
import LMLExplore.Probability.Distributions.Gaussian.Maximum
import LMLExplore.Probability.Moments.Covariance.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The noise of the rivals of an arm, and the mean of its maximum

Fix an arm `a` among finitely many, and proportions `w`. The other arms are the *rivals* of `a`. The
*share* of the rival `j` is `ϱ_j = w_j / (w_a + w_j)`. For a vector `G` of independent standard
Gaussian variables, indexed by the arms, the *noise of the rival* `j` is the variable
`Y_j = √ϱ_j G_a + √(1 - ϱ_j) G_j`. This file studies two constants of the Gaussian vector `Y`, which
depend only on the proportions and on the arm:

* the mean `κ` of the maximum `max_{j ≠ a} Y_j`;
* the lower constant `κ₀ = ∫ (𝟙{0 < u} - F u) du`, where `F u` is the supremum of the probabilities
  `P(∀ j ≠ a, Y_j ≤ u + x_j)` over the shifts `x` with `∑_{j ≠ a} q_j x_j = 0`, for the weights
  `q_j = w_j (w_a + w_j) / w_a`.

In [EVR26, Note 67, Theorem 2], for Gaussian arms of variance one, `w` is the vector of the optimal
proportions, `a` is the best arm, and the two constants are those of the terms of order
`√(log (1/δ))` in lower bounds for sampling rules that do not depend on the observations. Here `w`
is arbitrary, and each statement has the sign conditions that it needs.

## Main definitions

* `LMLExplore.Identification.rivalShare w a j`: the share `ϱ_j`.
* `LMLExplore.Identification.rivalNoise w a j g`: the value of `Y_j` when `G = g`.
* `LMLExplore.Identification.rivalDualWeight w a j`: the weight `q_j`.
* `LMLExplore.Identification.expectedMaxRivalNoise w a`: the constant `κ`.
* `LMLExplore.Identification.lowerExpectedMaxRivalNoise w a`: the constant `κ₀`.

## Main statements

* `LMLExplore.Identification.abs_rivalShare_sub_rivalShare_le`: the shares of a rival in two vectors
  are close if the coordinates of the two vectors are.
* `LMLExplore.Identification.hasGaussianLaw_rivalNoise`,
  `LMLExplore.Identification.integral_rivalNoise`, `LMLExplore.Identification.variance_rivalNoise`
  and `LMLExplore.Identification.covariance_rivalNoise`: the vector `Y` is Gaussian and centered
  and, for nonnegative proportions, its coordinates have variance one and the covariance of `Y_i`
  and `Y_j` is `√(ϱ_i ϱ_j)` for two distinct rivals.
* `LMLExplore.Identification.measureReal_forall_rivalNoise_le`: the probability that the noises are
  at most given thresholds is the same if the sign of `G_a` is changed.
* `LMLExplore.Identification.expectedMaxRivalNoise_eq_zero`: `κ = 0` for at most two arms.
* `LMLExplore.Identification.expectedMaxRivalNoise_pos`: `0 < κ` for at least three arms, if the
  proportions are nonnegative and `0 < w a`.
* `LMLExplore.Identification.expectedMaxRivalNoise_of_card_eq_three`: for three arms and nonnegative
  proportions, `κ = √((1 - √(ϱ_i ϱ_j)) / π)`, where `i` and `j` are the two rivals of `a`.
* `LMLExplore.Identification.lowerExpectedMaxRivalNoise_pos`: `0 < κ₀` for at least three arms and
  positive proportions.
* `LMLExplore.Identification.lowerExpectedMaxRivalNoise_le`: `κ₀ ≤ κ` for at least two arms and
  positive proportions.

## Implementation notes

The constant `κ₀` is `ProbabilityTheory.lowerExpectedMax` for the vector `Y` and the weights `q`.
The condition `∑_{j ≠ a} q_j x_j = 0` does not change when `q` is multiplied by a nonzero constant,
so no statement needs the sum of the weights to be one.

Adapted from the files `Basic.lean`, `MaxNoise.lean`, `Constants.lean` and `AltChart.lean` of
`EValuesResearch/Results/SecondOrderIdentification/` in `RemyDegenne/evalues_research` at commit
`6db2ef6`. The change of the sign of `G_a` is a step of a proof of `GaussianCounts.lean` in the same
directory, at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*, Sections 1 and 3.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LMLExplore.Identification

variable {α : Type*} {w : α → ℝ} {a i j : α}

/-! ### The shares and the weights of the rivals -/

/-- The share `w j / (w a + w j)` of the rival `j` of the arm `a` in the proportions `w`. -/
noncomputable def rivalShare (w : α → ℝ) (a j : α) : ℝ := w j / (w a + w j)

lemma rivalShare_def (w : α → ℝ) (a j : α) : rivalShare w a j = w j / (w a + w j) := (rfl)

lemma rivalShare_nonneg (ha : 0 ≤ w a) (hj : 0 ≤ w j) : 0 ≤ rivalShare w a j :=
  div_nonneg hj (add_nonneg ha hj)

lemma rivalShare_le_one (ha : 0 ≤ w a) (hj : 0 ≤ w j) : rivalShare w a j ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_left ha) (add_nonneg ha hj)

lemma rivalShare_lt_one (ha : 0 < w a) (hj : 0 ≤ w j) : rivalShare w a j < 1 :=
  (div_lt_one (add_pos_of_pos_of_nonneg ha hj)).2 (lt_add_of_pos_left _ ha)

/-- Let `w a + w j > 0`, and let `n` be a vector with `n a, n j ≥ 0` whose coordinates `a` and `j`
differ from those of `w` by at most `R`. Then the shares of `j` in `n` and in `w` differ by at most
`R / (w a + w j)`. -/
lemma abs_rivalShare_sub_rivalShare_le {n : α → ℝ} {R : ℝ} (hw : 0 < w a + w j) (ha : 0 ≤ n a)
    (hj : 0 ≤ n j) (haR : |n a - w a| ≤ R) (hjR : |n j - w j| ≤ R) :
    |rivalShare n a j - rivalShare w a j| ≤ R / (w a + w j) := by
  have hρ := rivalShare_nonneg ha hj
  have hρ' := sub_nonneg.2 (rivalShare_le_one ha hj)
  -- the difference is an average of `n j - w j` and `w a - n a`, divided by `w a + w j`
  have h_eq : rivalShare n a j - rivalShare w a j = ((1 - rivalShare n a j) * (n j - w j) +
      rivalShare n a j * (w a - n a)) / (w a + w j) := by
    have h_mul : rivalShare n a j * (n a + n j) = n j := by
      rcases (add_nonneg ha hj).eq_or_lt' with h0 | h_pos
      · rw [h0, mul_zero]
        linarith
      · rw [rivalShare_def, div_mul_cancel₀ _ h_pos.ne']
    rw [rivalShare_def w, eq_div_iff hw.ne', sub_mul, div_mul_cancel₀ _ hw.ne']
    linear_combination h_mul
  rw [h_eq, abs_div, abs_of_pos hw]
  gcongr
  rw [abs_le] at haR hjR ⊢
  constructor <;> nlinarith

/-- The weight `w j * (w a + w j) / w a` of the rival `j` of the arm `a` in the proportions `w`:
the weight `q_j` of [EVR26, Note 67, Section 1], written as a function of the proportions. -/
noncomputable def rivalDualWeight (w : α → ℝ) (a j : α) : ℝ := w j * (w a + w j) / w a

lemma rivalDualWeight_def (w : α → ℝ) (a j : α) :
    rivalDualWeight w a j = w j * (w a + w j) / w a := (rfl)

lemma rivalDualWeight_pos (ha : 0 < w a) (hj : 0 < w j) : 0 < rivalDualWeight w a j :=
  div_pos (mul_pos hj (add_pos ha hj)) ha

/-! ### The noise of the rivals -/

/-- The noise `√ϱ_j g_a + √(1 - ϱ_j) g_j` of the rival `j` of the arm `a`, with the share
`ϱ_j = rivalShare w a j`, as a function of the vector `g` [EVR26, Note 67, (1.5)]. Its law is
considered when the coordinates of `g` are independent standard Gaussian variables. -/
noncomputable def rivalNoise (w : α → ℝ) (a j : α) (g : α → ℝ) : ℝ :=
  √(rivalShare w a j) * g a + √(1 - rivalShare w a j) * g j

lemma rivalNoise_def (w : α → ℝ) (a j : α) (g : α → ℝ) :
    rivalNoise w a j g = √(rivalShare w a j) * g a + √(1 - rivalShare w a j) * g j := (rfl)

@[fun_prop]
lemma continuous_rivalNoise (w : α → ℝ) (a j : α) : Continuous (rivalNoise w a j) := by
  unfold rivalNoise
  fun_prop

/-- If the shares of the rivals are less than one, the noises of the rivals take all the values,
jointly. -/
lemma surjective_rivalNoise (hw : ∀ j ≠ a, rivalShare w a j < 1) :
    Function.Surjective fun g (j : {j // j ≠ a}) ↦ rivalNoise w a j g := by
  classical
  refine fun y ↦ ⟨fun j ↦ if hj : j ≠ a then y ⟨j, hj⟩ / √(1 - rivalShare w a j) else 0, ?_⟩
  ext ⟨j, hj⟩
  have h : √(1 - rivalShare w a j) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 (hw j hj))).ne'
  simp [rivalNoise, hj, mul_div_cancel₀, h]

variable [Fintype α]

/-- For independent standard Gaussian variables, the vector of the noises is Gaussian. -/
lemma hasGaussianLaw_rivalNoise (w : α → ℝ) (a : α) :
    HasGaussianLaw (fun g j ↦ rivalNoise w a j g) (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  have h : HasGaussianLaw (fun g : α → ℝ ↦ g) (Measure.pi fun _ : α ↦ gaussianReal 0 1) :=
    IsGaussian.hasGaussianLaw_id
  exact h.map_fun (ContinuousLinearMap.pi fun j ↦
    √(rivalShare w a j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a +
      √(1 - rivalShare w a j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) j)

/-- For independent standard Gaussian variables, the noise of a rival is integrable. -/
lemma integrable_rivalNoise (w : α → ℝ) (a j : α) :
    Integrable (rivalNoise w a j) (Measure.pi fun _ : α ↦ gaussianReal 0 1) :=
  ((hasGaussianLaw_rivalNoise w a).eval j).integrable

/-- For independent standard Gaussian variables, the noise of a rival has mean zero. -/
@[simp]
lemma integral_rivalNoise (w : α → ℝ) (a j : α) :
    ∫ g, rivalNoise w a j g ∂Measure.pi (fun _ : α ↦ gaussianReal 0 1) = 0 := by
  have h (c : α) : Integrable (fun g : α → ℝ ↦ g c) (Measure.pi fun _ : α ↦ gaussianReal 0 1) :=
    integrable_eval ((memLp_id_gaussianReal 1).integrable le_rfl)
  simp only [rivalNoise]
  rw [integral_add ((h a).const_mul _) ((h j).const_mul _), integral_const_mul, integral_const_mul]
  simp [integral_eval]

/-- For independent standard Gaussian variables, the covariance of the noises of two rivals, which
may be equal, in terms of the coefficients of the noises. -/
private lemma covariance_rivalNoise_eq_add_ite [DecidableEq α] (w : α → ℝ) (hi : i ≠ a)
    (hj : j ≠ a) :
    cov[rivalNoise w a i, rivalNoise w a j; Measure.pi fun _ : α ↦ gaussianReal 0 1] =
      √(rivalShare w a i) * √(rivalShare w a j) +
        if i = j then √(1 - rivalShare w a i) * √(1 - rivalShare w a j) else 0 := by
  have hL (k : α) : MemLp (fun g : α → ℝ ↦ g k) 2 (Measure.pi fun _ : α ↦ gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ k)
  have hcov (k l : α) := covariance_pi (fun _ : α ↦ memLp_id_gaussianReal (μ := 0) (v := 1) 2) k l
  simp only [id_eq, variance_id_gaussianReal, NNReal.coe_one] at hcov
  have hY (k : α) : rivalNoise w a k =
      (fun g ↦ √(rivalShare w a k) * g a) + fun g ↦ √(1 - rivalShare w a k) * g k :=
    funext (rivalNoise_def w a k)
  have hL' (c : ℝ) (k : α) := (hL k).const_mul c
  rw [hY, hY]
  rw [covariance_add_left (hL' _ _) (hL' _ _) ((hL' _ _).add (hL' _ _)),
    covariance_add_right (hL' _ _) (hL' _ _) (hL' _ _),
    covariance_add_right (hL' _ _) (hL' _ _) (hL' _ _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hcov]
  simp [hi, hj.symm, mul_comm]

/-- For independent standard Gaussian variables, the covariance of the noises of two distinct rivals
`i` and `j` of the arm `a` is `√(ϱ_i ϱ_j)`, where `ϱ_i` and `ϱ_j` are their shares, if the
proportions of `a` and `i` are nonnegative. -/
lemma covariance_rivalNoise (ha0 : 0 ≤ w a) (hi0 : 0 ≤ w i) (hi : i ≠ a) (hj : j ≠ a)
    (hij : i ≠ j) :
    cov[rivalNoise w a i, rivalNoise w a j; Measure.pi fun _ : α ↦ gaussianReal 0 1] =
      √(rivalShare w a i * rivalShare w a j) := by
  classical
  rw [covariance_rivalNoise_eq_add_ite w hi hj, ite_eq_right hij, add_zero,
    Real.sqrt_mul (rivalShare_nonneg ha0 hi0)]

/-- For independent standard Gaussian variables, the noise of a rival `j` of the arm `a` has
variance one, if the proportions of the two arms are nonnegative. -/
lemma variance_rivalNoise (ha0 : 0 ≤ w a) (hj0 : 0 ≤ w j) (hj : j ≠ a) :
    Var[rivalNoise w a j; Measure.pi fun _ : α ↦ gaussianReal 0 1] = 1 := by
  classical
  rw [← covariance_self (integrable_rivalNoise w a j).aemeasurable,
    covariance_rivalNoise_eq_add_ite w hj hj, ite_eq_left rfl,
    Real.mul_self_sqrt (rivalShare_nonneg ha0 hj0),
    Real.mul_self_sqrt (sub_nonneg.2 (rivalShare_le_one ha0 hj0)), add_sub_cancel]

/-- For independent standard Gaussian variables, the variance of the difference of the noises of two
distinct rivals `i` and `j` of the arm `a` is `2 (1 - √(ϱ_i ϱ_j))`, where `ϱ_i` and `ϱ_j` are their
shares, if the proportions of the three arms are nonnegative. -/
lemma variance_rivalNoise_sub_rivalNoise (ha0 : 0 ≤ w a) (hi0 : 0 ≤ w i) (hj0 : 0 ≤ w j)
    (hi : i ≠ a) (hj : j ≠ a) (hij : i ≠ j) :
    Var[rivalNoise w a i - rivalNoise w a j; Measure.pi fun _ : α ↦ gaussianReal 0 1] =
      2 * (1 - √(rivalShare w a i * rivalShare w a j)) := by
  have h := hasGaussianLaw_rivalNoise w a
  rw [variance_sub (h.eval i).memLp_two (h.eval j).memLp_two, variance_rivalNoise ha0 hi0 hi,
    variance_rivalNoise ha0 hj0 hj, covariance_rivalNoise ha0 hi0 hi hj hij]
  ring

/-- For independent standard Gaussian variables, the noises `√ϱ_j g_a + √(1 - ϱ_j) g_j` of the
rivals of the arm `a` are all at most given thresholds with the same probability as the variables
`√(1 - ϱ_j) g_j - √ϱ_j g_a`, in which the sign of `g_a` is changed. -/
lemma measureReal_forall_rivalNoise_le (w : α → ℝ) (a : α) (x : α → ℝ) :
    (Measure.pi fun _ : α ↦ gaussianReal 0 1).real {g | ∀ j ≠ a, rivalNoise w a j g ≤ x j} =
      (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
        {g | ∀ j ≠ a, √(1 - rivalShare w a j) * g j - √(rivalShare w a j) * g a ≤ x j} := by
  classical
  have hind : iIndepFun (fun c (g : α → ℝ) ↦ g c) (Measure.pi fun _ : α ↦ gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have h_sign := (hind.hasLaw_pi_mul_gaussianReal_of_abs_eq_one (σ := fun _ ↦ 1)
    (fun c ↦ (measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) c).hasLaw)
    (η := Pi.mulSingle a (-1)) fun c ↦ by by_cases hc : c = a <;> simp [hc]).measurePreserving
      (by fun_prop)
  rw [← h_sign.measureReal_preimage (MeasurableSet.nullMeasurableSet (by measurability))]
  congr 1 with g
  refine forall₂_congr fun j hj ↦ ?_
  simp only [rivalNoise_def, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hj]
  ring_nf

/-! ### The mean of the maximum -/

/-- The mean `κ = E[max_{j ≠ a} (√ϱ_j G_a + √(1 - ϱ_j) G_j)]` of the maximum of the noises of the
rivals of the arm `a`, for independent standard Gaussian variables `G` and the shares
`ϱ_j = w j / (w a + w j)` [EVR26, Note 67, Section 1]. -/
noncomputable def expectedMaxRivalNoise (w : α → ℝ) (a : α) : ℝ :=
  ∫ g, ⨆ j : {j // j ≠ a}, rivalNoise w a j g ∂Measure.pi fun _ : α ↦ gaussianReal 0 1

lemma expectedMaxRivalNoise_def (w : α → ℝ) (a : α) :
    expectedMaxRivalNoise w a =
      ∫ g, ⨆ j : {j // j ≠ a}, rivalNoise w a j g ∂Measure.pi fun _ : α ↦ gaussianReal 0 1 := (rfl)

/-- For at most two arms, the mean of the maximum of the noises of the rivals is zero. -/
theorem expectedMaxRivalNoise_eq_zero (hα : Fintype.card α ≤ 2) (w : α → ℝ) (a : α) :
    expectedMaxRivalNoise w a = 0 := by
  classical
  have h : Subsingleton {j // j ≠ a} := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  rw [expectedMaxRivalNoise]
  rcases isEmpty_or_nonempty {j // j ≠ a} with h' | h'
  · simp
  · have : Unique {j // j ≠ a} := uniqueOfSubsingleton h'.some
    simp only [ciSup_unique, integral_rivalNoise]

/-- For at least three arms, nonnegative proportions with `0 < w a` and positive weights `q` of the
rivals, the lower bound `ProbabilityTheory.lowerExpectedMax` of the means of the shifted maxima of
the noises of the rivals is positive. -/
theorem lowerExpectedMax_rivalNoise_pos (hα : 3 ≤ Fintype.card α) (hw : ∀ c, 0 ≤ w c) (ha : 0 < w a)
    [Fintype {j // j ≠ a}] {q : {j // j ≠ a} → ℝ} (hq : ∀ j, 0 < q j) :
    0 < lowerExpectedMax (fun j : {j // j ≠ a} ↦ rivalNoise w a j) q
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  obtain ⟨i, j, hij⟩ : ∃ i j : {j // j ≠ a}, i ≠ j := by
    classical
    refine Fintype.exists_pair_of_one_lt_card ?_
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have : ((Measure.pi fun _ : α ↦ gaussianReal 0 1).map
      fun g (j : {j // j ≠ a}) ↦ rivalNoise w a j g).IsOpenPosMeasure :=
    Continuous.isOpenPosMeasure_map (by fun_prop)
      (surjective_rivalNoise fun j _ ↦ rivalShare_lt_one ha (hw j))
  have h := sum_mul_integral_lt_mul_lowerExpectedMax
    (fun j : {j // j ≠ a} ↦ integrable_rivalNoise w a j) (fun j ↦ (hq j).le) hij (hq i) (hq j)
  simp only [integral_rivalNoise, mul_zero, Finset.sum_const_zero] at h
  exact pos_of_mul_pos_right h (Finset.sum_nonneg fun j _ ↦ (hq j).le)

/-- For nonnegative weights `q` of the rivals with a positive sum, the lower bound
`ProbabilityTheory.lowerExpectedMax` of the means of the shifted maxima of the noises of the rivals
is at most the mean of their maximum. -/
theorem lowerExpectedMax_rivalNoise_le (w : α → ℝ) (a : α) [Fintype {j // j ≠ a}]
    {q : {j // j ≠ a} → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : 0 < ∑ j, q j) :
    lowerExpectedMax (fun j : {j // j ≠ a} ↦ rivalNoise w a j) q
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) ≤ expectedMaxRivalNoise w a := by
  simpa [expectedMaxRivalNoise] using lowerExpectedMax_le_integral_iSup_sub (x := 0)
    (fun j : {j // j ≠ a} ↦ integrable_rivalNoise w a j) hq hs (by simp)

/-- For at least three arms and nonnegative proportions with `0 < w a`, the mean of the maximum of
the noises of the rivals of `a` is positive. -/
theorem expectedMaxRivalNoise_pos (hα : 3 ≤ Fintype.card α) (hw : ∀ c, 0 ≤ w c) (ha : 0 < w a) :
    0 < expectedMaxRivalNoise w a := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨i, hi⟩ := exists_ne a
  exact (lowerExpectedMax_rivalNoise_pos (q := 1) hα hw ha fun _ ↦ one_pos).trans_le
    (lowerExpectedMax_rivalNoise_le w a (fun _ ↦ zero_le_one)
      (Finset.sum_pos (fun _ _ ↦ one_pos) ⟨⟨i, hi⟩, Finset.mem_univ _⟩))

/-- For three arms `a`, `i` and `j` and nonnegative proportions, the mean of the maximum of the
noises of the rivals of `a` is `√((1 - √(ϱ_i ϱ_j)) / π)`, where `ϱ_i` and `ϱ_j` are the shares of
the two rivals. -/
theorem expectedMaxRivalNoise_of_card_eq_three (hα : Fintype.card α = 3) (hw : ∀ c, 0 ≤ w c)
    (hi : i ≠ a) (hj : j ≠ a) (hij : i ≠ j) :
    expectedMaxRivalNoise w a = √((1 - √(rivalShare w a i * rivalShare w a j)) / Real.pi) := by
  classical
  have huniv (k : α) (hk : k ≠ a) : k = i ∨ k = j := by
    have h : ({a, i, j} : Finset α) = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, hα, Finset.card_eq_three]
      exact ⟨a, i, j, hi.symm, hj.symm, hij, rfl⟩
    have h' := Finset.mem_univ k
    rw [← h] at h'
    simpa [hk] using h'
  have : Nonempty {k // k ≠ a} := ⟨i, hi⟩
  have hmax (g : α → ℝ) :
      ⨆ k : {k // k ≠ a}, rivalNoise w a k g = max (rivalNoise w a i g) (rivalNoise w a j g) := by
    refine le_antisymm (ciSup_le fun k ↦ ?_) (max_le ?_ ?_)
    · rcases huniv k k.property with h | h <;> simp [h]
    · exact Finite.le_ciSup (fun k : {k // k ≠ a} ↦ rivalNoise w a k g) ⟨i, hi⟩
    · exact Finite.le_ciSup (fun k : {k // k ≠ a} ↦ rivalNoise w a k g) ⟨j, hj⟩
  simp_rw [expectedMaxRivalNoise, hmax]
  rw [((hasGaussianLaw_rivalNoise w a).prodMk i j).integral_max (integral_rivalNoise w a i)
    (integral_rivalNoise w a j),
    variance_rivalNoise_sub_rivalNoise (hw a) (hw i) (hw j) hi hj hij]
  rw [zero_add, ← Real.sqrt_div' _ (by positivity), mul_div_mul_left _ _ two_ne_zero]

/-! ### The lower constant -/

open Classical in
/-- The lower constant `κ₀ = ∫ (𝟙{0 < u} - F u) du` of the noises `Y_j` of the rivals of `a`, for
independent standard Gaussian variables: `F u` is the supremum of the probabilities
`P(∀ j ≠ a, Y_j ≤ u + x_j)` over the shifts `x` with `∑_{j ≠ a} q_j x_j = 0`, for the weights
`q_j = w j * (w a + w j) / w a` [EVR26, Note 67, Section 3]. -/
noncomputable def lowerExpectedMaxRivalNoise (w : α → ℝ) (a : α) : ℝ :=
  lowerExpectedMax (fun j : {j // j ≠ a} ↦ rivalNoise w a j) (fun j ↦ rivalDualWeight w a j)
    (Measure.pi fun _ : α ↦ gaussianReal 0 1)

lemma lowerExpectedMaxRivalNoise_def (w : α → ℝ) (a : α) [Fintype {j // j ≠ a}] :
    lowerExpectedMaxRivalNoise w a =
      lowerExpectedMax (fun j : {j // j ≠ a} ↦ rivalNoise w a j) (fun j ↦ rivalDualWeight w a j)
        (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  rw [lowerExpectedMaxRivalNoise]
  congr!

/-- For at least two arms and positive proportions, the lower constant of the noises of the rivals
is at most the mean of their maximum. This is a part of [EVR26, Note 67, Theorem 2]. -/
theorem lowerExpectedMaxRivalNoise_le [Nontrivial α] (hw : ∀ c, 0 < w c) (a : α) :
    lowerExpectedMaxRivalNoise w a ≤ expectedMaxRivalNoise w a := by
  classical
  obtain ⟨i, hi⟩ := exists_ne a
  rw [lowerExpectedMaxRivalNoise_def]
  exact lowerExpectedMax_rivalNoise_le w a (fun j ↦ (rivalDualWeight_pos (hw a) (hw j)).le)
    (Finset.sum_pos (fun j _ ↦ rivalDualWeight_pos (hw a) (hw j)) ⟨⟨i, hi⟩, Finset.mem_univ _⟩)

/-- For at least three arms and positive proportions, the lower constant of the noises of the rivals
is positive. This is a part of [EVR26, Note 67, Theorem 2]. -/
theorem lowerExpectedMaxRivalNoise_pos (hα : 3 ≤ Fintype.card α) (hw : ∀ c, 0 < w c) (a : α) :
    0 < lowerExpectedMaxRivalNoise w a := by
  classical
  rw [lowerExpectedMaxRivalNoise_def]
  exact lowerExpectedMax_rivalNoise_pos hα (fun j ↦ (hw j).le) (hw a)
    fun j ↦ rivalDualWeight_pos (hw a) (hw j)

end LMLExplore.Identification
