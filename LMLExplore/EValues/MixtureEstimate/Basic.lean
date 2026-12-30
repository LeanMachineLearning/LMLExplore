/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Group.Measure
public import LMLExplore.Probability.Moments.Empirical
public import Mathlib.Analysis.Convex.Function
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ProdOneAdd
import LMLExplore.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# The mixture estimate of a mean

Let `x` be a sequence of observations and `θ` a possible mean. A gambler who bets the constant
fraction `l` of its wealth on the gains `x i - θ` has the wealth `∏ i < n, (1 + l * (x i - θ))`
after `n` observations. For a measure `π` on the bets, the wealth of the mixture of these gamblers
is `M n θ = ∫ ∏ i < n, (1 + l * (x i - θ)) ∂π(l)`. A **mixture estimate** of the mean is a minimizer
of `M n` over `[0, 1]`: a mean against which the mixture earns the least [WR26, Section 4.1].

This file defines these objects, for a finite measure `π` carried by `[-1, 1]` and observations in
`[0, 1]`, and gives their properties for a fixed sequence of observations. That the wealth is a test
martingale for the laws of mean `θ` is in `LMLExplore.EValues.MixtureEstimate.TestMartingale`, and
the consistency of the mixture estimates in `LMLExplore.EValues.MixtureEstimate.Consistency`. The
expansion of the wealth of a small bet and the pairs of opposite bets are in
`LMLExplore.EValues.MixtureEstimate.Expansion`, and a family of symmetric mixing measures in
`LMLExplore.EValues.MixtureEstimate.BetSizeLaw`.

## Main definitions

* `ProbabilityTheory.constBetWealth x n l θ`: the wealth of the constant bet `l` against `θ`.
* `ProbabilityTheory.mixtureBetWealth π x n θ`: the wealth `M n θ` of the mixture.
* `ProbabilityTheory.IsMixtureEstimate π x n t`: `t` is a mixture estimate.
* `ProbabilityTheory.ChargesBothSidesOfZero π`: the measure `π` charges `(0, ε)` and `(-ε, 0)` for
  every `ε > 0`.

## Main statements

The observations `x i`, `i < n`, and the mean `θ` are in `[0, 1]`, and the measure `π` is finite and
carried by `[-1, 1]`.

* `ProbabilityTheory.constBetWealth_empiricalMean_le_one`: the wealth of a bet against the empirical
  mean is at most `1`, as soon as its factors are nonnegative.
* `ProbabilityTheory.exp_le_constBetWealth`: for `|l| ≤ 1 / 2`, the wealth of the bet `l` is at
  least `exp (n * (l * δ - l ^ 2))`, where `δ` is the empirical mean minus `θ`.
* `ProbabilityTheory.constBetWealth_le_exp`: for `|l| ≤ 1`, the wealth of the bet `l` is at most
  `exp (n * (l * δ - l ^ 2 * (v + δ ^ 2) / 4))`, where `v` is the empirical variance.
* `ProbabilityTheory.convexOn_constBetWealth`, `ProbabilityTheory.convexOn_mixtureBetWealth`: the
  wealth of a bet in `[-1, 1]`, and the wealth of the mixture, are convex functions of the mean on
  `[0, 1]`.
* `ProbabilityTheory.isMixtureEstimate_neg_one_sub_iff`: the symmetry of the mixture estimates under
  `x ↦ 1 - x`, `t ↦ 1 - t`, `l ↦ -l`, for all `π` and `x`.
* `ProbabilityTheory.exists_measurable_isMixtureEstimate`: mixture estimates exist, and they can be
  chosen as measurable functions of the first `n` observations, which can be any real numbers.

## Implementation notes

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [WR26] H. Wang and A. Ramdas, *M-estimation with e-statistics*, arXiv:2605.30485.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open MeasureTheory Set
open Finset (range)

namespace ProbabilityTheory

variable {π : Measure ℝ} {x y : ℕ → ℝ} {n : ℕ} {l s t θ θ₀ θ₁ : ℝ}

/-! ### The wealth of a constant bet -/

/-- The **wealth of the constant bet** `l` against the mean `θ` after the first `n` observations of
the sequence `x`, from an initial wealth `1`: the product `∏ i < n, (1 + l * (x i - θ))`. -/
noncomputable def constBetWealth (x : ℕ → ℝ) (n : ℕ) (l θ : ℝ) : ℝ :=
  ∏ i ∈ range n, (1 + l * (x i - θ))

lemma constBetWealth_def (x : ℕ → ℝ) (n : ℕ) (l θ : ℝ) :
    constBetWealth x n l θ = ∏ i ∈ range n, (1 + l * (x i - θ)) := (rfl)

@[simp]
lemma constBetWealth_zero (x : ℕ → ℝ) (l θ : ℝ) : constBetWealth x 0 l θ = 1 := by
  simp [constBetWealth_def]

@[simp]
lemma constBetWealth_succ (x : ℕ → ℝ) (n : ℕ) (l θ : ℝ) :
    constBetWealth x (n + 1) l θ = constBetWealth x n l θ * (1 + l * (x n - θ)) := by
  simp only [constBetWealth_def, Finset.prod_range_succ]

/-- The bet `0` keeps the wealth equal to `1`. -/
@[simp]
lemma constBetWealth_zero_bet (x : ℕ → ℝ) (n : ℕ) (θ : ℝ) : constBetWealth x n 0 θ = 1 := by
  simp [constBetWealth_def]

/-- The wealth after `n` observations depends only on these observations. -/
lemma constBetWealth_congr (h : ∀ i < n, x i = y i) (l θ : ℝ) :
    constBetWealth x n l θ = constBetWealth y n l θ :=
  Finset.prod_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

/-- The wealth of a constant bet is a continuous function of the bet and of the mean. -/
@[fun_prop]
lemma continuous_constBetWealth (x : ℕ → ℝ) (n : ℕ) :
    Continuous fun q : ℝ × ℝ ↦ constBetWealth x n q.1 q.2 := by
  simp only [constBetWealth_def]
  fun_prop

/-- The symmetry of the wealth of a constant bet under `x ↦ 1 - x`, `l ↦ -l`, `θ ↦ 1 - θ`. -/
@[simp]
lemma constBetWealth_neg_one_sub (x : ℕ → ℝ) (n : ℕ) (l θ : ℝ) :
    constBetWealth (fun i ↦ 1 - x i) n (-l) (1 - θ) = constBetWealth x n l θ :=
  Finset.prod_congr rfl fun i _ ↦ by ring

/-- For an observation `z` and a mean `θ` in `[0, 1]` and a bet `l ∈ [-1, 1]`, the wealth is
multiplied by a number `1 + l * (z - θ)` in `[0, 2]`. -/
lemma one_add_mul_sub_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) (hθ : θ ∈ Icc 0 1)
    (hl : l ∈ Icc (-1) 1) : 1 + l * (z - θ) ∈ Icc 0 2 := by
  have h : |l * (z - θ)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg l) (abs_le.2 ⟨by linarith [hz.1, hθ.2], by
      linarith [hz.2, hθ.1]⟩)).trans (abs_le.2 hl)
  constructor <;> linarith [abs_le.1 h]

/-- The wealth of a bet `l ∈ [-1, 1]` is nonnegative, for observations and a mean in `[0, 1]`. -/
lemma constBetWealth_nonneg (hx : ∀ i < n, x i ∈ Icc 0 1) (hθ : θ ∈ Icc 0 1)
    (hl : l ∈ Icc (-1) 1) : 0 ≤ constBetWealth x n l θ :=
  Finset.prod_nonneg fun i hi ↦
    (one_add_mul_sub_mem_Icc (hx i (Finset.mem_range.1 hi)) hθ hl).1

/-- **The wealth against the empirical mean is at most `1`** [EVR26, Note 65, (3.1)], for a bet
whose factors `1 + l * (x i - m)` are nonnegative, where `m` is the empirical mean. -/
lemma constBetWealth_empiricalMean_le_one (h : ∀ i < n, 0 ≤ 1 + l * (x i - empiricalMean x n)) :
    constBetWealth x n l (empiricalMean x n) ≤ 1 := by
  calc constBetWealth x n l (empiricalMean x n)
    _ ≤ ∏ i ∈ range n, Real.exp (l * (x i - empiricalMean x n)) :=
        Finset.prod_le_prod₀ (fun i hi ↦ h i (Finset.mem_range.1 hi)) fun i _ ↦ by
          linarith [Real.add_one_le_exp (l * (x i - empiricalMean x n))]
    _ = 1 := by
        rw [← Real.exp_sum, ← Finset.mul_sum, sum_sub_eq_mul_empiricalMean_sub]
        simp

/-- **A lower bound of the wealth** [EVR26, Note 65, (3.2)]: for a bet `|l| ≤ 1 / 2`, and for
observations and a mean `θ` in `[0, 1]`, the wealth is at least `exp (n * (l * δ - l ^ 2))`, where
`δ` is the empirical mean minus `θ`. -/
lemma exp_le_constBetWealth (hx : ∀ i < n, x i ∈ Icc 0 1) (hθ : θ ∈ Icc 0 1) (hl : |l| ≤ 1 / 2) :
    Real.exp (n * (l * (empiricalMean x n - θ) - l ^ 2)) ≤ constBetWealth x n l θ := by
  have h : (n : ℝ) * (l * (empiricalMean x n - θ) - l ^ 2) =
      ∑ i ∈ range n, (l * (x i - θ) - l ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_eq_mul_empiricalMean_sub]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [h, Real.exp_sum, constBetWealth_def]
  refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
  obtain ⟨hx0, hx1⟩ := hx i (Finset.mem_range.1 hi)
  have h1 : |x i - θ| ≤ 1 := abs_le.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have h2 : |l * (x i - θ)| ≤ |l| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg l) h1
  rw [← Real.le_log_iff_exp_le (by linarith [(abs_le.1 h2).1]), ← sq_abs l]
  exact Real.sub_sq_le_log_one_add_of_abs_le h2 hl

/-- **An upper bound of the wealth** [EVR26, Note 65, (3.3)]: for a bet `l ∈ [-1, 1]`, and for
observations and a mean `θ` in `[0, 1]`, the wealth is at most
`exp (n * (l * δ - l ^ 2 * (v + δ ^ 2) / 4))`, where `δ` is the empirical mean minus `θ` and `v` is
the empirical variance. -/
lemma constBetWealth_le_exp (hx : ∀ i < n, x i ∈ Icc 0 1) (hθ : θ ∈ Icc 0 1)
    (hl : l ∈ Icc (-1) 1) :
    constBetWealth x n l θ ≤ Real.exp (n * (l * (empiricalMean x n - θ) -
      l ^ 2 * (empiricalCentralMoment x 2 n + (empiricalMean x n - θ) ^ 2) / 4)) := by
  rw [constBetWealth_def]
  refine (Real.prod_one_add_le_exp_sum_sub_sum_sq_div zero_le_one fun i hi ↦ ?_).trans_eq ?_
  · have h := one_add_mul_sub_mem_Icc (hx i (Finset.mem_range.1 hi)) hθ hl
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · simp only [mul_pow, ← Finset.mul_sum, sum_sub_eq_mul_empiricalMean_sub,
      sum_sub_sq_eq_mul_empiricalCentralMoment_add]
    ring_nf

/-- **A smaller bet loses less**: for `s ∈ [0, 1]` and a bet `l` with nonnegative factors, the
wealth of the bet `s * l` is at least the smaller of `1` and the wealth of the bet `l`. -/
lemma min_constBetWealth_one_le (h : ∀ i < n, 0 ≤ 1 + l * (x i - θ)) (hs : s ∈ Icc 0 1) :
    min (constBetWealth x n l θ) 1 ≤ constBetWealth x n (s * l) θ := by
  have h0 : 0 ≤ constBetWealth x n l θ :=
    Finset.prod_nonneg fun i hi ↦ h i (Finset.mem_range.1 hi)
  have hle : constBetWealth x n l θ ^ s ≤ constBetWealth x n (s * l) θ := by
    rw [constBetWealth_def, constBetWealth_def,
      ← Real.finsetProd_rpow _ _ fun i hi ↦ h i (Finset.mem_range.1 hi)]
    refine Finset.prod_le_prod₀ (fun i hi ↦ Real.rpow_nonneg (h i (Finset.mem_range.1 hi)) _)
      fun i hi ↦ ?_
    rw [mul_assoc]
    exact rpow_one_add_le_one_add_mul_self (by linarith [h i (Finset.mem_range.1 hi)]) hs.1
      hs.2
  refine le_trans ?_ hle
  rcases le_total (constBetWealth x n l θ) 1 with h1 | h1
  · exact (min_le_left _ _).trans (Real.self_le_rpow_of_le_one h0 h1 hs.2)
  · exact (min_le_right _ _).trans (Real.one_le_rpow h1 hs.1)

/-- For observations in `[0, 1]`, the wealth of a bet `l ∈ [0, 1]` is a nonincreasing function of
the mean on `[0, 1]`. -/
lemma antitoneOn_constBetWealth (hx : ∀ i < n, x i ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    AntitoneOn (constBetWealth x n l) (Icc 0 1) := fun _ _ _ hb hab ↦
  Finset.prod_le_prod₀
    (fun i hi ↦ (one_add_mul_sub_mem_Icc (hx i (Finset.mem_range.1 hi)) hb
      ⟨by linarith [hl.1], hl.2⟩).1)
    fun i _ ↦ by linarith [mul_le_mul_of_nonneg_left hab hl.1]

/-- **The wealth of a positive bet decreases with the mean**: for `n ≠ 0` observations in `[0, 1]`,
a bet `l ∈ [0, 1]` and two means `θ₀ ≤ θ₁` in `[0, 1]`, the wealth against `θ₀` exceeds the wealth
against `θ₁` by at least the fraction `l * (θ₁ - θ₀) / 2` of itself. -/
lemma mul_constBetWealth_le_sub (hx : ∀ i < n, x i ∈ Icc 0 1) (hn : n ≠ 0) (hl : l ∈ Icc 0 1)
    (h₀ : θ₀ ∈ Icc 0 1) (h₁ : θ₁ ∈ Icc 0 1) (h : θ₀ ≤ θ₁) :
    l * (θ₁ - θ₀) / 2 * constBetWealth x n l θ₀ ≤
      constBetWealth x n l θ₀ - constBetWealth x n l θ₁ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hx' : ∀ i < n, x i ∈ Icc 0 1 := fun i hi ↦ hx i (hi.trans n.lt_succ_self)
  have hl' : l ∈ Icc (-1) 1 := ⟨by linarith [hl.1], hl.2⟩
  have hanti := antitoneOn_constBetWealth hx' hl h₀ h₁ h
  have hW := constBetWealth_nonneg hx' h₀ hl'
  have h2 := one_add_mul_sub_mem_Icc (hx n n.lt_succ_self) h₀ hl'
  have h3 := one_add_mul_sub_mem_Icc (hx n n.lt_succ_self) h₁ hl'
  have hd : 0 ≤ l * (θ₁ - θ₀) := mul_nonneg hl.1 (sub_nonneg.2 h)
  -- one factor decreases by `l * (θ₁ - θ₀)`, and the others do not increase
  rw [Nat.succ_eq_add_one, constBetWealth_succ, constBetWealth_succ]
  linarith [mul_le_mul_of_nonneg_right hanti h3.1,
    mul_nonneg (mul_nonneg hd hW) (sub_nonneg.2 h2.2)]

/-- For observations in `[0, 1]` and a bet `l ∈ [-1, 1]`, the wealth is a convex function of the
mean on `[0, 1]`. -/
lemma convexOn_constBetWealth (hx : ∀ i < n, x i ∈ Icc 0 1) (hl : l ∈ Icc (-1) 1) :
    ConvexOn ℝ (Icc 0 1) (constBetWealth x n l) := by
  induction n with
  | zero =>
    rw [funext (constBetWealth_zero x l)]
    exact convexOn_const 1 (convex_Icc 0 1)
  | succ n ih =>
    have hx' : ∀ i < n, x i ∈ Icc 0 1 := fun i hi ↦ hx i (hi.trans n.lt_succ_self)
    have hfac {i : ℕ} (hi : i < n + 1) {θ : ℝ} (hθ : θ ∈ Icc 0 1) : 0 ≤ 1 + l * (x i - θ) :=
      (one_add_mul_sub_mem_Icc (hx i hi) hθ hl).1
    have haff : ConvexOn ℝ (Icc 0 1) fun θ ↦ 1 + l * (x n - θ) :=
      ⟨convex_Icc 0 1, fun a _ b _ u v _ _ huv ↦ le_of_eq (by
        simp only [smul_eq_mul]
        linear_combination (-(1 + l * x n)) * huv)⟩
    simp only [funext (constBetWealth_succ x n l)]
    refine (ih hx').mul haff (fun θ hθ ↦ constBetWealth_nonneg hx' hθ hl)
      (fun θ hθ ↦ hfac n.lt_succ_self hθ) ?_
    -- the two factors are monotone in the same direction, given by the sign of `l`
    rcases le_total 0 l with h0 | h0
    · exact (antitoneOn_constBetWealth hx' ⟨h0, hl.2⟩).monovaryOn fun a _ b _ hab ↦ by
        linarith [mul_le_mul_of_nonneg_left hab h0]
    · exact MonotoneOn.monovaryOn
        (fun a ha b _ hab ↦ Finset.prod_le_prod₀
          (fun i hi ↦ hfac ((Finset.mem_range.1 hi).trans n.lt_succ_self) ha)
          fun i _ ↦ by linarith [mul_le_mul_of_nonpos_left hab h0])
        fun a _ b _ hab ↦ by linarith [mul_le_mul_of_nonpos_left hab h0]

/-! ### The wealth of a mixture -/

/-- The **wealth of the mixture** of the constant bets against the mean `θ`, after the first `n`
observations of the sequence `x`, with the mixing measure `π` on the bets:
`M n θ = ∫ ∏ i < n, (1 + l * (x i - θ)) ∂π(l)` [WR26, Section 4.1]. -/
noncomputable def mixtureBetWealth (π : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∫ l, constBetWealth x n l θ ∂π

lemma mixtureBetWealth_def (π : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    mixtureBetWealth π x n θ = ∫ l, constBetWealth x n l θ ∂π := (rfl)

/-- Before the first observation, the wealth of the mixture is the mass of the mixing measure. -/
@[simp]
lemma mixtureBetWealth_zero (π : Measure ℝ) (x : ℕ → ℝ) (θ : ℝ) :
    mixtureBetWealth π x 0 θ = π.real univ := by
  simp [mixtureBetWealth_def]

/-- The wealth of the mixture after `n` observations depends only on these observations. -/
lemma mixtureBetWealth_congr (h : ∀ i < n, x i = y i) (π : Measure ℝ) (θ : ℝ) :
    mixtureBetWealth π x n θ = mixtureBetWealth π y n θ := by
  simp only [mixtureBetWealth_def, constBetWealth_congr h]

/-- The wealth of the mixture is nonnegative, for a mixing measure carried by `[-1, 1]` and for
observations and a mean in `[0, 1]`. -/
lemma mixtureBetWealth_nonneg (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hx : ∀ i < n, x i ∈ Icc 0 1)
    (hθ : θ ∈ Icc 0 1) : 0 ≤ mixtureBetWealth π x n θ := by
  rw [mixtureBetWealth_def]
  exact integral_nonneg_of_ae (hπ.mono fun _ hl ↦ constBetWealth_nonneg hx hθ hl)

/-- The symmetry of the wealth of the mixture under `x ↦ 1 - x`, `θ ↦ 1 - θ`, with the image of the
mixing measure under `l ↦ -l`. -/
@[simp]
lemma mixtureBetWealth_neg_one_sub (π : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    mixtureBetWealth π.neg (fun i ↦ 1 - x i) n (1 - θ) = mixtureBetWealth π x n θ := by
  rw [mixtureBetWealth_def, mixtureBetWealth_def, Measure.neg_def]
  exact (measurableEmbedding_neg.integral_map _).trans
    (integral_congr_ae (.of_forall fun l ↦ constBetWealth_neg_one_sub x n l θ))

section Mixture

variable [IsFiniteMeasure π]

/-- For a finite mixing measure carried by a bounded interval `[a, b]`, the wealth of the constant
bets is an integrable function of the bet. -/
lemma integrable_constBetWealth {a b : ℝ} (hπ : ∀ᵐ l ∂π, l ∈ Icc a b) (x : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    Integrable (fun l ↦ constBetWealth x n l θ) π :=
  (show Continuous fun l ↦ constBetWealth x n l θ by fun_prop).continuousOn.integrable_of_ae_mem
    isCompact_Icc hπ

/-- For a finite mixing measure carried by `[-1, 1]`, the wealth of the mixture is a continuous
function of the sequence of observations and of the mean. -/
lemma continuous_mixtureBetWealth (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (n : ℕ) :
    Continuous fun q : (ℕ → ℝ) × ℝ ↦ mixtureBetWealth π q.1 n q.2 := by
  -- the first `n` observations and the mean are in a locally compact space
  have h := continuous_parametric_integral_of_continuous (μ := π) (s := Icc (-1) 1)
    (f := fun (q : (Fin n → ℝ) × ℝ) l ↦ ∏ i, (1 + l * (q.1 i - q.2))) (by fun_prop) isCompact_Icc
  rw [Measure.restrict_eq_self_of_ae_mem hπ] at h
  refine (h.comp (f := fun q : (ℕ → ℝ) × ℝ ↦ (fun i : Fin n ↦ q.1 i, q.2)) (by fun_prop)).congr
    fun q ↦ integral_congr_ae (.of_forall fun l ↦ ?_)
  exact Fin.prod_univ_eq_prod_range (fun i ↦ 1 + l * (q.1 i - q.2)) n

/-- For observations in `[0, 1]` and a finite mixing measure carried by `[-1, 1]`, the wealth of the
mixture against the empirical mean is at most the mass of the mixing measure. -/
lemma mixtureBetWealth_empiricalMean_le (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1)
    (hx : ∀ i < n, x i ∈ Icc 0 1) :
    mixtureBetWealth π x n (empiricalMean x n) ≤ π.real univ := by
  have h1 : ∫ _, (1 : ℝ) ∂π = π.real univ := by simp
  rw [mixtureBetWealth_def, ← h1]
  refine integral_mono_ae (integrable_constBetWealth hπ x n _) (integrable_const _) ?_
  filter_upwards [hπ] with l hl
  exact constBetWealth_empiricalMean_le_one fun i hi ↦
    (one_add_mul_sub_mem_Icc (hx i hi) (empiricalMean_mem_Icc (Nat.ne_zero_of_lt hi) hx) hl).1

/-- **The wealth of the mixture is a convex function of the mean** on `[0, 1]`, for observations in
`[0, 1]` and a finite mixing measure carried by `[-1, 1]`. -/
lemma convexOn_mixtureBetWealth (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hx : ∀ i < n, x i ∈ Icc 0 1) :
    ConvexOn ℝ (Icc 0 1) (mixtureBetWealth π x n) := by
  simp only [funext (mixtureBetWealth_def π x n)]
  exact integral_convexOn_of_integrand_ae (convex_Icc 0 1)
    (hπ.mono fun l hl ↦ convexOn_constBetWealth hx hl)
    fun θ _ ↦ integrable_constBetWealth hπ x n θ

end Mixture

/-! ### Mixture estimates -/

/-- The number `t` is a **mixture estimate** of the mean from the first `n` observations of the
sequence `x`, for the mixing measure `π` on the bets: it minimizes the wealth of the mixture
`M n = mixtureBetWealth π x n` over `[0, 1]` [WR26, Section 4.1]. There can be several of them, and
`exists_measurable_isMixtureEstimate` shows that there is at least one. -/
def IsMixtureEstimate (π : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : Prop :=
  t ∈ Icc 0 1 ∧ IsMinOn (mixtureBetWealth π x n) (Icc 0 1) t

lemma isMixtureEstimate_iff : IsMixtureEstimate π x n t ↔
    t ∈ Icc 0 1 ∧ ∀ θ ∈ Icc 0 1, mixtureBetWealth π x n t ≤ mixtureBetWealth π x n θ :=
  Iff.rfl

lemma IsMixtureEstimate.mem_Icc (h : IsMixtureEstimate π x n t) : t ∈ Icc 0 1 := h.1

/-- The wealth of the mixture against a mixture estimate is at most its wealth against any mean in
`[0, 1]`. -/
lemma IsMixtureEstimate.mixtureBetWealth_le (h : IsMixtureEstimate π x n t) (hθ : θ ∈ Icc 0 1) :
    mixtureBetWealth π x n t ≤ mixtureBetWealth π x n θ :=
  h.2 hθ

/-- Before the first observation, every point of `[0, 1]` is a mixture estimate. -/
@[simp]
lemma isMixtureEstimate_zero_iff : IsMixtureEstimate π x 0 t ↔ t ∈ Icc 0 1 := by
  simp [isMixtureEstimate_iff]

/-- The mixture estimates from `n` observations depend only on these observations. -/
lemma isMixtureEstimate_congr (h : ∀ i < n, x i = y i) :
    IsMixtureEstimate π x n t ↔ IsMixtureEstimate π y n t := by
  simp only [isMixtureEstimate_iff, mixtureBetWealth_congr h]

/-- If the mixing measure is carried by the bet `0`, then every point of `[0, 1]` is a mixture
estimate. -/
lemma isMixtureEstimate_of_measure_compl_zero (hπ : π {0}ᶜ = 0) (x : ℕ → ℝ) (n : ℕ)
    (ht : t ∈ Icc 0 1) : IsMixtureEstimate π x n t := by
  have h (θ : ℝ) : mixtureBetWealth π x n θ = π.real univ := by
    rw [← mixtureBetWealth_zero π x θ]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hπ] with l hl
    simp [show l = 0 by simpa using hl]
  exact isMixtureEstimate_iff.2 ⟨ht, fun θ _ ↦ by rw [h, h]⟩

/-- The symmetry of the mixture estimates under `x ↦ 1 - x`, `t ↦ 1 - t`, with the image of the
mixing measure under `l ↦ -l`. -/
@[simp]
lemma isMixtureEstimate_neg_one_sub_iff :
    IsMixtureEstimate π.neg (fun i ↦ 1 - x i) n (1 - t) ↔ IsMixtureEstimate π x n t := by
  simp only [isMixtureEstimate_iff, mixtureBetWealth_neg_one_sub, ← Icc.mem_iff_one_sub_mem]
  refine and_congr_right fun _ ↦ ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · simpa only [mixtureBetWealth_neg_one_sub] using h (1 - θ) (Icc.mem_iff_one_sub_mem.1 hθ)
  · simpa only [← mixtureBetWealth_neg_one_sub π x n (1 - θ), sub_sub_cancel] using
      h (1 - θ) (Icc.mem_iff_one_sub_mem.1 hθ)

/-- **Mixture estimates exist, and they can be chosen as measurable functions of the observations**,
for a finite mixing measure carried by `[-1, 1]`: there are measurable functions `T n` of `n` real
numbers such that `T n (x 0, …, x (n - 1))` is a mixture estimate from the first `n` observations of
`x`, for every `n` and every real sequence `x`. -/
theorem exists_measurable_isMixtureEstimate [IsFiniteMeasure π] (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) :
    ∃ T : (n : ℕ) → (Fin n → ℝ) → ℝ, (∀ n, Measurable (T n)) ∧
      ∀ n (x : ℕ → ℝ), IsMixtureEstimate π x n (T n fun i ↦ x i) := by
  -- complete the `n` observations with zeros
  let e (n : ℕ) (y : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then y ⟨i, h⟩ else 0
  have he (n : ℕ) : Continuous (e n) := continuous_pi fun i ↦ by
    by_cases h : i < n <;> simp only [e, h, dite_true, dite_false] <;> fun_prop
  have hF (n : ℕ) : Continuous (Function.uncurry fun (y : Fin n → ℝ) (θ : Icc (0 : ℝ) 1) ↦
      mixtureBetWealth π (e n y) n θ) :=
    (continuous_mixtureBetWealth hπ n).comp
      (((he n).comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
  have hsel (n : ℕ) := (hF n).exists_measurable_isMinOn fun y ↦ by
    obtain ⟨θ, -, hθ⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ((hF n).comp (Continuous.prodMk_right y)).continuousOn
    exact ⟨θ, hθ⟩
  choose T hTm hT using hsel
  refine ⟨fun n y ↦ T n y, fun n ↦ measurable_subtypeVal.comp (hTm n), fun n x ↦ ?_⟩
  refine (isMixtureEstimate_congr (y := e n fun i ↦ x i) fun i hi ↦ by simp [e, hi]).2 ?_
  exact isMixtureEstimate_iff.2 ⟨(T n _).property, fun θ hθ ↦
    hT n (fun i ↦ x i) (mem_univ (⟨θ, hθ⟩ : Icc (0 : ℝ) 1))⟩

/-! ### Mixing measures that charge both sides of `0` -/

/-- The measure `π` **charges both sides of `0`**: it gives a positive mass to `(0, ε)` and to
`(-ε, 0)`, for every `ε > 0`. This is condition (C) of [EVR26, Note 65, Theorem 3.1]. -/
def ChargesBothSidesOfZero (π : Measure ℝ) : Prop :=
  ∀ ε > 0, 0 < π (Ioo 0 ε) ∧ 0 < π (Ioo (-ε) 0)

lemma chargesBothSidesOfZero_iff :
    ChargesBothSidesOfZero π ↔ ∀ ε > 0, 0 < π (Ioo 0 ε) ∧ 0 < π (Ioo (-ε) 0) :=
  Iff.rfl

/-- A measure charges both sides of `0` exactly when its image under `l ↦ -l` does. -/
@[simp]
lemma chargesBothSidesOfZero_neg_iff :
    ChargesBothSidesOfZero π.neg ↔ ChargesBothSidesOfZero π := by
  simp only [chargesBothSidesOfZero_iff, Measure.neg_apply, neg_Ioo, neg_zero, neg_neg]
  exact forall₂_congr fun _ _ ↦ and_comm

/-- A measure that is invariant under `l ↦ -l` charges both sides of `0` exactly when it charges the
positive side: it gives a positive mass to `(0, ε)` for every `ε > 0`. -/
lemma chargesBothSidesOfZero_iff_of_isNegInvariant [π.IsNegInvariant] :
    ChargesBothSidesOfZero π ↔ ∀ ε > 0, 0 < π (Ioo 0 ε) := by
  have h (ε : ℝ) : π (Ioo (-ε) 0) = π (Ioo 0 ε) := by
    simpa using Measure.measure_neg π (Ioo 0 ε)
  simp only [chargesBothSidesOfZero_iff, h, and_self]

end ProbabilityTheory
