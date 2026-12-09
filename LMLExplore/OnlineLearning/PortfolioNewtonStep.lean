/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.FTRL.Learner
public import LMLExplore.OnlineLearning.FTRL.OnlineNewtonStep
public import LMLExplore.OnlineLearning.Learner.Operations
public import LMLExplore.OnlineLearning.UniversalPortfolio
import LMLExplore.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Portfolio selection with the Online Newton Step

In portfolio selection (`LMLExplore.OnlineLearning.UniversalPortfolio`), the loss of the portfolio
`y ∈ simplex α` at round `t` is `-log (y ⬝ᵥ w t)`, for the market vector `w t`. These losses are
`1`-exp-concave, with gradient `-(x ⬝ᵥ w t)⁻¹ • w t` at `x`. When the gains of the assets lie in
an interval `[c, C]` with `c > 0`, the gradients at the portfolios have Euclidean norm at most
`√k C / c`, with `k` the number of assets, and `|⟪∇ℓ_t(x), u - x⟫| ≤ C / c` for all portfolios
`x` and `u`. The Online Newton Step [Ora, Algorithm 7.6] then has logarithmic regret: this is
[Ora, Section 10.4, Algorithm 10.2]. Its play at round `t` minimizes over the simplex

  `y ↦ λ / 2 * (y ⬝ᵥ y) + ∑ s < t, portfolioSurrogate μ (x s) (w s) y`,

where the quadratic surrogate of the loss of round `s` at the play `x s` is
`portfolioSurrogate μ (x s) (w s) y = -(y ⬝ᵥ w s) / (x s ⬝ᵥ w s) + μ / 2 * r ^ 2` with
`r = (y - x s) ⬝ᵥ w s / (x s ⬝ᵥ w s)`, that is `⟪g s, y⟫ + μ / 2 * ⟪g s, y - x s⟫ ^ 2` for the
gradient `g s` of the loss at `x s`. For `0 < λ` and `0 < μ` with `2 μ C ≤ c`, the regret for the
log losses against every portfolio `u` is at most
`λ / 2 + k / (2 μ) * log (1 + μ n C ^ 2 / (λ c ^ 2))`, that is, against every constantly
rebalanced portfolio `u`,

  `log W_n(u) - log W_n ≤ λ / 2 + k / (2 μ) * log (1 + μ n C ^ 2 / (λ c ^ 2))`.

With [Ora]'s choice `μ = c / (4 C)`, this is [Ora]'s bound
`λ / 2 + 2 k C / c * log (1 + C n / (4 c λ))`; the condition `2 μ C ≤ c` allows the larger
`μ = c / (2 C)`, which halves the leading constant. The bound follows from the logarithmic regret
of the Online Newton Step on exp-concave losses (`regret_le_onlineNewtonStep_of_expConcaveOn`), in
the Euclidean space `EuclideanSpace ℝ α`, where the regularizer is `λ / 2 * ‖y‖ ^ 2`.

The algorithm is the online learner `OnlineLearner.portfolioOnlineNewtonStep λ μ`, whose feedback
is the market vector. It is the black-box reduction (`OnlineLearner.reduce`) to the FTRL learner
for arbitrary losses (`OnlineLearner.regularizedLeader`) of the surrogate losses, which depend on
the plays of the learner.

## Main definitions

* `LMLExplore.OnlineLearning.portfolioSurrogate μ z w`: the quadratic surrogate of the log loss
  `y ↦ -log (y ⬝ᵥ w)` at the portfolio `z`.
* `LMLExplore.OnlineLearning.OnlineLearner.portfolioOnlineNewtonStep λ μ`: the Online Newton Step
  for portfolios, as an online learner whose feedback is the market vector.

## Main statements

* `abs_sub_dotProduct_neg_inv_smul_le`, `dotProduct_self_neg_inv_smul_le`: the bounds on the
  gradients of the log losses when the gains lie in `[c, C]`.
* `regret_neg_log_dotProduct_le_onlineNewtonStep`: [Ora, Section 10.4] the logarithmic regret of
  the Online Newton Step for portfolios.
* `log_portfolioWealth_const_sub_log_portfolioWealth_le_onlineNewtonStep`: the same bound on the
  gap of log-wealths to every constantly rebalanced portfolio.
* `OnlineLearner.run_portfolioOnlineNewtonStep_mem_and_isMinOn`: the plays of the learner are
  portfolios that minimize the objective of the Online Newton Step.
* `OnlineLearner.hasRegretBound_portfolioOnlineNewtonStep`: the regret guarantee of the learner.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Section 10.4, Algorithm 10.2.
-/

public section

open Finset Real WithLp
open scoped RealInnerProductSpace

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α]

/-- The **quadratic surrogate** of the log loss `y ↦ -log (y ⬝ᵥ w)` of portfolio selection at the
portfolio `z`, with curvature `μ`: `⟪g, y⟫ + μ / 2 * ⟪g, y - z⟫ ^ 2` for the gradient
`g = -(z ⬝ᵥ w)⁻¹ • w` of the loss at `z` [Ora, Algorithm 10.2]. -/
noncomputable def portfolioSurrogate (μ : ℝ) (z w y : α → ℝ) : ℝ :=
  -(y ⬝ᵥ w) / (z ⬝ᵥ w) + μ / 2 * ((y - z) ⬝ᵥ w / (z ⬝ᵥ w)) ^ 2

lemma portfolioSurrogate_def (μ : ℝ) (z w y : α → ℝ) :
    portfolioSurrogate μ z w y = -(y ⬝ᵥ w) / (z ⬝ᵥ w) + μ / 2 * ((y - z) ⬝ᵥ w / (z ⬝ᵥ w)) ^ 2 :=
  (rfl)

/-- The quadratic surrogate is continuous in the portfolio. -/
@[fun_prop]
lemma continuous_portfolioSurrogate (μ : ℝ) (z w : α → ℝ) :
    Continuous (portfolioSurrogate μ z w) := by
  have h : portfolioSurrogate μ z w =
      fun y ↦ -(y ⬝ᵥ w) / (z ⬝ᵥ w) + μ / 2 * ((y - z) ⬝ᵥ w / (z ⬝ᵥ w)) ^ 2 :=
    funext (portfolioSurrogate_def μ z w)
  rw [h]
  fun_prop

/-- The inner product with the gradient `-(z ⬝ᵥ w)⁻¹ • w` of the log loss `-log (· ⬝ᵥ w)` at `z`,
in the Euclidean space. -/
private lemma inner_toLp_neg_inv_smul (z w : α → ℝ) (y : EuclideanSpace ℝ α) :
    ⟪toLp 2 (-(z ⬝ᵥ w)⁻¹ • w), y⟫ = -(ofLp y ⬝ᵥ w) / (z ⬝ᵥ w) := by
  rw [EuclideanSpace.inner_toLp_left_eq_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The gradient `-(x ⬝ᵥ w)⁻¹ • w` at `x` of the log loss `-log (· ⬝ᵥ w)` has
`|(u - x) ⬝ᵥ (-(x ⬝ᵥ w)⁻¹ • w)| ≤ C / c` whenever the gains `x ⬝ᵥ w` and `u ⬝ᵥ w` lie in
`[c, C]`, `0 < c`. -/
lemma abs_sub_dotProduct_neg_inv_smul_le {c C : ℝ} (hc : 0 < c) {w x u : α → ℝ}
    (hx : x ⬝ᵥ w ∈ Set.Icc c C) (hu : u ⬝ᵥ w ∈ Set.Icc c C) :
    |(u - x) ⬝ᵥ (-(x ⬝ᵥ w)⁻¹ • w)| ≤ C / c := by
  have hx₀ : 0 < x ⬝ᵥ w := hc.trans_le hx.1
  have hcC : c ≤ C := hx.1.trans hx.2
  have hC : 0 < C := hc.trans_le hcC
  have h1 : 1 ≤ C / c := (one_le_div hc).2 hcC
  have h2 : C ≤ C / c * (x ⬝ᵥ w) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hx.1 hC.le
  rw [dotProduct_smul, smul_eq_mul, sub_dotProduct, neg_mul, inv_mul_eq_div, abs_neg, abs_le,
    le_div_iff₀ hx₀, div_le_iff₀ hx₀]
  constructor <;> nlinarith [hu.1, hu.2]

/-- When the market vector `w` has coordinates in `[c, C]`, `0 < c`, and the gain `x ⬝ᵥ w` is at
least `c`, the gradient `g = -(x ⬝ᵥ w)⁻¹ • w` at `x` of the log loss `-log (· ⬝ᵥ w)` has
`g ⬝ᵥ g ≤ k * (C / c) ^ 2`, with `k` the number of assets. -/
lemma dotProduct_self_neg_inv_smul_le {c C : ℝ} (hc : 0 < c) {w x : α → ℝ}
    (hw : ∀ a, w a ∈ Set.Icc c C) (hx : c ≤ x ⬝ᵥ w) :
    (-(x ⬝ᵥ w)⁻¹ • w) ⬝ᵥ (-(x ⬝ᵥ w)⁻¹ • w) ≤ Fintype.card α * (C / c) ^ 2 := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← sum_const]
  refine sum_le_sum fun a _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul, ← sq, ← div_eq_inv_mul, div_pow, neg_sq]
  gcongr
  · exact hc.le.trans (hw a).1
  · exact (hw a).2

/-- **Logarithmic regret of the Online Newton Step for portfolios** [Ora, Section 10.4,
Algorithm 10.2]. Let the market vectors `w t` have coordinates in `[c, C]`, `0 < c`, for `t < n`.
Let the portfolios `x t ∈ simplex α`, `t ≤ n`, minimize over the simplex the objective
`y ↦ λ / 2 * (y ⬝ᵥ y) + ∑ s < t, portfolioSurrogate μ (x s) (w s) y` of the Online Newton Step,
with `0 < λ`, `0 < μ` and `2 μ C ≤ c`. Then for every portfolio `u ∈ simplex α`, with `k` the
number of assets, the regret of the portfolios `x t` against `u` for the log losses
`y ↦ -log (y ⬝ᵥ w t)` is at most `λ / 2 + k / (2 μ) * log (1 + μ n C ^ 2 / (λ c ^ 2))`. -/
theorem regret_neg_log_dotProduct_le_onlineNewtonStep {c C lam μ : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hμ : 0 < μ) (hμc : 2 * μ * C ≤ c) (w x : ℕ → α → ℝ)
    {u : α → ℝ} {n : ℕ} (hw : ∀ t < n, ∀ a, w t a ∈ Set.Icc c C)
    (hx : ∀ t ≤ n, x t ∈ simplex α)
    (hmin : ∀ t ≤ n, IsMinOn
      (fun y ↦ lam / 2 * (y ⬝ᵥ y) + ∑ s ∈ range t, portfolioSurrogate μ (x s) (w s) y)
      (simplex α) (x t))
    (hu : u ∈ simplex α) :
    regret (fun t y ↦ -log (y ⬝ᵥ w t)) x u n ≤
      lam / 2 + Fintype.card α / (2 * μ) * log (1 + μ * n * C ^ 2 / (lam * c ^ 2)) := by
  -- the gains of the portfolios lie in `[c, C]`
  have hdot (t : ℕ) (ht : t < n) {v : α → ℝ} (hv : v ∈ simplex α) : v ⬝ᵥ w t ∈ Set.Icc c C :=
    dotProduct_mem_Icc_of_mem_simplex hv (hw t ht)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [regret_zero] using (by positivity : (0 : ℝ) ≤ lam / 2)
  have : Nonempty α := nonempty_of_mem_simplex hu
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hcC : c ≤ C := (hw 0 hn a₀).1.trans (hw 0 hn a₀).2
  have hC : 0 < C := hc.trans_le hcC
  -- Step 1: transport to the Euclidean space, with the plays `xE t`, the gradients `gE t` of the
  -- losses `ℓE t` at the plays, and the simplex `V`
  set V : Set (EuclideanSpace ℝ α) := ofLp ⁻¹' simplex α
  set W : ℕ → EuclideanSpace ℝ α →L[ℝ] ℝ := fun t ↦ innerSL ℝ (toLp 2 (w t)) with hW
  set ℓE : ℕ → EuclideanSpace ℝ α → ℝ := fun t y ↦ -log (W t y) with hℓE
  set xE : ℕ → EuclideanSpace ℝ α := fun t ↦ toLp 2 (x t) with hxE
  set gE : ℕ → EuclideanSpace ℝ α := fun t ↦ toLp 2 (-(x t ⬝ᵥ w t)⁻¹ • w t) with hgE
  have hW_apply (t : ℕ) (y : EuclideanSpace ℝ α) : W t y = ofLp y ⬝ᵥ w t := by
    rw [hW, innerSL_apply_apply, EuclideanSpace.inner_toLp_left_eq_dotProduct]
  -- `V` is the preimage of the simplex by `WithLp.linearEquiv`, whose underlying map is `ofLp`
  have hV : Convex ℝ V :=
    (convex_simplex (α := α)).linear_preimage (WithLp.linearEquiv 2 ℝ (α → ℝ)).toLinearMap
  have hVW : ∀ t < n, V ⊆ {y | 0 < W t y} := fun t ht y hy ↦ by
    rw [Set.mem_ofPred_eq, hW_apply]
    exact hc.trans_le (hdot t ht hy).1
  -- Step 2: the hypotheses of the logarithmic regret of the ONS on exp-concave losses
  have hμαB : 2 * μ ≤ min 1 (C / c)⁻¹ := by
    rw [inv_div, le_min_iff, le_div_iff₀ hC]
    exact ⟨by nlinarith [div_le_one_of_le₀ hcC hC.le], hμc⟩
  have hℓ : ∀ t < n, ExpConcaveOn V 1 (ℓE t) := fun t ht ↦
    (W t).toLinearMap.expConcaveOn_neg_log.subset (hVW t ht) hV
  have hgℓ : ∀ t < n, HasSubgradientWithinAt (ℓE t) (innerSL ℝ (gE t)) V (xE t) := by
    intro t ht
    have h_eq : innerSL ℝ (gE t) = -((W t (xE t))⁻¹ • W t) := by
      ext y
      rw [innerSL_apply_apply, hgE, inner_toLp_neg_inv_smul, neg_apply, smul_apply, hW_apply,
        hW_apply, hxE, ofLp_toLp, smul_eq_mul]
      ring
    -- the gradient of a convex function is a subgradient
    rw [h_eq]
    exact ((W t).hasFDerivAt.log (hVW t ht (hx t ht.le)).ne').fun_neg.hasSubgradientWithinAt
      ((hℓ t ht).convexOn one_pos) (hx t ht.le)
  have hgB : ∀ t < n, |⟪gE t, toLp 2 u - xE t⟫| ≤ C / c := fun t ht ↦ by
    rw [hgE, EuclideanSpace.inner_toLp_left_eq_dotProduct, hxE, ofLp_sub, ofLp_toLp, ofLp_toLp]
    exact abs_sub_dotProduct_neg_inv_smul_le hc (hdot t ht (hx t ht.le)) (hdot t ht hu)
  have hg : ∀ t < n, ‖gE t‖ ≤ √(Fintype.card α) * (C / c) := fun t ht ↦ by
    have h := EuclideanSpace.norm_toLp_le_abs_of_dotProduct_le_sq
      (u := -(x t ⬝ᵥ w t)⁻¹ • w t) (L := √(Fintype.card α) * (C / c)) (by
        rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
        exact dotProduct_self_neg_inv_smul_le hc (hw t ht) (hdot t ht (hx t ht.le)).1)
    rwa [abs_of_nonneg (by positivity)] at h
  -- the objective of the ONS in the Euclidean space is that of the portfolios
  have h_obj (t : ℕ) (y : EuclideanSpace ℝ α) : lam / 2 * ‖y‖ ^ 2 +
      ∑ s ∈ range t, (⟪gE s, y⟫ + μ / 2 * ⟪gE s, y - xE s⟫ ^ 2) =
      lam / 2 * (ofLp y ⬝ᵥ ofLp y) + ∑ s ∈ range t, portfolioSurrogate μ (x s) (w s) (ofLp y) := by
    rw [EuclideanSpace.dotProduct_ofLp_self]
    simp only [hgE, inner_toLp_neg_inv_smul, hxE, ofLp_sub, portfolioSurrogate_def,
      sub_dotProduct, neg_div, neg_sq]
  have hmin' : ∀ t ≤ n, IsMinOn (fun y ↦ lam / 2 * ‖y‖ ^ 2 +
      ∑ s ∈ range t, (⟪gE s, y⟫ + μ / 2 * ⟪gE s, y - xE s⟫ ^ 2)) V (xE t) := by
    intro t ht
    rw [isMinOn_iff]
    intro y hy
    rw [h_obj, h_obj, hxE, ofLp_toLp]
    exact isMinOn_iff.mp (hmin t ht) _ hy
  -- Step 3: the regret of the ONS is the regret of portfolio selection
  have h := regret_le_onlineNewtonStep_of_expConcaveOn hV hlam hμ hμαB ℓE gE xE hℓ hgℓ hgB hg hx
    hmin' (u := toLp 2 u) hu
  have h_regret : regret ℓE xE (toLp 2 u) n = regret (fun t y ↦ -log (y ⬝ᵥ w t)) x u n := by
    simp only [regret_def, hℓE, hW_apply, hxE]
  rw [h_regret, finrank_euclideanSpace] at h
  refine h.trans ?_
  -- Step 4: `‖u‖ ^ 2 ≤ 1` on the simplex, and `L ^ 2 = k (C / c) ^ 2`
  have hu_sq : ‖(toLp 2 u : EuclideanSpace ℝ α)‖ ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.dotProduct_ofLp_self, ofLp_toLp]
    exact dotProduct_self_le_one_of_mem_simplex hu
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h_arg : μ * n * (√(Fintype.card α) * (C / c)) ^ 2 / (lam * Fintype.card α) =
      μ * n * C ^ 2 / (lam * c ^ 2) := by
    rw [mul_pow, sq_sqrt hk.le]
    field_simp
  rw [h_arg]
  nlinarith [sq_nonneg ‖xE 0‖]

/-- **Logarithmic regret of the Online Newton Step for portfolios**, in wealth form [Ora,
Section 10.4, Algorithm 10.2]. Under the hypotheses of
`regret_neg_log_dotProduct_le_onlineNewtonStep`, for every portfolio `u ∈ simplex α`, with `k` the
number of assets,
`log W_n(u) - log W_n ≤ λ / 2 + k / (2 μ) * log (1 + μ n C ^ 2 / (λ c ^ 2))`,
where `W_n(u)` and `W_n` are the wealths of the constantly rebalanced portfolio `u` and of the
portfolios `x t`. -/
theorem log_portfolioWealth_const_sub_log_portfolioWealth_le_onlineNewtonStep {c C lam μ : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hμ : 0 < μ) (hμc : 2 * μ * C ≤ c) (w x : ℕ → α → ℝ)
    {u : α → ℝ} {n : ℕ} (hw : ∀ t < n, ∀ a, w t a ∈ Set.Icc c C)
    (hx : ∀ t ≤ n, x t ∈ simplex α)
    (hmin : ∀ t ≤ n, IsMinOn
      (fun y ↦ lam / 2 * (y ⬝ᵥ y) + ∑ s ∈ range t, portfolioSurrogate μ (x s) (w s) y)
      (simplex α) (x t))
    (hu : u ∈ simplex α) :
    log (portfolioWealth w (fun _ ↦ u) n) - log (portfolioWealth w x n) ≤
      lam / 2 + Fintype.card α / (2 * μ) * log (1 + μ * n * C ^ 2 / (lam * c ^ 2)) := by
  have hpos {t : ℕ} (ht : t < n) {v : α → ℝ} (hv : v ∈ simplex α) : 0 < v ⬝ᵥ w t :=
    hc.trans_le (dotProduct_mem_Icc_of_mem_simplex hv (hw t ht)).1
  rw [← regret_neg_log_dotProduct_eq_log_sub_log (fun t ht ↦ (hpos ht (hx t ht.le)).ne')
    (fun t ht ↦ (hpos ht hu).ne')]
  exact regret_neg_log_dotProduct_le_onlineNewtonStep hc hlam hμ hμc w x hw hx hmin hu

namespace OnlineLearner

variable {κ : Type*}

/-- The **Online Newton Step for portfolios** [Ora, Algorithm 10.2] with regularization `λ` and
curvature `μ`, as an online learner whose feedback is the market vector: at round `t`, it plays a
portfolio that minimizes over the simplex the objective
`y ↦ λ / 2 * (y ⬝ᵥ y) + ∑ s < t, portfolioSurrogate μ (x s) (w s) y` of its past plays `x s` and
market vectors `w s` (`run_portfolioOnlineNewtonStep_mem_and_isMinOn`). It is the reduction to the
FTRL learner for arbitrary losses on the simplex, fed the quadratic surrogates of the log losses at
its own plays. It ignores the contexts. -/
noncomputable def portfolioOnlineNewtonStep (lam μ : ℝ) : OnlineLearner κ (α → ℝ) (α → ℝ) :=
  (regularizedLeader (simplex α) (fun _ y ↦ lam / 2 * (y ⬝ᵥ y)) 0).reduce id
    (portfolioSurrogate μ)

/-- The plays of the Online Newton Step for portfolios are portfolios that minimize over the
simplex the objective of the Online Newton Step: the regularizer `λ / 2 * (y ⬝ᵥ y)` plus the
quadratic surrogates of the log losses of the past rounds at the past plays. -/
theorem run_portfolioOnlineNewtonStep_mem_and_isMinOn [Nonempty α] (lam μ : ℝ) (c : ℕ → κ)
    (w : ℕ → α → ℝ) (t : ℕ) :
    (portfolioOnlineNewtonStep lam μ).run c w t ∈ simplex α ∧
      IsMinOn (fun y ↦ lam / 2 * (y ⬝ᵥ y) + ∑ s ∈ range t,
        portfolioSurrogate μ ((portfolioOnlineNewtonStep lam μ).run c w s) (w s) y)
        (simplex α) ((portfolioOnlineNewtonStep lam μ).run c w t) := by
  set A : OnlineLearner κ ((α → ℝ) → ℝ) (α → ℝ) :=
    regularizedLeader (simplex α) (fun _ y ↦ lam / 2 * (y ⬝ᵥ y)) 0
  set g := A.closedLoopFeedback c fun s z ↦ portfolioSurrogate μ z (w s)
  have hrun (s : ℕ) : (portfolioOnlineNewtonStep lam μ).run c w s = A.run c g s :=
    run_reduce A id _ c w s
  have hg (s : ℕ) : g s = portfolioSurrogate μ (A.run c g s) (w s) :=
    A.closedLoopFeedback_eq c _ s
  simp only [hrun, ← hg]
  exact run_regularizedLeader_mem_and_isMinOn_of_isCompact (isCompact_simplex α)
    (simplex_nonempty α) c g (by fun_prop) fun s _ ↦ by rw [hg s]; fun_prop

/-- **Regret guarantee of the Online Newton Step for portfolios** [Ora, Section 10.4,
Algorithm 10.2]. For `0 < c`, `0 < λ` and `0 < μ` with `2 μ C ≤ c`, against every sequence of
market vectors with coordinates in `[c, C]`, the regret of the learner for the log losses
`y ↦ -log (y ⬝ᵥ w t)` against every portfolio of the simplex is at most
`λ / 2 + k / (2 μ) * log (1 + μ n C ^ 2 / (λ c ^ 2))` after `n` rounds, with `k` the number of
assets. -/
theorem hasRegretBound_portfolioOnlineNewtonStep {c C lam μ : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hμ : 0 < μ) (hμc : 2 * μ * C ≤ c) :
    (portfolioOnlineNewtonStep lam μ : OnlineLearner κ (α → ℝ) (α → ℝ)).HasRegretBound
      (fun w y ↦ -log (y ⬝ᵥ w)) (fun _ w ↦ ∀ a, w a ∈ Set.Icc c C) (simplex α)
      (fun n _ _ _ ↦ lam / 2 + Fintype.card α / (2 * μ) * log (1 + μ * n * C ^ 2 / (lam * c ^ 2)))
      := by
  refine hasRegretBound_iff.mpr fun ctx w n hw u hu ↦ ?_
  have : Nonempty α := nonempty_of_mem_simplex hu
  have hx (t : ℕ) := run_portfolioOnlineNewtonStep_mem_and_isMinOn lam μ ctx w t
  exact regret_neg_log_dotProduct_le_onlineNewtonStep hc hlam hμ hμc w _ hw (fun t _ ↦ (hx t).1)
    (fun t _ ↦ (hx t).2) hu

end OnlineLearner

end LMLExplore.OnlineLearning
