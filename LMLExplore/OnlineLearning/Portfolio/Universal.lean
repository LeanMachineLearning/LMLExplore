/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.Portfolio.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import LMLExplore.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cover's universal portfolio

For a prior `F` on the simplex `simplex α`, Cover's `F`-weighted portfolio [Cov91]
[Ora, Algorithm 10.1] plays at round `t` the mean of the constantly rebalanced portfolios `u`
weighted by `F` and by their wealths `W t u = portfolioWealth w (fun _ ↦ u) t` so far:
`x t = (∫ u * W t u dF(u)) / ∫ W t dF`, written coordinatewise in `universalPortfolio F w t`.

Its wealth after `n` rounds is the mean under `F` of the wealths of the constantly rebalanced
portfolios, `∫ W n dF` [Ora, (10.3)], for every sequence of market vectors with nonnegative
coordinates (`portfolioWealth_universalPortfolio`). The identity holds also when the wealth
vanishes: if `∫ W t dF = 0`, the play `x t` is `0`, outside the simplex, but the wealth stays
`0 = ∫ W n dF`.

Expanding the wealths into sums over the sequences `j : Fin n → α` of stocks
(`portfolioWealth_const_eq_sum`) bounds the ratio of the wealth of a constantly rebalanced
portfolio `u` to that of the universal portfolio by its value on the Kelly market vectors, which
reward a single stock `j t` at each round: the largest of the ratios
`(∏ t, u (j t)) / ∫ ∏ t, v (j t) dF(v)` [Ora, Lemma 10.6]. The market vectors disappear from the
bound, so the regret of the universal portfolio is at most its regret on the Kelly markets.

## Main definitions

* `LMLExplore.OnlineLearning.universalPortfolio F w t`: Cover's `F`-weighted portfolio of round
  `t` on the market vectors `w`.

## Main statements

* `universalPortfolio_mem_simplex`: the plays lie in the simplex while the mean wealth is nonzero.
* `portfolioWealth_universalPortfolio`: [Ora, (10.3)] the wealth of the universal portfolio is the
  mean under the prior of the wealths of the constantly rebalanced portfolios.
* `integral_portfolioWealth_const_eq_sum`: that mean as a sum over the sequences of stocks.
* `portfolioWealth_le_mul_portfolioWealth_universalPortfolio`: if
  `∏ t, u (j t) ≤ C * ∫ ∏ t, v (j t) dF(v)` for every sequence `j` of stocks, then the wealth of `u`
  is at most `C` times that of the universal portfolio.
* `portfolioWealth_div_portfolioWealth_universalPortfolio_le`: [Ora, Lemma 10.6] the ratio of the
  wealths is at most the largest of the ratios `(∏ t, u (j t)) / ∫ ∏ t, v (j t) dF(v)`.

## Implementation notes

The prior is a measure on `α → ℝ` concentrated on the simplex, rather than a measure on the
subtype, so that the plays are means in the ambient space. The plays are defined coordinatewise,
with real-valued integrals.

[Ora] derives Lemma 10.6 from the mediant inequality [Ora, Lemma 10.5]
(`Finset.sum_div_sum_le_sup'_div`), and so does
`portfolioWealth_div_portfolioWealth_universalPortfolio_le`.
The form `portfolioWealth_le_mul_portfolioWealth_universalPortfolio` with a constant `C` needs no
assumption on the prior, and it is the form that bounds the regret through the method of types.

## References

* [Cov91] T. M. Cover, *Universal portfolios*, Mathematical Finance 1(1), 1991.
* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset MeasureTheory

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α] {F : Measure (α → ℝ)} {w : ℕ → α → ℝ} {n t : ℕ}

/-- **Cover's `F`-weighted universal portfolio** [Cov91] [Ora, Algorithm 10.1]: for a prior `F` on
the simplex, the play of round `t` is the mean of the constantly rebalanced portfolios `u` under `F`
weighted by their wealths after the rounds `s < t`, `(∫ u * W t u dF(u)) / ∫ W t dF` with
`W t u = portfolioWealth w (fun _ ↦ u) t`, written coordinatewise. -/
noncomputable def universalPortfolio (F : Measure (α → ℝ)) (w : ℕ → α → ℝ) (t : ℕ) : α → ℝ :=
  fun a ↦ (∫ u, u a * portfolioWealth w (fun _ ↦ u) t ∂F) /
    ∫ u, portfolioWealth w (fun _ ↦ u) t ∂F

@[simp]
lemma universalPortfolio_apply (F : Measure (α → ℝ)) (w : ℕ → α → ℝ) (t : ℕ) (a : α) :
    universalPortfolio F w t a = (∫ u, u a * portfolioWealth w (fun _ ↦ u) t ∂F) /
      ∫ u, portfolioWealth w (fun _ ↦ u) t ∂F := (rfl)

/-- The first play of the universal portfolio is the mean of the prior. -/
@[simp]
lemma universalPortfolio_zero [IsProbabilityMeasure F] (w : ℕ → α → ℝ) :
    universalPortfolio F w 0 = fun a ↦ ∫ u, u a ∂F := by
  funext a
  simp [universalPortfolio_apply]

/-- The play of round `t` of the universal portfolio depends only on the market vectors of the
rounds `s < t`. -/
lemma universalPortfolio_congr {w' : ℕ → α → ℝ} (h : ∀ s < t, w s = w' s) :
    universalPortfolio F w t = universalPortfolio F w' t := by
  have hW (u : α → ℝ) : portfolioWealth w (fun _ ↦ u) t = portfolioWealth w' (fun _ ↦ u) t :=
    portfolioWealth_congr h fun _ _ ↦ rfl
  funext a
  simp_rw [universalPortfolio_apply, hW]

/-- A continuous function bounded on the simplex is integrable under a finite prior concentrated
on the simplex. -/
private lemma integrable_of_continuous_of_abs_le [IsFiniteMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) {f : (α → ℝ) → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ u ∈ simplex α, |f u| ≤ B) : Integrable f F :=
  .of_bound hf.aestronglyMeasurable B (hF.mono fun u hu ↦ (Real.norm_eq_abs _).trans_le (hB u hu))

/-- Under a finite prior concentrated on the simplex and on market vectors with nonnegative
coordinates, the coordinate `a` of the constantly rebalanced portfolios times their wealths is
integrable. -/
private lemma integrable_apply_mul_portfolioWealth_const [IsFiniteMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ s < t, 0 ≤ w s) (a : α) :
    Integrable (fun u ↦ u a * portfolioWealth w (fun _ ↦ u) t) F := by
  refine integrable_of_continuous_of_abs_le hF
    ((continuous_apply a).mul (continuous_portfolioWealth_const w t))
    (B := ∏ s ∈ range t, ∑ a, w s a) fun u hu ↦ ?_
  have hW := portfolioWealth_nonneg hw fun _ _ ↦ simplex_subset_nonneg hu
  rw [abs_mul, abs_of_nonneg hW, abs_of_nonneg ((simplex_subset_Icc hu).1 a)]
  exact mul_le_of_le_one_left hW ((simplex_subset_Icc hu).2 a) |>.trans
    (portfolioWealth_le_prod_sum hw fun _ _ ↦ hu)

/-- Under a finite prior concentrated on the simplex and on market vectors with nonnegative
coordinates, the wealth of the constantly rebalanced portfolios is integrable. -/
private lemma integrable_portfolioWealth_const [IsFiniteMeasure F] (hF : ∀ᵐ u ∂F, u ∈ simplex α)
    (hw : ∀ s < t, 0 ≤ w s) : Integrable (fun u ↦ portfolioWealth w (fun _ ↦ u) t) F := by
  refine integrable_of_continuous_of_abs_le hF (continuous_portfolioWealth_const w t)
    (B := ∏ s ∈ range t, ∑ a, w s a) fun u hu ↦ ?_
  rw [abs_of_nonneg (portfolioWealth_nonneg hw fun _ _ ↦ simplex_subset_nonneg hu)]
  exact portfolioWealth_le_prod_sum hw fun _ _ ↦ hu

/-- The numerator of the coordinate `a` of the play of the universal portfolio is that coordinate
times the mean wealth, also when the mean wealth vanishes. -/
private lemma integral_apply_mul_portfolioWealth_const [IsFiniteMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ s < t, 0 ≤ w s) (a : α) :
    ∫ u, u a * portfolioWealth w (fun _ ↦ u) t ∂F =
      universalPortfolio F w t a * ∫ u, portfolioWealth w (fun _ ↦ u) t ∂F := by
  rw [universalPortfolio_apply, div_mul_cancel_of_imp fun h ↦ ?_]
  -- a vanishing mean wealth vanishes almost everywhere
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (hF.mono fun u hu ↦
    portfolioWealth_nonneg hw fun _ _ ↦ simplex_subset_nonneg hu)
    (integrable_portfolioWealth_const hF hw)).1 h
  exact integral_eq_zero_of_ae (h0.mono fun u hu ↦ by
    simp only [Pi.zero_apply] at hu ⊢
    rw [hu, mul_zero])

/-- The mean wealth of round `t + 1` is `∑ a, w t a * ∫ u a * W t u dF(u)`. -/
private lemma integral_portfolioWealth_const_succ [IsFiniteMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ s < t, 0 ≤ w s) :
    ∫ u, portfolioWealth w (fun _ ↦ u) (t + 1) ∂F =
      ∑ a, w t a * ∫ u, u a * portfolioWealth w (fun _ ↦ u) t ∂F := by
  have h (u : α → ℝ) : portfolioWealth w (fun _ ↦ u) (t + 1) =
      ∑ a, w t a * (u a * portfolioWealth w (fun _ ↦ u) t) := by
    rw [portfolioWealth_succ, dotProduct, mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun a _ ↦
    (integrable_apply_mul_portfolioWealth_const hF hw a).const_mul _]
  simp_rw [integral_const_mul]

/-- **The plays of the universal portfolio are portfolios**: under a finite measure `F`
concentrated on the simplex and on market vectors with nonnegative coordinates in the rounds
`s < t`, the play of round `t` lies in the simplex if the mean wealth `∫ W t dF` is nonzero. -/
theorem universalPortfolio_mem_simplex [IsFiniteMeasure F] (hF : ∀ᵐ u ∂F, u ∈ simplex α)
    (hw : ∀ s < t, 0 ≤ w s) (h : ∫ u, portfolioWealth w (fun _ ↦ u) t ∂F ≠ 0) :
    universalPortfolio F w t ∈ simplex α := by
  have hW := hF.mono fun u hu ↦ portfolioWealth_nonneg hw fun _ _ ↦ simplex_subset_nonneg hu
  refine mem_simplex_iff.2
    ⟨fun a ↦ div_nonneg (integral_nonneg_of_ae ?_) (integral_nonneg_of_ae hW), ?_⟩
  · filter_upwards [hF, hW] with u hu hWu
    exact mul_nonneg ((simplex_subset_Icc hu).1 a) hWu
  · simp_rw [universalPortfolio_apply, ← sum_div]
    rw [div_eq_one_iff_eq h, ← integral_finsetSum _ fun a _ ↦
      integrable_apply_mul_portfolioWealth_const hF hw a]
    refine integral_congr_ae (hF.mono fun u hu ↦ ?_)
    simp only [← sum_mul, (mem_simplex_iff.1 hu).2, one_mul]

/-- **The wealth of the universal portfolio** [Cov91] [Ora, (10.3)]: under a probability measure
`F` concentrated on the simplex and on market vectors with nonnegative coordinates, the wealth of
the universal portfolio after `n` rounds is the mean under `F` of the wealths of the constantly
rebalanced portfolios. -/
theorem portfolioWealth_universalPortfolio [IsProbabilityMeasure F] (hF : ∀ᵐ u ∂F, u ∈ simplex α)
    (hw : ∀ t < n, 0 ≤ w t) :
    portfolioWealth w (universalPortfolio F w) n = ∫ u, portfolioWealth w (fun _ ↦ u) n ∂F := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw' : ∀ t < n, 0 ≤ w t := fun t ht ↦ hw t (by omega)
    rw [portfolioWealth_succ, ih hw', integral_portfolioWealth_const_succ hF hw', dotProduct,
      mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [integral_apply_mul_portfolioWealth_const hF hw' a]
    ring

/-- **The mean wealth of the constantly rebalanced portfolios as a sum over the sequences of
stocks**: under a finite measure `F` concentrated on the simplex, the mean under `F` of the wealths
after `n` rounds is the sum over the sequences `j : Fin n → α` of the product of the gains
`w t (j t)` times the moment `∫ ∏ t, v (j t) dF(v)`. -/
theorem integral_portfolioWealth_const_eq_sum [IsFiniteMeasure F] (hF : ∀ᵐ u ∂F, u ∈ simplex α)
    (w : ℕ → α → ℝ) (n : ℕ) :
    ∫ u, portfolioWealth w (fun _ ↦ u) n ∂F =
      ∑ j : Fin n → α, (∏ t : Fin n, w t (j t)) * ∫ v, ∏ t, v (j t) ∂F := by
  simp_rw [portfolioWealth_const_eq_sum]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_of_continuous_of_abs_le hF (by fun_prop)
    (B := 1) fun v hv ↦ ?_).const_mul _]
  · simp_rw [integral_const_mul]
  · rw [abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ by
      rw [abs_of_nonneg ((simplex_subset_Icc hv).1 (j t))]
      exact (simplex_subset_Icc hv).2 (j t)

/-- **The wealth of a constantly rebalanced portfolio against that of the universal portfolio**:
under a probability measure `F` concentrated on the simplex and on market vectors with nonnegative
coordinates, if `∏ t, u (j t) ≤ C * ∫ ∏ t, v (j t) dF(v)` for every sequence `j : Fin n → α` of
stocks, then the wealth of `u` after `n` rounds is at most `C` times that of the universal
portfolio. -/
theorem portfolioWealth_le_mul_portfolioWealth_universalPortfolio [IsProbabilityMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ t < n, 0 ≤ w t) {u : α → ℝ} {C : ℝ}
    (hC : ∀ j : Fin n → α, ∏ t, u (j t) ≤ C * ∫ v, ∏ t, v (j t) ∂F) :
    portfolioWealth w (fun _ ↦ u) n ≤ C * portfolioWealth w (universalPortfolio F w) n := by
  rw [portfolioWealth_universalPortfolio hF hw, integral_portfolioWealth_const_eq_sum hF,
    portfolioWealth_const_eq_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC j) (prod_nonneg fun t _ ↦ hw t t.isLt (j t))

/-- **The ratio of the wealths of a constantly rebalanced portfolio and of the universal
portfolio** [Ora, Lemma 10.6]: under a probability measure `F` concentrated on the simplex and on
market vectors with nonnegative coordinates, for a portfolio `u` with nonnegative coordinates such
that `∏ t, u (j t) = 0` for every sequence `j : Fin n → α` of stocks with
`∫ ∏ t, v (j t) dF(v) = 0`, the ratio of the wealth of `u` after `n` rounds to that of the
universal portfolio is at most the largest of the ratios `(∏ t, u (j t)) / ∫ ∏ t, v (j t) dF(v)`,
the ratios of the wealths on the Kelly market vectors. The hypothesis on the vanishing moments
replaces the convention `a / 0 = ∞` of [Ora]. -/
theorem portfolioWealth_div_portfolioWealth_universalPortfolio_le [Nonempty α]
    [IsProbabilityMeasure F] (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ t < n, 0 ≤ w t) {u : α → ℝ}
    (hu : 0 ≤ u) (hF0 : ∀ j : Fin n → α, ∫ v, ∏ t, v (j t) ∂F = 0 → ∏ t, u (j t) = 0) :
    portfolioWealth w (fun _ ↦ u) n / portfolioWealth w (universalPortfolio F w) n ≤
      univ.sup' univ_nonempty fun j : Fin n → α ↦ (∏ t, u (j t)) / ∫ v, ∏ t, v (j t) ∂F := by
  have hP (j : Fin n → α) : 0 ≤ ∏ t : Fin n, w t (j t) := prod_nonneg fun t _ ↦ hw t t.isLt (j t)
  have hI (j : Fin n → α) : 0 ≤ ∫ v, ∏ t, v (j t) ∂F :=
    integral_nonneg_of_ae (hF.mono fun v hv ↦ prod_nonneg fun t _ ↦ (simplex_subset_Icc hv).1 (j t))
  rw [portfolioWealth_universalPortfolio hF hw, integral_portfolioWealth_const_eq_sum hF,
    portfolioWealth_const_eq_sum]
  refine (sum_div_sum_le_sup'_div univ_nonempty (fun j _ ↦ mul_nonneg (hP j) (hI j))
    fun j _ h ↦ ?_).trans (sup'_mono_fun fun j _ ↦ ?_)
  · rcases mul_eq_zero.1 h with h | h
    · rw [h, zero_mul]
    · rw [hF0 j h, mul_zero]
  · -- the gains of the sequence `j` cancel, unless they vanish
    rcases (hP j).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_div]
      exact div_nonneg (prod_nonneg fun t _ ↦ hu (j t)) (hI j)
    · rw [mul_div_mul_left _ _ h.ne']

end LMLExplore.OnlineLearning
