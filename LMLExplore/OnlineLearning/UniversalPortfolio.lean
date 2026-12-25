/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.AggregatingAlgorithm
public import LMLExplore.Probability.Distributions.Dirichlet
import LMLExplore.Analysis.SpecialFunctions.Gamma.Inequalities
import LMLExplore.Data.Nat.Choose.Bounds
import LMLExplore.InformationTheory.KrichevskyTrofimov
import LMLExplore.InformationTheory.MethodOfTypes
import LMLExplore.MeasureTheory.Function.LocallyIntegrable
import LMLExplore.MeasureTheory.SpecificCodomains.Pi

/-!
# Portfolio selection and Cover's universal portfolio

In **portfolio selection** [Ora, §10.1], a market of finitely many assets `α` reveals at each round
`t` a market vector `w t : α → ℝ`, nonnegative, whose coordinates are the ratios of the closing and
opening prices of the assets. Before seeing it, the investor chooses a portfolio `x t`, a point of
`simplex α` giving the fractions of the current wealth invested in each asset. From an initial
wealth `1`, the wealth after `n` rounds is `portfolioWealth w x n = ∏ t < n, ⟨x t, w t⟩`, and that
of the constantly rebalanced portfolio `u` is `portfolioWealth w (fun _ ↦ u) n`. The regret against
`u` is the logarithm of the ratio of the two wealths, which is the regret for the log losses
`-log ⟨·, w t⟩` when no gain vanishes (`regret_neg_log_dotProduct_eq_log_sub_log`).

For a prior `F` on the portfolios, concentrated on the simplex, **Cover's universal portfolio**
[Cov91] [Ora, Algorithm 10.1] plays the mean of the portfolios weighted by their past wealth:
`x t = (∫ portfolioWealth w (fun _ ↦ u) t dF(u))⁻¹ • ∫ portfolioWealth w (fun _ ↦ u) t • u dF(u)`.
Its wealth is the mean under the prior of the wealths of the constantly rebalanced portfolios
[Ora, (10.3)]: `portfolioWealth w x n = ∫ portfolioWealth w (fun _ ↦ u) n dF(u)`. Expanding both
wealths as sums over the sequences `j : Fin n → α` of assets, the ratio of the wealth of `u` to
that of the universal portfolio is at most the largest of the ratios
`∏ i, u (j i) / ∫ ∏ i, y (j i) dF(y)` [Ora, Lemma 10.6]: these are the ratios of the wealths on
the *Kelly markets* `w i = Pi.single (j i) 1`, which are therefore the worst markets.

For the Dirichlet prior of parameters `1 / 2` and for the uniform prior on the simplex of `k`
assets, the ratio on a Kelly market is bounded through the method of types: the wealth
`∏ i, u (j i)` of `u` on the market `j` is at most `∏ a, (N a / n) ^ N a`, where `N a` is the number
of rounds whose asset is `a` [Ora, Lemma 10.3], and the mean `∫ ∏ i, y (j i) dF(y)` is a moment of
the Dirichlet law. With the vertex lemma for the Dirichlet prior and the multinomial bound for the
uniform prior, this gives [Ora, Theorem 10.1]: the wealth of every constantly rebalanced portfolio
is at most `√π Γ(n + k / 2) / (Γ(k / 2) Γ(n + 1 / 2))`, respectively `binom(n + k - 1, k - 1)`,
times that of the universal portfolio, and the regret is at most
`(k - 1) / 2 * log (n / ((k - 1) / 2) + 1) + k / 2 - 1 + log (π / 2) / 2`, respectively
`(k - 1) * (log (n / (k - 1) + 1) + 1)`.

The universal portfolio is an instance of the Aggregating Algorithm
(`LMLExplore.OnlineLearning.AggregatingAlgorithm`) with the log loss, the mean as substitution
function and the temperature `1`, whose Gibbs measure has the density `exp (log wealth) = wealth`
against the prior (`OnlineLearner.run_aggregating_id_eq_run_universalPortfolio`), as long as the
gains of the portfolios are positive almost surely under the prior. The statements of this file are
proved directly from the definition of the plays, and hold without this positivity.

## Main definitions

* `LMLExplore.OnlineLearning.portfolioWealth w x n`: the wealth after `n` rounds of the portfolios
  `x t` on the market vectors `w t`.
* `LMLExplore.OnlineLearning.OnlineLearner.universalPortfolio F`: Cover's universal portfolio with
  the prior `F`, as an online learner whose feedback is the market vector.

## Main statements

* `regret_neg_log_dotProduct_eq_log_sub_log`: [Ora, (10.1)] the regret for the log losses is the
  logarithm of the ratio of the wealths.
* `portfolioWealth_eq_integral`: [Ora, (10.3)] the wealth of the universal portfolio is the mean of
  the wealths of the constantly rebalanced portfolios under the prior.
* `portfolioWealth_const_le_mul_portfolioWealth`: the Kelly markets are the worst markets for the
  universal portfolio, in multiplicative form.
* `portfolioWealth_const_div_portfolioWealth_le_iSup`: [Ora, Lemma 10.6] the ratio of the wealth of
  a constantly rebalanced portfolio to that of the universal portfolio is at most the largest of the
  ratios of their wealths on the Kelly markets.
* `portfolioWealth_const_le_mul_portfolioWealth_dirichletMeasurePi_half`,
  `log_portfolioWealth_const_sub_log_portfolioWealth_le_dirichletMeasurePi_half`:
  [Ora, Theorem 10.1] for the Dirichlet prior of parameters `1 / 2`, with `k ≥ 2` assets for the
  second.
* `portfolioWealth_const_le_sqrt_mul_portfolioWealth_dirichletMeasurePi_half`: with the same prior,
  the factor `√(π (n + 1 / 2))` for two assets.
* `portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one`,
  `log_portfolioWealth_const_sub_log_portfolioWealth_le_dirichletMeasurePi_one`:
  [Ora, Theorem 10.1] for the uniform prior.
* `OnlineLearner.run_universalPortfolio`, `OnlineLearner.run_universalPortfolio_mem_simplex`,
  `OnlineLearner.portfolioWealth_run_universalPortfolio`: the plays of the learner, which are
  portfolios, and its wealth.
* `OnlineLearner.run_aggregating_id_eq_run_universalPortfolio`: the universal portfolio is an
  Aggregating Algorithm.

## Implementation notes

The prior is a measure on `α → ℝ` concentrated on `simplex α`, rather than a measure on the
subtype, as for the Weighted Average Algorithm, so that the mean of a measure is taken in the
ambient space. The ratio of [Ora, Lemma 10.6] is over the sequences `j` of assets whose integral
`∫ ∏ i, y (j i) dF(y)` is positive, which holds for the Dirichlet and uniform priors of
[Ora, Theorem 10.1]; the multiplicative form needs no such assumption. In multiplicative form, the
mediant inequality [Ora, Lemma 10.5] of the proof of [Ora] becomes `Finset.sum_le_sum`.

The regret of [Ora, Theorem 10.1] is a supremum over the portfolios `u` of
`log W_n(u) - log W_n` with `log 0 = -∞`. With the real logarithm, the bounds are stated for each
portfolio `u` of positive wealth `W_n(u)`, and the multiplicative bounds hold for every `u`. The
uniform prior is the Dirichlet law `LMLExplore.dirichletMeasurePi` of parameters `1`.

The bound for two assets is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KrichevskyTrofimovBinary.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the prior is the law `Beta(1/2, 1/2)` of
the fraction of the wealth put on the first asset; `LMLExplore.dirichletMeasurePi_fin_two` relates
the two priors.

## References

* [Cov91] T. M. Cover, *Universal portfolios*, Mathematical Finance 1(1), 1991.
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open MeasureTheory Real Finset

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α] {w x y : ℕ → α → ℝ} {u : α → ℝ} {F : Measure (α → ℝ)} {n t : ℕ}

/-! ### The wealth of portfolios -/

/-- The **wealth** after `n` rounds of the portfolios `x t` on the market vectors `w t`, from an
initial wealth `1`: the product `∏ t < n, ⟨x t, w t⟩` of the gains of the rounds. The wealth of the
constantly rebalanced portfolio `u` is `portfolioWealth w (fun _ ↦ u) n`. -/
def portfolioWealth (w x : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∏ t ∈ range n, x t ⬝ᵥ w t

lemma portfolioWealth_def (w x : ℕ → α → ℝ) (n : ℕ) :
    portfolioWealth w x n = ∏ t ∈ range n, x t ⬝ᵥ w t := (rfl)

@[simp]
lemma portfolioWealth_zero (w x : ℕ → α → ℝ) : portfolioWealth w x 0 = 1 := by
  simp [portfolioWealth_def]

@[simp]
lemma portfolioWealth_succ (w x : ℕ → α → ℝ) (n : ℕ) :
    portfolioWealth w x (n + 1) = portfolioWealth w x n * (x n ⬝ᵥ w n) := by
  simp only [portfolioWealth_def, prod_range_succ]

/-- The wealth after `n` rounds depends only on the portfolios of the rounds `t < n`. -/
lemma portfolioWealth_congr (h : ∀ t < n, x t = y t) :
    portfolioWealth w x n = portfolioWealth w y n :=
  prod_congr rfl fun t ht ↦ by rw [h t (mem_range.1 ht)]

/-- The wealth of nonnegative portfolios on nonnegative market vectors is nonnegative. -/
lemma portfolioWealth_nonneg (hw : ∀ t < n, 0 ≤ w t) (hx : ∀ t < n, 0 ≤ x t) :
    0 ≤ portfolioWealth w x n :=
  prod_nonneg fun t ht ↦
    dotProduct_nonneg_of_nonneg (hx t (mem_range.1 ht)) (hw t (mem_range.1 ht))

/-- The wealth of a constantly rebalanced portfolio is continuous in the portfolio. -/
@[fun_prop]
lemma continuous_portfolioWealth_const (w : ℕ → α → ℝ) (n : ℕ) :
    Continuous fun u : α → ℝ ↦ portfolioWealth w (fun _ ↦ u) n :=
  continuous_finsetProd _ fun _ _ ↦ continuous_id.dotProduct continuous_const

/-- The logarithm of the wealth is the sum of the logarithms of the gains of the rounds, when no
gain is zero. -/
lemma log_portfolioWealth (h : ∀ t < n, x t ⬝ᵥ w t ≠ 0) :
    log (portfolioWealth w x n) = ∑ t ∈ range n, log (x t ⬝ᵥ w t) :=
  log_prod fun t ht ↦ h t (mem_range.1 ht)

/-- **The regret of portfolio selection** [Ora, (10.1)]: when no gain of the portfolios `x t` and
`u` is zero, the regret of the portfolios `x t` against the constantly rebalanced portfolio `u`
for the log losses `-log ⟨·, w t⟩` is the logarithm of the wealth of `u` minus that of the wealth
of the portfolios `x t`. -/
lemma regret_neg_log_dotProduct_eq_log_sub_log (hx : ∀ t < n, x t ⬝ᵥ w t ≠ 0)
    (hu : ∀ t < n, u ⬝ᵥ w t ≠ 0) :
    regret (fun t y ↦ -log (y ⬝ᵥ w t)) x u n =
      log (portfolioWealth w (fun _ ↦ u) n) - log (portfolioWealth w x n) := by
  rw [regret_eq_sum_sub_sum, log_portfolioWealth hx, log_portfolioWealth hu, sum_neg_distrib,
    sum_neg_distrib]
  ring

/-- **The wealth of a constantly rebalanced portfolio as a sum over the sequences of assets**: the
product `∏ t < n, ⟨u, w t⟩` expands as the sum over the sequences `j : Fin n → α` of
`(∏ i : Fin n, w i (j i)) * ∏ i, u (j i)`. -/
lemma portfolioWealth_const_eq_sum (w : ℕ → α → ℝ) (u : α → ℝ) (n : ℕ) :
    portfolioWealth w (fun _ ↦ u) n = ∑ j : Fin n → α, (∏ i : Fin n, w i (j i)) * ∏ i, u (j i) := by
  rw [portfolioWealth_def, ← Fin.prod_univ_eq_prod_range (fun t ↦ u ⬝ᵥ w t)]
  simp only [dotProduct, Fintype.prod_sum, ← prod_mul_distrib, mul_comm]

/-! ### Cover's universal portfolio -/

/-- Under a finite measure concentrated on the simplex, the wealth of the constantly rebalanced
portfolios is integrable. -/
private lemma integrable_portfolioWealth_const [IsFiniteMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (w : ℕ → α → ℝ) (n : ℕ) :
    Integrable (fun u ↦ portfolioWealth w (fun _ ↦ u) n) F :=
  (continuous_portfolioWealth_const w n).continuousOn.integrable_of_ae_mem (isCompact_simplex α) hF

/-- Under a finite measure concentrated on the simplex, the constantly rebalanced portfolios
weighted by their wealth are integrable. -/
private lemma integrable_portfolioWealth_const_smul [IsFiniteMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (w : ℕ → α → ℝ) (n : ℕ) :
    Integrable (fun u ↦ portfolioWealth w (fun _ ↦ u) n • u) F :=
  ((continuous_portfolioWealth_const w n).smul continuous_id).continuousOn.integrable_of_ae_mem
    (isCompact_simplex α) hF

/-- On nonnegative market vectors, the wealth of the constantly rebalanced portfolios is
nonnegative almost surely under a measure concentrated on the simplex. -/
private lemma ae_portfolioWealth_const_nonneg (hF : ∀ᵐ u ∂F, u ∈ simplex α)
    (hw : ∀ t < n, 0 ≤ w t) : ∀ᵐ u ∂F, 0 ≤ portfolioWealth w (fun _ ↦ u) n := by
  filter_upwards [hF] with u hu
  exact portfolioWealth_nonneg hw fun _ _ ↦ simplex_subset_nonneg hu

/-- **The wealth of the universal portfolio** [Cov91] [Ora, (10.3)]. Let `F` be a probability
measure concentrated on the simplex, and let the market vectors `w t` be nonnegative. If each
portfolio `x t` is the mean of the constantly rebalanced portfolios `u` weighted by their wealth
after `t` rounds under `F`, then the wealth of the portfolios `x t` after `n` rounds is the mean
under `F` of the wealths of the constantly rebalanced portfolios. -/
theorem portfolioWealth_eq_integral [IsProbabilityMeasure F] (hF : ∀ᵐ u ∂F, u ∈ simplex α)
    (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t = (∫ u, portfolioWealth w (fun _ ↦ u) t ∂F)⁻¹ •
      ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂F) :
    portfolioWealth w x n = ∫ u, portfolioWealth w (fun _ ↦ u) n ∂F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [portfolioWealth_succ, ih (fun t ht ↦ hw t (by omega)) (fun t ht ↦ hx t (by omega)),
      hx n (by omega), smul_dotProduct, smul_eq_mul,
      ← integral_dotProduct (integrable_portfolioWealth_const_smul hF w n)]
    simp_rw [portfolioWealth_succ, smul_dotProduct, smul_eq_mul]
    rcases eq_or_ne (∫ u, portfolioWealth w (fun _ ↦ u) n ∂F) 0 with h | h
    · -- the wealths after `n` rounds vanish almost surely, and so do those after `n + 1` rounds
      have h0 := (integral_eq_zero_iff_of_nonneg_ae (ae_portfolioWealth_const_nonneg hF
        fun t ht ↦ hw t (by omega)) (integrable_portfolioWealth_const hF w n)).1 h
      rw [h, zero_mul, integral_eq_zero_of_ae]
      filter_upwards [h0] with u hu
      simp [hu]
    · rw [mul_inv_cancel_left₀ h]

/-- The integral of the wealth of the constantly rebalanced portfolios, expanded as a sum over the
sequences of assets. -/
private lemma integral_portfolioWealth_const_eq_sum [IsFiniteMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (w : ℕ → α → ℝ) (n : ℕ) :
    ∫ u, portfolioWealth w (fun _ ↦ u) n ∂F =
      ∑ j : Fin n → α, (∏ i : Fin n, w i (j i)) * ∫ y, ∏ i, y (j i) ∂F := by
  simp_rw [portfolioWealth_const_eq_sum]
  rw [integral_finsetSum _ fun j _ ↦ Integrable.const_mul
    ((continuous_finsetProd _ fun i _ ↦ continuous_apply (j i)).continuousOn.integrable_of_ae_mem
      (isCompact_simplex α) hF) _]
  exact sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- **The Kelly markets are the worst markets for the universal portfolio**, in multiplicative
form. Under the hypotheses of `portfolioWealth_eq_integral`, let `M` be such that, on every Kelly
market `j : Fin n → α`, the wealth `∏ i, u (j i)` of the constantly rebalanced portfolio `u` is at
most `M` times the mean `∫ ∏ i, y (j i) dF(y)` under `F` of the wealths of the constantly
rebalanced portfolios on that market. Then the wealth of `u` on the market vectors `w t` is at most
`M` times the wealth of the portfolios `x t`. -/
theorem portfolioWealth_const_le_mul_portfolioWealth [IsProbabilityMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t = (∫ u, portfolioWealth w (fun _ ↦ u) t ∂F)⁻¹ •
      ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂F)
    {M : ℝ} (hM : ∀ j : Fin n → α, ∏ i, u (j i) ≤ M * ∫ y, ∏ i, y (j i) ∂F) :
    portfolioWealth w (fun _ ↦ u) n ≤ M * portfolioWealth w x n := by
  rw [portfolioWealth_eq_integral hF hw hx, integral_portfolioWealth_const_eq_sum hF,
    portfolioWealth_const_eq_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  calc (∏ i : Fin n, w i (j i)) * ∏ i, u (j i)
      ≤ (∏ i : Fin n, w i (j i)) * (M * ∫ y, ∏ i, y (j i) ∂F) :=
        mul_le_mul_of_nonneg_left (hM j) (prod_nonneg fun i _ ↦ hw i i.isLt (j i))
    _ = M * ((∏ i : Fin n, w i (j i)) * ∫ y, ∏ i, y (j i) ∂F) := by ring

/-- **The Kelly markets are the worst markets for the universal portfolio** [Ora, Lemma 10.6].
Under the hypotheses of `portfolioWealth_eq_integral`, if the mean `∫ ∏ i, y (j i) dF(y)` of the
wealths of the constantly rebalanced portfolios on each Kelly market `j : Fin n → α` is positive,
then for every nonnegative `u` the ratio of the wealth of the constantly rebalanced portfolio `u` to
that of the portfolios `x t` is at most the largest over the Kelly markets `j` of the ratios
`∏ i, u (j i) / ∫ ∏ i, y (j i) dF(y)`. -/
theorem portfolioWealth_const_div_portfolioWealth_le_iSup [IsProbabilityMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t = (∫ u, portfolioWealth w (fun _ ↦ u) t ∂F)⁻¹ •
      ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂F)
    (hpos : ∀ j : Fin n → α, 0 < ∫ y, ∏ i, y (j i) ∂F) (hu : 0 ≤ u) :
    portfolioWealth w (fun _ ↦ u) n / portfolioWealth w x n ≤
      ⨆ j : Fin n → α, (∏ i, u (j i)) / ∫ y, ∏ i, y (j i) ∂F := by
  have hle := portfolioWealth_const_le_mul_portfolioWealth hF hw hx fun j ↦
    (div_le_iff₀ (hpos j)).1 (le_ciSup
      (f := fun j : Fin n → α ↦ (∏ i, u (j i)) / ∫ y, ∏ i, y (j i) ∂F)
      (Set.finite_range _).bddAbove j)
  refine div_le_of_le_mul₀ ?_ (Real.iSup_nonneg fun j ↦
    div_nonneg (prod_nonneg fun i _ ↦ hu (j i)) (hpos j).le) hle
  rw [portfolioWealth_eq_integral hF hw hx]
  exact integral_nonneg_of_ae (ae_portfolioWealth_const_nonneg hF hw)

namespace OnlineLearner

variable {C : Type*}

/-- **Cover's universal portfolio** with the prior `F` [Cov91] [Ora, Algorithm 10.1], as an online
learner whose feedback is the market vector of each round: at round `t`, it plays the mean of the
constantly rebalanced portfolios `u` weighted by their wealth `∏ s < t, ⟨u, w s⟩` on the past
market vectors under `F`. It ignores the contexts. -/
noncomputable def universalPortfolio (F : Measure (α → ℝ)) : OnlineLearner C (α → ℝ) (α → ℝ) where
  play _ h _ := (∫ u, ∏ s, u ⬝ᵥ (h s).2 ∂F)⁻¹ • ∫ u, (∏ s, u ⬝ᵥ (h s).2) • u ∂F

/-- The play of the universal portfolio from a history: the mean of the constantly rebalanced
portfolios weighted by their wealth on the past market vectors. -/
lemma play_universalPortfolio (t : ℕ) (h : Fin t → C × (α → ℝ)) (c : C) :
    (universalPortfolio F).play t h c =
      (∫ u, ∏ s, u ⬝ᵥ (h s).2 ∂F)⁻¹ • ∫ u, (∏ s, u ⬝ᵥ (h s).2) • u ∂F := (rfl)

/-- The play of round `t` of the universal portfolio is the mean of the constantly rebalanced
portfolios `u` weighted by their wealth after `t` rounds under the prior. -/
@[simp]
lemma run_universalPortfolio (c : ℕ → C) (w : ℕ → α → ℝ) (t : ℕ) :
    (universalPortfolio F).run c w t = (∫ u, portfolioWealth w (fun _ ↦ u) t ∂F)⁻¹ •
      ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂F := by
  have hW (u : α → ℝ) : ∏ s : Fin t, u ⬝ᵥ w s = portfolioWealth w (fun _ ↦ u) t :=
    Fin.prod_univ_eq_prod_range (fun s ↦ u ⬝ᵥ w s) t
  simp only [run_def, play_universalPortfolio, hW]

/-- **The plays of the universal portfolio are portfolios**: for a finite measure `F` concentrated
on the simplex and nonnegative market vectors on the rounds `s < t`, if the mean under `F` of the
wealths after `t` rounds of the constantly rebalanced portfolios is nonzero, then the play of round
`t` lies in the simplex. -/
lemma run_universalPortfolio_mem_simplex [IsFiniteMeasure F] (hF : ∀ᵐ u ∂F, u ∈ simplex α)
    (hw : ∀ s < t, 0 ≤ w s) (c : ℕ → C)
    (h : ∫ u, portfolioWealth w (fun _ ↦ u) t ∂F ≠ 0) :
    (universalPortfolio F).run c w t ∈ simplex α := by
  classical
  have hint := integrable_portfolioWealth_const_smul hF w t
  have hW := ae_portfolioWealth_const_nonneg hF hw
  rw [run_universalPortfolio, mem_simplex_iff]
  constructor
  · -- the coordinates are means of nonnegative functions
    intro a
    refine le_of_le_of_eq ?_ (dotProduct_single_one _ a)
    rw [smul_dotProduct, ← integral_dotProduct hint, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 (integral_nonneg_of_ae hW)) (integral_nonneg_of_ae ?_)
    filter_upwards [hF, hW] with u hu hWu
    rw [smul_dotProduct, dotProduct_single_one, smul_eq_mul]
    exact mul_nonneg hWu (simplex_subset_nonneg hu a)
  · -- the coordinates of the weighted portfolios sum to the weight
    rw [← dotProduct_one, smul_dotProduct, ← integral_dotProduct hint, smul_eq_mul,
      integral_congr_ae (f := fun u ↦ (portfolioWealth w (fun _ ↦ u) t • u) ⬝ᵥ 1)
        (g := fun u ↦ portfolioWealth w (fun _ ↦ u) t), inv_mul_cancel₀ h]
    filter_upwards [hF] with u hu
    rw [smul_dotProduct, dotProduct_one, (mem_simplex_iff.1 hu).2, smul_eq_mul, mul_one]

/-- **The wealth of the universal portfolio** [Cov91] [Ora, (10.3)]: for a probability measure `F`
concentrated on the simplex and nonnegative market vectors, the wealth of the universal portfolio
after `n` rounds is the mean under `F` of the wealths of the constantly rebalanced portfolios. -/
theorem portfolioWealth_run_universalPortfolio [IsProbabilityMeasure F]
    (hF : ∀ᵐ u ∂F, u ∈ simplex α) (hw : ∀ t < n, 0 ≤ w t) (c : ℕ → C) :
    portfolioWealth w ((universalPortfolio F).run c w) n =
      ∫ u, portfolioWealth w (fun _ ↦ u) n ∂F :=
  portfolioWealth_eq_integral hF hw fun t _ ↦ run_universalPortfolio c w t

/-- **The universal portfolio is an Aggregating Algorithm** [Ora, §11.3]: if almost every portfolio
`u` under the prior `F` has positive gains `⟨u, w s⟩` on the rounds `s < t`, then the play of round
`t` of the universal portfolio is that of the Aggregating Algorithm with the prior `F`, the experts
`u` predicting themselves, the log loss `-log ⟨·, w⟩`, the mean as substitution function and the
temperature `1`. -/
lemma run_aggregating_id_eq_run_universalPortfolio (c : ℕ → C)
    (hpos : ∀ᵐ u ∂F, ∀ s < t, 0 < u ⬝ᵥ w s) :
    (aggregating F (fun y v ↦ -log (y ⬝ᵥ v)) (fun P ↦ ∫ y, y ∂P) fun _ ↦ 1).run (fun _ ↦ id) w t =
      (universalPortfolio F).run c w t := by
  -- the density of the Gibbs measure against the prior is the wealth
  have hexp : (fun u ↦ exp (-(∑ s ∈ range t, fun y ↦ -log (id y ⬝ᵥ w s)) u / 1)) =ᵐ[F]
      fun u ↦ portfolioWealth w (fun _ ↦ u) t := by
    filter_upwards [hpos] with u hu
    rw [div_one, Finset.sum_apply, ← sum_neg_distrib, exp_sum, portfolioWealth_def]
    exact prod_congr rfl fun s hs ↦ by rw [neg_neg, id, exp_log (hu s (mem_range.1 hs))]
  rw [run_aggregating, run_universalPortfolio, Measure.map_id, Measure.integral_gibbs,
    integral_congr_ae hexp, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hexp] with u hu
  rw [hu, div_eq_inv_mul, smul_smul]

end OnlineLearner

/-! ### The regret of the universal portfolio with Dirichlet priors -/

section Dirichlet

open scoped Nat

/-- On every Kelly market `j`, the wealth `∏ i, u (j i)` of a portfolio `u` is at most
`√π Γ(n + k / 2) / (Γ(k / 2) Γ(n + 1 / 2))` times the mean of these wealths under the Dirichlet law
of parameters `1 / 2`, where `k` is the number of assets. -/
private lemma prod_le_mul_integral_prod_dirichletMeasurePi_half (hu : u ∈ simplex α)
    (j : Fin n → α) :
    ∏ i, u (j i) ≤ √π * Gamma (n + Fintype.card α / 2) /
        (Gamma (Fintype.card α / 2) * Gamma (n + 1 / 2)) *
      ∫ y, ∏ i, y (j i) ∂dirichletMeasurePi fun _ : α ↦ (1 / 2 : ℝ) := by
  classical
  have := nonempty_of_mem_simplex hu
  -- the method of types
  refine (prod_apply_le_prod_typeCount_div_pow (mem_simplex_iff.1 hu).1
    (mem_simplex_iff.1 hu).2.le j).trans ?_
  -- the mean of the wealths on the Kelly market `j` is a Krichevsky–Trofimov mixture
  simp_rw [prod_comp_eq_prod_pow_typeCount _ j]
  simpa only [sum_typeCount, Fintype.card_fin, krichevskyTrofimovMixture_def] using
    prod_div_pow_le_mul_krichevskyTrofimovMixture (typeCount j)

/-- **The universal portfolio with the Dirichlet prior of parameters `1 / 2`** [Ora, Theorem 10.1].
Let the market vectors `w t` be nonnegative, and let each portfolio `x t` be the mean of the
constantly rebalanced portfolios weighted by their wealth after `t` rounds under the Dirichlet law
of parameters `1 / 2` on `k` assets. Then the wealth of every constantly rebalanced portfolio `u`
is at most `√π Γ(n + k / 2) / (Γ(k / 2) Γ(n + 1 / 2))` times the wealth of the portfolios `x t`
after `n` rounds. -/
theorem portfolioWealth_const_le_mul_portfolioWealth_dirichletMeasurePi_half
    (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t =
      (∫ u, portfolioWealth w (fun _ ↦ u) t ∂dirichletMeasurePi fun _ ↦ (1 / 2 : ℝ))⁻¹ •
        ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂dirichletMeasurePi fun _ ↦ (1 / 2 : ℝ))
    (hu : u ∈ simplex α) :
    portfolioWealth w (fun _ ↦ u) n ≤ √π * Gamma (n + Fintype.card α / 2) /
      (Gamma (Fintype.card α / 2) * Gamma (n + 1 / 2)) * portfolioWealth w x n := by
  have := nonempty_of_mem_simplex hu
  have := isProbabilityMeasure_dirichletMeasurePi (ι := α) fun _ ↦ one_half_pos
  exact portfolioWealth_const_le_mul_portfolioWealth (ae_mem_simplex_dirichletMeasurePi _) hw hx
    (prod_le_mul_integral_prod_dirichletMeasurePi_half hu)

/-- **The universal portfolio on two assets**, a special case of [Ora, Theorem 10.1]. Under the
hypotheses of `portfolioWealth_const_le_mul_portfolioWealth_dirichletMeasurePi_half`, with two
assets, the wealth of every constantly rebalanced portfolio `u` is at most `√(π (n + 1 / 2))`, hence
at most `√(π (n + 1))`, times the wealth of the portfolios `x t` after `n` rounds. The logarithm of
this factor is the bound of
`log_portfolioWealth_const_sub_log_portfolioWealth_le_dirichletMeasurePi_half` for `k = 2`. -/
theorem portfolioWealth_const_le_sqrt_mul_portfolioWealth_dirichletMeasurePi_half
    (hα : Fintype.card α = 2) (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t =
      (∫ u, portfolioWealth w (fun _ ↦ u) t ∂dirichletMeasurePi fun _ ↦ (1 / 2 : ℝ))⁻¹ •
        ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂dirichletMeasurePi fun _ ↦ (1 / 2 : ℝ))
    (hu : u ∈ simplex α) :
    portfolioWealth w (fun _ ↦ u) n ≤ √(π * (n + 1 / 2)) * portfolioWealth w x n := by
  have := nonempty_of_mem_simplex hu
  have := isProbabilityMeasure_dirichletMeasurePi (ι := α) fun _ ↦ one_half_pos
  have hF := ae_mem_simplex_dirichletMeasurePi fun _ : α ↦ (1 / 2 : ℝ)
  have hcard : (Fintype.card α : ℝ) / 2 = 1 := by simp [hα]
  have hn : -(1 / 2) < (n : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have h := portfolioWealth_const_le_mul_portfolioWealth_dirichletMeasurePi_half hw hx hu
  rw [hcard, Gamma_one, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [div_le_iff₀ (Gamma_pos_of_pos (by linarith))]
    exact sqrt_pi_mul_Gamma_add_one_le_sqrt_pi_mul hn
  · rw [portfolioWealth_eq_integral hF hw hx]
    exact integral_nonneg_of_ae (ae_portfolioWealth_const_nonneg hF hw)

/-- **The regret of the universal portfolio with the Dirichlet prior of parameters `1 / 2`**
[Ora, Theorem 10.1]. Under the hypotheses of
`portfolioWealth_const_le_mul_portfolioWealth_dirichletMeasurePi_half`, with `k ≥ 2` assets, for
every constantly rebalanced portfolio `u` of positive wealth,
`log W_n(u) - log W_n ≤ (k - 1) / 2 * log (n / ((k - 1) / 2) + 1) + k / 2 - 1 + log (π / 2) / 2`,
where `W_n` is the wealth of the portfolios `x t` after `n` rounds. -/
theorem log_portfolioWealth_const_sub_log_portfolioWealth_le_dirichletMeasurePi_half
    (hα : 2 ≤ Fintype.card α) (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t =
      (∫ u, portfolioWealth w (fun _ ↦ u) t ∂dirichletMeasurePi fun _ ↦ (1 / 2 : ℝ))⁻¹ •
        ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂dirichletMeasurePi fun _ ↦ (1 / 2 : ℝ))
    (hu : u ∈ simplex α) (hpos : 0 < portfolioWealth w (fun _ ↦ u) n) :
    log (portfolioWealth w (fun _ ↦ u) n) - log (portfolioWealth w x n) ≤
      (Fintype.card α - 1) / 2 * log (n / ((Fintype.card α - 1) / 2) + 1) +
        Fintype.card α / 2 - 1 + log (π / 2) / 2 := by
  have := nonempty_of_mem_simplex hu
  have h := portfolioWealth_const_le_mul_portfolioWealth_dirichletMeasurePi_half hw hx hu
  have hM : 0 < √π * Gamma (n + Fintype.card α / 2) /
      (Gamma (Fintype.card α / 2) * Gamma (n + 1 / 2)) := by
    have : (0 : ℝ) < Fintype.card α := by simp [Fintype.card_pos]
    exact div_pos (mul_pos (sqrt_pos.2 pi_pos) (Gamma_pos_of_pos (by positivity)))
      (mul_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity)))
  exact (log_sub_log_le_log_of_le_mul hpos hM h).trans
    (log_sqrt_pi_mul_Gamma_div_Gamma_mul_Gamma_le (Nat.cast_nonneg n) hα)

/-- On every Kelly market `j`, the wealth `∏ i, u (j i)` of a portfolio `u` is at most
`binom(n + k - 1, k - 1)` times the mean of these wealths under the uniform law on the simplex, the
Dirichlet law of parameters `1`, where `k` is the number of assets. -/
private lemma prod_le_choose_mul_integral_prod_dirichletMeasurePi_one (hu : u ∈ simplex α)
    (j : Fin n → α) :
    ∏ i, u (j i) ≤ ((n + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ) *
      ∫ y, ∏ i, y (j i) ∂dirichletMeasurePi fun _ : α ↦ (1 : ℝ) := by
  classical
  have := nonempty_of_mem_simplex hu
  set k := Fintype.card α
  have hk : 1 ≤ k := Fintype.card_pos
  -- the method of types
  refine (prod_apply_le_prod_typeCount_div_pow (mem_simplex_iff.1 hu).1
    (mem_simplex_iff.1 hu).2.le j).trans ?_
  -- the mean of the wealths on the Kelly market `j` is a moment of the Dirichlet law, which is
  -- `(k - 1)! ∏ a, (typeCount j a)! / (n + k - 1)!`
  simp_rw [prod_comp_eq_prod_pow_typeCount _ j]
  rw [integral_prod_pow_dirichletMeasurePi (fun _ ↦ one_pos) (typeCount j)]
  have hG (m : ℕ) : Gamma ((m : ℝ) + 1) = m ! := Gamma_nat_eq_factorial m
  have hk' : (∑ _a : α, (1 : ℝ)) = ((k - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk]
    simp [k]
  have hkn : ((k - 1 : ℕ) : ℝ) + 1 + ∑ a, (typeCount j a : ℝ) = ((n + k - 1 : ℕ) : ℝ) + 1 := by
    rw [← Nat.cast_sum, sum_typeCount, Fintype.card_fin, Nat.cast_sub hk]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hk', hkn, hG, hG]
  simp only [add_comm (1 : ℝ), hG, Gamma_one, div_one]
  -- the multinomial bound
  have hm := Nat.prod_div_pow_le_prod_factorial_div (R := ℝ) univ (typeCount j)
  rw [sum_typeCount, Fintype.card_fin] at hm
  refine hm.trans (le_of_eq ?_)
  have hc := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n + k - 1 by omega)
  rw [show n + k - 1 - (k - 1) = n by omega] at hc
  have hc' : ((n + k - 1).choose (k - 1) : ℝ) * (k - 1)! * n ! = (n + k - 1)! := by
    exact_mod_cast hc
  have h₁ : ((n + k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₂ : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₃ : ((n + k - 1).choose (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  rw [← hc']
  field_simp

/-- **The universal portfolio with the uniform prior** [Ora, Theorem 10.1]. Let the market vectors
`w t` be nonnegative, and let each portfolio `x t` be the mean of the constantly rebalanced
portfolios weighted by their wealth after `t` rounds under the uniform law on the simplex of `k`
assets, the Dirichlet law of parameters `1`. Then the wealth of every constantly rebalanced
portfolio `u` is at most `binom(n + k - 1, k - 1)` times the wealth of the portfolios `x t` after
`n` rounds. -/
theorem portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one
    (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t =
      (∫ u, portfolioWealth w (fun _ ↦ u) t ∂dirichletMeasurePi fun _ ↦ (1 : ℝ))⁻¹ •
        ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂dirichletMeasurePi fun _ ↦ (1 : ℝ))
    (hu : u ∈ simplex α) :
    portfolioWealth w (fun _ ↦ u) n ≤
      ((n + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ) * portfolioWealth w x n := by
  have := nonempty_of_mem_simplex hu
  have := isProbabilityMeasure_dirichletMeasurePi (ι := α) fun _ ↦ one_pos
  exact portfolioWealth_const_le_mul_portfolioWealth (ae_mem_simplex_dirichletMeasurePi _) hw hx
    (prod_le_choose_mul_integral_prod_dirichletMeasurePi_one hu)

/-- **The regret of the universal portfolio with the uniform prior** [Ora, Theorem 10.1]. Under the
hypotheses of `portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one`, with
`k` assets, for every constantly rebalanced portfolio `u` of positive wealth,
`log W_n(u) - log W_n ≤ (k - 1) * (log (n / (k - 1) + 1) + 1)`, where `W_n` is the wealth of the
portfolios `x t` after `n` rounds. -/
theorem log_portfolioWealth_const_sub_log_portfolioWealth_le_dirichletMeasurePi_one
    (hw : ∀ t < n, 0 ≤ w t)
    (hx : ∀ t < n, x t =
      (∫ u, portfolioWealth w (fun _ ↦ u) t ∂dirichletMeasurePi fun _ ↦ (1 : ℝ))⁻¹ •
        ∫ u, portfolioWealth w (fun _ ↦ u) t • u ∂dirichletMeasurePi fun _ ↦ (1 : ℝ))
    (hu : u ∈ simplex α) (hpos : 0 < portfolioWealth w (fun _ ↦ u) n) :
    log (portfolioWealth w (fun _ ↦ u) n) - log (portfolioWealth w x n) ≤
      (Fintype.card α - 1) * (log (n / (Fintype.card α - 1) + 1) + 1) := by
  have := nonempty_of_mem_simplex hu
  set k := Fintype.card α
  have hk : 1 ≤ k := Fintype.card_pos
  have h := portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one hw hx hu
  have hC : (0 : ℝ) < (n + k - 1).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  refine (log_sub_log_le_log_of_le_mul hpos hC h).trans ?_
  -- `binom(n + k - 1, k - 1) ≤ (e (1 + n / (k - 1))) ^ (k - 1)`
  have hbin := Nat.choose_add_le_exp_one_mul_one_add_div_pow n (k - 1)
  rw [← Nat.add_sub_assoc hk, Nat.cast_sub hk, Nat.cast_one] at hbin
  refine (log_le_log hC hbin).trans_eq ?_
  have : (0 : ℝ) ≤ k - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hk)
  rw [log_pow, Nat.cast_sub hk, Nat.cast_one, log_mul (exp_pos 1).ne' (by positivity), log_exp,
    add_comm 1 (n / ((k : ℝ) - 1)), add_comm 1 (log _)]

end Dirichlet

end LMLExplore.OnlineLearning
