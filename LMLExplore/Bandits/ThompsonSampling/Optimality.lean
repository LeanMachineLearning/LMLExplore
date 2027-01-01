/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Log.Basic
public import LMLExplore.Bandits.Regret
public import LMLExplore.Bandits.ThompsonSampling.Jeffreys
public import LMLExplore.Probability.Distributions.ExponentialFamily.Posterior.Jeffreys
public import LMLExplore.Probability.Distributions.ExponentialFamily.Posterior.Odds
import LMLExplore.Analysis.SpecialFunctions.Exp

/-!
# Asymptotic optimality of Thompson sampling with the Jeffreys prior

Let every arm `a` have a natural exponential family `ρ a` on `ℝ`, with log-partition function
`ψ_a`, natural parameters `Θ_a` and divergence `d_a(μ, μ')` in the mean parametrization, and let
Thompson sampling sample the natural parameter of each arm from its posterior for the Jeffreys
prior `π_a` [KKM13]. By [LS, Theorem 36.2], for arms `i ≠ j`, a level `c` and every horizon `n`,
`E[T_i(n)] ≤ 1 + E[∑_{s < n} (1 / G_{j s} - 1)] + ∑_{s < n} P(G_{i s} > 1 / n)`, where `G_{a s}`
is the probability that the sampled mean of arm `a` after its first `s` rewards exceeds `c`. For
a suboptimal arm `i` of mean `μ_i < c`, the last sum is at most `log n / β + O(1)` for every
`β < d_i(μ_i, c)` (`ExpFamilyTS.exists_lintegral_pullCount_le_add_log`, through the posterior
concentration theorem [KKM13, Theorem 4]).

This file bounds the first sum, for an optimal arm `j` of mean `μ_j > c`. It uses the bound with
the odds truncated at the horizon, `E[∑_{s < n} min (1 / G_{j s} - 1) n]`, and calls the arm `j`
*rarely underestimated* at the level `c` if this sum is `o(log n)`
(`LMLExplore.Bandits.IsRarelyUnderestimated`). Here `1 / G_{j s} - 1` is the posterior odds of the
means at most `c`, whose expectation decays exponentially in `s`
(`MeasureTheory.Measure.inv_expFamilyPosterior_sub_one_le`,
`ProbabilityTheory.iIndepFun.lintegral_exp_sub_le`) as soon as the prior `π_j` gives finite mass
to the natural parameters of the means at most `c`: then the sum is bounded uniformly in `n`, even
without the truncation. Letting `c → μ_j` and `β → d_i(μ_i, μ_j)`,
`limsup_n E[T_i(n)] / log n ≤ 1 / d_i(μ_i, μ_j)`, and the regret of Thompson sampling with the
Jeffreys prior satisfies `limsup_n E[R_n] / log n ≤ ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`: the
upper bound of [KKM13, Theorem 1], which matches the Lai–Robbins lower bound.

When the prior gives infinite mass to the means at most `c`, let `m ≤ c` be a mean with
`s d_j(m, μ_j) ≥ log n + s`. The empirical mean of `s` rewards is less than `m` with probability at
most `exp (-s) / n`, and then the truncated odds are at most `n`. Otherwise, the likelihood of a
mean `x < m` is at most `exp (-d_j(m, x))` times that of `m`, so the prior enters only through its
mass truncated below `m`, `∫ exp (-d_j(m, min m x)) dπ_j`. If this mass is negligible compared to
`d_j(m, μ_j)` when `d_j(m, μ_j) → ∞`, then the arm `j` is rarely underestimated
(`LMLExplore.Bandits.isRarelyUnderestimated_of_lintegral_exp_neg_expFamilyDiv_le`).

A Jeffreys prior satisfies one of these two conditions, for all means `c < μ*`, if it has a light
lower tail (`MeasureTheory.Measure.HasLightJeffreysLowerTail`). The first one holds for Bernoulli
arms, whose Jeffreys prior is finite, and for Poisson arms, whose Jeffreys prior, proportional to
`e^{θ / 2} dθ`, is finite on every half-line `(-∞, θ]`. The second one holds when `ψ_j''` is
monotone near `-∞` and `θ² ψ_j''(θ) → ∞` as `θ → -∞`
(`MeasureTheory.Measure.HasLightJeffreysLowerTail.of_tendsto_sq_mul_iteratedDeriv`). Gaussian arms
of known variance, whose Jeffreys prior is a multiple of Lebesgue measure, and inverse Gaussian arms
of known shape satisfy this criterion, although their Jeffreys priors give infinite mass to the
small means.

Gamma arms of known shape `κ`, exponential arms (`κ = 1`) included, are at the boundary of the
criterion: `θ² ψ_j''(θ) → κ`. Their Jeffreys prior `dλ / λ` on the rate `λ` gives infinite mass to
the large rates, that is, to the small means. Then, after one observation `S` of the optimal arm,
the posterior of the rate is the gamma law of shape `κ` and rate `S`, `G_{j 1}` is of order `S ^ κ`
for small `S`, and `E[1 / G_{j 1}]` is infinite, so the bound without truncation gives nothing. The
second condition fails too: the prior mass truncated below `m` and `d_j(m, μ_j)` are both of order
`log (1 / m)`. The conclusion is in fact false for gamma arms of every shape when the best arm is
unique, and it holds for them when at least two arms are optimal:
`tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure_iff`
(`Bandits/ThompsonSampling/Gamma/Optimality.lean`).

For gamma arms of known shapes, the regret is nevertheless at most a multiple of `1 + log n`: see
`Bandits/ThompsonSampling/Gamma/LogarithmicRegret.lean`, which truncates the odds `1 / G_{j s} - 1`
at the horizon `n`.

## Main statements

* `LMLExplore.Bandits.inv_expFamilyTSStackLaw_Ioi_sub_one_le`: whatever the number of pulls and
  the sum of rewards of an arm, `1 / G - 1` is at most the bound on the posterior odds of
  `MeasureTheory.Measure.inv_expFamilyPosterior_sub_one_le`.
* `ProbabilityTheory.iIndepFun.exists_sum_lintegral_inv_expFamilyTSStackLaw_Ioi_sub_one_le`: for
  independent observations dominated on `Set.Iic 0` by the member of mean `μ > c`, and a prior
  that gives finite mass to the natural parameters of the means at most `c` and positive mass to
  every interval of natural parameters, `∑_{s < n} E[1 / G_s - 1]` is bounded uniformly in `n`.
* `LMLExplore.Bandits.exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_Ioi_sub_one_le`:
  the same bound in the reward-stack model of a stochastic bandit.
* `ProbabilityTheory.iIndepFun.exists_sum_lintegral_min_inv_expFamilyTSStackLaw_Ioi_sub_one_le`:
  for a prior whose mass truncated below `m` is negligible compared to `d(m, μ)`, and every
  `ε > 0`, `∑_{s < n} E[min (1 / G_s - 1) n] ≤ ε log n + C`.
* `LMLExplore.Bandits.IsRarelyUnderestimated`: the arm `j` is rarely underestimated at the level
  `c`; `LMLExplore.Bandits.isRarelyUnderestimated_of_measure_ne_top` and
  `LMLExplore.Bandits.isRarelyUnderestimated_of_lintegral_exp_neg_expFamilyDiv_le`: the two
  sufficient conditions above on the prior;
  `LMLExplore.Bandits.isRarelyUnderestimated_jeffreysPrior`: the case of a Jeffreys prior of light
  lower tail.
* `LMLExplore.Bandits.ExpFamilyTS.exists_lintegral_pullCount_le_log_div_add`: for Thompson
  sampling with the Jeffreys priors, if `j` is rarely underestimated at the level `c`, then
  `E[T_i(n)] ≤ log n / β + C` for every `β < d_i(μ_i, c)`.
* `LMLExplore.Bandits.integral_pullCount_eventually_le_of_forall_lt_expFamilyDiv`: bounds
  `E[T_a(n)] ≤ log n / β + C` for every `β < d(μ, m)` and every level `m < μ'` close to `μ'` imply
  `E[T_a(n)] ≤ c log n` eventually, for every `c > 1 / d(μ, μ')`.
* `LMLExplore.Bandits.ExpFamilyTS.integral_pullCount_eventually_le`: if `b` is rarely
  underestimated at every level close enough to `μ_b`, then for every `c > 1 / d_a(μ_a, μ_b)`,
  eventually `E[T_a(n)] ≤ c log n`.
* `LMLExplore.Bandits.expFamilyTS_jeffreysPrior_regret_eventually_le_of_isRarelyUnderestimated`: if
  the optimal arm is rarely underestimated at every level close enough to `μ*`, then for every
  `c > ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`, eventually `E[R_n] ≤ c log n`.
* `LMLExplore.Bandits.expFamilyTS_jeffreysPrior_regret_eventually_le`: [KKM13, Theorem 1], upper
  bound: the same conclusion when the Jeffreys prior of the optimal arm has a light lower tail.

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013, Theorem 1.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Theorem 36.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Learning Bandits Filter Topology LMLExplore
  LMLExplore.Bandits
open Real (exp log exp_add exp_pos exp_le_exp log_natCast_nonneg log_pos
  eventually_lt_mul_log_of_tendsto_div_log tendsto_div_add_div_log)

open scoped ENNReal

namespace LMLExplore.Bandits

variable {ρ π : Measure ℝ} {a b c : ℝ}

/-- **Posterior odds in Thompson sampling.** Let `[a, b]` be an interval of natural parameters of
the natural exponential family of `ρ`, of positive mass for the prior `π`, whose means exceed the
level `c`. Whatever the number of pulls `s` and the sum of rewards `S` of an arm, the probability
`G` that its perturbation exceeds `c` satisfies
`1 / G - 1 ≤ π([a, b])⁻¹ ∫_{θ ∈ Θ, ψ'(θ) ≤ c} (exp (f(θ) - f(a)) + exp (f(θ) - f(b))) dπ(θ)`, with
`f(θ) = θ S - s ψ(θ)`: for a pulled arm with a proper posterior, `1 / G - 1` is the posterior odds
of the means at most `c`, and otherwise `G = 1`. -/
theorem inv_expFamilyTSStackLaw_Ioi_sub_one_le (hΘ : Icc a b ⊆ interior (integrableExpSet id ρ))
    (hc : c < deriv (cgf id ρ) a) (hπ : π (Icc a b) ≠ 0) (s : ℕ) (S : ℝ) :
    (expFamilyTSStackLaw ρ π s S (Ioi (c : EReal)))⁻¹ - 1 ≤
      (π (Icc a b))⁻¹ * ∫⁻ θ in interior (integrableExpSet id ρ) ∩ {θ | deriv (cgf id ρ) θ ≤ c},
        (ENNReal.ofReal (exp (θ * S - s * cgf id ρ θ - (a * S - s * cgf id ρ a))) +
          ENNReal.ofReal (exp (θ * S - s * cgf id ρ θ - (b * S - s * cgf id ρ b)))) ∂π := by
  by_cases h0 : s = 0 ∨ ρ.expFamilyPosterior id π s S = 0
  · have h1 : expFamilyTSStackLaw ρ π s S (Ioi (c : EReal)) = 1 := by
      rcases h0 with h0 | h0
      · rw [h0, expFamilyTSStackLaw_zero]
        simp
      · rw [expFamilyTSStackLaw_of_expFamilyPosterior_eq_zero h0]
        simp
    simp [h1]
  push Not at h0
  rw [expFamilyTSStackLaw_Ioi h0.1 h0.2]
  exact Measure.inv_expFamilyPosterior_sub_one_le hΘ hc hπ h0.2

end LMLExplore.Bandits

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
  {ρ π : Measure ℝ} {μ c a b η k : ℝ}

/-- The expected likelihood ratio of the natural parameters `θ ≤ θ'` and `e ∈ [θ', η]`, after `s`
observations dominated on `Set.Iic 0` by the member of natural parameter `η`, is at most
`exp (-s k)` when `k ≤ (η - e) (ψ'(e) - ψ'(θ' + η - e))`. -/
private lemma iIndepFun.lintegral_exp_sub_le_exp_neg_mul {s : ℕ} {θ θ' e : ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ k, MGFDominatedOn (X k) P id (ρ.expFamily id η) (Iic 0))
    (hθ : θ ∈ interior (integrableExpSet id ρ)) (hη : η ∈ interior (integrableExpSet id ρ))
    (hθθ' : θ ≤ θ') (hθ'e : θ' ≤ e) (heη : e ≤ η)
    (hke : k ≤ (η - e) * (deriv (cgf id ρ) e - deriv (cgf id ρ) (θ' + η - e))) :
    ∫⁻ ω, ENNReal.ofReal (exp (θ * ∑ j ∈ Finset.range s, X j ω - s * cgf id ρ θ -
      (e * ∑ j ∈ Finset.range s, X j ω - s * cgf id ρ e))) ∂P ≤
        ENNReal.ofReal (exp (-(s * k))) := by
  have hΘ := (convex_integrableExpSet (X := (id : ℝ → ℝ)) (μ := ρ)).interior.ordConnected
  have h := h_indep.lintegral_exp_sub_le (s := Finset.range s) (e := e) (fun j _ ↦ hX j)
    hθ hη (by linarith) (by linarith)
  rw [Finset.card_range] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  -- `ψ'(θ + η - e) ≤ ψ'(θ' + η - e)` since `θ ≤ θ'`
  have hd : deriv (cgf id ρ) (θ + η - e) ≤ deriv (cgf id ρ) (θ' + η - e) :=
    monotoneOn_deriv_cgf (hΘ.out hθ hη ⟨by linarith, by linarith⟩)
      (hΘ.out hθ hη ⟨by linarith, by linarith⟩) (by linarith)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hw : 0 ≤ η - e := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hd hw, mul_le_mul_of_nonneg_left hke hs]

/-- The expected posterior odds of the means at most `c` after `s` observations dominated on
`Set.Iic 0` by the member of natural parameter `η`, through an interval `[a, b] ⊆ (η(c), η]`
whose exponents `(η - e) (ψ'(e) - ψ'(η(c) + η - e))`, for `e ∈ {a, b}`, are at least `k`:
`E[(1 / G_s - 1) 1{S ∈ B}] ≤ π([a, b])⁻¹ (∫_{ψ' ≤ c} g dπ) 2 exp (-s k)`. Here `B` is a set of sums
`S` for which the likelihood of a natural parameter `θ` of a mean at most `c` is at most `g(θ)`
times that of another such parameter `r(θ)`. With `B = ℝ`, `r(θ) = θ` and `g = 1`, the integral is
the prior mass of the means at most `c`. -/
private lemma iIndepFun.lintegral_indicator_inv_expFamilyTSStackLaw_Ioi_sub_one_le [SFinite ρ]
    [SFinite π] {s : ℕ} {B : Set ℝ} (hB : MeasurableSet B) {r : ℝ → ℝ} {g : ℝ → ℝ≥0∞}
    (hr : ∀ θ ∈ interior (integrableExpSet id ρ), deriv (cgf id ρ) θ ≤ c →
      r θ ∈ interior (integrableExpSet id ρ) ∧ deriv (cgf id ρ) (r θ) ≤ c)
    (hg : ∀ S ∈ B, ∀ θ ∈ interior (integrableExpSet id ρ), deriv (cgf id ρ) θ ≤ c →
      ENNReal.ofReal (exp (θ * S - s * cgf id ρ θ)) ≤
        g θ * ENNReal.ofReal (exp (r θ * S - s * cgf id ρ (r θ))))
    (h_indep : iIndepFun X P)
    (hX : ∀ k, MGFDominatedOn (X k) P id (ρ.expFamily id η) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hc : c ∈ ρ.expFamilyMeans id)
    (hη : η ∈ interior (integrableExpSet id ρ)) (hIcc : Icc a b ⊆ interior (integrableExpSet id ρ))
    (hca : c < deriv (cgf id ρ) a) (hbη : b ≤ η) (hπ : π (Icc a b) ≠ 0)
    (hka : k ≤ (η - a) * (deriv (cgf id ρ) a - deriv (cgf id ρ) (ρ.natParam id c + η - a)))
    (hkb : k ≤ (η - b) * (deriv (cgf id ρ) b - deriv (cgf id ρ) (ρ.natParam id c + η - b))) :
    ∫⁻ ω, B.indicator (fun S ↦ (expFamilyTSStackLaw ρ π s S (Ioi (c : EReal)))⁻¹ - 1)
        (∑ j ∈ Finset.range s, X j ω) ∂P ≤
      (π (Icc a b))⁻¹ * (∫⁻ θ in {θ | deriv (cgf id ρ) θ ≤ c}, g θ ∂π) *
        (2 * ENNReal.ofReal (exp (-(s * k)))) := by
  have := h_indep.isProbabilityMeasure
  set Θ := interior (integrableExpSet (id : ℝ → ℝ) ρ)
  set ψ := cgf id ρ
  set θc := ρ.natParam id c
  have hθc : θc ∈ Θ := Measure.natParam_mem_interior_integrableExpSet hc
  have hab : a ≤ b := nonempty_Icc.1 (nonempty_of_measure_ne_zero hπ)
  -- `η(c) < a`, since the mean at `a` exceeds `c`
  have hθca : θc < a := by
    by_contra! h
    have h' := monotoneOn_deriv_cgf (hIcc ⟨le_rfl, hab⟩) hθc h
    rw [Measure.deriv_cgf_natParam hc] at h'
    exact absurd hca (not_lt.2 h')
  have hS : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range s, X j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hX j).aemeasurable_of_expFamily (interior_subset hη)
      (interior_subset hθc) (by linarith) (mem_Iic.2 (by linarith))
  have hψm : Measurable ψ := measurable_cgf aemeasurable_id
  set Lset := Θ ∩ {θ | deriv ψ θ ≤ c}
  have hLm : MeasurableSet Lset :=
    isOpen_interior.measurableSet.inter (measurableSet_le (measurable_deriv _) measurable_const)
  obtain ⟨F, hF_def⟩ : ∃ F : ℝ → ℝ → ℝ≥0∞, F = fun x θ ↦
      ENNReal.ofReal (exp (θ * x - s * ψ θ - (a * x - s * ψ a))) +
        ENNReal.ofReal (exp (θ * x - s * ψ θ - (b * x - s * ψ b))) := ⟨_, rfl⟩
  have hF : Measurable (Function.uncurry F) := by
    rw [hF_def]
    fun_prop
  -- in expectation, for each natural parameter `θ` of a mean at most `c`, each of the two
  -- likelihood ratios is at most `exp (-s k)`
  have h_exp (θ : ℝ) (hθ : θ ∈ Lset) :
      ∫⁻ ω, F (∑ j ∈ Finset.range s, X j ω) θ ∂P ≤ 2 * ENNReal.ofReal (exp (-(s * k))) := by
    have hθc' : θ ≤ θc := Measure.natParam_deriv_cgf hT hθ.1 ▸
      Measure.monotoneOn_natParam (Measure.deriv_cgf_mem_expFamilyMeans hθ.1) hc hθ.2
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (exp (θ * ∑ j ∈ Finset.range s, X j ω -
        s * ψ θ - (a * ∑ j ∈ Finset.range s, X j ω - s * ψ a)))) P :=
      (by fun_prop : Measurable fun x : ℝ ↦
        ENNReal.ofReal (exp (θ * x - s * ψ θ - (a * x - s * ψ a)))).comp_aemeasurable hS
    rw [hF_def, lintegral_add_left' hm, two_mul]
    exact add_le_add
      (h_indep.lintegral_exp_sub_le_exp_neg_mul hX hθ.1 hη hθc' hθca.le (hab.trans hbη) hka)
      (h_indep.lintegral_exp_sub_le_exp_neg_mul hX hθ.1 hη hθc' (hθca.le.trans hab) hbη hkb)
  -- on `B`, the likelihood ratios of `θ` are at most `g(θ)` times those of `r(θ)`
  have hFr (x θ : ℝ) (hθ : θ ∈ Lset) : B.indicator (F · θ) x ≤ g θ * F x (r θ) := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, hF_def]
      have hdiv (u v : ℝ) : ENNReal.ofReal (exp (u - v)) =
          ENNReal.ofReal (exp u) * ENNReal.ofReal (exp (-v)) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, sub_eq_add_neg]
      simp only [hdiv (θ * x - s * ψ θ), hdiv (r θ * x - s * ψ (r θ)), ← mul_add, ← mul_assoc]
      gcongr
      exact hg x hx θ hθ.1 hθ.2
    · simp [indicator_of_notMem hx]
  have hmeas : AEMeasurable
      (Function.uncurry fun ω θ ↦ B.indicator (F · θ) (∑ j ∈ Finset.range s, X j ω))
      (P.prod (π.restrict Lset)) := by
    have hFB : Measurable fun p : ℝ × ℝ ↦ B.indicator (F · p.2) p.1 :=
      hF.indicator (measurable_fst hB)
    exact hFB.comp_aemeasurable (hS.comp_fst.prodMk measurable_snd.aemeasurable)
  -- the pointwise bound on the posterior odds, then Tonelli
  calc ∫⁻ ω, B.indicator (fun S ↦ (expFamilyTSStackLaw ρ π s S (Ioi (c : EReal)))⁻¹ - 1)
        (∑ j ∈ Finset.range s, X j ω) ∂P
      ≤ ∫⁻ ω, (π (Icc a b))⁻¹ *
          ∫⁻ θ in Lset, B.indicator (F · θ) (∑ j ∈ Finset.range s, X j ω) ∂π ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ∑ j ∈ Finset.range s, X j ω ∈ B
        · simp only [indicator_of_mem hω]
          exact hF_def ▸ inv_expFamilyTSStackLaw_Ioi_sub_one_le hIcc hca hπ s _
        · simp [indicator_of_notMem hω]
    _ = (π (Icc a b))⁻¹ *
          ∫⁻ θ in Lset, ∫⁻ ω, B.indicator (F · θ) (∑ j ∈ Finset.range s, X j ω) ∂P ∂π := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hπ), lintegral_lintegral_swap hmeas]
    _ ≤ (π (Icc a b))⁻¹ * ∫⁻ θ in Lset, g θ * (2 * ENNReal.ofReal (exp (-(s * k)))) ∂π := by
        refine mul_le_mul_right (setLIntegral_mono' hLm fun θ hθ ↦ ?_) _
        calc ∫⁻ ω, B.indicator (F · θ) (∑ j ∈ Finset.range s, X j ω) ∂P
            ≤ ∫⁻ ω, g θ * F (∑ j ∈ Finset.range s, X j ω) (r θ) ∂P :=
              lintegral_mono fun ω ↦ hFr _ θ hθ
          _ = g θ * ∫⁻ ω, F (∑ j ∈ Finset.range s, X j ω) (r θ) ∂P :=
              lintegral_const_mul'' _ ((hF.comp measurable_prodMk_right).comp_aemeasurable hS)
          _ ≤ _ := mul_le_mul_right (h_exp _ (hr θ hθ.1 hθ.2)) _
    _ ≤ (π (Icc a b))⁻¹ * ((∫⁻ θ in {θ | deriv ψ θ ≤ c}, g θ ∂π) *
          (2 * ENNReal.ofReal (exp (-(s * k))))) := by
        rw [lintegral_mul_const' _ _ (by finiteness)]
        gcongr
        exact inter_subset_right
    _ = _ := by ring

/-- The bound of `lintegral_indicator_inv_expFamilyTSStackLaw_Ioi_sub_one_le` with an interval
`[a, b]` and a rate `k > 0` that depend only on the family, the prior and the means `c < μ`. -/
private lemma iIndepFun.exists_lintegral_indicator_inv_expFamilyTSStackLaw_Ioi_sub_one_le
    [SFinite ρ] [SFinite π] (h_indep : iIndepFun X P)
    (hX : ∀ k, MGFDominatedOn (X k) P id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans id)
    (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ)
    (hπ : ∀ a b, a < b → Icc a b ⊆ interior (integrableExpSet id ρ) → π (Icc a b) ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ k > 0, ∀ (s : ℕ) (B : Set ℝ) (r : ℝ → ℝ) (g : ℝ → ℝ≥0∞),
      MeasurableSet B →
      (∀ θ ∈ interior (integrableExpSet id ρ), deriv (cgf id ρ) θ ≤ c →
        r θ ∈ interior (integrableExpSet id ρ) ∧ deriv (cgf id ρ) (r θ) ≤ c) →
      (∀ S ∈ B, ∀ θ ∈ interior (integrableExpSet id ρ), deriv (cgf id ρ) θ ≤ c →
        ENNReal.ofReal (exp (θ * S - s * cgf id ρ θ)) ≤
          g θ * ENNReal.ofReal (exp (r θ * S - s * cgf id ρ (r θ)))) →
      ∫⁻ ω, B.indicator (fun S ↦ (expFamilyTSStackLaw ρ π s S (Ioi (c : EReal)))⁻¹ - 1)
          (∑ j ∈ Finset.range s, X j ω) ∂P ≤
        ENNReal.ofReal (K * exp (-(k * s))) * ∫⁻ θ in {θ | deriv (cgf id ρ) θ ≤ c}, g θ ∂π := by
  set ψ := cgf id ρ
  set θc := ρ.natParam id c
  set θμ := ρ.natParam id μ
  have hθc := Measure.natParam_mem_interior_integrableExpSet hc
  have hθμ := Measure.natParam_mem_interior_integrableExpSet hμ
  have hlt : θc < θμ := Measure.strictMonoOn_natParam hT hc hμ hcμ
  have hmem (x : ℝ) (h1 : θc ≤ x) (h2 : x ≤ θμ) : x ∈ interior (integrableExpSet id ρ) :=
    (convex_integrableExpSet (X := (id : ℝ → ℝ)) (μ := ρ)).interior.ordConnected.out hθc hθμ
      ⟨h1, h2⟩
  have hmono := strictMonoOn_deriv_cgf (X := (id : ℝ → ℝ)) hT
  -- the interval `[a, b]` of natural parameters, above the midpoint of `η(c)` and `η(μ)`, and the
  -- exponent `k > 0` of the decay of the expected posterior odds
  set a := θμ - (θμ - θc) / 4 with ha
  set b := θμ - (θμ - θc) / 8 with hb
  have hab : a < b := by linarith
  have hIcc : Icc a b ⊆ interior (integrableExpSet id ρ) := fun θ hθ ↦
    hmem θ (by linarith [hθ.1]) (by linarith [hθ.2])
  have hca : c < deriv ψ a := by
    have h := hmono hθc (hmem a (by linarith) (by linarith)) (by linarith)
    rwa [Measure.deriv_cgf_natParam hc] at h
  have hκ (e : ℝ) (he₁ : a ≤ e) (he₂ : e ≤ b) :
      0 < (θμ - e) * (deriv ψ e - deriv ψ (θc + θμ - e)) :=
    mul_pos (by linarith) (sub_pos.2 (hmono (hmem _ (by linarith) (by linarith))
      (hmem e (by linarith) (by linarith)) (by linarith)))
  set k := min ((θμ - a) * (deriv ψ a - deriv ψ (θc + θμ - a)))
    ((θμ - b) * (deriv ψ b - deriv ψ (θc + θμ - b)))
  have hk : 0 < k := lt_min (hκ a le_rfl hab.le) (hκ b hab.le le_rfl)
  have hab0 := hπ a b hab hIcc
  refine ⟨((π (Icc a b))⁻¹).toReal * 2, by positivity, k, hk, fun s B r g hB hr hg ↦ ?_⟩
  refine (h_indep.lintegral_indicator_inv_expFamilyTSStackLaw_Ioi_sub_one_le (π := π) hB hr hg hX hT
    hc hθμ hIcc hca (by linarith) hab0 (min_le_left _ _) (min_le_right _ _)).trans_eq ?_
  have hK := ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hab0)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hK, mul_comm k]
  simp only [ENNReal.ofReal_ofNat]
  ring

/-- **The optimal arm is rarely underestimated by Thompson sampling.** Let `X₀, X₁, …` be
independent and dominated on `Set.Iic 0` by the member of mean `μ` of the natural exponential
family of `ρ`, let `c < μ` be a mean of the family, and let the prior `π` give finite mass to the
natural parameters of the means at most `c` and positive mass to every nondegenerate interval of
natural parameters. Write `G_s` for the probability that the perturbation of Thompson sampling
with the prior `π`, after the observations `X₀, …, X_{s-1}`, exceeds `c`. Then
`∑_{s < n} E[1 / G_s - 1]` is bounded uniformly in the horizon `n`. -/
theorem iIndepFun.exists_sum_lintegral_inv_expFamilyTSStackLaw_Ioi_sub_one_le [SFinite ρ]
    [SFinite π] (h_indep : iIndepFun X P)
    (hX : ∀ k, MGFDominatedOn (X k) P id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans id)
    (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ) (hπc : π {θ | deriv (cgf id ρ) θ ≤ c} ≠ ∞)
    (hπ : ∀ a b, a < b → Icc a b ⊆ interior (integrableExpSet id ρ) → π (Icc a b) ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ ω,
        (expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, X k ω) (Ioi (c : EReal)))⁻¹ - 1 ∂P ≤
      ENNReal.ofReal C := by
  obtain ⟨K, hK, k, hk, h⟩ :=
    h_indep.exists_lintegral_indicator_inv_expFamilyTSStackLaw_Ioi_sub_one_le hX hT hμ hc hcμ hπ
  set M := (π {θ | deriv (cgf id ρ) θ ≤ c}).toReal
  refine ⟨K * (1 + k⁻¹) * M, fun n ↦ ?_⟩
  calc ∑ s ∈ Finset.range n, ∫⁻ ω,
        (expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, X k ω) (Ioi (c : EReal)))⁻¹ - 1 ∂P
      ≤ ∑ s ∈ Finset.range n, ENNReal.ofReal (K * exp (-(k * s)) * M) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have h' := h s univ id 1 .univ (fun θ h1 h2 ↦ ⟨h1, h2⟩) (by simp)
        simp only [indicator_univ, Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] at h'
        rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hπc]
    _ = ENNReal.ofReal (K * (∑ s ∈ Finset.range n, exp (-(k * s))) * M) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_mul,
          ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (K * (1 + k⁻¹) * M) := by
        gcongr
        exact Real.sum_range_exp_neg_mul_le_one_add hk n

/-- One sample size `s ≠ 0` of
`exists_sum_lintegral_min_inv_expFamilyTSStackLaw_Ioi_sub_one_le`: the odds, truncated
at `n`, are at most `n` on the event that the empirical mean is less than a mean `m`, of probability
at most `exp (-s d(m, μ)) ≤ exp (-s) / n`, and on its complement the likelihood of the means below
`m` is at most that of `m`, up to the factor `exp (-d(m, ·))`. -/
private lemma iIndepFun.exists_lintegral_min_inv_expFamilyTSStackLaw_Ioi_sub_one_le
    [SFinite ρ] [SFinite π] (h_indep : iIndepFun X P)
    (hX : ∀ k, MGFDominatedOn (X k) P id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans id)
    (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ)
    (hπ : ∀ a b, a < b → Icc a b ⊆ interior (integrableExpSet id ρ) → π (Icc a b) ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ k > 0, ∀ s : ℕ, s ≠ 0 → ∀ n : ℕ, n ≠ 0 → ∀ m ∈ ρ.expFamilyMeans id, m ≤ c →
      log n + s ≤ s * ρ.expFamilyDiv id m μ →
      ∫⁻ ω, min ((expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, X k ω)
          (Ioi (c : EReal)))⁻¹ - 1) n ∂P ≤
        ENNReal.ofReal (K * exp (-(k * s))) * ∫⁻ θ in {θ | deriv (cgf id ρ) θ ≤ c},
          ENNReal.ofReal (exp (-ρ.expFamilyDiv id m (min m (deriv (cgf id ρ) θ)))) ∂π +
        ENNReal.ofReal (exp (-s)) := by
  have := h_indep.isProbabilityMeasure
  obtain ⟨K, hK, k, hk, h⟩ :=
    h_indep.exists_lintegral_indicator_inv_expFamilyTSStackLaw_Ioi_sub_one_le hX hT hμ hc hcμ hπ
  refine ⟨K, hK, k, hk, fun s hs n hn m hm hmc hlog ↦ ?_⟩
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hs)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hS : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range s, X j ω) P :=
    have hlt := Measure.strictMonoOn_natParam hT hc hμ hcμ
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hX j).aemeasurable_of_expFamily
      (interior_subset (Measure.natParam_mem_interior_integrableExpSet hμ))
      (interior_subset (Measure.natParam_mem_interior_integrableExpSet hc)) hlt.ne
      (mem_Iic.2 (sub_nonpos.2 hlt.le))
  -- the sums at least `s m`: the parameters `θ < η(m)` are replaced by `η(m)`
  have h_high := h s (Ici (s * m)) (max · (ρ.natParam id m))
    (fun θ ↦ ENNReal.ofReal (exp (-ρ.expFamilyDiv id m (min m (deriv (cgf id ρ) θ)))))
    measurableSet_Ici
    (fun θ hθ hθc ↦ by
      rcases max_choice θ (ρ.natParam id m) with h | h <;> rw [h]
      exacts [⟨hθ, hθc⟩, ⟨Measure.natParam_mem_interior_integrableExpSet hm,
        (Measure.deriv_cgf_natParam hm).trans_le hmc⟩])
    fun S (hS : s * m ≤ S) θ hθ _ ↦ by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      linarith [Measure.mul_sub_mul_cgf_le_max_natParam_sub_expFamilyDiv hT hm hs1 hS hθ]
  -- the sums less than `s m`: the Cramér–Chernoff bound
  have h_low : (n : ℝ≥0∞) * P ((fun ω ↦ ∑ j ∈ Finset.range s, X j ω) ⁻¹' Iio (s * m)) ≤
      ENNReal.ofReal (exp (-s)) := by
    have hdev := h_indep.measureReal_sum_le_le_exp_expFamilyDiv (s := Finset.range s)
      (fun j _ ↦ hX j) hμ hm (hmc.trans hcμ.le)
    rw [Finset.card_range] at hdev
    calc (n : ℝ≥0∞) * P ((fun ω ↦ ∑ j ∈ Finset.range s, X j ω) ⁻¹' Iio (s * m))
        ≤ ENNReal.ofReal n * ENNReal.ofReal (exp (-(s * ρ.expFamilyDiv id m μ))) := by
          rw [ENNReal.ofReal_natCast]
          gcongr
          refine (measure_mono fun ω hω ↦ ?_).trans ((ENNReal.le_ofReal_iff_toReal_le
            (measure_ne_top _ _) (exp_pos _).le).2 hdev)
          exact (mem_Iio.1 hω).le
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hn0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          nth_rw 1 [← Real.exp_log hn0]
          rw [← exp_add, exp_le_exp]
          linarith
  calc _ ≤ ∫⁻ ω, (Ici (s * m)).indicator
            (fun S ↦ (expFamilyTSStackLaw ρ π s S (Ioi (c : EReal)))⁻¹ - 1)
              (∑ j ∈ Finset.range s, X j ω) +
          ((fun ω ↦ ∑ j ∈ Finset.range s, X j ω) ⁻¹' Iio (s * m)).indicator
            (fun _ ↦ (n : ℝ≥0∞)) ω ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rcases le_or_gt (s * m) (∑ j ∈ Finset.range s, X j ω) with hω | hω
        · rw [indicator_of_mem (mem_Ici.2 hω)]
          exact (min_le_left _ _).trans le_self_add
        · have hω' : ω ∈ (fun ω ↦ ∑ j ∈ Finset.range s, X j ω) ⁻¹' Iio (s * m) :=
            mem_preimage.2 (mem_Iio.2 hω)
          rw [indicator_of_mem hω']
          exact (min_le_right _ _).trans le_add_self
    _ ≤ _ := by
        rw [lintegral_add_right' _ (aemeasurable_const.indicator₀
          (hS.nullMeasurable measurableSet_Iio))]
        exact add_le_add h_high ((lintegral_indicator_const_le _ _).trans h_low)

/-- **The optimal arm is rarely underestimated by Thompson sampling, for an infinite prior.** Let
`X₀, X₁, …` be independent and dominated on `Set.Iic 0` by the member of mean `μ` of the natural
exponential family of `ρ`, of divergence `d`, let `c < μ` be a mean of the family, and let the prior
`π` give positive mass to every nondegenerate interval of natural parameters. The mass of `π` on
the natural parameters of the means at most `c` may be infinite, but suppose that for every `ε > 0`
there is a constant `C` such that every `L ≥ 0` has a mean `m ≤ c` with `d(m, μ) ≥ L` and
`∫_{ψ'(θ) ≤ c} exp (-d(m, min m ψ'(θ))) dπ(θ) ≤ ε L + C`: the mass of `π`, truncated below the
mean `m`, is negligible compared to `d(m, μ)`. Write `G_s` for the probability that the perturbation
of Thompson sampling with the prior `π`, after the observations `X₀, …, X_{s-1}`, exceeds `c`. Then
for every `ε > 0` there is a constant `C` with
`∑_{s < n} E[min (1 / G_s - 1) n] ≤ ε log n + C` for every `n`. -/
theorem iIndepFun.exists_sum_lintegral_min_inv_expFamilyTSStackLaw_Ioi_sub_one_le
    [SFinite ρ] [SFinite π] (h_indep : iIndepFun X P)
    (hX : ∀ k, MGFDominatedOn (X k) P id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans id)
    (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ)
    (hπ : ∀ a b, a < b → Icc a b ⊆ interior (integrableExpSet id ρ) → π (Icc a b) ≠ 0)
    (hπc : ∀ ε > 0, ∃ C : ℝ, ∀ L ≥ 0, ∃ m ∈ ρ.expFamilyMeans id, m ≤ c ∧
      L ≤ ρ.expFamilyDiv id m μ ∧ ∫⁻ θ in {θ | deriv (cgf id ρ) θ ≤ c},
        ENNReal.ofReal (exp (-ρ.expFamilyDiv id m (min m (deriv (cgf id ρ) θ)))) ∂π ≤
          ENNReal.ofReal (ε * L + C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ ω, min
        ((expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, X k ω) (Ioi (c : EReal)))⁻¹ - 1) n ∂P ≤
      ENNReal.ofReal (ε * log n + C) := by
  obtain ⟨K, hK, k, hk, h⟩ :=
    h_indep.exists_lintegral_min_inv_expFamilyTSStackLaw_Ioi_sub_one_le hX hT hμ hc hcμ hπ
  -- the constant `A` of the sum over `s`, and the accuracy `δ` with `A δ ≤ ε`
  set A := K * (1 + k⁻¹)
  have hA : 0 ≤ A := by positivity
  set δ := ε / (A + 1)
  have hδ : 0 < δ := by positivity
  have hAδ : A * δ ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C, hC⟩ := hπc δ hδ
  refine ⟨ε + A * max C 0 + 2, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  set M := δ * (log n + 1) + max C 0 with hM_def
  have hM : 0 ≤ M := by positivity
  have h_term (s : ℕ) :
      ∫⁻ ω, min ((expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, X k ω)
          (Ioi (c : EReal)))⁻¹ - 1) n ∂P ≤
        ENNReal.ofReal (K * exp (-(k * s)) * M + exp (-(1 * s))) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [expFamilyTSStackLaw_zero]
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hs)
    -- a mean `m` with `s d(m, μ) ≥ log n + s`
    obtain ⟨m, hm, hmc, hLm, hmass⟩ := hC (log n / s + 1) (by positivity)
    have hLm' : log n + s ≤ s * ρ.expFamilyDiv id m μ := by
      have := mul_le_mul_of_nonneg_left hLm (by linarith : (0 : ℝ) ≤ s)
      rwa [mul_add, mul_div_cancel₀ _ (by linarith), mul_one] at this
    have hML : δ * (log n / s + 1) + C ≤ M := by
      have : log n / s ≤ log n := div_le_self hlog hs1
      rw [hM_def]
      gcongr
      exact le_max_left _ _
    rw [ENNReal.ofReal_add (by positivity) (exp_pos _).le, ENNReal.ofReal_mul (by positivity),
      one_mul]
    refine (h s hs n hn m hm hmc hLm').trans ?_
    gcongr
    exact hmass.trans (ENNReal.ofReal_le_ofReal hML)
  refine (Finset.sum_le_sum fun s _ ↦ h_term s).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : K * (∑ s ∈ Finset.range n, exp (-(k * s))) * M ≤ A * M := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sum_range_exp_neg_mul_le_one_add hk n) hK) hM
  have h2 := Real.sum_range_exp_neg_mul_le_one_add one_pos n
  have h3 : A * M ≤ ε * (log n + 1) + A * max C 0 := by
    rw [hM_def, mul_add, ← mul_assoc]
    gcongr
  linarith

end ProbabilityTheory

namespace LMLExplore.Bandits

/-- **The optimal arm is rarely underestimated by Thompson sampling, in the reward-stack model.**
Let the rewards of arm `j` be dominated on `Set.Iic 0` by the member of mean `μ` of the natural
exponential family of `ρ`, let `c < μ` be a mean of the family, and let the prior `π` give finite
mass to the natural parameters of the means at most `c` and positive mass to every nondegenerate
interval of natural parameters. In the reward-stack model `streamMeasure ν`, write `G_{j s}` for
the probability that the perturbation of `j` after its first `s` rewards exceeds `c`. Then
`∑_{s < n} E[1 / G_{j s} - 1]` is bounded uniformly in the horizon `n`. -/
theorem exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_Ioi_sub_one_le {α : Type*}
    [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} {ρ π : Measure ℝ} [SFinite ρ]
    [SFinite π] {μ c : ℝ}
    (hν : MGFDominatedOn id (ν j) id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans id)
    (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ) (hπc : π {θ | deriv (cgf id ρ) θ ≤ c} ≠ ∞)
    (hπ : ∀ a b, a < b → Icc a b ⊆ interior (integrableExpSet id ρ) → π (Icc a b) ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ x,
        (expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, x k j) (Ioi (c : EReal)))⁻¹ - 1
          ∂(streamMeasure ν) ≤ ENNReal.ofReal C :=
  iIndepFun.exists_sum_lintegral_inv_expFamilyTSStackLaw_Ioi_sub_one_le
    (iIndepFun_eval_streamMeasure'' ν j)
    (fun k ↦ (identDistrib_eval_eval_id_streamMeasure ν k j).mgfDominatedOn.trans hν)
    hT hμ hc hcμ hπc hπ

/-- **Arms rarely underestimated by Thompson sampling.** For the natural exponential family of `ρ`
and the prior `π`, write `G_s` for the probability that the perturbation of the arm `j` after its
first `s` rewards, in the reward-stack model `streamMeasure ν`, exceeds the level `c`. The arm `j`
is rarely underestimated at the level `c` if `∑_{s < n} E[min (1 / G_s - 1) n] = o(log n)`: for
every `ε > 0`, there is a constant `C` such that this sum is at most `ε log n + C` for every `n`.
In the regret bound [LS, Theorem 36.2], the term of an optimal arm `j` is then negligible at the
scale `log n`. -/
def IsRarelyUnderestimated {α : Type*} [MeasurableSpace α] (ρ π : Measure ℝ) (ν : Kernel α ℝ)
    (j : α) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ x,
      min ((expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, x k j) (Ioi (c : EReal)))⁻¹ - 1) n
        ∂(streamMeasure ν) ≤ ENNReal.ofReal (ε * log n + C)

section IsRarelyUnderestimated

variable {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} {j : α} {ρ π : Measure ℝ} {μ c : ℝ}

/-- The defining property of `IsRarelyUnderestimated`. -/
lemma isRarelyUnderestimated_iff : IsRarelyUnderestimated ρ π ν j c ↔
    ∀ ε > 0, ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ x,
      min ((expFamilyTSStackLaw ρ π s (∑ k ∈ Finset.range s, x k j) (Ioi (c : EReal)))⁻¹ - 1) n
        ∂(streamMeasure ν) ≤ ENNReal.ofReal (ε * log n + C) :=
  Iff.rfl

/-- An arm rarely underestimated at a level is rarely underestimated at every smaller level. -/
lemma IsRarelyUnderestimated.anti {c' : ℝ} (h : IsRarelyUnderestimated ρ π ν j c) (hc : c' ≤ c) :
    IsRarelyUnderestimated ρ π ν j c' := fun ε hε ↦ by
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun n ↦ le_trans ?_ (hC n)⟩
  gcongr

variable [IsMarkovKernel ν] [SFinite ρ] [SFinite π]

/-- **An optimal arm is rarely underestimated under a prior that is finite on the low means.** Let
the rewards of arm `j` be dominated on `Set.Iic 0` by the member of mean `μ` of the natural
exponential family of `ρ`, let `c < μ` be a mean of the family, and let the prior `π` give finite
mass to the natural parameters of the means at most `c` and positive mass to every nondegenerate
interval of natural parameters. Then `j` is rarely underestimated at the level `c`. -/
theorem isRarelyUnderestimated_of_measure_ne_top
    (hν : MGFDominatedOn id (ν j) id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans id)
    (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ) (hπc : π {θ | deriv (cgf id ρ) θ ≤ c} ≠ ∞)
    (hπ : ∀ a b, a < b → Icc a b ⊆ interior (integrableExpSet id ρ) → π (Icc a b) ≠ 0) :
    IsRarelyUnderestimated ρ π ν j c := fun ε hε ↦ by
  obtain ⟨C, hC⟩ := exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_Ioi_sub_one_le
    hν hT hμ hc hcμ hπc hπ
  refine ⟨C, fun n ↦ (Finset.sum_le_sum fun s _ ↦ lintegral_mono fun x ↦ min_le_left _ _).trans
    ((hC n).trans (ENNReal.ofReal_le_ofReal ?_))⟩
  linarith [mul_nonneg hε.le (log_natCast_nonneg n)]

/-- **An optimal arm is rarely underestimated under a prior of small truncated mass on the low
means.** Let the rewards of arm `j` be dominated on `Set.Iic 0` by the member of mean `μ` of the
natural exponential family of `ρ`, of divergence `d`, let `c < μ` be a mean of the family, and let
the prior `π` give positive mass to every nondegenerate interval of natural parameters. Suppose that
for every `ε > 0` there is a constant `C` such that every `L ≥ 0` has a mean `m ≤ c` with
`d(m, μ) ≥ L` and `∫_{ψ'(θ) ≤ c} exp (-d(m, min m ψ'(θ))) dπ(θ) ≤ ε L + C`. Then `j` is rarely
underestimated at the level `c`. -/
theorem isRarelyUnderestimated_of_lintegral_exp_neg_expFamilyDiv_le
    (hν : MGFDominatedOn id (ν j) id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hT : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans id)
    (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ)
    (hπ : ∀ a b, a < b → Icc a b ⊆ interior (integrableExpSet id ρ) → π (Icc a b) ≠ 0)
    (hπc : ∀ ε > 0, ∃ C : ℝ, ∀ L ≥ 0, ∃ m ∈ ρ.expFamilyMeans id, m ≤ c ∧
      L ≤ ρ.expFamilyDiv id m μ ∧ ∫⁻ θ in {θ | deriv (cgf id ρ) θ ≤ c},
        ENNReal.ofReal (exp (-ρ.expFamilyDiv id m (min m (deriv (cgf id ρ) θ)))) ∂π ≤
          ENNReal.ofReal (ε * L + C)) :
    IsRarelyUnderestimated ρ π ν j c := fun _ hε ↦
  iIndepFun.exists_sum_lintegral_min_inv_expFamilyTSStackLaw_Ioi_sub_one_le
    (iIndepFun_eval_streamMeasure'' ν j)
    (fun k ↦ (identDistrib_eval_eval_id_streamMeasure ν k j).mgfDominatedOn.trans hν)
    hT hμ hc hcμ hπ hπc hε

/-- **An optimal arm is rarely underestimated under a Jeffreys prior of light lower tail.** Let the
rewards of arm `j` be dominated on `Set.Iic 0` by the member of mean `μ` of the natural exponential
family of `ρ`, let `c < μ` be a mean of the family, and let the Jeffreys prior of the family have a
light lower tail. Then `j` is rarely underestimated at the level `c` under this prior. -/
theorem isRarelyUnderestimated_jeffreysPrior
    (hν : MGFDominatedOn id (ν j) id (ρ.expFamily id (ρ.natParam id μ)) (Iic 0))
    (hμ : μ ∈ ρ.expFamilyMeans id) (hc : c ∈ ρ.expFamilyMeans id) (hcμ : c < μ)
    (hρ : ρ.HasLightJeffreysLowerTail id) :
    IsRarelyUnderestimated ρ (ρ.jeffreysPrior id) ν j c := by
  have hT := Measure.not_ae_eq_const_of_mem_expFamilyMeans hc hμ hcμ.ne
  have hπ (a b : ℝ) (hab : a < b) (hΘ : Icc a b ⊆ interior (integrableExpSet id ρ)) :=
    Measure.jeffreysPrior_Icc_ne_zero hT hab hΘ
  rcases Measure.hasLightJeffreysLowerTail_iff.1 hρ with h | h
  · exact isRarelyUnderestimated_of_measure_ne_top hν hT hμ hc hcμ (h c hc) hπ
  · exact isRarelyUnderestimated_of_lintegral_exp_neg_expFamilyDiv_le hν hT hμ hc hcμ hπ
      (h c hc μ hμ hcμ)

end IsRarelyUnderestimated

/-- **From bounds at levels below `μ'` to the asymptotic number of pulls.** Let `μ < μ'` be means of
the exponential family of `ρ`, with divergence `d`. Suppose that for every level `m < μ'` close
enough to `μ'` and every `0 < β < d(μ, m)`, the expected number of pulls of `a` before round `n` is
at most `log n / β + C`, for some `C` and every `n`. Then for every `c > 1 / d(μ, μ')`, it is
eventually at most `c log n`; that is, `limsup_n E[T_a(n)] / log n ≤ 1 / d(μ, μ')`. -/
theorem integral_pullCount_eventually_le_of_forall_lt_expFamilyDiv {ρ : Measure ℝ} {α : Type*}
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Ω → α}
    (hA : ∀ t, Measurable (A t)) {a : α} {μ μ' : ℝ} (hμ : μ ∈ ρ.expFamilyMeans id)
    (hμ' : μ' ∈ ρ.expFamilyMeans id) (hμμ' : μ < μ')
    (h : ∀ᶠ m in 𝓝[<] μ', ∀ β, 0 < β → β < ρ.expFamilyDiv id μ m → ∃ C : ℝ, ∀ n : ℕ,
      ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (log n / β + C))
    {c : ℝ} (hc : (ρ.expFamilyDiv id μ μ')⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, P[fun ω ↦ (pullCount A a n ω : ℝ)] ≤ c * log n := by
  have hρ := Measure.not_ae_eq_const_of_mem_expFamilyMeans hμ hμ' hμμ'.ne
  have hd0 : 0 < ρ.expFamilyDiv id μ μ' := Measure.expFamilyDiv_pos hμ hμ' hμμ'.ne
  have hc0 : 0 < c := (inv_pos.2 hd0).trans hc
  -- choose a level `m < μ'`, close enough to `μ'` that `1 / d(μ, m) < c`
  have h_div : Tendsto (fun x : ℝ ↦ (ρ.expFamilyDiv id μ x)⁻¹) (𝓝[<] μ')
      (𝓝 (ρ.expFamilyDiv id μ μ')⁻¹) := by
    have h_pair : Tendsto (fun x : ℝ ↦ (μ, x)) (𝓝[<] μ') (𝓝 (μ, μ')) :=
      ((Continuous.prodMk_right μ).tendsto μ').mono_left nhdsWithin_le_nhds
    have hM := Measure.isOpen_expFamilyMeans hρ
    exact (((Measure.continuousOn_expFamilyDiv hρ).continuousAt
      ((hM.prod hM).mem_nhds ⟨hμ, hμ'⟩)).tendsto.comp h_pair).inv₀ hd0.ne'
  have h_Ioo : ∀ᶠ x in 𝓝[<] μ', x ∈ Ioo μ μ' := Ioo_mem_nhdsLT hμμ'
  obtain ⟨m, hm, ⟨hμm, hmμ'⟩, hmc⟩ :=
    (h.and (h_Ioo.and (h_div.eventually_lt_const hc))).exists
  have hdm : 0 < ρ.expFamilyDiv id μ m := Measure.expFamilyDiv_pos hμ
    (Measure.Icc_subset_expFamilyMeans hμ hμ' ⟨hμm.le, hmμ'.le⟩) hμm.ne
  -- a rate `β` with `1 / β < c` and `β < d(μ, m)`
  have hcd : c⁻¹ < ρ.expFamilyDiv id μ m := inv_lt_of_inv_lt₀ hdm hmc
  obtain ⟨β, hcβ, hβd⟩ := exists_between hcd
  have hβ : 0 < β := (inv_pos.2 hc0).trans hcβ
  have hβc : β⁻¹ < c := inv_lt_of_inv_lt₀ hc0 hcβ
  obtain ⟨C, hC⟩ := hm β hβ hβd
  have hL : Tendsto (fun n : ℕ ↦ log n / log n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact (div_self (log_pos (by exact_mod_cast hn)).ne').symm
  filter_upwards [eventually_lt_mul_log_of_tendsto_div_log (tendsto_div_add_div_log hL β C) hβc]
    with n hn
  have h_le := hC n
  rw [lintegral_pullCount_eq_ofReal_integral hA] at h_le
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 h_le) with h_le | h_le
  · exact h_le.trans hn.le
  · exact h_le.trans (mul_nonneg hc0.le (log_natCast_nonneg n))

namespace ExpFamilyTS

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ρ : α → Measure ℝ} [∀ a, SFinite (ρ a)] {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- **Number of pulls of Thompson sampling with the Jeffreys prior** [KKM13, proof of
Theorem 2]. In a run of Thompson sampling with the Jeffreys priors of the families `ρ a` against
the stochastic bandit `Environment.bandit ν`, let `i` and `j` be arms and `c` a level with:
* the rewards of `i` dominated on `Set.univ` by the member of mean `μ < c` of `ρ i`, `c` a mean of
  `ρ i`, and the Jeffreys posterior of `ρ i` proper after some observations;
* the arm `j` rarely underestimated at the level `c`.
Then for every `0 < β < d_i(μ, c)` there is a constant `C` such that for every horizon `n`,
`E[T_i(n)] ≤ log n / β + C`. -/
theorem exists_lintegral_pullCount_le_log_div_add
    (h : IsAlgEnvSeq O A R (expFamilyTS ρ fun a ↦ (ρ a).jeffreysPrior id)
      (Environment.bandit ν) P)
    {i j : α} {μ c β : ℝ}
    (hνi : MGFDominatedOn id (ν i) id ((ρ i).expFamily id ((ρ i).natParam id μ)) univ)
    (hTi : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ i] fun _ ↦ c) (hμ : μ ∈ (ρ i).expFamilyMeans id)
    (hci : c ∈ (ρ i).expFamilyMeans id) (hμc : μ < c)
    (hprop : ∃ s₀ S₀, (ρ i).expFamilyPosterior id ((ρ i).jeffreysPrior id) s₀ S₀ ≠ 0)
    (hβ : 0 < β) (hβd : β < (ρ i).expFamilyDiv id μ c)
    (hj : IsRarelyUnderestimated (ρ j) ((ρ j).jeffreysPrior id) ν j c) :
    ∃ C : ℝ, ∀ n : ℕ, ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (log n / β + C) := by
  -- a rate `β' ∈ (β, d_i(μ, c))` leaves room for the term `ε log n`, with `ε = 1 / β - 1 / β'`
  obtain ⟨β', hββ', hβ'd⟩ := exists_between hβd
  have hβ' : 0 < β' := hβ.trans hββ'
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_pullCount_le_add_log h j hνi hTi hμ hci hμc hprop hβ' hβ'd
  obtain ⟨C₂, hC₂⟩ := hj (β⁻¹ - β'⁻¹) (sub_pos.2 (inv_strictAnti₀ hβ hββ'))
  have hε : 0 ≤ β⁻¹ - β'⁻¹ := (sub_pos.2 (inv_strictAnti₀ hβ hββ')).le
  refine ⟨1 + max C₂ 0 + max C₁ 0, fun n ↦ (hC₁ n).trans ?_⟩
  have hL : 0 ≤ log n := log_natCast_nonneg n
  calc _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal ((β⁻¹ - β'⁻¹) * log n + max C₂ 0) +
          ENNReal.ofReal (log n / β' + max C₁ 0) := by
        rw [ENNReal.ofReal_one]
        gcongr
        · refine (hC₂ n).trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
          exact le_max_left _ _
        · exact le_max_left _ _
    _ = ENNReal.ofReal (log n / β + (1 + max C₂ 0 + max C₁ 0)) := by
        rw [← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **Asymptotic number of pulls of Thompson sampling with the Jeffreys prior** [KKM13, Theorem 2].
In a run of Thompson sampling with the Jeffreys priors of the families `ρ a` against the
stochastic bandit `Environment.bandit ν`, let `a` and `b` be arms with means `μ_a < μ_b`, both
means of `ρ a`. Let the law of `a` be dominated on `Set.univ` by the member of mean `μ_a` of `ρ a`,
whose Jeffreys posterior is proper after some observations, and let `b` be rarely underestimated at
every level `m < μ_b` close enough to `μ_b`. Then for every `c > 1 / d_a(μ_a, μ_b)`, the expected
number of pulls of `a` during the first `n` rounds is eventually at most `c log n`; that is,
`limsup_n E[T_a(n)] / log n ≤ 1 / d_a(μ_a, μ_b)`. The arm `b` is typically an optimal arm. -/
theorem integral_pullCount_eventually_le
    (h : IsAlgEnvSeq O A R (expFamilyTS ρ fun a ↦ (ρ a).jeffreysPrior id)
      (Environment.bandit ν) P)
    {a b : α} (ha : (ν a)[id] ∈ (ρ a).expFamilyMeans id)
    (hνa : MGFDominatedOn id (ν a) id ((ρ a).expFamily id ((ρ a).natParam id (ν a)[id])) univ)
    (hpropa : ∃ s₀ S₀, (ρ a).expFamilyPosterior id ((ρ a).jeffreysPrior id) s₀ S₀ ≠ 0)
    (hb : ∀ᶠ m in 𝓝[<] (ν b)[id],
      IsRarelyUnderestimated (ρ b) ((ρ b).jeffreysPrior id) ν b m)
    (hab : (ν a)[id] < (ν b)[id]) (hba : (ν b)[id] ∈ (ρ a).expFamilyMeans id) {c : ℝ}
    (hc : ((ρ a).expFamilyDiv id (ν a)[id] (ν b)[id])⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, P[fun ω ↦ (pullCount A a n ω : ℝ)] ≤ c * log n := by
  have hρa := Measure.not_ae_eq_const_of_mem_expFamilyMeans ha hba hab.ne
  refine integral_pullCount_eventually_le_of_forall_lt_expFamilyDiv h.measurable_action ha hba hab
    ?_ hc
  have h_Ioo : ∀ᶠ m in 𝓝[<] (ν b)[id], m ∈ Ioo (ν a)[id] (ν b)[id] := Ioo_mem_nhdsLT hab
  filter_upwards [hb, h_Ioo] with m hbm ⟨ham, hmb⟩ β hβ hβd
  exact exists_lintegral_pullCount_le_log_div_add h hνa hρa ha
    (Measure.Icc_subset_expFamilyMeans ha hba ⟨ham.le, hmb.le⟩) ham hpropa hβ hβd hbm

end ExpFamilyTS

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ρ : α → Measure ℝ} [∀ a, SFinite (ρ a)] {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- **Asymptotic regret of Thompson sampling with the Jeffreys prior, when the optimal arm is rarely
underestimated**: the upper bound of [KKM13, Theorem 1] for a larger class of families. In a run of
Thompson sampling with the Jeffreys priors of the families `ρ a` against the stochastic bandit
`Environment.bandit ν`, let the mean `μ_a` of every arm `a` with positive gap lie in the interval of
means of `ρ a`, together with the largest mean `μ*`, let its law be dominated on `Set.univ` by the
member of mean `μ_a` of `ρ a`, and let the Jeffreys posterior of `ρ a` be proper after some
observations. Let the optimal arm be rarely
underestimated at every level `m < μ*` close enough to `μ*`. Then for every
`c > ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`, the expected regret at horizon `n` is eventually at most
`c log n`; that is, `limsup_n E[R_n] / log n ≤ ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`. -/
theorem expFamilyTS_jeffreysPrior_regret_eventually_le_of_isRarelyUnderestimated
    [StandardBorelSpace α]
    (h : IsAlgEnvSeq O A R (expFamilyTS ρ fun a ↦ (ρ a).jeffreysPrior id)
      (Environment.bandit ν) P)
    (hμ : ∀ a, 0 < gap ν a → (ν a)[id] ∈ (ρ a).expFamilyMeans id)
    (hν : ∀ a, 0 < gap ν a →
      MGFDominatedOn id (ν a) id ((ρ a).expFamily id ((ρ a).natParam id (ν a)[id])) univ)
    (hprop : ∀ a, 0 < gap ν a →
      ∃ s₀ S₀, (ρ a).expFamilyPosterior id ((ρ a).jeffreysPrior id) s₀ S₀ ≠ 0)
    (hμs : ∀ a, 0 < gap ν a → (ν (bestArm ν))[id] ∈ (ρ a).expFamilyMeans id)
    (hs : ∀ᶠ m in 𝓝[<] (ν (bestArm ν))[id], IsRarelyUnderestimated (ρ (bestArm ν))
      ((ρ (bestArm ν)).jeffreysPrior id) ν (bestArm ν) m) {c : ℝ}
    (hc : ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
      gap ν a / (ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id] < c) :
    ∀ᶠ n : ℕ in atTop, P[regret ν A n] ≤ c * log n :=
  integral_regret_eventually_le_of_forall_integral_pullCount_eventually_le
    h.measurable_action (.of_forall fun n ↦ log_natCast_nonneg n)
    (fun a ↦ ((ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id])⁻¹)
    (fun a ha _ hc ↦ ExpFamilyTS.integral_pullCount_eventually_le h (hμ a ha) (hν a ha)
      (hprop a ha) hs (by linarith [gap_eq_bestArm_sub (ν := ν) (a := a)]) (hμs a ha) hc)
    (by simpa only [div_eq_mul_inv] using hc)

/-- **Asymptotic regret of Thompson sampling with the Jeffreys prior** [KKM13, Theorem 1, upper
bound]. In a run of Thompson sampling with the Jeffreys priors of the families `ρ a` against the
stochastic bandit `Environment.bandit ν`, let the mean `μ_a` of every arm `a` with positive gap
lie in the interval of means of `ρ a`, together with the largest mean `μ*`, let its law be
dominated on `Set.univ` by the member of mean `μ_a` of `ρ a`, and let the Jeffreys posterior of
`ρ a` be proper after some observations. Let the optimal arm `a*` have its mean `μ*` in the
interval of means of `ρ a*`, its law dominated on `Set.Iic 0` by the member of mean `μ*`, a
statistic that is not almost everywhere constant, and a Jeffreys prior of light lower tail. Then for
every
`c > ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`, the expected regret at horizon `n` is eventually at most
`c log n`; that is, `limsup_n E[R_n] / log n ≤ ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`. -/
theorem expFamilyTS_jeffreysPrior_regret_eventually_le [StandardBorelSpace α]
    (h : IsAlgEnvSeq O A R (expFamilyTS ρ fun a ↦ (ρ a).jeffreysPrior id)
      (Environment.bandit ν) P)
    (hμ : ∀ a, 0 < gap ν a → (ν a)[id] ∈ (ρ a).expFamilyMeans id)
    (hν : ∀ a, 0 < gap ν a →
      MGFDominatedOn id (ν a) id ((ρ a).expFamily id ((ρ a).natParam id (ν a)[id])) univ)
    (hprop : ∀ a, 0 < gap ν a →
      ∃ s₀ S₀, (ρ a).expFamilyPosterior id ((ρ a).jeffreysPrior id) s₀ S₀ ≠ 0)
    (hμs : ∀ a, 0 < gap ν a → (ν (bestArm ν))[id] ∈ (ρ a).expFamilyMeans id)
    (hs : (ν (bestArm ν))[id] ∈ (ρ (bestArm ν)).expFamilyMeans id)
    (hνs : MGFDominatedOn id (ν (bestArm ν)) id ((ρ (bestArm ν)).expFamily id
      ((ρ (bestArm ν)).natParam id (ν (bestArm ν))[id])) (Iic 0))
    (hρs : ∀ c, ¬ (id : ℝ → ℝ) =ᵐ[ρ (bestArm ν)] fun _ ↦ c)
    (hπs : (ρ (bestArm ν)).HasLightJeffreysLowerTail id) {c : ℝ}
    (hc : ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
      gap ν a / (ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id] < c) :
    ∀ᶠ n : ℕ in atTop, P[regret ν A n] ≤ c * log n :=
  expFamilyTS_jeffreysPrior_regret_eventually_le_of_isRarelyUnderestimated h hμ hν hprop hμs
    (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((Measure.isOpen_expFamilyMeans hρs).mem_nhds hs),
        self_mem_nhdsWithin] with m hm hmμ
      exact isRarelyUnderestimated_jeffreysPrior hνs hs hm hmμ hπs) hc

end LMLExplore.Bandits
