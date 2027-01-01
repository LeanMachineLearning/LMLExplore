/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Kernel.Poisson
public import LMLExplore.Probability.MarkovChain.MarkovProperty
public import LMLExplore.Probability.Martingale.SubGaussian
public import LMLExplore.Probability.Moments.SubGaussian.Conditional
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import LMLExplore.Algebra.BigOperators.Intervals
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.MeasureTheory.Integral.Layercake
import LMLExplore.Order.ConditionallyCompleteLattice.Group
import LMLExplore.Probability.Kernel.Matrix
import LMLExplore.Probability.MarkovChain.RecurrentClass
import LMLExplore.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.MarkovChain.Filtered.Path

/-!
# The Poisson equation along a Markov chain

Let `X` be a homogeneous Markov chain with transition kernel `κ`, on any measurable space. A
solution of a Poisson equation turns an additive functional of the chain into a sum of martingale
differences and a bounded term. The Azuma–Hoeffding inequality then bounds its deviations.

**Functions of two states.** Let `F` be a function of two states and `g`, `u` functions of one state
with `κ F - g = u - κ u`, where `κ F` is the function `x ↦ ∫ y, F x y ∂κ x`. Then
`∑ k < n, (F (X k) (X (k + 1)) - g (X k)) = u (X 0) - u (X n) + M n`, where the increments
`F (X k) (X (k + 1)) + u (X (k + 1)) - (g (X k) + u (X k))` of `M` are centered given the past. If
the values of `u` differ by at most `b`, and those of `y ↦ F x y + u y` by at most `d` for every
`x`, then `P(s + b ≤ |∑ k < n, (F (X k) (X (k + 1)) - g (X k))|) ≤ 2 exp (-2 s ^ 2 / (n d ^ 2))` for
`s ≥ 0`, also for the maximum over the times up to `n`. The probabilities that the average
`(1 / n) ∑ k < n, (F (X k) (X (k + 1)) - g (X k))` is at least `ε > 0` in absolute value thus have a
finite sum over `n`. The chain is any process with the Markov property for a filtration.

**Finite spaces.** On a finite space, with any communicating classes and any period, the equation
has a solution with `g` harmonic, `κ g = g`, for every `F`
(`ProbabilityTheory.Kernel.exists_eq_harmonic_add_sub`). This gives a Hoeffding bound with constants
that depend only on `κ` and `F`, not on the chain or its initial law. A harmonic function is
constant on each closed communicating class
(`ProbabilityTheory.Kernel.eq_of_integral_eq_of_mem_communicatingClass`), but it can take different
values on two of them. The function `g` is the only harmonic function whose integral for every
invariant probability measure `π` is that of `F` under `π ⊗ κ`
(`ProbabilityTheory.Kernel.eq_of_forall_invariant_integral_eq`).

**Functions of one state, centered at a constant.** Let now `X` be the coordinate process on path
space `ℕ → α` under the law `markovChainLaw ν κ` of the chain with initial law `ν`, with its natural
filtration `MeasureTheory.Filtration.piLE`. If a bounded measurable `g` solves the Poisson equation
`g - κ g = f - c` for a bounded measurable `f` and a constant `c` (for instance the solution
`ProbabilityTheory.Kernel.poissonSolution` with `c = ∫ f dπ` when `κ` is uniformly ergodic with
invariant law `π`), then `∑ k < n, (f (X k) - c) = g (X 0) - g (X n) + M n`, where
`M n = ∑ k < n, (g (X (k + 1)) - κ g (X k))` is a martingale. For every `b ≥ osc g = sup g - inf g`,
the concentration bound is
`P(|(1 / n) ∑ k < n, f (X k) - c| ≥ ε) ≤ 2 exp (-2 (n ε - b)₊ ^ 2 / (n b ^ 2))`,
and the Borel–Cantelli lemma gives the law of large numbers: `(1 / n) ∑ k < n, f (X k) → c` almost
surely and in mean square. When `κ` is uniformly ergodic, the averages tend almost surely to
`∫ f dπ` for the states of any homogeneous Markov chain with kernel `κ`, for any filtration.

The conditional sub-Gaussian bound on the increments is `LMLExplore.IsCondSubgaussian`, which does
not go through regular conditional distributions.

## Main statements

* `TauCeti.Probability.IsMarkovChain.isCondSubgaussian_sub_integral`: if the values of `G x` differ
  by at most `d` for every `x`, then `G (X n) (X (n + 1)) - ∫ y, G (X n) y ∂κ (X n)` is
  conditionally `(d / 2) ^ 2`-sub-Gaussian given the past.
* `TauCeti.Probability.IsMarkovChain.measureReal_exists_le_sum_sub_le`,
  `TauCeti.Probability.IsMarkovChain.measureReal_exists_le_abs_sum_sub_le`: the Hoeffding bounds for
  the additive functionals of two successive states.
* `TauCeti.Probability.IsMarkovChain.measureReal_le_abs_average_sub_le`,
  `TauCeti.Probability.IsMarkovChain.tsum_measure_le_abs_average_sub_ne_top`: the Hoeffding bound
  for their averages, and the finite sum over `n` of the probabilities of a deviation by `ε > 0`.
* `ProbabilityTheory.Kernel.exists_harmonic_measureReal_exists_le_abs_sum_sub_le`: the Hoeffding
  bound on a finite space, with a harmonic function.
* `ProbabilityTheory.Kernel.exists_harmonic_integral_abs_sum_sub_le`: the mean deviations on a
  finite space are at most `C * √n`, with a constant `C` that depends only on `κ` and `F`.
* `TauCeti.Probability.IsMarkovChain.tsum_measure_le_abs_average_sub_harmonic_ne_top`: the
  summable deviations on a finite space, for this harmonic function.
* `ProbabilityTheory.Kernel.sum_sub_eq_add_sum_sub_integralCLM`: the path-level decomposition for a
  function of one state.
* `MeasureTheory.Measure.martingale_sum_sub_integralCLM`: `M` is a martingale.
* `MeasureTheory.Measure.isCondSubgaussian_sub_integralCLM`: its increments are conditionally
  `(b / 2) ^ 2`-sub-Gaussian.
* `MeasureTheory.Measure.measureReal_le_sum_sub_le`,
  `MeasureTheory.Measure.measureReal_le_abs_average_sub_le`: the Hoeffding bounds for a function of
  one state.
* `MeasureTheory.Measure.ae_tendsto_average_markovChainLaw`,
  `MeasureTheory.Measure.tendsto_integral_sq_average_sub_markovChainLaw`: the law of large numbers,
  almost surely and in mean square.
* `TauCeti.Probability.IsMarkovChain.ae_tendsto_average`: the almost sure law of large numbers for
  the states of a uniformly ergodic chain.

## Implementation notes

The results on functions of two states and on finite spaces are adapted from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/FiniteChain.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has them for the coordinate process on a
finite space.

## References

* [S. Meyn and R. L. Tweedie, *Markov chains and stochastic stability*, 2nd edition, 2009][MT09],
  Chapter 17
* [P. W. Glynn and D. Ormoneit, *Hoeffding's inequality for uniformly ergodic Markov chains*,
  2002][GO02]
-/

public section

open MeasureTheory Filter Topology Finset LMLExplore TauCeti.Probability
open scoped ENNReal NNReal lp

/-! ### Additive functionals of two successive states -/

namespace TauCeti.Probability.IsMarkovChain

open ProbabilityTheory

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]

/-- **Conditional Hoeffding lemma for the transitions of a Markov chain.** If, for every `x`, the
values of the measurable function `G x` differ by at most `d`, then
`G (X n) (X (n + 1)) - ∫ y, G (X n) y ∂κ (X n)` is conditionally `(d / 2) ^ 2`-sub-Gaussian given
the past up to time `n`. -/
theorem isCondSubgaussian_sub_integral (h : IsMarkovChain ℱ X κ μ) {G : α → α → ℝ}
    (hG : Measurable (Function.uncurry G)) {d : ℝ} (hd : ∀ x y z, G x y - G x z ≤ d) (n : ℕ) :
    IsCondSubgaussian (ℱ n)
      (fun ω ↦ G (X n ω) (X (n + 1) ω) - ∫ y, G (X n ω) y ∂κ (X n ω)) ((‖d‖₊ / 2) ^ 2) μ := by
  have := h.isFiniteMeasure
  have hX (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hX2 : Measurable fun ω ↦ (X n ω, X (n + 1) ω) := by fun_prop
  -- given `X n = x`, the variable is `Y x (X (n + 1))`
  set Y : α → α → ℝ := fun x y ↦ G x y - ∫ z, G x z ∂κ x
  have hY : Measurable (Function.uncurry Y) := hG.sub
    (hG.stronglyMeasurable.integral_kernel_prod_right.measurable.comp measurable_fst)
  -- Hoeffding's lemma under `κ x`: `G x` has its values in an interval of length `d`
  have hGx (x : α) : ∀ᵐ y ∂κ x, G x y ∈ Set.Icc (⨅ z, G x z) ((⨅ z, G x z) + d) :=
    ae_of_all _ (mem_Icc_ciInf_of_forall_sub_le (hd x))
  have hYsub (x : α) : HasSubgaussianMGF (Y x) ((‖d‖₊ / 2) ^ 2) (κ x) := by
    simpa only [add_sub_cancel_left] using
      hasSubgaussianMGF_of_mem_Icc hG.of_uncurry_left.aemeasurable (hGx x)
  -- the exponentials of `Y` are bounded
  have hYd (x y : α) : |Y x y| ≤ d := by
    simp only [Y]
    rw [← one_smul ℝ (G _ _), ← probReal_univ (μ := κ x),
      ← integral_const_sub (.of_mem_Icc _ _ hG.of_uncurry_left.aemeasurable (hGx x))]
    exact abs_integral_le_of_abs_le fun z ↦ abs_le'.2 ⟨hd x y z, by linarith [hd x z y]⟩
  refine (isCondSubgaussian_iff_condExp_le (ℱ.le n)).2 ⟨hY.comp hX2, fun t ↦ ?_⟩
  have hexp (x y : α) : ‖Real.exp (t * Y x y)‖ ≤ Real.exp (|t| * d) := by
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr; exact hYd x y))
  have hm : Measurable (Function.uncurry fun x y ↦ Real.exp (t * Y x y)) := (hY.const_mul t).exp
  refine ⟨.of_bound (hm.comp hX2).aestronglyMeasurable _ (ae_of_all _ fun ω ↦ hexp _ _), ?_⟩
  filter_upwards [h.condExp_pair_succ n hm ⟨_, hexp⟩] with ω hω
  exact hω.trans_le ((hYsub (X n ω)).mgf_le t)

variable [IsProbabilityMeasure μ] {F : α → α → ℝ} {g u : α → ℝ} {b d s : ℝ}

/-- **Hoeffding's inequality for an additive functional of a Markov chain**, upper tail, up to
time `N`. Let `F` and `u` be measurable functions of two states and of one state that solve the
Poisson equation `κ F - g = u - κ u`, that is, `∫ y, (F x y + u y) ∂κ x = g x + u x` for every `x`.
If the values of `u` differ by at most `b`, and those of `y ↦ F x y + u y` by at most `d` for every
`x`, then for `s ≥ 0` the probability that
`s + b ≤ ∑ k < n, (F (X k) (X (k + 1)) - g (X k))` for some `n ≤ N` is at most
`exp (-2 s ^ 2 / (N d ^ 2))`. -/
theorem measureReal_exists_le_sum_sub_le (h : IsMarkovChain ℱ X κ μ)
    (hF : Measurable (Function.uncurry F)) (hu : Measurable u)
    (hg : ∀ x, ∫ y, (F x y + u y) ∂κ x = g x + u x) (hb : ∀ x y, u x - u y ≤ b)
    (hd : ∀ x y z, F x y + u y - (F x z + u z) ≤ d) (N : ℕ) (hs : 0 ≤ s) :
    μ.real {ω | ∃ n ≤ N, s + b ≤ ∑ k ∈ range n, (F (X k ω) (X (k + 1) ω) - g (X k ω))} ≤
      Real.exp (-2 * s ^ 2 / (N * d ^ 2)) := by
  -- the maximal Azuma–Hoeffding inequality for the differences
  -- `F (X k) (X (k + 1)) + u (X (k + 1)) - (g (X k) + u (X k))`
  have hG : Measurable (Function.uncurry fun x y ↦ F x y + u y) := hF.add (hu.comp measurable_snd)
  have hGm : Measurable (Function.uncurry fun x y ↦ F x y + u y - ∫ z, (F x z + u z) ∂κ x) :=
    hG.sub (hG.stronglyMeasurable.integral_kernel_prod_right.measurable.comp measurable_fst)
  have hH := measure_exists_le_sum_le_of_isCondSubgaussian (fun n ↦ hGm.comp
      (((h.adapted n).mono (ℱ.mono n.le_succ) le_rfl).prodMk (h.adapted (n + 1))))
    (h.isCondSubgaussian_sub_integral hG hd) hs N
  have hexp : -s ^ 2 / (2 * N * ((‖d‖₊ / 2) ^ 2 : ℝ≥0)) = -2 * s ^ 2 / (N * d ^ 2) := by
    push_cast
    rw [div_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hexp] at hH
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ((measure_mono ?_).trans hH)
  rintro ω ⟨n, hn, hω⟩
  refine ⟨n, hn, ?_⟩
  -- the terms `u (X (k + 1)) - u (X k)` have the sum `u (X n) - u (X 0) ≥ -b`
  have htel := sum_range_sub (fun k ↦ u (X k ω)) n
  simp only [Function.comp_apply, Function.uncurry_apply_pair, hg, sum_sub_distrib,
    sum_add_distrib] at hω htel ⊢
  linarith [hb (X 0 ω) (X n ω)]

/-- **Hoeffding's inequality for an additive functional of a Markov chain**, two-sided, up to
time `N`. Let `F` and `u` be measurable functions of two states and of one state that solve the
Poisson equation `κ F - g = u - κ u`, that is, `∫ y, (F x y + u y) ∂κ x = g x + u x` for every `x`.
If the values of `u` differ by at most `b`, and those of `y ↦ F x y + u y` by at most `d` for every
`x`, then for `s ≥ 0` the probability that
`s + b ≤ |∑ k < n, (F (X k) (X (k + 1)) - g (X k))|` for some `n ≤ N` is at most
`2 exp (-2 s ^ 2 / (N d ^ 2))`. -/
theorem measureReal_exists_le_abs_sum_sub_le (h : IsMarkovChain ℱ X κ μ)
    (hF : Measurable (Function.uncurry F)) (hu : Measurable u)
    (hg : ∀ x, ∫ y, (F x y + u y) ∂κ x = g x + u x) (hb : ∀ x y, u x - u y ≤ b)
    (hd : ∀ x y z, F x y + u y - (F x z + u z) ≤ d) (N : ℕ) (hs : 0 ≤ s) :
    μ.real {ω | ∃ n ≤ N, s + b ≤ |∑ k ∈ range n, (F (X k ω) (X (k + 1) ω) - g (X k ω))|} ≤
      2 * Real.exp (-2 * s ^ 2 / (N * d ^ 2)) := by
  -- the lower tail is the upper tail for `-F`, `-g` and `-u`
  have h₁ := h.measureReal_exists_le_sum_sub_le hF hu hg hb hd N hs
  have h₂ := h.measureReal_exists_le_sum_sub_le (F := fun x y ↦ -F x y) (g := fun x ↦ -g x)
    (u := fun x ↦ -u x) (b := b) (d := d) hF.neg hu.neg
    (fun x ↦ by simp_rw [← neg_add, integral_neg, hg]) (fun x y ↦ by linarith [hb y x])
    (fun x y z ↦ by linarith [hd x z y]) N hs
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  rintro ω ⟨n, hn, hω⟩
  refine (le_abs.1 hω).imp (fun hω ↦ ⟨n, hn, hω⟩) fun hω ↦ ⟨n, hn, ?_⟩
  simpa only [neg_sub_neg, ← sum_neg_distrib, neg_sub] using hω

/-- **Hoeffding's inequality for the average of an additive functional of a Markov chain.** Let `F`
and `u` be measurable functions of two states and of one state that solve the Poisson equation
`κ F - g = u - κ u`, that is, `∫ y, (F x y + u y) ∂κ x = g x + u x` for every `x`. If the values of
`u` differ by at most `b`, and those of `y ↦ F x y + u y` by at most `d` for every `x`, then
`P(ε ≤ |(1 / n) ∑ k < n, (F (X k) (X (k + 1)) - g (X k))|) ≤ 2 exp (-2 (n ε - b)₊ ^ 2 / (n d ^ 2))`
for every `n` and `ε`. -/
theorem measureReal_le_abs_average_sub_le (h : IsMarkovChain ℱ X κ μ)
    (hF : Measurable (Function.uncurry F)) (hu : Measurable u)
    (hg : ∀ x, ∫ y, (F x y + u y) ∂κ x = g x + u x) (hb : ∀ x y, u x - u y ≤ b)
    (hd : ∀ x y z, F x y + u y - (F x z + u z) ≤ d) (n : ℕ) (ε : ℝ) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k ∈ range n, (F (X k ω) (X (k + 1) ω) - g (X k ω))|} ≤
      2 * Real.exp (-2 * max (n * ε - b) 0 ^ 2 / (n * d ^ 2)) := by
  rcases le_or_gt (n * ε - b) 0 with hnε | hnε
  · rw [max_eq_right hnε]
    simpa using (measureReal_le_one (μ := μ)).trans one_le_two
  rw [max_eq_left hnε.le]
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (h.measureReal_exists_le_abs_sum_sub_le hF hu hg hb hd n hnε.le)
  rw [Set.mem_ofPred_eq, abs_mul, abs_inv, Nat.abs_cast] at hω
  refine ⟨n, le_rfl, ?_⟩
  rw [sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left hω n.cast_nonneg).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (abs_nonneg _) mul_inv_le_one

/-- **Summable deviations for the averages of an additive functional of a Markov chain.** Let `F`
and `u` be measurable functions of two states and of one state that solve the Poisson equation
`κ F - g = u - κ u`, that is, `∫ y, (F x y + u y) ∂κ x = g x + u x` for every `x`. If the values of
`u` differ by at most `b`, and those of `y ↦ F x y + u y` by at most `d` for every `x`, then for
every `ε > 0` the probabilities of
`ε ≤ |(1 / n) ∑ k < n, (F (X k) (X (k + 1)) - g (X k))|` have a finite sum over `n`. -/
theorem tsum_measure_le_abs_average_sub_ne_top (h : IsMarkovChain ℱ X κ μ)
    (hF : Measurable (Function.uncurry F)) (hu : Measurable u)
    (hg : ∀ x, ∫ y, (F x y + u y) ∂κ x = g x + u x) (hb : ∀ x y, u x - u y ≤ b)
    (hd : ∀ x y z, F x y + u y - (F x z + u z) ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ, μ {ω | ε ≤
      |(n : ℝ)⁻¹ * ∑ k ∈ range n, (F (X k ω) (X (k + 1) ω) - g (X k ω))|} ≠ ∞ := by
  have hs : Summable fun n : ℕ ↦
      2 * Real.exp (-2 * max (n * ε - b) 0 ^ 2 / (n * max d 1 ^ 2)) := by
    refine ((Real.summable_exp_neg_mul_sq_max_sub_div b (c := 2 / max d 1 ^ 2) (by positivity)
      hε).mul_left 2).congr fun n ↦ ?_
    congr 2
    ring
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n ↦ ?_)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h.measureReal_le_abs_average_sub_le hF hu hg hb
    (fun x y z ↦ (hd x y z).trans (le_max_left _ _)) n ε)

end TauCeti.Probability.IsMarkovChain

namespace ProbabilityTheory.Kernel

/-- Constants of the Hoeffding bounds for a function `F` of two states and a function `u` of one
state, on a finite space. -/
private lemma exists_forall_sub_le {α : Type*} [Finite α] (F : α → α → ℝ) (u : α → ℝ) :
    ∃ b d : ℝ, 0 ≤ b ∧ 0 < d ∧ (∀ x y, u x - u y ≤ b) ∧
      ∀ x y z, F x y + u y - (F x z + u z) ≤ d := by
  obtain ⟨b, hb⟩ := Finite.exists_le fun p : α × α ↦ u p.1 - u p.2
  obtain ⟨d, hd⟩ := Finite.exists_le fun p : α × α × α ↦
    F p.1 p.2.1 + u p.2.1 - (F p.1 p.2.2 + u p.2.2)
  exact ⟨max b 0, max d 1, le_max_right _ _, by positivity,
    fun x y ↦ (hb (x, y)).trans (le_max_left _ _),
    fun x y z ↦ (hd (x, y, z)).trans (le_max_left _ _)⟩

variable {α : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]

/-- **Hoeffding's inequality for the additive functionals of a finite Markov chain**, with any
communicating classes and any period. For every function `F` of two states there are a harmonic
function `h`, `κ h = h`, and constants `b ≥ 0` and `c > 0` such that, for every Markov chain `X`
with transition kernel `κ` on a probability space, for any filtration and any initial law, every `N`
and every `s ≥ 0`, the probability that `s + b ≤ |∑ t < n, (F (X t) (X (t + 1)) - h (X t))|` for
some `n ≤ N` is at most `2 exp (-s ^ 2 / (c N))`. For every finite invariant measure `π`, `h` has
the same integral under `π` as `F` under `π ⊗ κ`. -/
theorem exists_harmonic_measureReal_exists_le_abs_sum_sub_le (κ : Kernel α α) [IsMarkovKernel κ]
    (F : α → α → ℝ) :
    ∃ (h : α → ℝ) (b c : ℝ), (∀ x, ∫ y, h y ∂κ x = h x) ∧
      (∀ (π : Measure α) [IsFiniteMeasure π], κ.Invariant π →
        ∫ x, ∫ y, F x y ∂κ x ∂π = ∫ x, h x ∂π) ∧ 0 ≤ b ∧ 0 < c ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → α}, IsMarkovChain ℱ X κ μ →
        ∀ (N : ℕ) {s : ℝ}, 0 ≤ s →
          μ.real {ω | ∃ n ≤ N, s + b ≤
              |∑ t ∈ range n, (F (X t ω) (X (t + 1) ω) - h (X t ω))|} ≤
            2 * Real.exp (-s ^ 2 / (c * N)) := by
  obtain ⟨h, u, hh, hu⟩ := κ.exists_eq_harmonic_add_sub fun x ↦ ∫ y, F x y ∂κ x
  obtain ⟨b, d, hb0, hd0, hb, hd⟩ := exists_forall_sub_le F u
  refine ⟨h, b, d ^ 2 / 2, hh, fun π _ hπ ↦ hπ.integral_eq_of_eq_add_sub .of_finite .of_finite hu,
    hb0, by positivity, fun hX N s hs ↦ ?_⟩
  have hH := hX.measureReal_exists_le_abs_sum_sub_le (F := F) (g := h) .of_discrete .of_discrete
    (fun x ↦ by rw [integral_add .of_finite .of_finite, hu]; ring) hb hd N hs
  have hexp : -s ^ 2 / (d ^ 2 / 2 * N) = -2 * s ^ 2 / (N * d ^ 2) := by ring
  rwa [hexp]

/-- **Mean deviations of the additive functionals of a finite Markov chain**, with any communicating
classes and any period. For every function `F` of two states there are a harmonic function `h`,
`κ h = h`, and a constant `C ≥ 0` such that, for every Markov chain `X` with transition kernel `κ`
on a probability space, for any filtration and any initial law, and every `n`, the mean of
`|∑ t < n, (F (X t) (X (t + 1)) - h (X t))|` is at most `C * √n`. For every finite invariant measure
`π`, `h` has the same integral under `π` as `F` under `π ⊗ κ`. -/
theorem exists_harmonic_integral_abs_sum_sub_le (κ : Kernel α α) [IsMarkovKernel κ]
    (F : α → α → ℝ) :
    ∃ (h : α → ℝ) (C : ℝ), (∀ x, ∫ y, h y ∂κ x = h x) ∧
      (∀ (π : Measure α) [IsFiniteMeasure π], κ.Invariant π →
        ∫ x, ∫ y, F x y ∂κ x ∂π = ∫ x, h x ∂π) ∧ 0 ≤ C ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → α}, IsMarkovChain ℱ X κ μ → ∀ n : ℕ,
          ∫ ω, |∑ t ∈ range n, (F (X t ω) (X (t + 1) ω) - h (X t ω))| ∂μ ≤ C * √n := by
  obtain ⟨h, b, c, hh, hFh, hb, hc, hH⟩ :=
    exists_harmonic_measureReal_exists_le_abs_sum_sub_le κ F
  refine ⟨h, b + 2 * √(2 * c), hh, hFh, by positivity, fun {Ω mΩ μ _ ℱ X} hX n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  set S : Ω → ℝ := fun ω ↦ |∑ t ∈ range n, (F (X t ω) (X (t + 1) ω) - h (X t ω))|
  have hXm (t : ℕ) : Measurable (X t) := hX.adapted.measurable
  have hS : Measurable S := by
    refine continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun t _ ↦ ?_)
    exact ((Measurable.of_discrete (f := Function.uncurry F)).comp
      ((hXm t).prodMk (hXm (t + 1)))).sub (Measurable.of_discrete.comp (hXm t))
  -- the tail of `S - b` is at most quadratic, since `exp (-u) ≤ 1 / u`
  have htail (s : ℝ) (hs : s > 0) :
      μ {ω | s < S ω - b} ≤ ENNReal.ofReal (2 * (c * n) / s ^ 2) := by
    rw [← ofReal_measureReal]
    have hsub : {ω | s < S ω - b} ⊆ {ω | ∃ m ≤ n, s + b ≤
        |∑ t ∈ range m, (F (X t ω) (X (t + 1) ω) - h (X t ω))|} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω
      exact ⟨n, le_rfl, (lt_sub_iff_add_lt.1 hω).le⟩
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans ((hH hX n hs.le).trans ?_))
    rw [mul_div_assoc]
    gcongr
    rw [neg_div, Real.exp_neg, ← inv_div (s ^ 2)]
    gcongr
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc ∫ ω, S ω ∂μ
  _ ≤ b + 2 * √(2 * (c * n)) := integral_le_add_two_mul_sqrt_of_measure_lt_sub_le hb (by positivity)
    hS.aestronglyMeasurable (ae_of_all _ fun ω ↦ abs_nonneg _) htail
  _ = b + 2 * √(2 * c) * √n := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), mul_assoc 2]
  _ ≤ (b + 2 * √(2 * c)) * √n := by nlinarith
/-- **Summable deviations for the additive functionals of a finite Markov chain**, with any
communicating classes and any period. Let `F` be a function of two states and `h` a harmonic
function, `κ h = h`, with the same integral as `F` for every invariant law: `∫ h dπ` is the integral
of `F` under `π ⊗ κ` for every invariant probability measure `π`. This is the function `h` of
`ProbabilityTheory.Kernel.exists_harmonic_measureReal_exists_le_abs_sum_sub_le`, and the only one
(`ProbabilityTheory.Kernel.eq_of_forall_invariant_integral_eq`). Then, for every Markov chain
`X` with transition kernel `κ` on a probability space, for any filtration and any initial law, and
every `ε > 0`, the probabilities of `ε ≤ |(1 / n) ∑ t < n, (F (X t) (X (t + 1)) - h (X t))|` have a
finite sum over `n`. -/
theorem _root_.TauCeti.Probability.IsMarkovChain.tsum_measure_le_abs_average_sub_harmonic_ne_top
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]
    (hX : IsMarkovChain ℱ X κ μ) {F : α → α → ℝ} {h : α → ℝ} (hh : ∀ x, ∫ y, h y ∂κ x = h x)
    (hF : ∀ (π : Measure α) [IsProbabilityMeasure π], κ.Invariant π →
      ∫ x, ∫ y, F x y ∂κ x ∂π = ∫ x, h x ∂π) {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ, μ {ω | ε ≤
      |(n : ℝ)⁻¹ * ∑ t ∈ range n, (F (X t ω) (X (t + 1) ω) - h (X t ω))|} ≠ ∞ := by
  obtain ⟨u, hu⟩ := (exists_eq_add_sub_iff_forall_invariant hh).2 hF
  obtain ⟨b, d, -, -, hb, hd⟩ := exists_forall_sub_le F u
  exact hX.tsum_measure_le_abs_average_sub_ne_top .of_discrete .of_discrete
    (fun x ↦ by rw [integral_add .of_finite .of_finite, hu]; ring) hb hd hε

end ProbabilityTheory.Kernel

/-! ### Additive functionals of one state, centered at a constant -/

namespace ProbabilityTheory.Kernel

variable {α : Type*} {mα : MeasurableSpace α} {κ : Kernel α α} [IsMarkovKernel κ]
  {f g : boundedMeasurable α} {c : ℝ}

/-- The Poisson equation `g - κ g = f - c • 1`, evaluated at a point. -/
lemma apply_sub_integralCLM_apply (hg : g - κ.integralCLM g = f - c • 1) (x : α) :
    (g : ℓ^∞(α, ℝ)) x - (κ.integralCLM g : ℓ^∞(α, ℝ)) x = (f : ℓ^∞(α, ℝ)) x - c := by
  rw [← boundedMeasurable.sub_smul_one_apply f c x, ← hg, boundedMeasurable.coeFn_sub,
    Pi.sub_apply]

/-- The Poisson equation `g - κ g = f - c • 1` in the form `∫ y, (f x + g y) ∂κ x = c + g x`. -/
private lemma integral_add_eq_of_sub_integralCLM_eq (hg : g - κ.integralCLM g = f - c • 1) (x : α) :
    ∫ y, ((f : ℓ^∞(α, ℝ)) x + (g : ℓ^∞(α, ℝ)) y) ∂κ x = c + (g : ℓ^∞(α, ℝ)) x := by
  rw [integral_add (integrable_const _) (boundedMeasurable.integrable g _), integral_const,
    probReal_univ, one_smul, ← integralCLM_apply]
  linarith [apply_sub_integralCLM_apply hg x]

/-- **The Poisson decomposition of an additive functional.** If `g - κ g = f - c`, then along every
path `ω`, `∑ k < n, (f (ω k) - c) = g (ω 0) - g (ω n) + ∑ k < n, (g (ω (k + 1)) - κ g (ω k))`. -/
theorem sum_sub_eq_add_sum_sub_integralCLM (hg : g - κ.integralCLM g = f - c • 1) (ω : ℕ → α)
    (n : ℕ) :
    ∑ k ∈ range n, ((f : ℓ^∞(α, ℝ)) (ω k) - c) =
      (g : ℓ^∞(α, ℝ)) (ω 0) - (g : ℓ^∞(α, ℝ)) (ω n) +
        ∑ k ∈ range n, ((g : ℓ^∞(α, ℝ)) (ω (k + 1)) - (κ.integralCLM g : ℓ^∞(α, ℝ)) (ω k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, ← apply_sub_integralCLM_apply hg]
    ring

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open ProbabilityTheory Kernel

variable {α : Type*} {mα : MeasurableSpace α} {κ : Kernel α α} [IsMarkovKernel κ]
  {ν : Measure α} [IsProbabilityMeasure ν] {f g : boundedMeasurable α} {c b : ℝ}

/-! ### The martingale -/

/-- The increment `g (X (k + 1)) - κ g (X k)` of the martingale of the Poisson decomposition. -/
private lemma measurable_increment (g : boundedMeasurable α) (k : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) (k + 1)] fun ω : ℕ → α ↦
      (g : ℓ^∞(α, ℝ)) (ω (k + 1)) - (κ.integralCLM g : ℓ^∞(α, ℝ)) (ω k) :=
  ((boundedMeasurable.measurable g).comp (Filtration.measurable_piLE_apply le_rfl)).sub
    ((boundedMeasurable.measurable _).comp (Filtration.measurable_piLE_apply k.le_succ))

private lemma integrable_increment (g : boundedMeasurable α) (k : ℕ) :
    Integrable (fun ω : ℕ → α ↦
      (g : ℓ^∞(α, ℝ)) (ω (k + 1)) - (κ.integralCLM g : ℓ^∞(α, ℝ)) (ω k)) (markovChainLaw ν κ) :=
  ((boundedMeasurable.integrable g _).comp_measurable (measurable_pi_apply _)).sub
    ((boundedMeasurable.integrable _ _).comp_measurable (measurable_pi_apply _))

/-- **The martingale of the Poisson decomposition.** For a bounded measurable `g`,
`M n = ∑ k < n, (g (X (k + 1)) - κ g (X k))` is a martingale for the natural filtration of the
chain. -/
theorem martingale_sum_sub_integralCLM (g : boundedMeasurable α) :
    Martingale (fun n ω ↦ ∑ k ∈ range n,
      ((g : ℓ^∞(α, ℝ)) (ω (k + 1)) - (κ.integralCLM g : ℓ^∞(α, ℝ)) (ω k)))
      (Filtration.piLE (X := fun _ : ℕ ↦ α)) (markovChainLaw ν κ) := by
  refine martingale_sum_range_of_condExp_eq_zero
    (fun n ↦ (measurable_increment g n).stronglyMeasurable) (integrable_increment g) fun n ↦ ?_
  -- the increment `g (X (n + 1)) - κ g (X n)` has conditional expectation zero
  have hκg : StronglyMeasurable[Filtration.piLE n]
      fun ω : ℕ → α ↦ (κ.integralCLM g : ℓ^∞(α, ℝ)) (ω n) :=
    ((boundedMeasurable.measurable _).comp
      (Filtration.measurable_piLE_apply le_rfl)).stronglyMeasurable
  have hgint : Integrable (fun ω : ℕ → α ↦ (g : ℓ^∞(α, ℝ)) (ω (n + 1))) (markovChainLaw ν κ) :=
    (boundedMeasurable.integrable g _).comp_measurable (measurable_pi_apply _)
  have hκint : Integrable (fun ω : ℕ → α ↦ (κ.integralCLM g : ℓ^∞(α, ℝ)) (ω n))
      (markovChainLaw ν κ) :=
    (boundedMeasurable.integrable _ _).comp_measurable (measurable_pi_apply _)
  filter_upwards [condExp_sub hgint hκint (Filtration.piLE n),
    (isMarkovChain_markovChainLaw ν κ).condExp_eq n _ (boundedMeasurable.measurable g)
      ⟨‖g‖, boundedMeasurable.abs_apply_le_norm g⟩] with ω h₁ h₂
  rw [← Pi.sub_def, h₁, Pi.sub_apply, h₂, ← integralCLM_apply,
    condExp_of_stronglyMeasurable (Filtration.le _ n) hκg hκint, sub_self, Pi.zero_apply]

/-! ### Concentration -/

/-- **Conditional Hoeffding lemma for the increments.** Given the history `X 0, …, X n`, the
increment `g (X (n + 1)) - κ g (X n)` is centered and lies in an interval of length `osc g`, hence
is conditionally `(b / 2) ^ 2`-sub-Gaussian for every `b ≥ osc g`. -/
theorem isCondSubgaussian_sub_integralCLM (g : boundedMeasurable α) (hb : orderUnitOsc 1 g ≤ b)
    (n : ℕ) :
    IsCondSubgaussian (Filtration.piLE n)
      (fun ω : ℕ → α ↦ (g : ℓ^∞(α, ℝ)) (ω (n + 1)) - (κ.integralCLM g : ℓ^∞(α, ℝ)) (ω n))
      ((‖b‖₊ / 2) ^ 2) (markovChainLaw ν κ) := by
  simpa only [integralCLM_apply] using
    (isMarkovChain_markovChainLaw ν κ).isCondSubgaussian_sub_integral
      (G := fun _ y ↦ (g : ℓ^∞(α, ℝ)) y) ((boundedMeasurable.measurable g).comp measurable_snd)
      (fun _ y z ↦ (boundedMeasurable.sub_apply_le_orderUnitOsc_one g y z).trans hb) n

/-- **Hoeffding's inequality for an additive functional of a Markov chain.** If `g - κ g = f - c`
for bounded measurable `f` and `g`, then for `osc g ≤ b ≤ ε`,
`P(ε ≤ ∑ k < n, (f (X k) - c)) ≤ exp (-2 (ε - b) ^ 2 / (n b ^ 2))`. -/
theorem measureReal_le_sum_sub_le
    (hg : g - κ.integralCLM g = f - c • 1) (hb : orderUnitOsc 1 g ≤ b) (n : ℕ) {ε : ℝ}
    (hbε : b ≤ ε) :
    (markovChainLaw ν κ).real {ω | ε ≤ ∑ k ∈ range n, ((f : ℓ^∞(α, ℝ)) (ω k) - c)} ≤
      Real.exp (-2 * (ε - b) ^ 2 / (n * b ^ 2)) := by
  have hosc (y z : α) : (g : ℓ^∞(α, ℝ)) y - (g : ℓ^∞(α, ℝ)) z ≤ b :=
    (boundedMeasurable.sub_apply_le_orderUnitOsc_one g y z).trans hb
  have h := (isMarkovChain_markovChainLaw ν κ).measureReal_exists_le_sum_sub_le
    (F := fun x _ ↦ (f : ℓ^∞(α, ℝ)) x) (g := fun _ ↦ c) (u := (g : ℓ^∞(α, ℝ))) (d := b)
    ((boundedMeasurable.measurable f).comp measurable_fst) (boundedMeasurable.measurable g)
    (integral_add_eq_of_sub_integralCLM_eq hg) hosc (fun x y z ↦ by linarith [hosc y z]) n
    (sub_nonneg.2 hbε)
  rw [sub_add_cancel] at h
  refine (measureReal_mono ?_).trans h
  exact fun ω hω ↦ ⟨n, le_rfl, hω⟩

/-- **Two-sided Hoeffding inequality for the averages of a Markov chain.** If `g - κ g = f - c`
for bounded measurable `f` and `g`, then for every `b ≥ osc g`,
`P(ε ≤ |(1 / n) ∑ k < n, f (X k) - c|) ≤ 2 exp (-2 (n ε - b)₊ ^ 2 / (n b ^ 2))`. -/
theorem measureReal_le_abs_average_sub_le
    (hg : g - κ.integralCLM g = f - c • 1) (hb : orderUnitOsc 1 g ≤ b) (n : ℕ) (ε : ℝ) :
    (markovChainLaw ν κ).real
        {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k ∈ range n, (f : ℓ^∞(α, ℝ)) (ω k) - c|} ≤
      2 * Real.exp (-2 * max (n * ε - b) 0 ^ 2 / (n * b ^ 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- both sides are trivial
    have hb0 := (orderUnitOsc_nonneg (1 : boundedMeasurable α) g).trans hb
    simpa [hb0] using (measureReal_le_one (μ := markovChainLaw ν κ)).trans one_le_two
  have hosc (y z : α) : (g : ℓ^∞(α, ℝ)) y - (g : ℓ^∞(α, ℝ)) z ≤ b :=
    (boundedMeasurable.sub_apply_le_orderUnitOsc_one g y z).trans hb
  simpa only [inv_mul_sum_range_sub_const hn] using
    (isMarkovChain_markovChainLaw ν κ).measureReal_le_abs_average_sub_le
      (F := fun x _ ↦ (f : ℓ^∞(α, ℝ)) x) (g := fun _ ↦ c) (u := (g : ℓ^∞(α, ℝ))) (d := b)
      ((boundedMeasurable.measurable f).comp measurable_fst) (boundedMeasurable.measurable g)
      (integral_add_eq_of_sub_integralCLM_eq hg) hosc (fun x y z ↦ by linarith [hosc y z]) n ε

/-! ### The law of large numbers -/

/-- **Law of large numbers for a Markov chain.** If `g - κ g = f - c` for bounded measurable `f`
and `g`, then the averages `(1 / n) ∑ k < n, f (X k)` converge to `c` almost surely. -/
theorem ae_tendsto_average_markovChainLaw (hg : g - κ.integralCLM g = f - c • 1) :
    ∀ᵐ ω ∂(markovChainLaw ν κ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, (f : ℓ^∞(α, ℝ)) (ω k)) atTop (𝓝 c) := by
  have hosc (y z : α) : (g : ℓ^∞(α, ℝ)) y - (g : ℓ^∞(α, ℝ)) z ≤ orderUnitOsc 1 g :=
    boundedMeasurable.sub_apply_le_orderUnitOsc_one g y z
  -- for each `ε = 1 / (j + 1)`, Borel–Cantelli: eventually `|average - c| < ε`
  have hε (j : ℕ) : ∀ᵐ ω ∂(markovChainLaw ν κ), ∀ᶠ n : ℕ in atTop, ω ∉ {ω | 1 / ((j : ℝ) + 1) ≤
      |(n : ℝ)⁻¹ * ∑ k ∈ range n, ((f : ℓ^∞(α, ℝ)) (ω k) - c)|} := by
    refine ae_eventually_notMem ?_
    exact (isMarkovChain_markovChainLaw ν κ).tsum_measure_le_abs_average_sub_ne_top
      (F := fun x _ ↦ (f : ℓ^∞(α, ℝ)) x) (g := fun _ ↦ c) (u := (g : ℓ^∞(α, ℝ)))
      ((boundedMeasurable.measurable f).comp measurable_fst) (boundedMeasurable.measurable g)
      (integral_add_eq_of_sub_integralCLM_eq hg) hosc (fun x y z ↦ by linarith [hosc y z])
      (by positivity)
  filter_upwards [ae_all_iff.2 hε] with ω hω
  refine Metric.tendsto_atTop.2 fun ε hεpos ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hεpos
  obtain ⟨N, hN⟩ := ((hω j).and (eventually_ne_atTop 0)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlt, hn0⟩ := hN n hn
  rw [not_le, inv_mul_sum_range_sub_const hn0] at hlt
  rw [Real.dist_eq]
  exact hlt.trans hj

/-- **Mean-square law of large numbers for a Markov chain.** If `g - κ g = f - c` for bounded
measurable `f` and `g`, then `E[((1 / n) ∑ k < n, f (X k) - c) ^ 2] → 0`. -/
theorem tendsto_integral_sq_average_sub_markovChainLaw (hg : g - κ.integralCLM g = f - c • 1) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ range n, (f : ℓ^∞(α, ℝ)) (ω k) - c) ^ 2
      ∂(markovChainLaw ν κ)) atTop (𝓝 0) := by
  -- dominated convergence, with the constant bound `(‖f‖ + |c|) ^ 2`
  have hbound (n : ℕ) (ω : ℕ → α) :
      |(n : ℝ)⁻¹ * ∑ k ∈ range n, (f : ℓ^∞(α, ℝ)) (ω k)| ≤ ‖f‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by exact_mod_cast hn)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum fun k (_ : k ∈ range n) ↦ boundedMeasurable.abs_apply_le_norm f (ω k)
  have hlim : ∀ᵐ ω ∂(markovChainLaw ν κ), Tendsto (fun n : ℕ ↦
      ((n : ℝ)⁻¹ * ∑ k ∈ range n, (f : ℓ^∞(α, ℝ)) (ω k) - c) ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_average_markovChainLaw (ν := ν) hg] with ω hω
    simpa using (hω.sub_const c).pow 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω : ℕ → α ↦
      ((n : ℝ)⁻¹ * ∑ k ∈ range n, (f : ℓ^∞(α, ℝ)) (ω k) - c) ^ 2) (markovChainLaw ν κ) :=
    ((((Finset.measurable_sum _ fun k _ ↦ (boundedMeasurable.measurable f).comp
      (measurable_pi_apply k)).const_mul _).sub_const _).pow_const 2).aestronglyMeasurable
  have hle (n : ℕ) : ∀ᵐ ω ∂(markovChainLaw ν κ),
      ‖((n : ℝ)⁻¹ * ∑ k ∈ range n, (f : ℓ^∞(α, ℝ)) (ω k) - c) ^ 2‖ ≤ (‖f‖ + |c|) ^ 2 := by
    refine .of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, sq_le_sq₀ (abs_nonneg _) (by positivity)]
    exact (abs_sub _ _).trans (add_le_add (hbound n ω) le_rfl)
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ (‖f‖ + |c|) ^ 2) hmeas
    (integrable_const _) hle hlim
  simpa only [integral_zero] using h

end MeasureTheory.Measure

namespace TauCeti.Probability.IsMarkovChain

open ProbabilityTheory

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → α} {κ : Kernel α α}
  [IsMarkovKernel κ] {π : Measure α} [IsProbabilityMeasure π]

/-- **The law of large numbers for a uniformly ergodic Markov chain**, from any initial law: the
averages of a bounded measurable function of the states tend almost surely to its integral for the
invariant law. -/
theorem ae_tendsto_average (h : IsMarkovChain ℱ X κ μ) (hκ : κ.IsUniformlyErgodic)
    (hπ : κ.Invariant π) {f : α → ℝ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) atTop
      (𝓝 (∫ x, f x ∂π)) := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨m, hm⟩ := hκ.exists_tvContraction_pow_le
  set F := boundedMeasurable.mk f hf ⟨C, Set.forall_mem_range.2 hC⟩
  have hF : ((F : ℓ^∞(α, ℝ)) : α → ℝ) = f := boundedMeasurable.coeFn_mk ..
  have hX (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hlaw : μ.map (fun ω n ↦ X n ω) = markovChainLaw (μ.map (X 0)) κ := by
    simpa [processShift_eq_shift_iterate, Function.comp_def] using
      h.map_processShift_restrict 0 MeasurableSet.univ
  have hlim := Measure.ae_tendsto_average_markovChainLaw (ν := μ.map (X 0))
    (Kernel.poissonSolution_sub_integralCLM hπ (hm.trans_lt (by norm_num)) F)
  rw [← hlaw, hF] at hlim
  exact ae_of_ae_map (by fun_prop) hlim

end TauCeti.Probability.IsMarkovChain
