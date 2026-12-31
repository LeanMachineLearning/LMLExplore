/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.PairwiseBetting.Basic
public import LMLExplore.Probability.MarkovChain.TransitionEstimate
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Probability.MarkovChain.BlockAverage
import LMLExplore.Probability.MarkovChain.MarkovProperty
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Probability.Kernel.Matrix.Transition
import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Pairwise betting against Markov alternatives

Pairwise betting tests exchangeability by betting on the order of the pairs
`(x (2 k), x (2 k + 1))` (`ProbabilityTheory.pairwiseWealth`). Against the alternative of a Markov
chain on a finite space, the statistician predicts the pair `(b, c)` of round `k ≥ 1` from the last
observation `a = x (2 k - 1)` with the mass `p a b * p b c`, for estimates `p` of the transition
probabilities chosen from the past [SR24, Section 2.1]. The wealth is a test martingale for the
exchangeable laws, whatever the estimates.

Let the observations be a uniformly ergodic Markov chain with transition kernel `κ`, invariant law
`π` and any initial law. If the estimates are strongly consistent, and positive at the transitions
that the chain can make, then almost surely `log W_n / (2 n)` tends to
`markovPairRate κ π = (1 / 2) ∑ a, π {a} ∑ (b, c), κ a {b} * κ b {c} *
  log (2 κ a {b} κ b {c} / (κ a {b} κ b {c} + κ a {c} κ c {b}))`,
where `W_n` is the wealth after `n` pairs [SR24, Theorem 2.1]. The rate is nonnegative, and it is
positive unless `κ a = π` for every state `a` that `π` charges, that is, unless the stationary chain
is i.i.d.; the wealth then tends to `∞`, and the test has power one. Laplace's estimates of the
transition probabilities (`ProbabilityTheory.laplaceTransition`) satisfy the hypotheses when `π`
charges every state.

## Main definitions

* `ProbabilityTheory.twoStepMass p a z`: the mass `p a z.1 * p z.1 z.2` of two successive
  transitions from `a`.
* `ProbabilityTheory.markovPairPredictor p`: the predictions of the pairs from the estimates `p` of
  the transition probabilities.
* `ProbabilityTheory.markovPairRate κ π`: the growth rate, per observation.

## Main statements

* `ProbabilityTheory.isTestMartingale_pairwiseWealth_markovPairPredictor`: the wealth is a test
  martingale for the exchangeable laws.
* `ProbabilityTheory.tendsto_log_pairwiseWealth_markovPairPredictor_div`: the growth rate of the
  wealth along a sequence of observations, for estimates that converge.
* `ProbabilityTheory.ae_tendsto_log_pairwiseWealth_markovPairPredictor_div`: the growth rate under a
  uniformly ergodic Markov chain [SR24, Theorem 2.1].
* `ProbabilityTheory.markovPairRate_nonneg`, `ProbabilityTheory.markovPairRate_pos_iff`: the rate is
  nonnegative, and positive exactly when the stationary chain is not i.i.d.
* `ProbabilityTheory.ae_tendsto_pairwiseWealth_markovPairPredictor_nhds_top`: the wealth then tends
  to `∞` almost surely.
* `ProbabilityTheory.isTestMartingale_pairwiseWealth_laplaceTransition`,
  `ProbabilityTheory.ae_tendsto_log_pairwiseWealth_laplaceTransition_div`: the case of Laplace's
  estimates.

## Implementation notes

[SR24, Theorem 2.1] is stated for two letters and transition probabilities in `(0, 1)`, for which
the chain is uniformly ergodic and `π` charges both letters.

[SR24, Theorem 2.1] takes the maximum likelihood estimates of the transition probabilities, without
smoothing. They may vanish at a possible transition, and the wealth may then vanish forever: after
the observations `0, 1, 0, 1` these estimates give the mass `0` to the pair `(1, 0)` and the mass
`1` to the pair `(0, 1)`, so that the wealth is `0` from the moment when `(1, 0)` is observed. This
is why the estimates are assumed positive here, and why the instance uses Laplace's rule.

## References

* [SR24] A. Saha and A. Ramdas, *Testing exchangeability by pairwise betting*, AISTATS 2024,
  arXiv:2310.14293v2, Section 2.1, Theorem 2.1.
-/

public section

open MeasureTheory Filter Topology TauCeti.Probability
open Finset (range)
open scoped ENNReal

namespace ProbabilityTheory

variable {α : Type*}

/-! ### The predictions of a Markov model -/

/-- The **mass of two successive transitions** from the state `a` to `z.1` and then to `z.2`, for
the transition probabilities `p`. -/
def twoStepMass (p : α → α → ℝ) (a : α) (z : α × α) : ℝ := p a z.1 * p z.1 z.2

@[simp]
lemma twoStepMass_apply (p : α → α → ℝ) (a b c : α) : twoStepMass p a (b, c) = p a b * p b c :=
  (rfl)

lemma twoStepMass_nonneg {p : α → α → ℝ} (hp : ∀ a b, 0 ≤ p a b) (a : α) (z : α × α) :
    0 ≤ twoStepMass p a z :=
  mul_nonneg (hp _ _) (hp _ _)

/-- The **predictions of the pairs of observations by a Markov model** [SR24, (6)] with the
transition probabilities `p k x`, chosen before round `k`: in round `k + 1`, the pair `z` has the
mass `p (k + 1) x a z.1 * p (k + 1) x z.1 z.2`, where `a = x (2 * k + 1)` is the last observation.
In round `0` no transition has been seen, and the prediction is constant: no bet is placed. -/
def markovPairPredictor (p : ℕ → (ℕ → α) → α → α → ℝ) : ℕ → (ℕ → α) → α × α → ℝ
  | 0, _, _ => 1
  | k + 1, x, z => twoStepMass (p (k + 1) x) (x (2 * k + 1)) z

variable {p : ℕ → (ℕ → α) → α → α → ℝ}

@[simp]
lemma markovPairPredictor_zero (x : ℕ → α) (z : α × α) : markovPairPredictor p 0 x z = 1 := (rfl)

@[simp]
lemma markovPairPredictor_succ (k : ℕ) (x : ℕ → α) :
    markovPairPredictor p (k + 1) x = twoStepMass (p (k + 1) x) (x (2 * k + 1)) := (rfl)

lemma markovPairPredictor_nonneg (hp : ∀ k x a b, 0 ≤ p k x a b) (k : ℕ) (x : ℕ → α) (z : α × α) :
    0 ≤ markovPairPredictor p k x z := by
  cases k with
  | zero => simp
  | succ k => exact twoStepMass_nonneg (hp _ x) _ z

section Validity

variable [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- **Pairwise betting with a Markov model is a test martingale for exchangeability** [SR24,
Section 2.1]. On a countable space, for nonnegative transition probabilities `p k x` chosen from the
pairs before round `k`, the wealth of the bets on the order of the pairs is a test martingale for
the exchangeable probability laws, in the filtration of the pairs. -/
theorem isTestMartingale_pairwiseWealth_markovPairPredictor
    (hpm : ∀ k a b, Measurable[pairFiltration α k] fun x ↦ p k x a b)
    (hp : ∀ k x a b, 0 ≤ p k x a b) :
    IsTestMartingale (pairwiseWealth (markovPairPredictor p)) (pairFiltration α)
      (exchangeableProbabilityMeasures α) := by
  refine isTestMartingale_pairwiseWealth (fun k ↦ ?_) (markovPairPredictor_nonneg hp)
  refine measurable_from_prod_countable_left (m := pairFiltration α k) fun (b, c) ↦ ?_
  cases k with
  | zero => exact measurable_const
  | succ k =>
    -- on a countable space, it is enough that the prediction depends on the past only
    have hdep (a b : α) : DependsOn (fun x ↦ p (k + 1) x a b) (Set.Iio (2 * (k + 1))) := by
      have h := hpm (k + 1) a b
      rw [pairFiltration_apply] at h
      exact h.dependsOn_of_piLT
    rw [pairFiltration_apply]
    refine Filtration.measurable_piLT_of_dependsOn_of_countable fun x y hxy ↦ ?_
    simp only [Function.uncurry_apply_pair, markovPairPredictor_succ, twoStepMass_apply,
      hxy (2 * k + 1) (Set.mem_Iio.2 (by lia)), hdep _ _ hxy]

end Validity

/-! ### The growth rate along a sequence -/

/-- The logarithm of the wealth of pairwise betting with a Markov model is the sum over the rounds
after the first one of the logarithms of the ratios, when the estimates are nonnegative and give a
positive mass to the transitions of the sequence. -/
lemma log_pairwiseWealth_markovPairPredictor_succ {x : ℕ → α} (hp : ∀ k a b, 0 ≤ p k x a b)
    (hpos : ∀ k j, 0 < p k x (x j) (x (j + 1))) (n : ℕ) :
    ENNReal.log (pairwiseWealth (markovPairPredictor p) (n + 1) x) =
      (∑ k ∈ range n, Real.log (symmetrizationRatio Prod.swap
        (twoStepMass (p (k + 1) x) (x (2 * k + 1))) (observationPair (k + 1) x)) : ℝ) := by
  have hr (k : ℕ) : 0 < symmetrizationRatio Prod.swap (markovPairPredictor p k x)
      (observationPair k x) := by
    cases k with
    | zero => exact symmetrizationRatio_pos (by simp) (by simp)
    | succ k =>
      rw [markovPairPredictor_succ]
      refine symmetrizationRatio_pos ?_ (twoStepMass_nonneg (hp _) _ _)
      simpa only [observationPair_apply, twoStepMass_apply, mul_add, mul_one] using
        mul_pos (hpos (k + 1) (2 * k + 1)) (hpos (k + 1) (2 * k + 2))
  rw [log_pairwiseWealth fun k _ ↦ hr k, Finset.sum_range_succ',
    symmetrizationRatio_eq_one (by simp), Real.log_one, add_zero]
  simp only [markovPairPredictor_succ]

/-- The ratio of a two-step mass to its symmetrization is continuous in the transition
probabilities, at a pair of positive mass. -/
private lemma tendsto_log_symmetrizationRatio_twoStepMass {q : ℕ → α → α → ℝ} {P : α → α → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hq : ∀ a b, Tendsto (fun k ↦ q k a b) atTop (𝓝 (P a b))) {a : α}
    {z : α × α} (hz : 0 < twoStepMass P a z) :
    Tendsto (fun k ↦ Real.log (symmetrizationRatio Prod.swap (twoStepMass (q k) a) z)) atTop
      (𝓝 (Real.log (symmetrizationRatio Prod.swap (twoStepMass P a) z))) := by
  have hz' := twoStepMass_nonneg hP a z.swap
  have hlim (z : α × α) : Tendsto (fun k ↦ twoStepMass (q k) a z) atTop (𝓝 (twoStepMass P a z)) :=
    (hq a z.1).mul (hq z.1 z.2)
  refine Tendsto.log ?_ (symmetrizationRatio_pos hz hz').ne'
  simp only [symmetrizationRatio_def]
  exact tendsto_const_nhds.add (((hlim z).sub (hlim _)).div ((hlim z).add (hlim _)) (by positivity))

/-- **The growth rate of pairwise betting along a sequence** of observations in a finite space. Let
`x` only make transitions of positive mass for the transition probabilities `P`, let the estimates
`p k x` be nonnegative, positive where `P` is, and tend to `P`, and let the logarithms of the ratios
for the predictions of `P` in the rounds `1, …, n` have averages that tend to `c`. Then
`log W_n / (2 n)` tends to `c / 2`, where `W_n` is the wealth after `n` pairs. -/
theorem tendsto_log_pairwiseWealth_markovPairPredictor_div [Finite α] {P : α → α → ℝ} {x : ℕ → α}
    {c : ℝ} (hP : ∀ a b, 0 ≤ P a b) (hx : ∀ k, 0 < P (x k) (x (k + 1)))
    (hp : ∀ k a b, 0 ≤ p k x a b) (hpos : ∀ k a b, 0 < P a b → 0 < p k x a b)
    (hcons : ∀ a b, Tendsto (fun k ↦ p k x a b) atTop (𝓝 (P a b)))
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, Real.log (symmetrizationRatio Prod.swap
      (twoStepMass P (x (2 * k + 1))) (observationPair (k + 1) x))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (pairwiseWealth (markovPairPredictor p) n x) / (2 * n : ℕ))
      atTop (𝓝 ((c / 2 : ℝ) : EReal)) := by
  -- `g q (a, z)` is the logarithm of the ratio at `z` for the predictions of `q` from the state `a`
  set g : (α → α → ℝ) → α × α × α → ℝ := fun q w ↦
    Real.log (symmetrizationRatio Prod.swap (twoStepMass q w.1) w.2)
  set w : ℕ → α × α × α := fun k ↦ (x (2 * k + 1), observationPair (k + 1) x)
  have hx' (k : ℕ) : 0 < P (x (2 * k + 1)) (x (2 * (k + 1))) := by
    simpa only [mul_add, mul_one] using hx (2 * k + 1)
  have hw (k : ℕ) : 0 < twoStepMass P (w k).1 (w k).2 := by
    simpa only [w, observationPair_apply, twoStepMass_apply] using
      mul_pos (hx' k) (hx (2 * (k + 1)))
  -- Step 1: the logarithms of the ratios for the estimates have the same averages in the limit
  have hdiff : Tendsto (fun k ↦ g (p (k + 1) x) (w k) - g P (w k)) atTop (𝓝 0) := by
    -- the convergence is uniform over the finitely many triples `v` of positive mass
    have := Fintype.ofFinite α
    set u : ℕ → α × α × α → ℝ := fun k ↦
      {v | 0 < twoStepMass P v.1 v.2}.indicator fun v ↦ g (p (k + 1) x) v - g P v with hu
    have hu0 : Tendsto u atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun v ↦ ?_
      by_cases hv : v ∈ {v : α × α × α | 0 < twoStepMass P v.1 v.2}
      · have hlim : Tendsto (fun k ↦ g (p (k + 1) x) v) atTop (𝓝 (g P v)) :=
          tendsto_log_symmetrizationRatio_twoStepMass hP
            (fun a b ↦ (tendsto_add_atTop_iff_nat 1).2 (hcons a b)) (by simpa using hv)
        simpa only [hu, Set.indicator_of_mem hv, sub_self, Pi.zero_apply] using
          hlim.sub_const (g P v)
      · simp [hu, Set.indicator_of_notMem hv]
    refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hu0)
    simpa [hu, hw k] using norm_le_pi_norm (u k) (w k)
  have havg : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, g (p (k + 1) x) (w k)) atTop
      (𝓝 c) := by
    simpa only [g, w, Finset.sum_sub_distrib, mul_sub, sub_add_cancel, zero_add] using
      hdiff.cesaro.add hc
  -- Step 2: the logarithm of the wealth is their sum, divided by the number of observations
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have hlim := (havg.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).div_const 2
  rw [mul_one] at hlim
  refine (EReal.tendsto_coe.2 hlim).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [log_pairwiseWealth_markovPairPredictor_succ hp fun k j ↦ hpos k _ _ (hx j),
    ← EReal.coe_natCast, ← EReal.coe_div]
  congr 1
  push_cast
  field_simp
  simp only [g, w]

/-! ### The growth rate under a Markov chain -/

section Rate

variable [Fintype α] [MeasurableSpace α] {κ : Kernel α α} {π : Measure α}

/-- The **growth rate of pairwise betting** [SR24, Theorem 2.1] per observation against the Markov
chain with transition kernel `κ` and invariant law `π`: half the expectation, for three successive
states `(a, b, c)` of the stationary chain, of the logarithm of the ratio of the conditional mass of
`(b, c)` given `a` to its symmetrization under the swap of `b` and `c`. -/
noncomputable def markovPairRate (κ : Kernel α α) (π : Measure α) : ℝ :=
  2⁻¹ * ∑ a, π.real {a} * ∑ z, twoStepMass (fun b c ↦ (κ b).real {c}) a z *
    Real.log (symmetrizationRatio Prod.swap (twoStepMass (fun b c ↦ (κ b).real {c}) a) z)

lemma markovPairRate_def (κ : Kernel α α) (π : Measure α) :
    markovPairRate κ π = 2⁻¹ * ∑ a, π.real {a} *
      ∑ z, twoStepMass (fun b c ↦ (κ b).real {c}) a z *
        Real.log (symmetrizationRatio Prod.swap (twoStepMass (fun b c ↦ (κ b).real {c}) a) z) :=
  (rfl)

private lemma sum_twoStepMass_mul_log_nonneg (κ : Kernel α α) (a : α) :
    0 ≤ ∑ z, twoStepMass (fun b c ↦ (κ b).real {c}) a z *
      Real.log (symmetrizationRatio Prod.swap (twoStepMass (fun b c ↦ (κ b).real {c}) a) z) :=
  sum_mul_log_symmetrizationRatio_nonneg Prod.swap_swap
    (twoStepMass_nonneg (fun _ _ ↦ measureReal_nonneg) a)

/-- The growth rate of pairwise betting is nonnegative. -/
theorem markovPairRate_nonneg (κ : Kernel α α) (π : Measure α) : 0 ≤ markovPairRate κ π :=
  mul_nonneg (by simp)
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg measureReal_nonneg (sum_twoStepMass_mul_log_nonneg κ a))

variable [MeasurableSingletonClass α] [IsMarkovKernel κ] [IsProbabilityMeasure π]

/-- The masses of two successive transitions sum over the last state to that of the first one, and
over the middle state to the mass of `κ ^ 2`. -/
private lemma sum_twoStepMass (a b : α) :
    ∑ c, twoStepMass (fun b c ↦ (κ b).real {c}) a (b, c) = (κ a).real {b} ∧
      ∑ c, twoStepMass (fun b c ↦ (κ b).real {c}) a (c, b) = ((κ ^ 2) a).real {b} := by
  constructor
  · simp [← Finset.mul_sum]
  · classical
    rw [← Kernel.transitionMatrix_apply, Kernel.transitionMatrix_pow, pow_two, Matrix.mul_apply]
    simp

/-- **The rate is positive unless the stationary chain is i.i.d.** [SR24, Theorem 2.1]. For a
uniformly ergodic Markov chain, the growth rate of pairwise betting is positive exactly when the law
`κ a` of the next state differs from the invariant law `π` for some state `a` that `π` charges. -/
theorem markovPairRate_pos_iff (hκ : κ.IsUniformlyErgodic) (hπ : κ.Invariant π) :
    0 < markovPairRate κ π ↔ ∃ a, π {a} ≠ 0 ∧ κ a ≠ π := by
  have hterm (a : α) := mul_nonneg (measureReal_nonneg (μ := π) (s := {a}))
    (sum_twoStepMass_mul_log_nonneg κ a)
  have hsymm (a : α) := sum_mul_log_symmetrizationRatio_eq_zero_iff Prod.swap_swap
    (twoStepMass_nonneg (p := fun b c ↦ (κ b).real {c}) (fun _ _ ↦ measureReal_nonneg) a)
  have hreal (a : α) : π.real {a} = 0 ↔ π {a} = 0 := measureReal_eq_zero_iff
  have hzero : markovPairRate κ π = 0 ↔ ∀ a, π {a} = 0 ∨
      ∀ z : α × α, twoStepMass (fun b c ↦ (κ b).real {c}) a z.swap =
        twoStepMass (fun b c ↦ (κ b).real {c}) a z := by
    simp [markovPairRate_def, Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hterm a, hreal, hsymm]
  suffices h : markovPairRate κ π = 0 ↔ ∀ a, π {a} ≠ 0 → κ a = π by
    simp [(markovPairRate_nonneg κ π).lt_iff_ne', h]
  rw [hzero]
  refine ⟨fun h a ha ↦ hκ.apply_eq_of_pow_two_apply_eq hπ ?_, fun h a ↦ or_iff_not_imp_left.2
    fun ha z ↦ ?_⟩
  · -- the symmetry of the law of the next two states gives them the same law
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [← measureReal_eq_measureReal_iff, ← (sum_twoStepMass a b).2, ← (sum_twoStepMass a b).1]
    exact Finset.sum_congr rfl fun c _ ↦ ((h a).resolve_left ha (b, c))
  · -- both masses are products of masses of `π`
    have hmass (b c : α) : π.real {b} * (κ b).real {c} = π.real {b} * π.real {c} := by
      rcases eq_or_ne (π {b}) 0 with hb | hb
      · simp [(hreal b).2 hb]
      · rw [h b hb]
    obtain ⟨b, c⟩ := z
    simp [h a ha, hmass, mul_comm]

/-- The growth rate is half the expectation, under the stationary chain, of the logarithm of the
ratio for its first three states. -/
private lemma integral_log_symmetrizationRatio_twoStepMass :
    ∫ w, Real.log (symmetrizationRatio Prod.swap
      (twoStepMass (fun b c ↦ (κ b).real {c}) (w (0 : Fin 3))) (w (1 : Fin 3), w (2 : Fin 3)))
        ∂markovChainLaw π κ = 2 * markovPairRate κ π := by
  have h := integral_prefix_markovChainLaw π κ 2 fun v ↦ Real.log (symmetrizationRatio Prod.swap
    (twoStepMass (fun b c ↦ (κ b).real {c}) (v 0)) (v 1, v 2))
  refine h.trans ?_
  let e : (Fin 3 → α) ≃ α × α × α :=
    { toFun v := (v 0, v 1, v 2)
      invFun w := ![w.1, w.2.1, w.2.2]
      left_inv v := by ext i; fin_cases i <;> rfl
      right_inv w := rfl }
  rw [markovPairRate_def, mul_inv_cancel_left₀ two_ne_zero]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← e.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [e, Fin.prod_univ_two]
  -- the two sides are equal once the indices in `Fin 3` are evaluated
  exact mul_assoc ..

variable (ν : Measure α) [IsProbabilityMeasure ν]

/-- **The growth rate of pairwise betting against a Markov chain** [SR24, Theorem 2.1, for a finite
space and smoothed estimates]. Under a uniformly ergodic Markov chain on a finite space with
transition kernel `κ`, invariant law `π` and any initial law, let the nonnegative estimates `p k x`
of the transition probabilities be almost surely strongly consistent, and positive at the
transitions of positive probability. Then almost surely `log W_n / (2 n)` tends to
`markovPairRate κ π`, where `W_n` is the wealth of pairwise betting after `n` pairs. -/
theorem ae_tendsto_log_pairwiseWealth_markovPairPredictor_div (hκ : κ.IsUniformlyErgodic)
    (hπ : κ.Invariant π) (hp : ∀ k x a b, 0 ≤ p k x a b)
    (hpos : ∀ᵐ x ∂markovChainLaw ν κ, ∀ k a b, 0 < (κ a).real {b} → 0 < p k x a b)
    (hcons : ∀ᵐ x ∂markovChainLaw ν κ, ∀ a b,
      Tendsto (fun k ↦ p k x a b) atTop (𝓝 ((κ a).real {b}))) :
    ∀ᵐ x ∂markovChainLaw ν κ, Tendsto
      (fun n : ℕ ↦ ENNReal.log (pairwiseWealth (markovPairPredictor p) n x) / (2 * n : ℕ)) atTop
      (𝓝 (markovPairRate κ π : EReal)) := by
  set F : (Fin 3 → α) → ℝ := fun v ↦ Real.log (symmetrizationRatio Prod.swap
    (twoStepMass (fun b c ↦ (κ b).real {c}) (v 0)) (v 1, v 2)) with hF
  obtain ⟨C, hC⟩ := (Set.finite_range fun v ↦ ‖F v‖).bddAbove
  -- the law of large numbers for the blocks `(x (2 k + 1), x (2 k + 2), x (2 k + 3))`
  have havg := (isMarkovChain_markovChainLaw ν κ).ae_tendsto_average_block hκ hπ 1 two_ne_zero
    (measurable_of_finite F) ⟨C, fun v ↦ hC ⟨v, rfl⟩⟩
  filter_upwards [havg, Measure.ae_forall_singleton_ne_zero_markovChainLaw ν κ, hpos, hcons]
    with x h1 h2 h3 h4
  have hlim : ∫ w, F (fun i ↦ w i) ∂markovChainLaw π κ = 2 * markovPairRate κ π := by
    simpa only [hF] using integral_log_symmetrizationRatio_twoStepMass
  rw [hlim] at h1
  rw [← mul_div_cancel_left₀ (markovPairRate κ π) two_ne_zero]
  refine tendsto_log_pairwiseWealth_markovPairPredictor_div (fun _ _ ↦ measureReal_nonneg)
    (fun k ↦ measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 (h2 k)))
    (fun k ↦ hp k x) h3 h4 (h1.congr fun n ↦ ?_)
  simp [hF, add_comm 1, mul_add]

omit [Fintype α] in
/-- **Pairwise betting has power one against dependent Markov chains** [SR24, Section 2.1.1]. Under
the hypotheses of `ae_tendsto_log_pairwiseWealth_markovPairPredictor_div`, if the law `κ a` of the
next state differs from the invariant law `π` for some state `a` that `π` charges, then the wealth
tends to `∞` almost surely. -/
theorem ae_tendsto_pairwiseWealth_markovPairPredictor_nhds_top [Finite α]
    (hκ : κ.IsUniformlyErgodic) (hπ : κ.Invariant π) (hne : ∃ a, π {a} ≠ 0 ∧ κ a ≠ π)
    (hp : ∀ k x a b, 0 ≤ p k x a b)
    (hpos : ∀ᵐ x ∂markovChainLaw ν κ, ∀ k a b, 0 < (κ a).real {b} → 0 < p k x a b)
    (hcons : ∀ᵐ x ∂markovChainLaw ν κ, ∀ a b,
      Tendsto (fun k ↦ p k x a b) atTop (𝓝 ((κ a).real {b}))) :
    ∀ᵐ x ∂markovChainLaw ν κ,
      Tendsto (fun n ↦ pairwiseWealth (markovPairPredictor p) n x) atTop (𝓝 ∞) := by
  have := Fintype.ofFinite α
  filter_upwards [ae_tendsto_log_pairwiseWealth_markovPairPredictor_div ν hκ hπ hp hpos hcons]
    with x hx
  obtain ⟨c, hc0, hc⟩ := exists_between ((markovPairRate_pos_iff hκ hπ).2 hne)
  -- the logarithm of the wealth after `n` pairs is eventually at least `2 n c ≥ n c`
  refine ENNReal.tendsto_nhds_top_of_liminf_log_div_pos
    ((EReal.coe_pos.2 hc0).trans_le (le_liminf_of_le (by isBoundedDefault) ?_))
  filter_upwards [hx.eventually_const_lt (EReal.coe_lt_coe_iff.2 hc), eventually_gt_atTop 0]
    with n hn hn0
  have hn1 : (0 : EReal) < n := by exact_mod_cast hn0
  have hn2 : (0 : EReal) < (2 * n : ℕ) := by exact_mod_cast (by lia : 0 < 2 * n)
  rw [EReal.lt_div_iff hn2 (EReal.natCast_ne_top _)] at hn
  rw [EReal.le_div_iff_mul_le hn1 (EReal.natCast_ne_top _)]
  refine le_trans ?_ hn.le
  gcongr
  lia

/-! ### Laplace's estimates -/

omit [IsMarkovKernel κ] [IsProbabilityMeasure π] in
/-- **Pairwise betting with Laplace's estimates is a test martingale for exchangeability.** On a
finite space, before round `k` the transition probabilities are estimated by Laplace's rule from the
`2 * k - 1` transitions among the first `2 * k` observations. -/
theorem isTestMartingale_pairwiseWealth_laplaceTransition :
    IsTestMartingale (pairwiseWealth (markovPairPredictor fun k ↦ laplaceTransition (2 * k - 1)))
      (pairFiltration α) (exchangeableProbabilityMeasures α) := by
  refine isTestMartingale_pairwiseWealth_markovPairPredictor (fun k a b ↦ ?_)
    fun k x a b ↦ (laplaceTransition_pos _ x a b).le
  cases k with
  | zero => simp only [mul_zero, zero_tsub, laplaceTransition_zero, measurable_const]
  | succ k =>
    rw [pairFiltration_apply]
    exact measurable_laplaceTransition (2 * (k + 1) - 1) a b

/-- **The growth rate of pairwise betting with Laplace's estimates** [SR24, Theorem 2.1 and
Remark 2.2, for a finite space]. Under a uniformly ergodic Markov chain on a finite space with
transition kernel `κ`, any initial law, and an invariant law `π` that charges every state, almost
surely `log W_n / (2 n)` tends to `markovPairRate κ π`, where `W_n` is the wealth after `n` pairs of
pairwise betting with Laplace's estimates of the transition probabilities. -/
theorem ae_tendsto_log_pairwiseWealth_laplaceTransition_div (hκ : κ.IsUniformlyErgodic)
    (hπ : κ.Invariant π) (hπ0 : ∀ a, π {a} ≠ 0) :
    ∀ᵐ x ∂markovChainLaw ν κ, Tendsto
      (fun n : ℕ ↦ ENNReal.log (pairwiseWealth
        (markovPairPredictor fun k ↦ laplaceTransition (2 * k - 1)) n x) / (2 * n : ℕ)) atTop
      (𝓝 (markovPairRate κ π : EReal)) := by
  refine ae_tendsto_log_pairwiseWealth_markovPairPredictor_div ν hκ hπ
    (fun _ x a b ↦ (laplaceTransition_pos _ x a b).le)
    (ae_of_all _ fun x _ a b _ ↦ laplaceTransition_pos _ x a b) ?_
  filter_upwards [ae_tendsto_laplaceTransition hκ hπ hπ0 ν] with x hx a b
  exact (hx a b).comp (tendsto_atTop_mono (fun k ↦ (by lia : k ≤ 2 * k - 1)) tendsto_id)

end Rate

end ProbabilityTheory
