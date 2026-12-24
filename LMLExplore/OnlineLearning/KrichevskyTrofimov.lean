/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.CoinBetting
public import LMLExplore.OnlineLearning.Learner.Operations
public import LMLExplore.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import LMLExplore.Algebra.BigOperators.Intervals
import LMLExplore.Analysis.Convex.Conjugate.ExpSq
import LMLExplore.Analysis.Normed.Group.Basic
import LMLExplore.Analysis.SpecialFunctions.Gamma.Inequalities
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Krichevsky–Trofimov bettor

The **Krichevsky–Trofimov (KT) bettor** [Ora, Algorithm 13.1] plays the coin-betting game of
`LMLExplore.OnlineLearning.CoinBetting` by betting at round `t` the fraction
`β t = (∑ s < t, c s) / (t + 1)` of its current wealth: the running mean of the past coins, shrunk
towards `0`. It has no parameter besides its initial wealth `ε`. Through the regret–reward duality
[Ora, Theorem 13.5], it is a **parameter-free** algorithm for one-dimensional online linear
optimization [Ora, Algorithm 13.2]: for `ε, L > 0` and losses `g t` with `|g t| ≤ L`, its regret
against every `u ∈ ℝ` is at most `|u| L √(2 n log (e |u| n / ε + 1)) + ε L`, with no learning rate
to tune and no bound on `|u|` to know.

More generally, let a clock advance by `a t ∈ [0, 1]` at round `t`, with `|c t| ≤ a t`, and let the
bettor bet the fraction `(∑ s < t, c s) / (∑ s < t, a s + 1)` of its wealth. The KT bettor is the
case `a t = 1`. The regret bound then holds with the horizon `n` replaced by the final time
`A = ∑ t < n, a t` of the clock. The **adaptive KT algorithm** is the case `a t = |c t|`, for which
`A = (∑ t < n, |g t|) / L`: rounds of small losses cost little, and rounds of zero loss nothing.

The analysis [Ora, Theorem 13.4] goes through the **potential**
`ktPotential t x = 2 ^ t Γ((t + 1 + x) / 2) Γ((t + 1 - x) / 2) / (π Γ(t + 1))` of the time `t` of
the clock, a real number, and of the sum `x` of the coins.

* For `|x| < t + 1` and coins in `{-1, 1}`, the potential satisfies the recursion
  `ktPotential (t + 1) (x ± 1) = (1 ± x / (t + 1)) ktPotential t x` [Ora, Problem 13.1]
  (`ktPotential_add_one_add_one`, `ktPotential_add_one_sub_one`), from `Γ(y + 1) = y Γ(y)` and the
  symmetry `ktPotential t (-x) = ktPotential t x` (`ktPotential_neg`).
* For `|x| < t + 1` and a coin with `|c| ≤ a ≤ 1`, the recursion becomes the inequality
  `ktPotential (t + a) (x + c) ≤ (1 + c x / (t + 1)) ktPotential t x` (`ktPotential_add_add_le`), by
  Wendel's inequality for the beta function (`ProbabilityTheory.beta_add_add_le`) and the weighted
  inequality of arithmetic and geometric means. For `a = 1`, [Ora] proves it by the log-convexity
  of `Γ` in `c`.
* Hence, for `ε ≥ 0`, the wealth of the bettor is at least
  `ε ktPotential (∑ t < n, a t) (∑ t < n, c t)` (`mul_ktPotential_sum_le_wealth`, and
  `mul_ktPotential_le_wealth` for the KT bettor).
* By the vertex lemma `Real.mul_log_add_mul_log_sub_log_Gamma_add_half_le` and
  `Real.sqrt_pi_mul_Gamma_add_one_le` [Ora, Lemmas A.12 and A.13], for `t ≥ 1` and `|x| ≤ t`,
  `ktPotential t x ≥ exp (t d(1 / 2 + x / (2 t), 1 / 2) - log t / 2 - 1)`, where `d` is the binary
  relative entropy (`exp_mul_klBerReal_sub_le_ktPotential`), and by Pinsker's inequality
  `ktPotential t x ≥ exp (x ^ 2 / (2 t) - log t / 2 - 1)` (`exp_sq_div_sub_le_ktPotential`).
* With the conjugate bound `Real.mul_sub_mul_exp_sq_div_le` [Ora, Lemma 13.6], this gives
  `x u - ε ktPotential t x ≤ |u| √(2 t log (e |u| t / ε + 1))` for `ε > 0`, `|x| ≤ t` and every
  `u ∈ ℝ` (`mul_sub_mul_ktPotential_le`).

The main consequences are:
* the wealth bound of [Ora, Theorem 13.4] for coins in `[-1, 1]`
  (`mul_exp_sq_div_sub_le_wealth`);
* for coins in `{-1, 1}`, the KT bettor earns at least `1 / (e √n)` times the wealth of every
  constant fraction [Ora, Theorem 13.2] (`mul_prod_one_add_mul_le_mul_wealth`);
* the parameter-free regret bound of one-dimensional online linear optimization for a general clock
  (`krichevskyTrofimov_regret_le_of_abs_le_mul`), hence for the adaptive KT algorithm
  `OnlineLearner.adaptiveKrichevskyTrofimovOCO`
  (`OnlineLearner.hasRegretBound_adaptiveKrichevskyTrofimovOCO`); this bound is nondecreasing in the
  final time of the clock (`sqrt_mul_log_le_sqrt_mul_log`);
* the parameter-free regret bound of the KT algorithm (`krichevskyTrofimov_regret_le`), for
  the learner `OnlineLearner.krichevskyTrofimovOCO`
  (`OnlineLearner.hasRegretBound_krichevskyTrofimovOCO`), and with the horizon replaced by the
  number of rounds of nonzero losses when the rounds of zero losses are skipped
  (`OnlineLearner.hasRegretBound_skipZero_krichevskyTrofimovOCO`) [Ora, §13.2.1].

For coins in `[-1, 1]`, the bets of the KT bettor at round `t` are measurable functions of the
coins (`OnlineLearner.measurable_run_krichevskyTrofimov`) of absolute value at most `ε 2 ^ t`
(`OnlineLearner.abs_run_krichevskyTrofimov_le`), as the reduction of prediction with expert advice
to coin betting needs (`LMLExplore.OnlineLearning.ExpertsBetting`).

## Main definitions

* `LMLExplore.OnlineLearning.ktPotential t x`: the potential of the KT bettor, at a real time `t`.
* `LMLExplore.OnlineLearning.OnlineLearner.krichevskyTrofimov ε`: the KT bettor from the initial
  wealth `ε` [Ora, Algorithm 13.1].
* `LMLExplore.OnlineLearning.OnlineLearner.krichevskyTrofimovOCO L ε`: the KT algorithm for
  one-dimensional online linear optimization with losses bounded by `L` [Ora, Algorithm 13.2].
* `LMLExplore.OnlineLearning.OnlineLearner.adaptiveKrichevskyTrofimovOCO L ε`: the variant whose
  clock advances by `|g t| / L` at round `t`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Chapter 13.
* R. Krichevsky and V. Trofimov, *The performance of universal encoding*, IEEE Trans. Inform.
  Theory 27 (1981).
* F. Orabona and D. Pál, *Coin betting and parameter-free online learning*, NeurIPS 2016.
-/

public section

open Finset Real InformationTheory ProbabilityTheory

namespace LMLExplore.OnlineLearning

section Potential

variable {t x c : ℝ}

/-- The **potential of the Krichevsky–Trofimov bettor** [Ora, Theorem 13.4] at the real time `t`:
`ktPotential t x = 2 ^ t Γ((t + 1 + x) / 2) Γ((t + 1 - x) / 2) / (π Γ(t + 1))`. After `n` rounds
with coins in `[-1, 1]` summing to `x`, the wealth of the KT bettor from the initial wealth `ε ≥ 0`
is at least `ε * ktPotential n x` (`mul_ktPotential_le_wealth`). -/
noncomputable def ktPotential (t x : ℝ) : ℝ :=
  2 ^ t * Gamma ((t + 1 + x) / 2) * Gamma ((t + 1 - x) / 2) / (π * Gamma (t + 1))

lemma ktPotential_def (t x : ℝ) : ktPotential t x =
    2 ^ t * Gamma ((t + 1 + x) / 2) * Gamma ((t + 1 - x) / 2) / (π * Gamma (t + 1)) := (rfl)

/-- The potential is `2 ^ t / π` times the beta function at `((t + 1 + x) / 2, (t + 1 - x) / 2)`. -/
lemma ktPotential_eq_beta (t x : ℝ) :
    ktPotential t x = 2 ^ t / π * beta ((t + 1 + x) / 2) ((t + 1 - x) / 2) := by
  rw [ktPotential_def, beta, show (t + 1 + x) / 2 + (t + 1 - x) / 2 = t + 1 by ring]
  ring

/-- Before the first round, the potential is `1`, since `Γ(1 / 2) = √π`. -/
@[simp]
lemma ktPotential_zero_zero : ktPotential 0 0 = 1 := by
  simp [ktPotential_def, -one_div, Gamma_one_half_eq, mul_self_sqrt pi_pos.le, pi_ne_zero]

/-- The potential is positive on `(-(t + 1), t + 1)`. -/
lemma ktPotential_pos (hx : |x| < t + 1) : 0 < ktPotential t x := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  have := pi_pos
  rw [ktPotential_eq_beta]
  exact mul_pos (by positivity) (beta_pos (by linarith) (by linarith))

/-- The potential is symmetric: heads and tails play the same role. -/
lemma ktPotential_neg (t x : ℝ) : ktPotential t (-x) = ktPotential t x := by
  rw [ktPotential_def, ktPotential_def, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- The logarithm of the potential on `(-(t + 1), t + 1)`. -/
lemma log_ktPotential (hx : |x| < t + 1) :
    log (ktPotential t x) = t * log 2 + log (Gamma ((t + 1 + x) / 2)) +
      log (Gamma ((t + 1 - x) / 2)) - log π - log (Gamma (t + 1)) := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  have h₁ := Gamma_pos_of_pos (show 0 < (t + 1 + x) / 2 by linarith)
  have h₂ := Gamma_pos_of_pos (show 0 < (t + 1 - x) / 2 by linarith)
  have h₃ := Gamma_pos_of_pos (show 0 < t + 1 by linarith)
  have := pi_pos
  rw [ktPotential_def, log_div (by positivity) (by positivity), log_mul (by positivity) h₂.ne',
    log_mul (by positivity) h₁.ne', log_rpow two_pos, log_mul pi_pos.ne' h₃.ne']
  ring

/-- **The recursion of the potential for a head** [Ora, Problem 13.1]: the coin `1` multiplies the
potential by `1 + x / (t + 1)`. -/
lemma ktPotential_add_one_add_one (ht : t + 1 ≠ 0) (hx : t + 1 + x ≠ 0) :
    ktPotential (t + 1) (x + 1) = (1 + x / (t + 1)) * ktPotential t x := by
  have e₁ : (t + 1 + 1 + (x + 1)) / 2 = (t + 1 + x) / 2 + 1 := by ring
  have e₂ : (t + 1 + 1 - (x + 1)) / 2 = (t + 1 - x) / 2 := by ring
  have hsum : (t + 1 + x) / 2 + (t + 1 - x) / 2 = t + 1 := by ring
  rw [ktPotential_eq_beta, ktPotential_eq_beta, e₁, e₂,
    beta_add_one_left (div_ne_zero hx two_ne_zero) (by rwa [hsum]), hsum, rpow_add_one two_ne_zero]
  field_simp

/-- **The recursion of the potential for a tail** [Ora, Problem 13.1]: the coin `-1` multiplies
the potential by `1 - x / (t + 1)`. It is the recursion for a head at `-x`, by the symmetry
`ktPotential_neg`. -/
lemma ktPotential_add_one_sub_one (ht : t + 1 ≠ 0) (hx : t + 1 - x ≠ 0) :
    ktPotential (t + 1) (x - 1) = (1 - x / (t + 1)) * ktPotential t x := by
  have h := ktPotential_add_one_add_one (x := -x) ht (by rwa [← sub_eq_add_neg])
  rwa [neg_add_eq_sub, ← neg_sub, ktPotential_neg, ktPotential_neg, neg_div,
    ← sub_eq_add_neg] at h

/-- **The potential inequality of the Krichevsky–Trofimov bettor**: for `|x| < t + 1`, a time
increment `a ≤ 1` and a coin `c` with `|c| ≤ a`,
`ktPotential (t + a) (x + c) ≤ (1 + c x / (t + 1)) ktPotential t x`. The case `a = 1` is
[Ora, (13.1)]. -/
theorem ktPotential_add_add_le {a : ℝ} (hx : |x| < t + 1) (hc : |c| ≤ a) (ha : a ≤ 1) :
    ktPotential (t + a) (x + c) ≤ (1 + c * x / (t + 1)) * ktPotential t x := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  have := pi_pos
  have ht : 0 < t + 1 := by linarith
  have hP : 0 < (t + 1 + x) / 2 := by linarith
  have hQ : 0 < (t + 1 - x) / 2 := by linarith
  have hr : 0 ≤ (a + c) / 2 := by linarith
  have hs : 0 ≤ (a - c) / 2 := by linarith
  -- Wendel's inequality for the beta function, with weights `(a + c) / 2` and `(a - c) / 2`
  have hbeta := beta_add_add_le hP hQ hr hs (by linarith)
  rw [show (t + 1 + x) / 2 + (t + 1 - x) / 2 = t + 1 by ring] at hbeta
  set p := (t + 1 + x) / 2 / (t + 1) with hp_def
  set q := (t + 1 - x) / 2 / (t + 1) with hq_def
  have hp : 0 < p := div_pos hP ht
  have hq : 0 < q := div_pos hQ ht
  have hB := beta_pos hP hQ
  -- the weighted inequality of arithmetic and geometric means
  have hmean := geom_mean_le_arith_mean3_weighted hr hs (sub_nonneg.2 ha)
    (mul_pos two_pos hp).le (mul_pos two_pos hq).le zero_le_one (by ring)
  have hpow : (2 : ℝ) ^ a = 2 ^ ((a + c) / 2) * 2 ^ ((a - c) / 2) := by
    rw [← rpow_add two_pos]
    ring_nf
  have key : 2 ^ a * (p ^ ((a + c) / 2) * q ^ ((a - c) / 2)) ≤ 1 + c * x / (t + 1) := by
    rw [one_rpow, mul_one, mul_rpow zero_le_two hp.le, mul_rpow zero_le_two hq.le] at hmean
    calc 2 ^ a * (p ^ ((a + c) / 2) * q ^ ((a - c) / 2))
        = 2 ^ ((a + c) / 2) * p ^ ((a + c) / 2) * (2 ^ ((a - c) / 2) * q ^ ((a - c) / 2)) := by
          rw [hpow]; ring
      _ ≤ _ := hmean
      _ = 1 + c * x / (t + 1) := by rw [hp_def, hq_def]; field_simp; ring
  rw [ktPotential_eq_beta, ktPotential_eq_beta, rpow_add two_pos,
    show (t + a + 1 + (x + c)) / 2 = (t + 1 + x) / 2 + (a + c) / 2 by ring,
    show (t + a + 1 - (x + c)) / 2 = (t + 1 - x) / 2 + (a - c) / 2 by ring]
  set B := beta ((t + 1 + x) / 2) ((t + 1 - x) / 2)
  calc 2 ^ t * 2 ^ a / π * beta ((t + 1 + x) / 2 + (a + c) / 2) ((t + 1 - x) / 2 + (a - c) / 2)
      ≤ 2 ^ t * 2 ^ a / π * (p ^ ((a + c) / 2) * q ^ ((a - c) / 2) * B) := by gcongr
    _ = 2 ^ t / π * B * (2 ^ a * (p ^ ((a + c) / 2) * q ^ ((a - c) / 2))) := by ring
    _ ≤ 2 ^ t / π * B * (1 + c * x / (t + 1)) := by gcongr
    _ = (1 + c * x / (t + 1)) * (2 ^ t / π * B) := by ring

/-- **The lower bound on the potential through the binary relative entropy** [Ora, proof of
Theorem 13.4]: for `t ≥ 1` and `|x| ≤ t`,
`exp (t d(1 / 2 + x / (2 t), 1 / 2) - log t / 2 - 1) ≤ ktPotential t x`, where `d` is the binary
relative entropy. This combines the vertex lemma
`Real.mul_log_add_mul_log_sub_log_Gamma_add_half_le` at `((t + x) / 2, (t - x) / 2)` [Ora,
Lemma A.13] with the logarithmic form
`Real.log_pi_div_two_add_log_Gamma_add_one_sub_log_Gamma_add_half_le` of [Ora, Lemma A.12]. -/
theorem exp_mul_klBerReal_sub_le_ktPotential (ht : 1 ≤ t) (hx : |x| ≤ t) :
    exp (t * klBerReal (1 / 2 + x / (2 * t)) (1 / 2) - log t / 2 - 1) ≤ ktPotential t x := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  have htpos : 0 < t := by linarith
  set a : ℝ := (t + x) / 2 with ha_def
  set b : ℝ := (t - x) / 2 with hb_def
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hab : a + b = t := by rw [ha_def, hb_def]; ring
  have hlt : |x| < t + 1 := by rw [abs_lt]; constructor <;> linarith
  have hpos : 0 < ktPotential t x := ktPotential_pos hlt
  -- the logarithm of the potential
  have hlog := log_ktPotential hlt
  rw [show (t + 1 + x) / 2 = a + 1 / 2 by rw [ha_def]; ring,
    show (t + 1 - x) / 2 = b + 1 / 2 by rw [hb_def]; ring] at hlog
  -- the vertex lemma and Lemma A.12
  have hvertex := Real.mul_log_add_mul_log_sub_log_Gamma_add_half_le ha hb
  rw [hab, Gamma_one_half_eq, log_sqrt pi_pos.le] at hvertex
  have hA := Real.log_pi_div_two_add_log_Gamma_add_one_sub_log_Gamma_add_half_le ht
  have hp : 1 / 2 + x / (2 * t) = a / t := by rw [ha_def]; field_simp
  -- `y log (2 y / t) = y log 2 + y log y - y log t` for `y ≥ 0`, with `0 log 0 = 0`
  have hexpand {y : ℝ} (hy : 0 ≤ y) : y * log (2 * y / t) = y * log 2 + y * log y - y * log t := by
    rcases hy.eq_or_lt with rfl | hy
    · simp
    rw [log_div (by positivity) htpos.ne', log_mul two_ne_zero hy.ne']
    ring
  have hb' : t - a = b := by linarith
  have h2 : a * log 2 + b * log 2 = t * log 2 := by rw [← add_mul, hab]
  have h3 : a * log t + b * log t = t * log t := by rw [← add_mul, hab]
  rw [hp, mul_klBerReal_div_one_div_two, hb', hexpand ha, hexpand hb, ← exp_log hpos, hlog]
  exact exp_le_exp.2 (by linarith)

/-- **The Gaussian lower bound on the potential** [Ora, proof of Theorem 13.4]: for `t ≥ 1` and
`|x| ≤ t`, `exp (x ^ 2 / (2 t) - log t / 2 - 1) ≤ ktPotential t x`. It follows from
`exp_mul_klBerReal_sub_le_ktPotential` by Pinsker's inequality. -/
theorem exp_sq_div_sub_le_ktPotential (ht : 1 ≤ t) (hx : |x| ≤ t) :
    exp (x ^ 2 / (2 * t) - log t / 2 - 1) ≤ ktPotential t x := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  have htpos : 0 < t := by linarith
  refine (exp_le_exp.2 ?_).trans (exp_mul_klBerReal_sub_le_ktPotential ht hx)
  have hp : 1 / 2 + x / (2 * t) ∈ Set.Icc (0 : ℝ) 1 := by
    have e : 1 / 2 + x / (2 * t) = (t + x) / (2 * t) := by field_simp
    rw [e]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  have hpinsker := two_mul_sq_le_klBerReal (q := 1 / 2) hp ⟨by norm_num, by norm_num⟩
    (klBer_ne_top ⟨by norm_num, by norm_num⟩)
  have e : x ^ 2 / (2 * t) = t * (2 * (1 / 2 + x / (2 * t) - 1 / 2) ^ 2) := by
    field_simp
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hpinsker htpos.le]

/-- **The potential at small times**: for `t ≤ 1` and `|x| ≤ t`, `e⁻¹ ≤ ktPotential t x`. -/
lemma exp_neg_one_le_ktPotential (ht : t ≤ 1) (hx : |x| ≤ t) : exp (-1) ≤ ktPotential t x := by
  -- letting the time run until `1` without tossing a coin can only decrease the potential
  have h := ktPotential_add_add_le (c := 0) (a := 1 - t) (by linarith : |x| < t + 1)
    (by simpa using ht) (by linarith [abs_nonneg x])
  rw [zero_mul, zero_div, add_zero, add_zero, one_mul, add_sub_cancel] at h
  refine le_trans (exp_le_exp.2 ?_) ((exp_sq_div_sub_le_ktPotential le_rfl (hx.trans ht)).trans h)
  rw [log_one]
  linarith [show 0 ≤ x ^ 2 / (2 * 1) by positivity]

/-- **The conjugate bound of the potential**: for `ε > 0` and `|x| ≤ t`, every `u ∈ ℝ` satisfies
`x u - ε ktPotential t x ≤ |u| √(2 t log (e |u| t / ε + 1))`. -/
theorem mul_sub_mul_ktPotential_le {ε : ℝ} (hε : 0 < ε) (hx : |x| ≤ t) (u : ℝ) :
    x * u - ε * ktPotential t x ≤ |u| * √(2 * t * log (exp 1 * |u| * t / ε + 1)) := by
  have ht₀ : 0 ≤ t := (abs_nonneg x).trans hx
  set z := exp 1 * |u| * t / ε with hz_def
  have hz : 0 ≤ z := by positivity
  rcases le_total t 1 with ht | ht
  · have hxu : x * u ≤ |u| * t := by
      rw [mul_comm |u|]
      exact (le_abs_self _).trans ((abs_mul x u).trans_le (by gcongr))
    rcases le_total z 1 with hz₁ | hz₁
    · -- the potential alone is enough, since `|u| t ≤ ε / e`
      have h := mul_le_mul_of_nonneg_left (exp_neg_one_le_ktPotential ht hx) hε.le
      have hut : |u| * t ≤ ε * exp (-1) := by
        rw [hz_def, div_le_one hε] at hz₁
        rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos 1)]
        linarith
      have : 0 ≤ |u| * √(2 * t * log (z + 1)) := by positivity
      linarith
    · -- the square root alone is enough, since `t ≤ 1` and `log 2 ≥ 1 / 2`
      have hlog : 1 / 2 ≤ log (z + 1) := by
        have := log_le_log two_pos (by linarith : 2 ≤ z + 1)
        linarith [log_two_gt_d9]
      have hsqrt : t ≤ √(2 * t * log (z + 1)) := le_sqrt_of_sq_le (by nlinarith)
      have h := mul_nonneg hε.le (ktPotential_pos (by linarith : |x| < t + 1)).le
      linarith [mul_le_mul_of_nonneg_left hsqrt (abs_nonneg u)]
  · have htpos : 0 < t := by linarith
    set β := ε * exp (-(log t / 2) - 1) with hβ_def
    -- the potential is at least `β * exp (x ^ 2 / (2 t))`
    have hF : β * exp (x ^ 2 / (2 * t)) ≤ ε * ktPotential t x := by
      refine le_of_eq_of_le ?_
        (mul_le_mul_of_nonneg_left (exp_sq_div_sub_le_ktPotential ht hx) hε.le)
      rw [hβ_def, mul_assoc, ← exp_add]
      ring_nf
    have hconj := Real.mul_sub_mul_exp_sq_div_le htpos (by positivity : 0 < β) x u
    -- `t * u ^ 2 / β ^ 2 = z ^ 2`
    have hβsq : t * u ^ 2 / β ^ 2 = z ^ 2 := by
      rw [hβ_def, mul_pow, ← exp_natCast_mul,
        show ((2 : ℕ) : ℝ) * (-(log t / 2) - 1) = -log t - 2 by push_cast; ring,
        exp_sub, exp_neg, exp_log htpos, hz_def, div_pow, mul_pow, mul_pow, sq_abs,
        show exp 2 = exp 1 ^ 2 by rw [← exp_natCast_mul]; norm_num]
      field_simp
    rw [hβsq] at hconj
    have hsqrt : √(t * log (1 + z ^ 2)) ≤ √(2 * t * log (z + 1)) := by
      refine sqrt_le_sqrt ?_
      nlinarith [Real.log_one_add_sq_le_two_mul_log_add_one hz]
    linarith [mul_le_mul_of_nonneg_left hsqrt (abs_nonneg u), (by positivity : 0 < β)]

end Potential

section Wealth

variable {ε : ℝ} {a c x : ℕ → ℝ} {n : ℕ}

/-- **The wealth of a Krichevsky–Trofimov bettor with a clock is at least its potential.** Let the
clock advance by `a t ≤ 1` at round `t`, and let the coins satisfy `|c t| ≤ a t`. If the bets are
`x t = (∑ s < t, c s) / (∑ s < t, a s + 1) * W t`, a fraction of the current wealth `W t` from the
initial wealth `ε ≥ 0`, then `ε * ktPotential (∑ t < n, a t) (∑ t < n, c t)` is at most the wealth
after `n` rounds. For `a t = 1`, these are the KT bets (`mul_ktPotential_le_wealth`). -/
theorem mul_ktPotential_sum_le_wealth (hε : 0 ≤ ε) (hc : ∀ t < n, |c t| ≤ a t)
    (ha : ∀ t < n, a t ≤ 1)
    (hx : ∀ t < n, x t = (∑ s ∈ range t, c s) / (∑ s ∈ range t, a s + 1) * wealth ε c x t) :
    ε * ktPotential (∑ t ∈ range n, a t) (∑ t ∈ range n, c t) ≤ wealth ε c x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun t ht ↦ hc t (by omega)) (fun t ht ↦ ha t (by omega))
      fun t ht ↦ hx t (by omega)
    have hcn := hc n n.lt_succ_self
    have han := ha n n.lt_succ_self
    have hS : |∑ t ∈ range n, c t| ≤ ∑ t ∈ range n, a t :=
      (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun t ht ↦ hc t ((mem_range.1 ht).trans n.lt_succ_self))
    rw [wealth_add_one, hx n n.lt_succ_self, sum_range_succ, sum_range_succ]
    set S := ∑ t ∈ range n, c t
    set A := ∑ t ∈ range n, a t
    have hA : 0 ≤ A := (abs_nonneg S).trans hS
    -- the factor `1 + c n * S / (A + 1)` of the round is nonnegative
    have hfac : 0 ≤ 1 + c n * S / (A + 1) := by
      have h1 : |c n * S| ≤ A := by
        rw [abs_mul]
        nlinarith [abs_nonneg (c n), abs_nonneg S]
      have e : 1 + c n * S / (A + 1) = (A + 1 + c n * S) / (A + 1) := by field_simp
      rw [e]
      exact div_nonneg (by linarith [neg_abs_le (c n * S)]) (by positivity)
    calc ε * ktPotential (A + a n) (S + c n)
        ≤ ε * ((1 + c n * S / (A + 1)) * ktPotential A S) :=
          mul_le_mul_of_nonneg_left (ktPotential_add_add_le (by linarith) hcn han) hε
      _ = (1 + c n * S / (A + 1)) * (ε * ktPotential A S) := by ring
      _ ≤ (1 + c n * S / (A + 1)) * wealth ε c x n := mul_le_mul_of_nonneg_left ih hfac
      _ = wealth ε c x n + c n * (S / (A + 1) * wealth ε c x n) := by ring

/-- **The wealth of the Krichevsky–Trofimov bettor is at least its potential** [Ora, proof of
Theorem 13.4]: if the bets `x` are the KT bets `x t = (∑ s < t, c s) / (t + 1) * W t` on coins
in `[-1, 1]` from the initial wealth `ε ≥ 0`, then `ε * ktPotential n (∑ t < n, c t)` is at most
the wealth after `n` rounds. -/
theorem mul_ktPotential_le_wealth (hε : 0 ≤ ε) (hc : ∀ t < n, |c t| ≤ 1)
    (hx : ∀ t < n, x t = (∑ s ∈ range t, c s) / (t + 1) * wealth ε c x t) :
    ε * ktPotential n (∑ t ∈ range n, c t) ≤ wealth ε c x n := by
  simpa using mul_ktPotential_sum_le_wealth (a := fun _ ↦ 1) hε hc (fun _ _ ↦ le_rfl)
    (by simpa using hx)

/-- **The wealth bound of the Krichevsky–Trofimov bettor** [Ora, Theorem 13.4]: for coins in
`[-1, 1]`, the KT bets from the initial wealth `ε ≥ 0` have, after `n ≥ 1` rounds, a wealth at
least `ε exp ((∑ t < n, c t) ^ 2 / (2 n) - log n / 2 - 1)`. -/
theorem mul_exp_sq_div_sub_le_wealth (hε : 0 ≤ ε) (hn : 1 ≤ n) (hc : ∀ t < n, |c t| ≤ 1)
    (hx : ∀ t < n, x t = (∑ s ∈ range t, c s) / (t + 1) * wealth ε c x t) :
    ε * exp ((∑ t ∈ range n, c t) ^ 2 / (2 * n) - log n / 2 - 1) ≤ wealth ε c x n :=
  (mul_le_mul_of_nonneg_left (exp_sq_div_sub_le_ktPotential (by exact_mod_cast hn)
    (abs_sum_le_of_abs_le_one hc)) hε).trans
    (mul_ktPotential_le_wealth hε hc hx)

/-- **The Krichevsky–Trofimov bettor against constant fractions** [Ora, Theorem 13.2]: for coins
in `{-1, 1}` and every constant fraction `β ∈ [-1, 1]`, the wealth `ε ∏ t < n, (1 + β c t)` of
the constant fraction is at most `e √n` times the wealth of the KT bets after `n ≥ 1` rounds.
Equivalently, the logarithm of the wealth of the KT bettor is at least the logarithm of the wealth
of the best constant fraction minus `log n / 2 + 1`. -/
theorem mul_prod_one_add_mul_le_mul_wealth (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (hc : ∀ t < n, c t = 1 ∨ c t = -1)
    (hx : ∀ t < n, x t = (∑ s ∈ range t, c s) / (t + 1) * wealth ε c x t) {β : ℝ}
    (hβ : |β| ≤ 1) :
    ε * ∏ t ∈ range n, (1 + β * c t) ≤ exp 1 * √n * wealth ε c x n := by
  have hc' : ∀ t < n, |c t| ≤ 1 := fun t ht ↦ by rcases hc t ht with h | h <;> simp [h]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set S := ∑ t ∈ range n, c t
  set K := n * klBerReal (1 / 2 + S / (2 * n)) (1 / 2)
  have hsqrt : √(n : ℝ) = exp (log n / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hnpos]
    ring_nf
  have hK : exp K = exp 1 * √n * exp (K - log n / 2 - 1) := by
    rw [hsqrt, ← exp_add, ← exp_add]
    ring_nf
  calc ε * ∏ t ∈ range n, (1 + β * c t) ≤ ε * exp K :=
        mul_le_mul_of_nonneg_left (prod_one_add_mul_le_exp hc hβ) hε
    _ = exp 1 * √n * (ε * exp (K - log n / 2 - 1)) := by rw [hK]; ring
    _ ≤ exp 1 * √n * (ε * ktPotential n S) := by
        gcongr
        exact exp_mul_klBerReal_sub_le_ktPotential (by exact_mod_cast hn)
          (abs_sum_le_of_abs_le_one hc')
    _ ≤ exp 1 * √n * wealth ε c x n := by
        gcongr
        exact mul_ktPotential_le_wealth hε hc' hx

end Wealth

section Regret

/-- For `ε, u ≥ 0`, the term `√(2 A log (e u A / ε + 1))` of the regret bounds of the
Krichevsky–Trofimov algorithms is nondecreasing in the final time `A ≥ 0` of the clock. -/
lemma sqrt_mul_log_le_sqrt_mul_log {ε u A A' : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (h : A ≤ A') : √(2 * A * log (exp 1 * u * A / ε + 1)) ≤
      √(2 * A' * log (exp 1 * u * A' / ε + 1)) := by
  have hlog : 0 ≤ log (exp 1 * u * A / ε + 1) :=
    log_nonneg (le_add_of_nonneg_left (by positivity))
  have hA' : 0 ≤ A' := hA.trans h
  gcongr

variable {ε L : ℝ} {a g x : ℕ → ℝ} {n : ℕ}

/-- **The regret of a Krichevsky–Trofimov algorithm with a clock** for one-dimensional online linear
optimization. Let the clock advance by `a t ≤ 1` at round `t`, let `|g t| ≤ a t * L` for the rounds
`t < n`, and let `x` be the bets `x t = (∑ s < t, c s) / (∑ s < t, a s + 1) * W t` on the coins
`c t = -g t / L` from the initial wealth `ε > 0`, where `W t` is the current wealth. With
`A = ∑ t < n, a t`, for every `u ∈ ℝ`,
`∑ t < n, g t (x t - u) ≤ |u| L √(2 A log (e |u| A / ε + 1)) + ε L`. -/
theorem krichevskyTrofimov_regret_le_of_abs_le_mul (hε : 0 < ε) (hL : 0 < L)
    (hg : ∀ t < n, |g t| ≤ a t * L) (ha : ∀ t < n, a t ≤ 1)
    (hx : ∀ t < n, x t = (∑ s ∈ range t, -g s / L) / (∑ s ∈ range t, a s + 1) *
      wealth ε (fun s ↦ -g s / L) x t) (u : ℝ) :
    regret (fun t y ↦ g t * y) x u n ≤ |u| * L * √(2 * (∑ t ∈ range n, a t) *
      log (exp 1 * |u| * (∑ t ∈ range n, a t) / ε + 1)) + ε * L := by
  have hc : ∀ t < n, |-g t / L| ≤ a t := fun t ht ↦ by
    rw [abs_div, abs_neg, abs_of_pos hL, div_le_iff₀ hL]
    exact hg t ht
  have hW := mul_ktPotential_sum_le_wealth hε.le hc ha hx
  have hS : |∑ t ∈ range n, -g t / L| ≤ ∑ t ∈ range n, a t :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht ↦ hc t (mem_range.1 ht))
  have hconj := mul_sub_mul_ktPotential_le hε hS u
  rw [regret_mul_eq_mul_sub_wealth_add_mul ε hL.ne' g x u n]
  linarith [mul_le_mul_of_nonneg_left (hconj.trans' (sub_le_sub_left hW _)) hL.le]

/-- **The regret of the Krichevsky–Trofimov algorithm** for one-dimensional online linear
optimization [Ora, §13.2]. Let `|g t| ≤ L` for the rounds `t < n`, and let `x` be the KT bets
from the initial wealth `ε > 0` on the coins `-g t / L`. Then for every `u ∈ ℝ`,
`∑ t < n, g t (x t - u) ≤ |u| L √(2 n log (e |u| n / ε + 1)) + ε L`. -/
theorem krichevskyTrofimov_regret_le (hε : 0 < ε) (hL : 0 < L) (hg : ∀ t < n, |g t| ≤ L)
    (hx : ∀ t < n, x t = (∑ s ∈ range t, -g s / L) / (t + 1) * wealth ε (fun s ↦ -g s / L) x t)
    (u : ℝ) :
    regret (fun t y ↦ g t * y) x u n ≤ |u| * L * √(2 * n * log (exp 1 * |u| * n / ε + 1)) +
      ε * L := by
  simpa using krichevskyTrofimov_regret_le_of_abs_le_mul (a := fun _ ↦ 1) hε hL (by simpa using hg)
    (fun _ _ ↦ le_rfl) (by simpa using hx) u

end Regret

namespace OnlineLearner

variable {C : Type*}

/-- The **Krichevsky–Trofimov bettor** [Ora, Algorithm 13.1] from the initial wealth `ε`: a bettor
whose feedback is the coins, and which bets at round `t` the fraction `(∑ s < t, c s) / (t + 1)`
of its wealth (`run_krichevskyTrofimov`). -/
noncomputable def krichevskyTrofimov (ε : ℝ) : OnlineLearner C ℝ ℝ :=
  fractionBettor (fun t c ↦ (∑ s ∈ range t, c s) / (t + 1)) ε

/-- **The bets of the Krichevsky–Trofimov bettor**: at round `t`, it bets the fraction
`(∑ s < t, c s) / (t + 1)` of its wealth on the coins `c`. -/
theorem run_krichevskyTrofimov (ε : ℝ) (d : ℕ → C) (c : ℕ → ℝ) (t : ℕ) :
    (krichevskyTrofimov ε).run d c t =
      (∑ s ∈ range t, c s) / (t + 1) * wealth ε c ((krichevskyTrofimov ε).run d c) t :=
  run_fractionBettor (fun _ _ _ ↦ apply_sum_range_congr fun t (S : ℝ) ↦ S / (t + 1)) ε d c t

/-- The **Krichevsky–Trofimov algorithm for one-dimensional online linear optimization**
[Ora, Algorithm 13.2] with losses bounded by `L`, from the initial wealth `ε`: on the linear
losses `g t`, it plays the bets of the KT bettor on the coins `-g t / L`
(`run_krichevskyTrofimovOCO`). -/
noncomputable def krichevskyTrofimovOCO (L ε : ℝ) : OnlineLearner C ℝ ℝ :=
  fractionBettorOCO (fun t c ↦ (∑ s ∈ range t, c s) / (t + 1)) L ε

/-- The plays of the Krichevsky–Trofimov algorithm are the bets of the KT bettor on the coins
`-g t / L`. -/
theorem run_krichevskyTrofimovOCO (L ε : ℝ) (d : ℕ → C) (g : ℕ → ℝ) (t : ℕ) :
    (krichevskyTrofimovOCO L ε).run d g t =
      (krichevskyTrofimov ε).run d (fun s ↦ -g s / L) t :=
  run_fractionBettorOCO _ L ε d g t

variable {ε L : ℝ}

/-- **The parameter-free regret bound of the Krichevsky–Trofimov algorithm** [Ora, §13.2]: for
`ε, L > 0`, on linear losses `g t` with `|g t| ≤ L`, the regret against every `u ∈ ℝ` after `n`
rounds is at most `|u| L √(2 n log (e |u| n / ε + 1)) + ε L`. -/
theorem hasRegretBound_krichevskyTrofimovOCO (hε : 0 < ε) (hL : 0 < L) :
    (krichevskyTrofimovOCO (C := C) L ε).HasRegretBound (fun g x ↦ g * x) (fun _ g ↦ |g| ≤ L)
      Set.univ fun n _ _ u ↦ |u| * L * √(2 * n * log (exp 1 * |u| * n / ε + 1)) + ε * L :=
  hasRegretBound_iff.2 fun d g _ hg u _ ↦ krichevskyTrofimov_regret_le hε hL hg
    (fun t _ ↦ run_fractionBettorOCO_eq_mul_wealth
      (fun _ _ _ ↦ apply_sum_range_congr fun t (S : ℝ) ↦ S / (t + 1)) L ε d g t) u

/-- **The Krichevsky–Trofimov algorithm skipping the rounds of zero loss** [Ora, §13.2.1]: run
on the rounds with `g t ≠ 0` only, its regret bound holds with the horizon `n` replaced by the
number `Nat.count (g · ≠ 0) n` of these rounds. -/
theorem hasRegretBound_skipZero_krichevskyTrofimovOCO (hε : 0 < ε) (hL : 0 < L) :
    (krichevskyTrofimovOCO (C := C) L ε).skipZero.HasRegretBound (fun g x ↦ g * x)
      (fun _ g ↦ |g| ≤ L) Set.univ fun n _ g u ↦
        |u| * L * √(2 * Nat.count (g · ≠ 0) n *
          log (exp 1 * |u| * Nat.count (g · ≠ 0) n / ε + 1)) + ε * L :=
  (hasRegretBound_krichevskyTrofimovOCO hε hL).skipZero fun _ ↦ zero_mul _

/-- The **adaptive Krichevsky–Trofimov algorithm** for one-dimensional online linear optimization
with losses bounded by `L`, from the initial wealth `ε`: on the linear losses `g t`, it bets at
round `t` the fraction `(∑ s < t, c s) / (∑ s < t, |c s| + 1)` of its wealth on the coins
`c t = -g t / L` (`run_adaptiveKrichevskyTrofimovOCO`). Its clock advances by `|c t|` where that of
`krichevskyTrofimovOCO` advances by `1`. For losses in `{-L, 0, L}`, it plays as the
Krichevsky–Trofimov algorithm skipping the rounds of zero loss. -/
noncomputable def adaptiveKrichevskyTrofimovOCO (L ε : ℝ) : OnlineLearner C ℝ ℝ :=
  fractionBettorOCO (fun t c ↦ (∑ s ∈ range t, c s) / (∑ s ∈ range t, |c s| + 1)) L ε

/-- The plays of the adaptive Krichevsky–Trofimov algorithm are the fractions
`(∑ s < t, c s) / (∑ s < t, |c s| + 1)` of its wealth on the coins `c t = -g t / L`. -/
theorem run_adaptiveKrichevskyTrofimovOCO (L ε : ℝ) (d : ℕ → C) (g : ℕ → ℝ) (t : ℕ) :
    (adaptiveKrichevskyTrofimovOCO L ε).run d g t =
      (∑ s ∈ range t, -g s / L) / (∑ s ∈ range t, |-g s / L| + 1) *
        wealth ε (fun s ↦ -g s / L) ((adaptiveKrichevskyTrofimovOCO L ε).run d g) t :=
  run_fractionBettorOCO_eq_mul_wealth (fun t c c' h ↦ by
    have h' (s : ℕ) (hs : s ∈ range t) : c s = c' s := h s (mem_range.1 hs)
    rw [sum_congr rfl h', sum_congr rfl fun s hs ↦ congrArg abs (h' s hs)]) L ε d g t

/-- **The regret bound of the adaptive Krichevsky–Trofimov algorithm**: for `ε, L > 0`, on linear
losses `g t` with `|g t| ≤ L`, the regret against every `u ∈ ℝ` after `n` rounds is at most
`|u| L √(2 A log (e |u| A / ε + 1)) + ε L` with `A = (∑ t < n, |g t|) / L ≤ n`. -/
theorem hasRegretBound_adaptiveKrichevskyTrofimovOCO (hε : 0 < ε) (hL : 0 < L) :
    (adaptiveKrichevskyTrofimovOCO (C := C) L ε).HasRegretBound (fun g x ↦ g * x)
      (fun _ g ↦ |g| ≤ L) Set.univ fun n _ g u ↦
        |u| * L * √(2 * ((∑ t ∈ range n, |g t|) / L) *
          log (exp 1 * |u| * ((∑ t ∈ range n, |g t|) / L) / ε + 1)) + ε * L :=
  hasRegretBound_iff.2 fun d g n hg u _ ↦ by
    have habs (t : ℕ) : |-g t / L| = |g t| / L := by rw [abs_div, abs_neg, abs_of_pos hL]
    simpa only [habs, ← sum_div] using krichevskyTrofimov_regret_le_of_abs_le_mul hε hL
      (a := fun t ↦ |-g t / L|) (fun t _ ↦ by rw [habs, div_mul_cancel₀ _ hL.ne'])
      (fun t ht ↦ by simpa only [habs] using (div_le_one hL).2 (hg t ht))
      (fun t _ ↦ run_adaptiveKrichevskyTrofimovOCO L ε d g t) u

/-- The bets of the Krichevsky–Trofimov bettor are measurable functions of the coins. -/
lemma measurable_run_krichevskyTrofimov (ε : ℝ) (d : ℕ → C) (t : ℕ) :
    Measurable fun c : ℕ → ℝ ↦ (krichevskyTrofimov ε).run d c t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    simp_rw [run_krichevskyTrofimov ε d _ t, wealth_def]
    refine ((Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s).div_const _).mul
      (measurable_const.add (Finset.measurable_sum _ fun s hs ↦
        (measurable_pi_apply s).mul (ih s (mem_range.1 hs))))

/-- For coins in `[-1, 1]`, the Krichevsky–Trofimov bettor from the initial wealth `ε ≥ 0` bets
at most `ε 2 ^ t` in absolute value at round `t`. -/
lemma abs_run_krichevskyTrofimov_le (hε : 0 ≤ ε) (d : ℕ → C) {c : ℕ → ℝ} {t : ℕ}
    (hc : ∀ s < t, |c s| ≤ 1) : |(krichevskyTrofimov ε).run d c t| ≤ ε * 2 ^ t := by
  set β : ℕ → ℝ := fun s ↦ (∑ r ∈ range s, c r) / (s + 1)
  have hβ (s : ℕ) (hs : s ≤ t) : |β s| ≤ 1 := by
    have hsum : |∑ r ∈ range s, c r| ≤ s := by
      simpa using norm_sum_le_card_mul (range s) (L := 1) fun r hr ↦
        (Real.norm_eq_abs _).trans_le (hc r ((mem_range.1 hr).trans_le hs))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s + 1), div_le_one (by positivity)]
    linarith
  have hrun (s : ℕ) : (krichevskyTrofimov ε).run d c s =
      β s * wealth ε c ((krichevskyTrofimov ε).run d c) s := run_krichevskyTrofimov ε d c s
  have hfac (s : ℕ) (hs : s < t) : 0 ≤ 1 + β s * c s ∧ 1 + β s * c s ≤ 2 := by
    have : |β s * c s| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (β s), abs_nonneg (c s), hβ s hs.le, hc s hs]
    constructor <;> linarith [abs_le.1 this]
  have hW : wealth ε c ((krichevskyTrofimov ε).run d c) t ≤ ε * 2 ^ t := by
    rw [wealth_eq_mul_prod fun s _ ↦ hrun s]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc ∏ s ∈ range t, (1 + β s * c s) ≤ ∏ _s ∈ range t, (2 : ℝ) :=
          prod_le_prod₀ (fun s hs ↦ (hfac s (mem_range.1 hs)).1)
            fun s hs ↦ (hfac s (mem_range.1 hs)).2
      _ = 2 ^ t := by rw [prod_const, card_range]
  have hW0 : 0 ≤ wealth ε c ((krichevskyTrofimov ε).run d c) t :=
    wealth_nonneg hε (fun s _ ↦ hrun s) (fun s hs ↦ hβ s hs.le) hc
  rw [hrun, abs_mul, abs_of_nonneg hW0]
  calc |β t| * wealth ε c ((krichevskyTrofimov ε).run d c) t
      ≤ 1 * wealth ε c ((krichevskyTrofimov ε).run d c) t :=
        mul_le_mul_of_nonneg_right (hβ t le_rfl) hW0
    _ ≤ ε * 2 ^ t := by rw [one_mul]; exact hW

end OnlineLearner

end LMLExplore.OnlineLearning
