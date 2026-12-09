/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Algebra.BigOperators.Intervals
public import LMLExplore.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.Probability.Moments.Basic

/-!
# Sums of independent random variables with exponential tails

A real random variable `X` has an *exponential tail* if `P(y ≤ X) ≤ exp (-y)` for every `y ≥ 0`,
as `log (1 / W)` does for a random variable `W` with `P(W ≤ w) ≤ w` on `[0, 1]`. Such a variable
has the moment generating function of a standard exponential law at most:
`E[exp (t X)] ≤ 1 / (1 - t)` for `0 ≤ t < 1`. For `k` independent such variables and `x ≥ k`,
the Chernoff bound at `t = 1 - k / x` then gives the tail bound of a sum of `k` standard
exponential variables, `P(x ≤ X₁ + ⋯ + X_k) ≤ (x / k) ^ k exp (k - x)` [LS, Exercise 5.16].

A union bound over the number `n` of samples turns two-sided exponential tails at each `n` into a
time-uniform tail: if `E 0 z = ∅` for `z > 0` and `P(E n z) ≤ 2 exp (-z)` for each `n ≥ 1` and
`z ≥ 0`, then for `y ≥ 0` the events `E n z` happen at the levels `z = log (2 n (n + 1)) + y` for
some `n` with probability at most `exp (-y)` [LS, Lemma 33.8].

This bound is the source of the union-bound thresholds of generalized likelihood ratio stopping
rules [LS, Proposition 33.9]. Let `S i n` be independent processes indexed by `i ∈ ι`, with
`k = card ι`, and let `g` be monotone, such that for each `i`, the process `S i` crosses the
boundary `g n + y` at some `n` with probability at most `exp (-y)`. Then the probability that for
some indices `n : ι → ℕ`, the sum `∑ i, S i (n i)` exceeds `k g(∑ i, n i) + x` is at most
`(x / k) ^ k exp (k - x)`. In a bandit model, `S i n` is a statistic of the first `n` rewards of
the arm `i`, `n` is the vector of the numbers of pulls of the arms at some round, and `∑ i, n i`
is that round.

## Main statements

* `LMLExplore.lintegral_exp_mul_le_inv_one_sub`, `LMLExplore.integrable_exp_mul_of_measure_le`,
  `LMLExplore.mgf_le_inv_one_sub`: a random variable with an exponential tail has
  `E[exp (t X)] ≤ 1 / (1 - t)` for `0 ≤ t < 1`.
* `LMLExplore.measure_le_sum_le_exp_mul_inv_one_sub_pow`: for independent random variables
  `X i`, `i ∈ s`, with exponential tails, `0 ≤ t < 1` and every real `x`,
  `P(x ≤ ∑ i ∈ s, X i) ≤ exp (-(t x)) (1 - t)⁻¹ ^ #s`, the Chernoff bound at `t`.
* `LMLExplore.measure_le_sum_le_div_pow_mul_exp`: for independent random variables `X i`,
  `i ∈ s`, with exponential tails and `x ≥ #s`,
  `P(x ≤ ∑ i ∈ s, X i) ≤ (x / #s) ^ #s exp (#s - x)` [LS, Exercise 5.16], the Chernoff bound
  at `t = 1 - #s / x`.
* `LMLExplore.measure_iUnion_log_two_mul_mul_add_one_add_le`: the union bound over the number of
  samples of [LS, Lemma 33.8].
* `LMLExplore.measure_exists_card_mul_add_le_sum_le`: [LS, Proposition 33.9], the maximal form
  over all indices `n : ι → ℕ`, and
  `LMLExplore.measure_exists_card_mul_add_le_sum_le_exp_mul_inv_one_sub_pow`, its form with the
  Chernoff bound at any `t ∈ [0, 1)`, with which Kaufmann and Koolen tune their joint deviation
  inequality [KK21, Theorem 7].

## References

* [KK21] E. Kaufmann and W. M. Koolen, *Mixture martingales revisited with applications to
  sequential tests and confidence intervals*, JMLR 22 (2021), Theorem 7.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Exercise 5.16, Lemma 33.8 and Proposition 33.9.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset

open scoped ENNReal

namespace LMLExplore

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {t : ℝ}

/-! ### One random variable with an exponential tail -/

/-- **Exponential moments from an exponential tail.** If `P(y ≤ X) ≤ exp (-y)` for every
`y ≥ 0`, then `E[exp (t X)] ≤ 1 / (1 - t)` for `0 ≤ t < 1`, the moment generating function of the
standard exponential law. -/
theorem lintegral_exp_mul_le_inv_one_sub (hXm : AEMeasurable X P)
    (hX : ∀ y, 0 ≤ y → P {ω | y ≤ X ω} ≤ ENNReal.ofReal (exp (-y))) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂P ≤ ENNReal.ofReal (1 - t)⁻¹ := by
  rcases ht0.eq_or_lt with rfl | ht
  · simp
  -- the layer cake formula for `exp (t X)`
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (hXm.const_mul t).exp]
  -- above the level `1`, the tail of `exp (t X)` is at most `u ^ (-1 / t)`
  have h_tail (u : ℝ) (hu : 1 < u) :
      P {ω | u < exp (t * X ω)} ≤ ENNReal.ofReal (1 * u ^ (-t⁻¹)) := by
    have hu0 : 0 < u := one_pos.trans hu
    calc P {ω | u < exp (t * X ω)}
    _ ≤ P {ω | log u / t ≤ X ω} := measure_mono fun ω (hω : u < exp (t * X ω)) ↦ by
      rw [Set.mem_ofPred_eq, div_le_iff₀ ht, mul_comm]
      exact ((log_lt_iff_lt_exp hu0).2 hω).le
    _ ≤ ENNReal.ofReal (exp (-(log u / t))) := hX _ (div_nonneg (log_nonneg hu.le) ht.le)
    _ = ENNReal.ofReal (1 * u ^ (-t⁻¹)) := by
      rw [one_mul, rpow_def_of_pos hu0, div_eq_mul_inv, ← mul_neg]
  -- split the levels at `1`: below, bound the probability by `1`; above, by `u ^ (-1 / t)`
  refine (lintegral_Ioi_measure_lt_le_of_le_rpow one_pos zero_le_one
    (neg_lt_neg ((one_lt_inv₀ ht).2 ht1)) h_tail).trans_eq ?_
  have h1t : 1 - t ≠ 0 := (sub_pos.2 ht1).ne'
  rw [one_rpow, one_mul, show -t⁻¹ + 1 = -(1 - t) / t by field_simp; ring]
  congr 1
  field_simp
  ring

/-- A random variable with an exponential tail, `P(y ≤ X) ≤ exp (-y)` for every `y ≥ 0`, has
exponential moments of every order `0 ≤ t < 1`. -/
theorem integrable_exp_mul_of_measure_le (hXm : AEMeasurable X P)
    (hX : ∀ y, 0 ≤ y → P {ω | y ≤ X ω} ≤ ENNReal.ofReal (exp (-y))) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    Integrable (fun ω ↦ exp (t * X ω)) P :=
  (lintegral_ofReal_ne_top_iff_integrable (hXm.const_mul t).exp.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (exp_pos _).le)).1
    ((lintegral_exp_mul_le_inv_one_sub hXm hX ht0 ht1).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Moment generating function from an exponential tail.** If `P(y ≤ X) ≤ exp (-y)` for every
`y ≥ 0`, then `mgf X P t ≤ 1 / (1 - t)` for `0 ≤ t < 1`. -/
theorem mgf_le_inv_one_sub (hXm : AEMeasurable X P)
    (hX : ∀ y, 0 ≤ y → P {ω | y ≤ X ω} ≤ ENNReal.ofReal (exp (-y))) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    mgf X P t ≤ (1 - t)⁻¹ := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (hXm.const_mul t).exp.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (inv_nonneg.2 (sub_pos.2 ht1).le)
    (lintegral_exp_mul_le_inv_one_sub hXm hX ht0 ht1)

/-! ### A union bound over the number of samples -/

/-- **Union bound over the number of samples** [LS, Lemma 33.8]. Let `E n z`, for `n : ℕ` and
`z : ℝ`, be events with `P(E n z) ≤ 2 exp (-z)` for `n ≠ 0` and `z ≥ 0`, and `E 0 z = ∅` for
`z > 0`; typically `E n z` is the event that a statistic of `n` samples with two exponential tails
is at least `z`. Then for `y ≥ 0`, the probability that `E n (log (2 n (n + 1)) + y)` happens for
some `n` is at most `exp (-y)`. -/
theorem measure_iUnion_log_two_mul_mul_add_one_add_le {E : ℕ → ℝ → Set Ω}
    (hE0 : ∀ z, 0 < z → E 0 z = ∅)
    (hE : ∀ n z, n ≠ 0 → 0 ≤ z → P (E n z) ≤ ENNReal.ofReal (2 * exp (-z))) {y : ℝ}
    (hy : 0 ≤ y) :
    P (⋃ n : ℕ, E n (log (2 * n * (n + 1)) + y)) ≤ ENNReal.ofReal (exp (-y)) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa using prob_le_one
  -- with `n + 1` samples, the level is `log (2 (n + 1) (n + 2)) + y`, at which the event has
  -- probability at most `exp (-y) / ((n + 1) (n + 2))`
  have hE' (n : ℕ) : P (E (n + 1) (log (2 * (n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) + y)) ≤
      ENNReal.ofReal (exp (-y) * ((n + 1 : ℝ) * (n + 2))⁻¹) := by
    have hlog : 0 ≤ log (2 * (n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) :=
      log_nonneg (by push_cast; nlinarith)
    refine (hE _ _ n.succ_ne_zero (by positivity)).trans_eq ?_
    congr 1
    rw [neg_add, exp_add, exp_neg, exp_log (by positivity)]
    push_cast
    field_simp
    ring
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ n =>
    -- no sample: the level is `y > 0` and the event is empty
    have h0 : E 0 (log (2 * ((0 : ℕ) : ℝ) * ((0 : ℕ) + 1)) + y) = ∅ := by
      simpa using hE0 y hy
    rw [sum_range_succ', h0, measure_empty, add_zero]
    calc ∑ n ∈ range n, P (E (n + 1) (log (2 * (n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) + y))
    _ ≤ ∑ n ∈ range n, ENNReal.ofReal (exp (-y) * ((n + 1 : ℝ) * (n + 2))⁻¹) :=
      sum_le_sum fun n _ ↦ hE' n
    _ = ENNReal.ofReal (exp (-y) * ∑ n ∈ range n, ((n + 1 : ℝ) * (n + 2))⁻¹) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity, mul_sum]
    _ ≤ ENNReal.ofReal (exp (-y)) :=
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (exp_pos _).le
        (sum_range_inv_add_one_mul_add_two_le_one n))

/-! ### Sums of independent random variables with exponential tails -/

/-- **Chernoff bound for a sum of independent variables with exponential tails.** Let `X i`,
`i ∈ s`, be independent random variables with `P(y ≤ X i) ≤ exp (-y)` for every `y ≥ 0`. Then for
`0 ≤ t < 1` and every real `x`, `P(x ≤ ∑ i ∈ s, X i) ≤ exp (-(t x)) (1 - t)⁻¹ ^ #s`, the Chernoff
bound at `t` for a sum of `#s` independent standard exponential variables. -/
theorem measure_le_sum_le_exp_mul_inv_one_sub_pow {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hXm : ∀ i, Measurable (X i)) {s : Finset ι}
    (hX : ∀ i ∈ s, ∀ y, 0 ≤ y → P {ω | y ≤ X i ω} ≤ ENNReal.ofReal (exp (-y))) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (x : ℝ) :
    P {ω | x ≤ ∑ i ∈ s, X i ω} ≤ ENNReal.ofReal (exp (-(t * x)) * (1 - t)⁻¹ ^ #s) := by
  have h_int : ∀ i ∈ s, Integrable (fun ω ↦ exp (t * X i ω)) P := fun i hi ↦
    integrable_exp_mul_of_measure_le (hXm i).aemeasurable (hX i hi) ht0 ht1
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc P.real {ω | x ≤ ∑ i ∈ s, X i ω}
  _ ≤ exp (-t * x) * mgf (∑ i ∈ s, X i) P t := by
    simpa only [Finset.sum_apply] using
      measure_ge_le_exp_mul_mgf x ht0 (h_indep.integrable_exp_mul_sum hXm h_int)
  _ = exp (-t * x) * ∏ i ∈ s, mgf (X i) P t := by rw [h_indep.mgf_sum hXm]
  _ ≤ exp (-t * x) * ∏ _ ∈ s, (1 - t)⁻¹ := by
    gcongr with i hi
    · exact fun i _ ↦ mgf_nonneg
    · exact mgf_le_inv_one_sub (hXm i).aemeasurable (hX i hi) ht0 ht1
  _ = exp (-(t * x)) * (1 - t)⁻¹ ^ #s := by rw [prod_const, neg_mul]

/-- The Chernoff bound `exp (-(t x)) (1 - t)⁻¹ ^ k` at `t = 1 - k / x` is
`(x / k) ^ k exp (k - x)`, for `x ≠ 0`. -/
private lemma exp_neg_mul_mul_inv_one_sub_pow_eq {k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    exp (-((1 - k / x) * x)) * (1 - (1 - k / x))⁻¹ ^ k = (x / k) ^ k * exp (k - x) := by
  rw [mul_comm (exp _), sub_sub_cancel, inv_div]
  congr 2
  field_simp
  ring

/-- **Tail of a sum of independent variables with exponential tails** [LS, Exercise 5.16]. Let
`X i`, `i ∈ s`, be independent random variables with `P(y ≤ X i) ≤ exp (-y)` for every `y ≥ 0`.
Then for `x ≥ #s`, `P(x ≤ ∑ i ∈ s, X i) ≤ (x / #s) ^ #s exp (#s - x)`, the Chernoff bound for a
sum of `#s` independent standard exponential variables. The condition `x ≥ #s` cannot be dropped:
for `0 ≤ x < #s` the right-hand side is less than `1`, while `P(x ≤ ∑ i ∈ s, X i) = 1` for `x = 0`
and nonnegative variables. -/
theorem measure_le_sum_le_div_pow_mul_exp {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hXm : ∀ i, Measurable (X i)) {s : Finset ι}
    (hX : ∀ i ∈ s, ∀ y, 0 ≤ y → P {ω | y ≤ X i ω} ≤ ENNReal.ofReal (exp (-y))) {x : ℝ}
    (hx : #s ≤ x) :
    P {ω | x ≤ ∑ i ∈ s, X i ω} ≤ ENNReal.ofReal ((x / #s) ^ #s * exp (#s - x)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · -- for no variables, the event `x ≤ 0` is sure for `x = 0` and impossible for `x > 0`
    simp only [Finset.card_empty, CharP.cast_eq_zero, pow_zero, one_mul, zero_sub,
      sum_empty] at hx ⊢
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · simp [hx.not_ge]
  have hk : (0 : ℝ) < #s := mod_cast hs.card_pos
  have hx0 : 0 < x := hk.trans_le hx
  -- the Chernoff bound at `t = 1 - #s / x`
  refine (measure_le_sum_le_exp_mul_inv_one_sub_pow h_indep hXm hX
    (sub_nonneg.2 ((div_le_one hx0).2 hx)) (sub_lt_self _ (div_pos hk hx0)) x).trans_eq ?_
  rw [exp_neg_mul_mul_inv_one_sub_pow_eq hx0.ne']

omit [IsProbabilityMeasure P] in
/-- **Maximal form of a tail bound for independent processes.** Let `S i`, `i ∈ ι`, be
independent real processes indexed by `ℕ`, with `k = card ι`, and let `g` be monotone, such that
for each `i` and `y ≥ 0`, the probability that `g n + y ≤ S i n` for some `n` is at most
`exp (-y)`. If `B` bounds `P(x ≤ ∑ i, M i)` for all independent random variables `M i` with
exponential tails, then `B` bounds the probability that `k g(∑ i, n i) + x ≤ ∑ i, S i (n i)` for
some indices `n : ι → ℕ`. -/
private lemma measure_exists_card_mul_add_le_sum_le_of [Fintype ι] {S : ι → ℕ → Ω → ℝ}
    (h_indep : iIndepFun (fun i ω n ↦ S i n ω) P) (hSm : ∀ i n, Measurable (S i n))
    {g : ℕ → ℝ} (hg : Monotone g)
    (hS : ∀ i y, 0 ≤ y → P {ω | ∃ n, g n + y ≤ S i n ω} ≤ ENNReal.ofReal (exp (-y)))
    {x : ℝ} {B : ℝ≥0∞}
    (hB : ∀ M : ι → Ω → ℝ, iIndepFun M P → (∀ i, Measurable (M i)) →
      (∀ i ∈ (univ : Finset ι), ∀ y, 0 ≤ y → P {ω | y ≤ M i ω} ≤ ENNReal.ofReal (exp (-y))) →
      P {ω | x ≤ ∑ i, M i ω} ≤ B) :
    P {ω | ∃ n : ι → ℕ, Fintype.card ι * g (∑ i, n i) + x ≤ ∑ i, S i (n i) ω} ≤ B := by
  -- the largest excess `S i n - g n` of the process `i` over the indices `n ≤ N`
  let sup (N : ℕ) (f : ℕ → ℝ) : ℝ := (range (N + 1)).sup' nonempty_range_add_one fun n ↦ f n - g n
  have h_sup (N : ℕ) : Measurable (sup N) :=
    Finset.measurable_range_sup'' fun n _ ↦ (measurable_pi_apply n).sub_const _
  set M : ℕ → ι → Ω → ℝ := fun N i ω ↦ sup N fun n ↦ S i n ω
  have hMm (N : ℕ) (i : ι) : Measurable (M N i) :=
    (h_sup N).comp (Measurable.of_eval fun n ↦ hSm i n)
  have hM_indep (N : ℕ) : iIndepFun (M N) P := h_indep.comp (fun _ ↦ sup N) fun _ ↦ h_sup N
  -- each excess has an exponential tail
  have hM (N : ℕ) (i : ι) (y : ℝ) (hy : 0 ≤ y) :
      P {ω | y ≤ M N i ω} ≤ ENNReal.ofReal (exp (-y)) := by
    have h_sub : {ω | y ≤ M N i ω} ⊆ {ω | ∃ n, g n + y ≤ S i n ω} := fun ω hω ↦ by
      obtain ⟨n, -, hn⟩ := exists_mem_eq_sup' nonempty_range_add_one fun n ↦ S i n ω - g n
      refine ⟨n, ?_⟩
      simp only [Set.mem_ofPred_eq, M, sup] at hω
      linarith
    exact (measure_mono h_sub).trans (hS i y hy)
  -- the event is the increasing union over `N` of its restrictions to the indices `n ≤ N`
  set E : ℕ → Set Ω := fun N ↦ {ω | ∃ n : ι → ℕ, (∀ i, n i ≤ N) ∧
    Fintype.card ι * g (∑ i, n i) + x ≤ ∑ i, S i (n i) ω}
  have hE_mono : Monotone E := fun N N' hN ω ⟨n, hnN, hω⟩ ↦ ⟨n, fun i ↦ (hnN i).trans hN, hω⟩
  have hE : {ω | ∃ n : ι → ℕ, Fintype.card ι * g (∑ i, n i) + x ≤ ∑ i, S i (n i) ω} =
      ⋃ N, E N := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨∑ i, n i, n, fun i ↦ single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (mem_univ i), hn⟩, fun ⟨_, n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rw [hE, hE_mono.measure_iUnion]
  refine iSup_le fun N ↦ (measure_mono (t := {ω | x ≤ ∑ i, M N i ω}) ?_).trans
    (hB (M N) (hM_indep N) (hMm N) fun i _ ↦ hM N i)
  rintro ω ⟨n, hnN, hω⟩
  -- on the event, `∑ i, S i (n i) ≤ ∑ i, M N i + k g(∑ i, n i)`, hence `x ≤ ∑ i, M N i`
  have h1 : ∑ i, (S i (n i) ω - g (n i)) ≤ ∑ i, M N i ω := sum_le_sum fun i _ ↦
    le_sup' (fun n ↦ S i n ω - g n) (mem_range.2 (Nat.lt_succ_of_le (hnN i)))
  have h2 : ∑ i, g (n i) ≤ ∑ _ : ι, g (∑ j, n j) := sum_le_sum fun i _ ↦
    hg (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  rw [sum_sub_distrib] at h1
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  rw [Set.mem_ofPred_eq]
  linarith

/-- **Union-bound deviations of independent processes over all indices** [LS, Proposition 33.9].
Let `S i`, `i ∈ ι`, be independent real processes indexed by `ℕ`, with `k = card ι`, and let `g`
be monotone. Suppose that for each `i` and `y ≥ 0`, the probability that `g n + y ≤ S i n` for
some `n` is at most `exp (-y)`. Then for `x ≥ k`, the probability that
`k g(∑ i, n i) + x ≤ ∑ i, S i (n i)` for some indices `n : ι → ℕ` is at most
`(x / k) ^ k exp (k - x)`. -/
theorem measure_exists_card_mul_add_le_sum_le [Fintype ι] {S : ι → ℕ → Ω → ℝ}
    (h_indep : iIndepFun (fun i ω n ↦ S i n ω) P) (hSm : ∀ i n, Measurable (S i n))
    {g : ℕ → ℝ} (hg : Monotone g)
    (hS : ∀ i y, 0 ≤ y → P {ω | ∃ n, g n + y ≤ S i n ω} ≤ ENNReal.ofReal (exp (-y)))
    {x : ℝ} (hx : Fintype.card ι ≤ x) :
    P {ω | ∃ n : ι → ℕ, Fintype.card ι * g (∑ i, n i) + x ≤ ∑ i, S i (n i) ω} ≤
      ENNReal.ofReal ((x / Fintype.card ι) ^ Fintype.card ι * exp (Fintype.card ι - x)) :=
  measure_exists_card_mul_add_le_sum_le_of h_indep hSm hg hS fun _ hM hMm hMt ↦
    measure_le_sum_le_div_pow_mul_exp hM hMm hMt (by rwa [card_univ])

/-- **Chernoff bound for independent processes over all indices.** Let `S i`, `i ∈ ι`, be
independent real processes indexed by `ℕ`, with `k = card ι`, and let `g` be monotone. Suppose
that for each `i` and `y ≥ 0`, the probability that `g n + y ≤ S i n` for some `n` is at most
`exp (-y)`. Then for `0 ≤ t < 1` and every real `x`, the probability that
`k g(∑ i, n i) + x ≤ ∑ i, S i (n i)` for some indices `n : ι → ℕ` is at most
`exp (-(t x)) (1 - t)⁻¹ ^ k`. -/
theorem measure_exists_card_mul_add_le_sum_le_exp_mul_inv_one_sub_pow [Fintype ι]
    {S : ι → ℕ → Ω → ℝ} (h_indep : iIndepFun (fun i ω n ↦ S i n ω) P)
    (hSm : ∀ i n, Measurable (S i n)) {g : ℕ → ℝ} (hg : Monotone g)
    (hS : ∀ i y, 0 ≤ y → P {ω | ∃ n, g n + y ≤ S i n ω} ≤ ENNReal.ofReal (exp (-y)))
    (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ℝ) :
    P {ω | ∃ n : ι → ℕ, Fintype.card ι * g (∑ i, n i) + x ≤ ∑ i, S i (n i) ω} ≤
      ENNReal.ofReal (exp (-(t * x)) * (1 - t)⁻¹ ^ Fintype.card ι) :=
  measure_exists_card_mul_add_le_sum_le_of h_indep hSm hg hS fun _ hM hMm hMt ↦
    (measure_le_sum_le_exp_mul_inv_one_sub_pow hM hMm hMt ht0 ht1 x).trans_eq (by rw [card_univ])

end LMLExplore
