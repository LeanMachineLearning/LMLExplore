/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MixtureEstimate.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Bernoulli
import LMLExplore.Analysis.Convex.Quasiconvex
import LMLExplore.Probability.Distributions.Bernoulli
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Consistency of the mixture estimates of a mean

Let `π` be a finite measure carried by `[-1, 1]`, and consider the mixture estimates of the mean of
observations in `[0, 1]` with the mixing measure `π` (`ProbabilityTheory.IsMixtureEstimate`): the
minimizers over `θ ∈ [0, 1]` of the wealth `M n θ = ∫ ∏ i < n, (1 + l * (x i - θ)) ∂π(l)`. They are
consistent for every law on `[0, 1]` if and only if `π` charges `(0, ε)` and `(-ε, 0)` for every
`ε > 0` [EVR26, Note 65, Theorem 3.1].

## Main statements

* `ProbabilityTheory.ChargesBothSidesOfZero.eventually_forall_abs_sub_empiricalMean_le`: if `π`
  charges both sides of `0`, the mixture estimates are close to the empirical mean, uniformly over
  the sequences in `[0, 1]`.
* `ProbabilityTheory.ChargesBothSidesOfZero.ae_tendsto_of_isMixtureEstimate`: if `π` charges both
  sides of `0`, the mixture estimates converge almost surely to the mean, for pairwise independent
  observations with the same law on `[0, 1]`.
* `ProbabilityTheory.exists_eventually_le_abs_sub_of_not_chargesBothSidesOfZero`: if `π` does not
  charge both sides of `0` and is not carried by `{0}`, then for some `q ∈ (0, 1)`, the mixture
  estimates stay away from `q` along every sequence of zeros and ones whose empirical mean tends to
  `q`.
* `ProbabilityTheory.chargesBothSidesOfZero_tfae`: the equivalence of the condition on `π`, of
  the uniform closeness to the empirical mean, of the almost sure convergence to the mean for every
  law on `[0, 1]`, and of the convergence in probability for the Bernoulli laws.

## Implementation notes

*The condition is sufficient.* Against the empirical mean, the wealth of the mixture is at most the
mass of `π`. Against a mean at distance more than `ε` below the empirical mean, the bets
`l ∈ (0, ε / 2]` have a wealth of at least `n * l * ε / 2`, so that the wealth of the mixture tends
to infinity, uniformly over the sequences.

*The condition is necessary.* For a sequence of zeros and ones whose empirical mean tends to `q`,
the wealth of the bet `l` against `θ` grows at the rate
`q * log (1 + l * (1 - θ)) + (1 - q) * log (1 - l * θ)`. Suppose that `π` does not charge `(-a, 0)`,
that it charges `(0, c]`, and that at `θ = q` the bet `c` has a larger rate than the bet `-a`. The
wealth against the means close to `q` is then mostly due to the positive bets, so that it is smaller
against `θ₁` than against `θ₀`, for some `q < θ₀ < θ₁`. The wealth is a convex function of the mean,
so its minimizers are larger than `θ₀`. If `π` does not charge both sides of `0` and is not carried
by `{0}`, there are such `a` and `c` for `q = 1 / 4`, or for `q = 3 / 4` after the exchange of the
two sides. If `π` is carried by `{0}`, the wealth is constant and every point of `[0, 1]` is a
mixture estimate, so the estimates need not converge to the mean.

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/Consistency.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [WR26] H. Wang and A. Ramdas, *M-estimation with e-statistics*, arXiv:2605.30485.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open MeasureTheory Filter Set
open scoped Function Topology

namespace ProbabilityTheory

variable {π : Measure ℝ} {x : ℕ → ℝ} {n : ℕ} {a c l q r t ε θ θ₀ θ₁ : ℝ}

/-- The mean of the bets in `(0, c]` is positive when they have a positive mass. -/
private lemma setIntegral_Ioc_zero_pos [IsFiniteMeasure π] (hc : 0 < π (Ioc 0 c)) :
    0 < ∫ l in Ioc 0 c, l ∂π :=
  TauCeti.setIntegral_pos_of_ae_pos hc.ne'
    (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hl ↦ hl.1)

/-- The image under `l ↦ -l` of a measure carried by `[-1, 1]` is carried by `[-1, 1]`. -/
private lemma ae_neg_mem_Icc (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) : ∀ᵐ l ∂π.neg, l ∈ Icc (-1) 1 :=
  Measure.ae_neg_iff.2 (hπ.mono fun l hl ↦ ⟨neg_le_neg hl.2, by linarith [hl.1]⟩)

/-- The numbers `0` and `1` are in `[0, 1]`. -/
private lemma mem_Icc_zero_one_of_eq_or_eq {z : ℝ} (hz : z = 0 ∨ z = 1) : z ∈ Icc 0 1 := by
  rcases hz with rfl | rfl <;> simp

/-! ### Charging both sides of `0` is sufficient -/

/-- If a finite mixing measure carried by `[-1, 1]` charges `(0, ε)` for every `ε > 0`, then for
large `n` the mixture estimates are not far below the empirical mean, uniformly over the sequences
in `[0, 1]`. -/
private lemma eventually_forall_empiricalMean_sub_le [IsFiniteMeasure π]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hC : ∀ ε > 0, 0 < π (Ioo 0 ε)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Icc 0 1) →
      ∀ t, IsMixtureEstimate π x n t → empiricalMean x n - t ≤ ε := by
  set b := min (ε / 2) (1 / 2)
  have hb : 0 < b := lt_min (by linarith) (by norm_num)
  set K := ∫ l in Ioc 0 b, l ∂π
  have hK : 0 < K :=
    setIntegral_Ioc_zero_pos ((hC b hb).trans_le (measure_mono Ioo_subset_Ioc_self))
  have hlim : Tendsto (fun n : ℕ ↦ n * (ε / 2 * K)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [hlim.eventually_gt_atTop (π.real univ), eventually_ne_atTop 0]
    with n hn hn0 x hx t ht
  by_contra! hlt
  refine hn.not_ge ?_
  calc n * (ε / 2 * K)
    _ = ∫ l, (Ioc 0 b).indicator (fun l ↦ n * (ε / 2) * l) l ∂π := by
        rw [integral_indicator measurableSet_Ioc, integral_const_mul, mul_assoc]
    _ ≤ mixtureBetWealth π x n t := by
        rw [mixtureBetWealth_def]
        refine integral_mono_ae (((continuous_const_mul _).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)
          (integrable_constBetWealth hπ x n t) ?_
        filter_upwards [hπ] with l hl
        refine indicator_apply_le' (fun hlb ↦ ?_) fun _ ↦ constBetWealth_nonneg hx ht.mem_Icc hl
        have hl2 : |l| ≤ 1 / 2 := by
          rw [abs_of_pos hlb.1]
          exact hlb.2.trans (min_le_right _ _)
        refine le_trans ?_ (exp_le_constBetWealth hx ht.mem_Icc hl2)
        have h1 : ε / 2 * l ≤ l * (empiricalMean x n - t) - l ^ 2 := by
          nlinarith [mul_nonneg hlb.1.le (sub_nonneg.2 (hlb.2.trans (min_le_left (ε / 2) _))),
            mul_pos hlb.1 (sub_pos.2 hlt)]
        have h2 := mul_le_mul_of_nonneg_left h1 n.cast_nonneg
        linarith [Real.add_one_le_exp (n * (l * (empiricalMean x n - t) - l ^ 2))]
    _ ≤ mixtureBetWealth π x n (empiricalMean x n) :=
        ht.mixtureBetWealth_le (empiricalMean_mem_Icc hn0 hx)
    _ ≤ π.real univ := mixtureBetWealth_empiricalMean_le hπ hx

/-- **If the mixing measure charges both sides of `0`, the mixture estimates are close to the
empirical mean**, uniformly over the sequences in `[0, 1]`, for a finite mixing measure carried by
`[-1, 1]` [EVR26, Note 65, one direction of Theorem 3.1]: for every `ε > 0`, for all large `n`, from
any `n` observations in `[0, 1]`, all the mixture estimates are at distance at most `ε` of the
empirical mean. -/
theorem ChargesBothSidesOfZero.eventually_forall_abs_sub_empiricalMean_le [IsFiniteMeasure π]
    (hC : ChargesBothSidesOfZero π) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Icc 0 1) →
      ∀ t, IsMixtureEstimate π x n t → |t - empiricalMean x n| ≤ ε := by
  have hC' := chargesBothSidesOfZero_iff.1 (chargesBothSidesOfZero_neg_iff.2 hC)
  rw [chargesBothSidesOfZero_iff] at hC
  filter_upwards [eventually_forall_empiricalMean_sub_le hπ (fun ε hε ↦ (hC ε hε).1) hε,
    eventually_forall_empiricalMean_sub_le (ae_neg_mem_Icc hπ) (fun ε hε ↦ (hC' ε hε).1) hε,
    eventually_ne_atTop 0] with n h1 h2 hn x hx t ht
  have h3 := h2 (fun i ↦ 1 - x i) (fun i hi ↦ Icc.mem_iff_one_sub_mem.1 (hx i hi)) (1 - t)
    (isMixtureEstimate_neg_one_sub_iff.2 ht)
  have h4 : empiricalMean (fun i ↦ 1 - x i) n = 1 - empiricalMean x n := by
    simpa [sub_eq_add_neg] using empiricalMean_affine x 1 (-1) hn
  rw [h4] at h3
  exact abs_le.2 ⟨by linarith [h1 x hx t ht], by linarith⟩

/-- If the mixture estimates are uniformly close to the empirical mean, then they converge along
every sequence in `[0, 1]` whose empirical mean converges. -/
private lemma tendsto_of_eventually_forall_abs_sub_empiricalMean_le
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Icc 0 1) →
      ∀ t, IsMixtureEstimate π x n t → |t - empiricalMean x n| ≤ ε)
    (hx : ∀ i, x i ∈ Icc 0 1) {m : ℝ} (hm : Tendsto (empiricalMean x) atTop (𝓝 m)) {t : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) : Tendsto t atTop (𝓝 m) := by
  have h1 : Tendsto (fun n ↦ t n - empiricalMean x n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [ht, h (ε / 2) (half_pos hε)] with n hn hn'
    rw [Real.dist_0_eq_abs]
    linarith [hn' x (fun i _ ↦ hx i) _ hn]
  simpa using h1.add hm

/-- **Strong consistency of the mixture estimates** [EVR26, Note 65, one direction of Theorem 3.1].
Let `π` be a finite mixing measure carried by `[-1, 1]` that charges both sides of `0`. For pairwise
independent observations with the same law, carried by `[0, 1]`, under a finite measure, almost
surely, every sequence of mixture estimates converges to the mean of the observations. -/
theorem ChargesBothSidesOfZero.ae_tendsto_of_isMixtureEstimate [IsFiniteMeasure π]
    (hC : ChargesBothSidesOfZero π) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, X 0 ω ∈ Icc 0 1) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ → ℝ, (∀ᶠ n in atTop, IsMixtureEstimate π (fun i ↦ X i ω) n (t n)) →
      Tendsto t atTop (𝓝 P[X 0]) := by
  have hX' : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc 0 1 := ae_all_iff.2 fun i ↦
    (hident i).symm.ae_snd (p := fun y ↦ y ∈ Icc 0 1) measurableSet_Icc hX
  filter_upwards [hX', ae_tendsto_empiricalMean
    (.of_mem_Icc 0 1 (hident 0).aemeasurable_fst hX) hindep hident] with ω h1 h2 t ht
  exact tendsto_of_eventually_forall_abs_sub_empiricalMean_le
    (fun _ hε ↦ hC.eventually_forall_abs_sub_empiricalMean_le hπ hε) h1 h2 ht

/-! ### The growth rate of a bet along a sequence of zeros and ones -/

/-- The growth rate `y * log (1 + l * (1 - θ)) + (1 - y) * log (1 - l * θ)` of the bet `l` against
the mean `θ`, for a sequence with a proportion `y` of ones and `1 - y` of zeros
(`constBetWealth_eq_exp_mul_binaryBetRate`). -/
private noncomputable def binaryBetRate (y l θ : ℝ) : ℝ :=
  y * Real.log (1 + l * (1 - θ)) + (1 - y) * Real.log (1 - l * θ)

/-- For `l ∈ [-1, 1]` and `θ ∈ (0, 1)`, the wealth is multiplied by a positive number at each
observation in `{0, 1}`. -/
private lemma one_add_mul_one_sub_pos_and_one_sub_mul_pos (hl : l ∈ Icc (-1) 1)
    (hθ : θ ∈ Ioo 0 1) : 0 < 1 + l * (1 - θ) ∧ 0 < 1 - l * θ := by
  constructor <;> nlinarith [hl.1, hl.2, hθ.1, hθ.2]

/-- For a sequence of zeros and ones, the wealth of a bet is a function of the empirical mean. -/
private lemma constBetWealth_eq_exp_mul_binaryBetRate (hx : ∀ i, x i = 0 ∨ x i = 1) (n : ℕ)
    (hl : l ∈ Icc (-1) 1) (hθ : θ ∈ Ioo 0 1) :
    constBetWealth x n l θ = Real.exp (n * binaryBetRate (empiricalMean x n) l θ) := by
  obtain ⟨h1, h2⟩ := one_add_mul_one_sub_pos_and_one_sub_mul_pos hl hθ
  have h3 (i : ℕ) : 1 + l * (x i - θ) =
      Real.exp (x i * Real.log (1 + l * (1 - θ)) + (1 - x i) * Real.log (1 - l * θ)) := by
    rcases hx i with h | h
    · rw [h, zero_mul, zero_add, sub_zero, one_mul, Real.exp_log h2]
      ring
    · simp [h, Real.exp_log h1]
  simp only [constBetWealth_def, h3, ← Real.exp_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← mul_empiricalMean]
  simp only [binaryBetRate, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf

/-- The growth rate is a continuous function of the proportion of ones. -/
private lemma continuous_binaryBetRate_left (l θ : ℝ) :
    Continuous fun y ↦ binaryBetRate y l θ := by
  unfold binaryBetRate
  fun_prop

/-- The growth rate is a continuous function of the bet and of the mean, at `l ∈ [-1, 1]` and
`θ ∈ (0, 1)`. -/
private lemma continuousAt_binaryBetRate (y : ℝ) (hl : l ∈ Icc (-1) 1) (hθ : θ ∈ Ioo 0 1) :
    ContinuousAt (fun p : ℝ × ℝ ↦ binaryBetRate y p.1 p.2) (l, θ) := by
  obtain ⟨h1, h2⟩ := one_add_mul_one_sub_pos_and_one_sub_mul_pos hl hθ
  have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ 1 + p.1 * (1 - p.2)) (l, θ) := by fun_prop
  have h4 : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - p.1 * p.2) (l, θ) := by fun_prop
  exact (continuousAt_const.mul (h3.log h1.ne')).add (continuousAt_const.mul (h4.log h2.ne'))

/-- Against the true mean, no bet has a positive growth rate. -/
private lemma binaryBetRate_self_nonpos (hl : l ∈ Icc (-1) 1) (hq : q ∈ Ioo 0 1) :
    binaryBetRate q l q ≤ 0 := by
  obtain ⟨h1, h2⟩ := one_add_mul_one_sub_pos_and_one_sub_mul_pos hl hq
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1) hq.1.le
  have h4 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2) (sub_nonneg.2 hq.2.le)
  rw [binaryBetRate]
  linarith

/-- Against the mean `1 / 4`, with a proportion `1 / 4` of ones, the bet `a > 0` has a larger growth
rate than the bet `-a`. -/
private lemma binaryBetRate_neg_lt (ha : a ∈ Ioc 0 1) :
    binaryBetRate (1 / 4) (-a) (1 / 4) < binaryBetRate (1 / 4) a (1 / 4) := by
  have hq : (1 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  -- the wealth after one observation `1` and three observations `0`
  have h {m : ℝ} (hm : m ∈ Icc (-1) 1) : 4 * binaryBetRate (1 / 4) m (1 / 4) =
      Real.log ((1 + m * (1 - 1 / 4)) * (1 - m * (1 / 4)) ^ 3) := by
    obtain ⟨h1, h2⟩ := one_add_mul_one_sub_pos_and_one_sub_mul_pos hm hq
    rw [Real.log_mul h1.ne' (by positivity), Real.log_pow, binaryBetRate]
    push_cast
    ring
  have ha' : a ∈ Icc (-1) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hna : -a ∈ Icc (-1) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  obtain ⟨h1, h2⟩ := one_add_mul_one_sub_pos_and_one_sub_mul_pos hna hq
  have hlt := Real.log_lt_log (by positivity) (show
    (1 + -a * (1 - 1 / 4)) * (1 - -a * (1 / 4)) ^ 3 < (1 + a * (1 - 1 / 4)) * (1 - a * (1 / 4)) ^ 3
    by linarith [show (1 + a * (1 - 1 / 4)) * (1 - a * (1 / 4)) ^ 3 -
      (1 + -a * (1 - 1 / 4)) * (1 - -a * (1 / 4)) ^ 3 = a ^ 3 / 4 by ring, pow_pos ha.1 3])
  linarith [h ha', h hna]

/-! ### Charging both sides of `0` is necessary -/

/-- The mixture estimates **miss the mean `q`** of the sequences of zeros and ones: for some
`η > 0`, along every sequence of zeros and ones whose empirical mean tends to `q`, all the mixture
estimates are eventually at distance at least `η` of `q`. -/
private def MissesBinaryMean (π : Measure ℝ) (q : ℝ) : Prop :=
  ∃ η > 0, ∀ x : ℕ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → Tendsto (empiricalMean x) atTop (𝓝 q) →
    ∀ᶠ n in atTop, ∀ t, IsMixtureEstimate π x n t → η ≤ |t - q|

/-- The symmetry `x ↦ 1 - x`, `l ↦ -l`. -/
private lemma MissesBinaryMean.of_neg (h : MissesBinaryMean π.neg (1 - q)) :
    MissesBinaryMean π q := by
  obtain ⟨η, hη, h⟩ := h
  refine ⟨η, hη, fun x hx hxq ↦ ?_⟩
  have h1 : Tendsto (empiricalMean fun i ↦ 1 - x i) atTop (𝓝 (1 - q)) := by
    refine (tendsto_const_nhds.sub hxq).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simpa [sub_eq_add_neg] using (empiricalMean_affine x 1 (-1) hn).symm
  filter_upwards [h (fun i ↦ 1 - x i) (fun i ↦ by rcases hx i with h | h <;> simp [h]) h1]
    with n hn t ht
  simpa [abs_sub_comm] using hn (1 - t) (isMixtureEstimate_neg_one_sub_iff.2 ht)

/-- Suppose that the bets in `(0, c]` have a wealth of at least `exp (n * r')` against `θ₀`, that
the bets in `[-1, -a]` have a wealth of at most `exp (n * r)` against `θ₁ ≥ θ₀`, and that `π` does
not charge `(-a, 0)`. Then the wealth of the mixture decreases between `θ₀` and `θ₁` by at least a
positive multiple of `exp (n * r')`, minus a multiple of `exp (n * r)`. -/
private lemma mul_exp_sub_mul_exp_le_mixtureBetWealth_sub [IsFiniteMeasure π]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hπa : π (Ioo (-a) 0) = 0) (hn : n ≠ 0)
    (hx : ∀ i < n, x i ∈ Icc 0 1) (h₀ : θ₀ ∈ Icc 0 1) (h₁ : θ₁ ∈ Icc 0 1) (h : θ₀ ≤ θ₁) {r' : ℝ}
    (hr' : ∀ l ∈ Ioc 0 c, Real.exp (n * r') ≤ constBetWealth x n l θ₀)
    (hr : ∀ l ∈ Icc (-1) (-a), constBetWealth x n l θ₁ ≤ Real.exp (n * r)) :
    Real.exp (n * r') * ((θ₁ - θ₀) / 2 * ∫ l in Ioc 0 c, l ∂π) - Real.exp (n * r) * π.real univ ≤
      mixtureBetWealth π x n θ₀ - mixtureBetWealth π x n θ₁ := by
  set f : ℝ → ℝ := (Ioc 0 c).indicator fun l ↦ Real.exp (n * r') * ((θ₁ - θ₀) / 2) * l
  have hf : Integrable f π := ((continuous_const_mul _).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hint := integrable_constBetWealth hπ x n
  have hleft : ∫ l, (f l - Real.exp (n * r)) ∂π =
      Real.exp (n * r') * ((θ₁ - θ₀) / 2 * ∫ l in Ioc 0 c, l ∂π) -
        Real.exp (n * r) * π.real univ := by
    rw [integral_sub hf (integrable_const _), integral_indicator measurableSet_Ioc,
      integral_const_mul, integral_const, smul_eq_mul]
    ring
  rw [← hleft, mixtureBetWealth_def, mixtureBetWealth_def, ← integral_sub (hint θ₀) (hint θ₁)]
  refine integral_mono_ae (hf.sub (integrable_const _)) ((hint θ₀).sub (hint θ₁)) ?_
  filter_upwards [hπ, measure_eq_zero_iff_ae_notMem.1 hπa] with l hl hla
  have hW := constBetWealth_nonneg hx h₀ hl
  have hexp := Real.exp_pos (n * r)
  rcases lt_or_ge l 0 with hl0 | hl0
  · -- a negative bet
    have hfl : f l = 0 := indicator_of_notMem (fun h : l ∈ Ioc 0 c ↦ hl0.not_gt h.1) _
    linarith [hr l ⟨hl.1, not_lt.1 fun h ↦ hla ⟨h, hl0⟩⟩]
  · -- a nonnegative bet
    have hdecr := mul_constBetWealth_le_sub hx hn ⟨hl0, hl.2⟩ h₀ h₁ h
    have hd : 0 ≤ l * (θ₁ - θ₀) / 2 := by have := sub_nonneg.2 h; positivity
    have hfl : f l ≤ l * (θ₁ - θ₀) / 2 * constBetWealth x n l θ₀ :=
      indicator_apply_le' (fun hlc ↦ by linarith [mul_le_mul_of_nonneg_left (hr' l hlc) hd])
        fun _ ↦ mul_nonneg hd hW
    linarith

/-- Along a sequence of zeros and ones, if the growth rate of the bet `c ∈ (0, 1]` against `θ` is at
least `r ≤ 0` after `n` observations, the wealth of all the bets in `(0, c]` is at least
`exp (n * r)`. -/
private lemma exp_mul_le_constBetWealth (hx : ∀ i, x i = 0 ∨ x i = 1) (hc : c ∈ Ioc 0 1)
    (hθ : θ ∈ Ioo 0 1) (hr : r ≤ 0) (hrc : r ≤ binaryBetRate (empiricalMean x n) c θ)
    (hl : l ∈ Ioc 0 c) : Real.exp (n * r) ≤ constBetWealth x n l θ := by
  have hc' : c ∈ Icc (-1) 1 := ⟨by linarith [hc.1], hc.2⟩
  have h := min_constBetWealth_one_le (n := n) (fun i _ ↦ (one_add_mul_sub_mem_Icc
      (mem_Icc_zero_one_of_eq_or_eq (hx i)) (Ioo_subset_Icc_self hθ) hc').1)
    ⟨div_nonneg hl.1.le hc.1.le, (div_le_one hc.1).2 hl.2⟩
  rw [div_mul_cancel₀ _ hc.1.ne'] at h
  refine (le_min ?_ (Real.exp_le_one_iff.2
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr))).trans h
  rw [constBetWealth_eq_exp_mul_binaryBetRate hx n hc' hθ]
  gcongr

/-- Along a sequence of zeros and ones, if the growth rate of the bet `-a ∈ [-1, 0)` against `θ` is
less than `r ≤ 0` after `n ≠ 0` observations, the wealth of all the bets in `[-1, -a]` is at most
`exp (n * r)`. -/
private lemma constBetWealth_le_exp_mul (hx : ∀ i, x i = 0 ∨ x i = 1) (hn : n ≠ 0)
    (ha : a ∈ Ioc 0 1) (hθ : θ ∈ Ioo 0 1) (hr : r ≤ 0)
    (hra : binaryBetRate (empiricalMean x n) (-a) θ < r) (hl : l ∈ Icc (-1) (-a)) :
    constBetWealth x n l θ ≤ Real.exp (n * r) := by
  have hl0 : l < 0 := by linarith [hl.2, ha.1]
  have h := min_constBetWealth_one_le (n := n) (fun i _ ↦ (one_add_mul_sub_mem_Icc
      (mem_Icc_zero_one_of_eq_or_eq (hx i)) (Ioo_subset_Icc_self hθ) ⟨hl.1, by linarith⟩).1)
    ⟨div_nonneg_of_nonpos (by linarith [ha.1]) hl0.le, (div_le_one_of_neg hl0).2 hl.2⟩
  have hlt : constBetWealth x n (-a) θ < Real.exp (n * r) := by
    rw [constBetWealth_eq_exp_mul_binaryBetRate hx n ⟨by linarith [ha.2], by linarith [ha.1]⟩ hθ]
    gcongr
  rw [div_mul_cancel₀ _ hl0.ne] at h
  refine (min_le_iff.1 h).elim (·.trans hlt.le) fun h1 ↦ absurd (h1.trans_lt hlt) (not_lt.2 ?_)
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr)

/-- If against the mean `q`, for a proportion `q` of ones, the bet `c` has a larger growth rate than
the bet `-a`, then for some `r < r' ≤ 0` and some means `q < θ₀ < θ₁ < 1`, the growth rate of `-a`
is less than `r` against `θ₁`, and that of `c` is more than `r'` against `θ₀`. -/
private lemma exists_binaryBetRate_lt_and_lt (hq : q ∈ Ioo 0 1) (ha : a ∈ Ioc 0 1)
    (hc : c ∈ Ioc 0 1) (hac : binaryBetRate q (-a) q < binaryBetRate q c q) :
    ∃ r r' θ₀ θ₁, r < r' ∧ r' ≤ 0 ∧ q < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < 1 ∧
      binaryBetRate q (-a) θ₁ < r ∧ r' < binaryBetRate q c θ₀ := by
  have ha' : -a ∈ Icc (-1) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hc' : c ∈ Icc (-1) 1 := ⟨by linarith [hc.1], hc.2⟩
  obtain ⟨r, hr, hrc⟩ := exists_between hac
  obtain ⟨r', hrr', hr'⟩ := exists_between hrc
  have hcont {l : ℝ} (hl : l ∈ Icc (-1) 1) : ContinuousAt (fun θ ↦ binaryBetRate q l θ) q :=
    (continuousAt_binaryBetRate q hl hq).comp (f := fun θ ↦ (l, θ)) (by fun_prop)
  have hev : ∀ᶠ θ in 𝓝[>] q, binaryBetRate q (-a) θ < r ∧ r' < binaryBetRate q c θ :=
    nhdsWithin_le_nhds
      (((hcont ha').eventually_lt_const hr).and ((hcont hc').eventually_const_lt hr'))
  obtain ⟨θ₁, ⟨hθ₁, -⟩, hqθ₁, hθ₁1⟩ := (hev.and (Ioo_mem_nhdsGT hq.2)).exists
  obtain ⟨θ₀, ⟨-, hθ₀⟩, hqθ₀, hθ₀₁⟩ := (hev.and (Ioo_mem_nhdsGT hqθ₁)).exists
  exact ⟨r, r', θ₀, θ₁, hrr', hr'.le.trans (binaryBetRate_self_nonpos hc' hq), hqθ₀, hθ₀₁, hθ₁1,
    hθ₁, hθ₀⟩

/-- Suppose that the mixing measure charges `(0, c]` but not `(-a, 0)`, and that against the mean
`q`, for a proportion `q` of ones, the bet `c` has a larger growth rate than the bet `-a`. Then the
mixture estimates miss the mean `q`. -/
private lemma missesBinaryMean_of_binaryBetRate_lt [IsFiniteMeasure π]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hq : q ∈ Ioo 0 1) (ha : a ∈ Ioc 0 1) (hc : c ∈ Ioc 0 1)
    (hπa : π (Ioo (-a) 0) = 0) (hπc : 0 < π (Ioc 0 c))
    (hac : binaryBetRate q (-a) q < binaryBetRate q c q) : MissesBinaryMean π q := by
  obtain ⟨r, r', θ₀, θ₁, hrr', hr', hqθ₀, hθ₀₁, hθ₁1, hθ₁, hθ₀⟩ :=
    exists_binaryBetRate_lt_and_lt hq ha hc hac
  have h₀ : θ₀ ∈ Ioo 0 1 := ⟨hq.1.trans hqθ₀, hθ₀₁.trans hθ₁1⟩
  have h₁ : θ₁ ∈ Ioo 0 1 := ⟨h₀.1.trans hθ₀₁, hθ₁1⟩
  refine ⟨θ₀ - q, sub_pos.2 hqθ₀, fun x hx hxq ↦ ?_⟩
  have hx' (i : ℕ) : x i ∈ Icc 0 1 := mem_Icc_zero_one_of_eq_or_eq (hx i)
  have hrate (l θ : ℝ) : Tendsto (fun n ↦ binaryBetRate (empiricalMean x n) l θ) atTop
      (𝓝 (binaryBetRate q l θ)) := ((continuous_binaryBetRate_left l θ).tendsto q).comp hxq
  set K := (θ₁ - θ₀) / 2 * ∫ l in Ioc 0 c, l ∂π with hKdef
  have hK : 0 < K := mul_pos (half_pos (sub_pos.2 hθ₀₁)) (setIntegral_Ioc_zero_pos hπc)
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (n * (r' - r)) * K) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (sub_pos.2 hrr'))).atTop_mul_const hK
  filter_upwards [(hrate (-a) θ₁).eventually_lt_const hθ₁, (hrate c θ₀).eventually_const_lt hθ₀,
    hlim.eventually_gt_atTop (π.real univ), eventually_ne_atTop 0] with n hna hnc hnK hn t ht
  -- the wealth of the mixture is smaller against `θ₁` than against `θ₀`
  have hlt : mixtureBetWealth π x n θ₁ < mixtureBetWealth π x n θ₀ := by
    have h := mul_exp_sub_mul_exp_le_mixtureBetWealth_sub hπ hπa hn (fun i _ ↦ hx' i)
      (Ioo_subset_Icc_self h₀) (Ioo_subset_Icc_self h₁) hθ₀₁.le
      (fun l ↦ exp_mul_le_constBetWealth hx hc h₀ hr' hnc.le)
      (fun l ↦ constBetWealth_le_exp_mul hx hn ha h₁ (hrr'.le.trans hr') hna)
    have hexp : Real.exp (n * r') = Real.exp (n * r) * Real.exp (n * (r' - r)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp, mul_assoc, ← hKdef] at h
    linarith [mul_lt_mul_of_pos_left hnK (Real.exp_pos (n * r))]
  -- by convexity, its minimizers are larger than `θ₀`
  have ht₀ : θ₀ < t := not_le.1 fun htθ ↦
    (convexOn_mixtureBetWealth hπ fun i _ ↦ hx' i).quasiconvexOn.notMem_uIcc_of_apply_lt
      (Ioo_subset_Icc_self h₁) ht.mem_Icc hlt
      ((ht.mixtureBetWealth_le (Ioo_subset_Icc_self h₁)).trans_lt hlt) (mem_uIcc_of_ge htθ hθ₀₁.le)
  exact (by linarith : θ₀ - q ≤ t - q).trans (le_abs_self _)

/-- Suppose that the bet `c` has a larger growth rate than the bet `-a` against the mean `1 / 4`,
for a proportion `1 / 4` of ones. If the mixing measure charges `(0, c]` but not `(-a, 0)`, or if it
charges `[-c, 0)` but not `(0, a)`, then the mixture estimates miss the mean `1 / 4` or the mean
`3 / 4`. -/
private lemma exists_missesBinaryMean_of_binaryBetRate_lt [IsFiniteMeasure π]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (ha : a ∈ Ioc 0 1) (hc : c ∈ Ioc 0 1)
    (hac : binaryBetRate (1 / 4) (-a) (1 / 4) < binaryBetRate (1 / 4) c (1 / 4))
    (h : π (Ioo (-a) 0) = 0 ∧ 0 < π (Ioc 0 c) ∨ π (Ioo 0 a) = 0 ∧ 0 < π (Ico (-c) 0)) :
    ∃ q ∈ Ioo 0 1, MissesBinaryMean π q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hq : (1 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    exact ⟨1 / 4, hq, missesBinaryMean_of_binaryBetRate_lt hπ hq ha hc h1 h2 hac⟩
  · refine ⟨3 / 4, by constructor <;> norm_num, .of_neg ?_⟩
    norm_num only
    exact missesBinaryMean_of_binaryBetRate_lt (ae_neg_mem_Icc hπ) (by constructor <;> norm_num) ha
      hc (by simpa [Measure.neg_apply] using h1) (by simpa [Measure.neg_apply] using h2) hac

/-- For a measure `π` carried by `[-1, 1]` that is not carried by `{0}`, there is a smallest
absolute value `r ∈ [0, 1]` of the nonzero points that `π` charges: `π` does not charge the points
`l ≠ 0` with `|l| < r`, and it charges those with `|l| < d`, for every `d > r`. -/
private lemma exists_measure_abs_lt_eq_zero_and_pos (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1)
    (hπ0 : π {0}ᶜ ≠ 0) :
    ∃ r ∈ Icc (0 : ℝ) 1, (∀ᵐ l ∂π, l ≠ 0 → r ≤ |l|) ∧ ∀ d > r, 0 < π {l | l ≠ 0 ∧ |l| < d} := by
  set ν := π.restrict {0}ᶜ
  have : NeZero ν := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hν {p : ℝ → Prop} : (∀ᵐ l ∂ν, p l) ↔ ∀ᵐ l ∂π, l ≠ 0 → p l := by
    rw [ae_restrict_iff' (measurableSet_singleton 0).compl]
    simp only [mem_compl_iff, mem_singleton_iff, ne_eq]
  have h1 : ∀ᵐ l ∂ν, |l| ≤ 1 := hν.2 (hπ.mono fun l hl _ ↦ abs_le.2 hl)
  have hbdd : IsBoundedUnder (· ≥ ·) (ae ν) fun l : ℝ ↦ |l| :=
    isBoundedUnder_of ⟨0, fun l ↦ abs_nonneg l⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae ν) fun l : ℝ ↦ |l| :=
    (isBoundedUnder_of_eventually_le h1).isCoboundedUnder_ge
  refine ⟨essInf (fun l ↦ |l|) ν, ⟨?_, ?_⟩, hν.1 (ae_essInf_le hbdd), fun d hd ↦ ?_⟩
  · exact le_essInf_of_ae_le 0 (.of_forall fun l ↦ abs_nonneg l) hcobdd
  · obtain ⟨l, hl, hl'⟩ := ((ae_essInf_le hbdd).and h1).exists
    exact hl.trans hl'
  · refine pos_iff_ne_zero.2 fun h ↦ hd.not_ge (le_essInf_of_ae_le d (hν.2 ?_) hcobdd)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with l hl hl0
    exact not_lt.1 fun hld ↦ hl ⟨hl0, hld⟩

/-- **If the mixing measure does not charge both sides of `0`, the mixture estimates are not
consistent** [EVR26, Note 65, one direction of Theorem 3.1]. Let `π` be a finite mixing measure
carried by `[-1, 1]` that does not charge both sides of `0`, and that is not carried by `{0}`. Then
for some `q ∈ (0, 1)` and `η > 0`, along every sequence of zeros and ones whose empirical mean tends
to `q`, for all large `n`, all the mixture estimates are at distance at least `η` of `q`. -/
theorem exists_eventually_le_abs_sub_of_not_chargesBothSidesOfZero [IsFiniteMeasure π]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hπ0 : π {0}ᶜ ≠ 0) (hC : ¬ ChargesBothSidesOfZero π) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∃ η > 0, ∀ x : ℕ → ℝ, (∀ i, x i = 0 ∨ x i = 1) →
      Tendsto (empiricalMean x) atTop (𝓝 q) →
        ∀ᶠ n in atTop, ∀ t, IsMixtureEstimate π x n t → η ≤ |t - q| := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr, hpos⟩ := exists_measure_abs_lt_eq_zero_and_pos hπ hπ0
  -- `π` charges one of the two sides of `0`
  have hside {d c : ℝ} (hd : r < d) (hdc : ∀ᵐ l ∂π, |l| < d → |l| ≤ c) :
      0 < π (Ioc 0 c) ∨ 0 < π (Ico (-c) 0) := by
    by_contra! h
    refine (hpos d hd).ne' (measure_mono_null_ae ?_ (measure_union_null (nonpos_iff_eq_zero.1 h.1)
      (nonpos_iff_eq_zero.1 h.2)))
    filter_upwards [hdc] with l hlc hl
    have := abs_le.1 (hlc hl.2)
    exact (lt_or_gt_of_ne hl.1).elim (fun h ↦ .inr ⟨this.1, h⟩) fun h ↦ .inl ⟨h, this.2⟩
  rcases hr0.eq_or_lt with rfl | hr0
  · -- `π` charges every neighborhood of `0`, but not both sides
    obtain ⟨ε, hε, h⟩ : ∃ ε > 0, π (Ioo 0 ε) = 0 ∨ π (Ioo (-ε) 0) = 0 := by
      simpa [chargesBothSidesOfZero_iff, imp_iff_not_or, pos_iff_ne_zero] using hC
    set a := min (ε / 2) 1
    have ha : a ∈ Ioc 0 1 := ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩
    have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine exists_missesBinaryMean_of_binaryBetRate_lt hπ ha ha (binaryBetRate_neg_lt ha) ?_
    have hside' := hside ha.1 (.of_forall fun _ ↦ le_of_lt)
    rcases h with h | h
    · refine .inr ⟨measure_mono_null (Ioo_subset_Ioo_right haε.le) h, hside'.resolve_left ?_⟩
      exact fun h' ↦ h'.ne' (measure_mono_null (Ioc_subset_Ioo_right haε) h)
    · refine .inl ⟨measure_mono_null (Ioo_subset_Ioo_left (neg_le_neg haε.le)) h,
        hside'.resolve_right ?_⟩
      exact fun h' ↦ h'.ne' (measure_mono_null (Ico_subset_Ioo_left (neg_lt_neg haε)) h)
  · -- the two sides are not charged up to `r`, and one of them is charged up to any `c > r`
    have hcont : ContinuousAt (fun c ↦ binaryBetRate (1 / 4) c (1 / 4)) r :=
      (continuousAt_binaryBetRate (1 / 4) (θ := 1 / 4) ⟨by linarith, hr1⟩ (by
        constructor <;> norm_num)).comp (f := fun c ↦ (c, 1 / 4)) (by fun_prop)
    obtain ⟨d, hrd, hd⟩ := exists_Ico_subset_of_mem_nhds
      (hcont.eventually_const_lt (binaryBetRate_neg_lt ⟨hr0, hr1⟩)) ⟨r + 1, by linarith⟩
    obtain ⟨d', hrd', hd'⟩ := exists_between hrd
    have hc : r ≤ min d' 1 := le_min hrd'.le hr1
    refine exists_missesBinaryMean_of_binaryBetRate_lt hπ ⟨hr0, hr1⟩
      ⟨hr0.trans_le hc, min_le_right _ _⟩ (hd ⟨hc, (min_le_left _ _).trans_lt hd'⟩) ?_
    refine (hside hrd' ?_).imp (⟨?_, ·⟩) (⟨?_, ·⟩)
    · filter_upwards [hπ] with l hl hld using le_min hld.le (abs_le.2 hl)
    · refine measure_eq_zero_iff_ae_notMem.2 (hr.mono fun l hl hl' ↦ ?_)
      linarith [hl hl'.2.ne, abs_of_neg hl'.2, hl'.1]
    · refine measure_eq_zero_iff_ae_notMem.2 (hr.mono fun l hl hl' ↦ ?_)
      linarith [hl hl'.1.ne', abs_of_pos hl'.1, hl'.2]

/-! ### The equivalence -/

/-- If a finite mixing measure carried by `[-1, 1]` does not charge both sides of `0`, then for some
`p ∈ (0, 1)`, some measurable mixture estimates stay away from `p` along every sequence of zeros and
ones whose empirical mean tends to `p`. -/
private lemma exists_measurable_isMixtureEstimate_and_le_abs_sub [IsFiniteMeasure π]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hC : ¬ ChargesBothSidesOfZero π) :
    ∃ p ∈ Ioo (0 : unitInterval) 1, ∃ η > 0, ∃ T : (n : ℕ) → (Fin n → ℝ) → ℝ,
      (∀ n, Measurable (T n)) ∧ (∀ n (x : ℕ → ℝ), IsMixtureEstimate π x n (T n fun i ↦ x i)) ∧
      ∀ x : ℕ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → Tendsto (empiricalMean x) atTop (𝓝 (p : ℝ)) →
        ∀ᶠ n in atTop, η ≤ |T n (fun i ↦ x i) - p| := by
  by_cases hπ0 : π {0}ᶜ = 0
  · -- every point of `[0, 1]` is an estimate: `0` stays away from `1 / 2`
    refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨Subtype.coe_lt_coe.1 (by norm_num),
      Subtype.coe_lt_coe.1 (by norm_num)⟩, 1 / 2, by norm_num, fun _ _ ↦ 0,
      fun _ ↦ measurable_const, fun n x ↦ isMixtureEstimate_of_measure_compl_zero hπ0 x n (by simp),
      fun x _ _ ↦ .of_forall fun n ↦ ?_⟩
    norm_num [abs_of_pos]
  · obtain ⟨q, hq, η, hη, hmiss⟩ :=
      exists_eventually_le_abs_sub_of_not_chargesBothSidesOfZero hπ hπ0 hC
    obtain ⟨T, hTm, hT⟩ := exists_measurable_isMixtureEstimate hπ
    exact ⟨⟨q, hq.1.le, hq.2.le⟩, ⟨Subtype.coe_lt_coe.1 hq.1, Subtype.coe_lt_coe.1 hq.2⟩, η, hη, T,
      hTm, hT, fun x hx hxq ↦ (hmiss x hx hxq).mono fun n hn ↦ hn _ (hT n x)⟩

/-- **Consistency of the mixture estimates of a mean** [EVR26, Note 65, Theorem 3.1]. For a finite
mixing measure `π` carried by `[-1, 1]`, the following are equivalent.

1. The measure `π` charges `(0, ε)` and `(-ε, 0)` for every `ε > 0`.
2. The mixture estimates are close to the empirical mean, uniformly over the sequences in `[0, 1]`:
   for every `ε > 0`, for all large `n`, from any `n` observations in `[0, 1]`, all the mixture
   estimates are at distance at most `ε` of the empirical mean.
3. For every probability measure `μ` carried by `[0, 1]` and independent observations of law `μ`,
   almost surely, every sequence of mixture estimates converges to the mean of `μ`.
4. For every `p ∈ (0, 1)` and independent observations with the Bernoulli law of mean `p`, every
   sequence of estimators `T n` which are measurable functions of the first `n` observations, and
   which are mixture estimates for observations in `[0, 1]`, converges to `p` in probability.

In 3, `ChargesBothSidesOfZero.ae_tendsto_of_isMixtureEstimate` gives the same conclusion for
pairwise independent observations with the same law. Estimators `T n` as in 4 exist
(`exists_measurable_isMixtureEstimate`). -/
theorem chargesBothSidesOfZero_tfae [IsFiniteMeasure π] (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) :
    [ChargesBothSidesOfZero π,
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Icc 0 1) →
        ∀ t, IsMixtureEstimate π x n t → |t - empiricalMean x n| ≤ ε,
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ y ∂μ, y ∈ Icc 0 1) →
        ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ μ, ∀ t : ℕ → ℝ,
          (∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) → Tendsto t atTop (𝓝 (∫ y, y ∂μ)),
      ∀ p ∈ Ioo (0 : unitInterval) 1, ∀ T : (n : ℕ) → (Fin n → ℝ) → ℝ, (∀ n, Measurable (T n)) →
        (∀ n (x : ℕ → ℝ), (∀ i < n, x i ∈ Icc 0 1) → IsMixtureEstimate π x n (T n fun i ↦ x i)) →
          TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) 0 p)
            (fun n x ↦ T n fun i ↦ x i) atTop fun _ ↦ (p : ℝ)].TFAE := by
  tfae_have 1 → 2 := fun hC ε hε ↦ hC.eventually_forall_abs_sub_empiricalMean_le hπ hε
  tfae_have 2 → 3 := fun h μ _ hμ ↦ by
    filter_upwards [Measure.ae_forall_apply_infinitePi (fun _ : ℕ ↦ μ) fun _ ↦ hμ,
      ae_tendsto_empiricalMean_infinitePi (.of_mem_Icc 0 1 aemeasurable_id hμ)] with x hx hx' t ht
    exact tendsto_of_eventually_forall_abs_sub_empiricalMean_le h hx hx' ht
  tfae_have 3 → 4 := fun h p _ T hT hT' ↦ by
    have hμ : ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 p, y ∈ Icc (0 : ℝ) 1 :=
      (LMLExplore.ae_eq_or_eq_bernoulliMeasure 1 0 p).mono fun y hy ↦
        mem_Icc_zero_one_of_eq_or_eq hy.symm
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hT n).comp (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [h _ hμ, Measure.ae_forall_apply_infinitePi _ fun _ : ℕ ↦ hμ] with x hx hx'
    simpa [integral_bernoulliMeasure] using
      hx (fun n ↦ T n fun i ↦ x i) (.of_forall fun n ↦ hT' n x fun i _ ↦ hx' i)
  tfae_have 4 → 1 := fun h ↦ by
    by_contra hC
    obtain ⟨p, hp, η, hη, T, hTm, hT, hmiss⟩ :=
      exists_measurable_isMixtureEstimate_and_le_abs_sub hπ hC
    -- almost surely, the observations are zeros and ones, and their empirical mean tends to `p`
    have hbin := Measure.ae_forall_apply_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) 0 p)
      fun _ ↦ LMLExplore.ae_eq_or_eq_bernoulliMeasure 1 0 p
    have hmean := ae_tendsto_empiricalMean_infinitePi (f := fun y ↦ y)
      (integrable_bernoulliMeasure (1 : ℝ) 0 p _)
    simp only [integral_bernoulliMeasure, smul_eq_mul, mul_one, mul_zero, add_zero] at hmean
    obtain ⟨ns, hns, hlim⟩ := (h p hp T hTm fun n x _ ↦ hT n x).exists_seq_tendsto_ae
    obtain ⟨x, hx, hx0, hxp⟩ := (hlim.and (hbin.and hmean)).exists
    obtain ⟨i, hi, hi'⟩ := ((hns.tendsto_atTop.eventually (hmiss x (fun i ↦ (hx0 i).symm) hxp)).and
      (Metric.tendsto_nhds.1 hx η hη)).exists
    rw [Real.dist_eq] at hi'
    exact hi.not_gt hi'
  tfae_finish

end ProbabilityTheory
