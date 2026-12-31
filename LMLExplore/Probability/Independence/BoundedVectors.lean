/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LMLExplore.Probability.Independence.Basic
import LMLExplore.Probability.Independence.SmallBall
import LMLExplore.Probability.Moments.Variance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Order.Group.Lattice
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.Probability.McDiarmid.Independent
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Sums of bounded independent random vectors

Let `X i`, `i ∈ s`, be independent random vectors, each in a ball of radius `b i`, and let `S` be
their sum. This file has bounds on the size of `S`, on its components, and on their ratio, with
explicit constants that do not depend on the dimension.

* The norm of `S` exceeds its mean by at least `t ≥ 0` with probability at most
  `exp (- t ^ 2 / (2 ∑ b i ^ 2))`, by McDiarmid's inequality, in every separable normed group. If
  the vectors are centered and bounded by `b i` and the space is a Hilbert space, the mean is at
  most `√(∑ b i ^ 2)`, so that `‖S‖ ≥ √(∑ b i ^ 2) + t` has probability at most
  `exp (- t ^ 2 / (2 ∑ b i ^ 2))`. This is Hoeffding's inequality for the norm.
* In an inner product space, the component of `S` in a direction `V` that is random, but independent
  of the vectors, is not concentrated: if the balls have radius `b` and `‖V‖ ≤ 1`, it is in any
  given interval of half-length `a ≥ 0` with probability at most `6 (a + b) / √v`, if its variance
  is at least `v > 0` for almost every value of `V`. The interval can be random too. For a random
  walk, this is a bound for the increment after a time `m` in a direction that depends on the first
  `m` steps.
* For `n ≥ 3` centered vectors bounded by `b`, a component `Y` of `S` in a direction of norm at most
  `1` with a variance at least `n σ ^ 2`, `σ > 0`, and `c > 0`, the mean of `exp (- c Y ^ 2 / ‖S‖)`
  is at most `C n ^ (-1/4) (log n) ^ (3/4)`, where `C` depends only on `b`, `c` and `σ`: the norm of
  `S` is at most of order `√(n log n)`, so that this is about the probability that `|Y|` is at most
  of order `n ^ (1/4)`, up to logarithms.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_le_norm_sum_sub_integral_le`: an upper tail bound for
  `‖S‖` around its mean, for independent vectors in balls.
* `ProbabilityTheory.integral_norm_sum_le_sqrt`: the mean of `‖S‖` is at most `√(∑ E ‖X i‖ ^ 2)`,
  for pairwise independent, centered and square-integrable vectors of a Hilbert space.
* `ProbabilityTheory.iIndepFun.measureReal_sqrt_add_le_norm_sum_le`: Hoeffding's inequality for the
  norm, for independent, centered and bounded vectors of a separable Hilbert space.
* `ProbabilityTheory.IndepFun.measureReal_abs_inner_sum_sub_le_le`: the small-ball inequality in a
  random direction, independent of the vectors.
* `ProbabilityTheory.iIndepFun.integral_exp_neg_mul_sq_inner_div_norm_sum_le`: the exponential
  moment of `Y ^ 2 / ‖S‖`.

## Implementation notes

The theorems on the components and on the exponential moment are adapted from
`EValuesResearch/Results/Atlas/PlanarWalk.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, where the vectors are identically distributed in the plane and the bounds on the norm
come from Hoeffding's inequality for each coordinate.
-/

public section

open MeasureTheory Real Set
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E} {s : Finset ι}

/-! ### The norm of the sum -/

/-- **An upper tail bound for the norm of a sum of independent bounded vectors.** Let the random
vectors `X i`, `i ∈ s`, of a separable normed group be independent, with `‖X i - c i‖ ≤ b i` almost
surely (`c = 0` for vectors bounded by `b i`). Then the norm of their sum exceeds its mean by at
least `t ≥ 0` with probability at most `exp (- t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2))`. The vectors need
not be centered. -/
theorem iIndepFun.measureReal_le_norm_sum_sub_integral_le [SecondCountableTopology E]
    (hX : iIndepFun (s.restrict X) P) (hXm : ∀ i ∈ s, AEMeasurable (X i) P) {b : ι → ℝ}
    {c : ι → E} (hXb : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω - c i‖ ≤ b i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖ - ∫ ω', ‖∑ i ∈ s, X i ω'‖ ∂P} ≤
      exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)) := by
  have := hX.isProbabilityMeasure
  have hb (i : s) : 0 ≤ b i :=
    TauCeti.nonneg_of_ae_abs_le ((hXb i i.property).mono fun _ h ↦ (abs_norm _).trans_le h)
  -- the norm of the sum of the vectors, set to `c i` out of the balls, has bounded differences
  let B (i : s) : Set E := Metric.closedBall 0 (b i)
  let f (x : s → E) : ℝ := ‖∑ i : s, (c i + (B i).indicator id (x i - c i))‖
  have hB (i : s) (y : E) : ‖(B i).indicator id y‖ ≤ b i := by
    by_cases hy : y ∈ B i
    · simpa [hy] using mem_closedBall_zero_iff.1 hy
    · simpa [hy] using hb i
  have hf : Measurable f := by
    have hBm (i : s) : Measurable ((B i).indicator (id : E → E)) :=
      measurable_id.indicator Metric.isClosed_closedBall.measurableSet
    fun_prop
  have hbd (i : s) (x x' : s → E) (h : ∀ l, l ≠ i → x l = x' l) :
      |f x - f x'| ≤ (2 * (b i).toNNReal : ℝ≥0) := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj ↦ by rw [h j hj, sub_self])
      (by simp), add_sub_add_left_eq_sub, NNReal.coe_mul, Real.coe_toNNReal _ (hb i)]
    exact (norm_sub_le _ _).trans ((add_le_add (hB i _) (hB i _)).trans_eq (by push_cast; ring))
  have hfX : ∀ᵐ ω ∂P, f (fun i ↦ s.restrict X i ω) = ‖∑ i ∈ s, X i ω‖ := by
    filter_upwards [(Finset.eventually_all s).2 hXb] with ω hω
    simp only [f, ← Finset.sum_coe_sort s fun i ↦ X i ω]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : X i ω - c i ∈ B i := mem_closedBall_zero_iff.2 (hω i i.property)
    simp [hi]
  have hsum : ∑ i : s, ((2 * (b i).toNNReal : ℝ≥0) : ℝ) ^ 2 = 4 * ∑ i ∈ s, b i ^ 2 := by
    rw [← Finset.sum_coe_sort s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hb i)]
    push_cast
    ring
  have h := hX.measureReal_sub_integral_ge_le_of_bounded_differences
    (fun i ↦ hXm i i.property) f hf _ hbd ht
  rw [integral_congr_ae hfX, hsum] at h
  have hae : {ω | t ≤ ‖∑ i ∈ s, X i ω‖ - ∫ ω', ‖∑ i ∈ s, X i ω'‖ ∂P} =ᵐ[P]
      {ω | t ≤ f (fun i ↦ s.restrict X i ω) - ∫ ω', ‖∑ i ∈ s, X i ω'‖ ∂P} :=
    Filter.eventuallyEqSet_iff.2 (hfX.mono fun ω hω ↦ by rw [mem_ofPred_eq, mem_ofPred_eq, hω])
  refine (measureReal_congr hae).trans_le (h.trans_eq ?_)
  congr 1
  ring

variable [InnerProductSpace ℝ E]

/-- **The mean norm of a sum of independent centered vectors.** If the random vectors `X i`,
`i ∈ s`, of a Hilbert space are pairwise independent, centered and square-integrable, then the mean
of the norm of their sum is at most `√(∑ i ∈ s, E ‖X i‖ ^ 2)`. -/
theorem integral_norm_sum_le_sqrt [CompleteSpace E] [IsProbabilityMeasure P]
    (hX : ∀ i ∈ s, MemLp (X i) 2 P) (hmean : ∀ i ∈ s, P[X i] = 0)
    (hindep : (s : Set ι).Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ∂P ≤ √(∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) := by
  rw [← TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hX hmean hindep]
  have hS : MemLp (fun ω ↦ ‖∑ i ∈ s, X i ω‖) 2 P := (memLp_finsetSum s hX).norm
  exact le_sqrt_of_sq_le (sq_integral_le_integral_sq hS)

/-- If the random vectors `X i`, `i ∈ s`, of a separable Hilbert space are independent and centered,
with `‖X i‖ ≤ b i` almost surely, then the mean of the norm of their sum is at most
`√(∑ i ∈ s, b i ^ 2)`. -/
lemma iIndepFun.integral_norm_sum_le_sqrt_of_ae_norm_le [CompleteSpace E]
    [SecondCountableTopology E] (hX : iIndepFun (s.restrict X) P)
    (hXm : ∀ i ∈ s, AEMeasurable (X i) P) {b : ι → ℝ} (hXb : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b i)
    (hmean : ∀ i ∈ s, P[X i] = 0) : ∫ ω, ‖∑ i ∈ s, X i ω‖ ∂P ≤ √(∑ i ∈ s, b i ^ 2) := by
  have := hX.isProbabilityMeasure
  have hLp (i) (hi : i ∈ s) : MemLp (X i) 2 P :=
    .of_bound (hXm i hi).aestronglyMeasurable (b i) (hXb i hi)
  refine (integral_norm_sum_le_sqrt hLp hmean fun i hi j hj hij ↦
    hX.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (by simpa using hij)).trans
    (sqrt_le_sqrt (Finset.sum_le_sum fun i hi ↦ ?_))
  refine (integral_mono_ae (hLp i hi).integrable_norm_pow' (integrable_const (b i ^ 2)) ?_).trans
    (by simp)
  filter_upwards [hXb i hi] with ω hω
  simpa using pow_le_pow_left₀ (norm_nonneg _) hω 2

/-- **Hoeffding's inequality for the norm** of a sum of independent vectors. If the random vectors
`X i`, `i ∈ s`, of a separable Hilbert space are independent and centered, with `‖X i‖ ≤ b i` almost
surely, then for every `t ≥ 0` the norm of their sum is at least `√(∑ i ∈ s, b i ^ 2) + t` with
probability at most `exp (- t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2))`. -/
theorem iIndepFun.measureReal_sqrt_add_le_norm_sum_le [CompleteSpace E] [SecondCountableTopology E]
    (hX : iIndepFun (s.restrict X) P) (hXm : ∀ i ∈ s, AEMeasurable (X i) P) {b : ι → ℝ}
    (hXb : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b i) (hmean : ∀ i ∈ s, P[X i] = 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(∑ i ∈ s, b i ^ 2) + t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)) := by
  have := hX.isProbabilityMeasure
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hX.measureReal_le_norm_sum_sub_integral_le (c := 0) hXm (by simpa using hXb) ht)
  have h := hX.integral_norm_sum_le_sqrt_of_ae_norm_le hXm hXb hmean
  exact le_sub_iff_add_le'.2 ((add_le_add_left h t).trans hω)

/-! ### The component in a random direction -/

/-- **A small-ball inequality in a random direction.** Let the random vectors `X i`, `i ∈ s`, of a
separable inner product space be independent, with `‖X i - c i‖ ≤ b` almost surely (`c = 0` for
vectors bounded by `b`). Let `V` be a random vector of norm at most `1` and `ξ` a random variable,
such that `(V, ξ)` is independent of the vectors `X i`. If for almost every value of `V`, the
variances of the components `⟪V, X i⟫` for the law of `X i` sum to at least `v > 0`, then for every
`a ≥ 0`, the component `⟪V, ∑ i ∈ s, X i⟫` is at distance at most `a` of `ξ` with probability at
most `6 * (a + b) / √v`. -/
theorem IndepFun.measureReal_abs_inner_sum_sub_le_le [SecondCountableTopology E] {V : Ω → E}
    {ξ : Ω → ℝ} (hVX : (fun ω ↦ (V ω, ξ ω)) ⟂ᵢ[P] fun ω ↦ s.restrict fun i ↦ X i ω)
    (hX : iIndepFun (s.restrict X) P) (hXm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hV : AEMeasurable V P) (hξ : AEMeasurable ξ P) {b v : ℝ} {c : ι → E}
    (hXb : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω - c i‖ ≤ b) (hV1 : ∀ᵐ ω ∂P, ‖V ω‖ ≤ 1) (hv : 0 < v)
    (hvar : ∀ᵐ ω ∂P, v ≤ ∑ i ∈ s, Var[fun ω' ↦ ⟪V ω, X i ω'⟫; P]) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | |⟪V ω, ∑ i ∈ s, X i ω⟫ - ξ ω| ≤ a} ≤ 6 * (a + b) / √v := by
  have := hX.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := by
    obtain ⟨ω, hω⟩ := hvar.exists
    by_contra! hs
    exact (hv.trans_le (hω.trans_eq (by simp [hs]))).false
  have hb : 0 ≤ b :=
    TauCeti.nonneg_of_ae_abs_le ((hXb i₀ hi₀).mono fun _ h ↦ (abs_norm _).trans_le h)
  -- the event is `(X, (V, ξ)) ∈ A`
  let A : Set ((s → E) × (E × ℝ)) := {p | |⟪p.2.1, ∑ i, p.1 i⟫ - p.2.2| ≤ a}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hset (e : E) (x : ℝ) (ω : Ω) : (s.restrict fun i ↦ X i ω, e, x) ∈ A ↔
      |∑ i ∈ s, ⟪e, X i ω⟫ - x| ≤ a := by
    simp only [A, mem_ofPred_eq, Finset.restrict_def, inner_sum,
      Finset.sum_coe_sort s fun i ↦ ⟪e, X i ω⟫]
  simp_rw [inner_sum, ← hset]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [hVX.symm.measure_prodMk_mem_eq_lintegral
    (AEMeasurable.of_eval fun i ↦ hXm i i.property) (hV.prodMk hξ) hA]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (6 * (a + b) / √v)) ?_).trans (by simp)
  -- the small-ball inequality for a fixed direction
  filter_upwards [hV1, hvar] with ω hω hωv
  simp_rw [hset]
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hind : iIndepFun (s.restrict fun i ω' ↦ ⟪V ω, X i ω'⟫) P :=
    hX.comp (fun _ y ↦ ⟪V ω, y⟫) fun _ ↦ by fun_prop
  have h := hind.measureReal_abs_sum_sub_le_le (c := fun i ↦ ⟪V ω, c i⟫) (b := b)
    (fun i hi ↦ (hXm i hi).const_inner) (fun i hi ↦ ?_) (hv.trans_le hωv) ha (ξ ω)
  · exact h.trans (by gcongr)
  · filter_upwards [hXb i hi] with ω' hω'
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hω hω' (norm_nonneg _) zero_le_one).trans_eq (one_mul b))

/-! ### An exponential moment -/

/-- For a random vector `S` and a vector `e`, the mean of `exp (- c ⟪e, S⟫ ^ 2 / ‖S‖)` is at most
the sum of the probabilities of `r ≤ ‖S‖` and of `|⟪e, S⟫| ≤ a` and of `exp (- c a ^ 2 / r)`, for
all `r`, all `a ≥ 0` and all `c ≥ 0`. -/
lemma integral_exp_neg_mul_sq_inner_div_norm_le_add [IsProbabilityMeasure P] {S : Ω → E}
    (hS : AEMeasurable S P) (e : E) {a r c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∫ ω, exp (-(c * ⟪e, S ω⟫ ^ 2 / ‖S ω‖)) ∂P ≤
      P.real {ω | r ≤ ‖S ω‖} + P.real {ω | |⟪e, S ω⟫| ≤ a} + exp (-(c * a ^ 2 / r)) := by
  set A : Set Ω := {ω | r ≤ ‖S ω‖}
  set B : Set Ω := {ω | |⟪e, S ω⟫| ≤ a}
  have hA : NullMeasurableSet A P := nullMeasurableSet_le aemeasurable_const hS.norm
  have hSe : AEMeasurable (fun ω ↦ ⟪e, S ω⟫) P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable hS
  have hB : NullMeasurableSet B P := nullMeasurableSet_le hSe.abs aemeasurable_const
  have hle (ω : Ω) : exp (-(c * ⟪e, S ω⟫ ^ 2 / ‖S ω‖)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  -- the pointwise bound
  have hpt (ω : Ω) : exp (-(c * ⟪e, S ω⟫ ^ 2 / ‖S ω‖)) ≤
      A.indicator 1 ω + B.indicator 1 ω + exp (-(c * a ^ 2 / r)) := by
    have hAnn : 0 ≤ A.indicator (1 : Ω → ℝ) ω := indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hBnn : 0 ≤ B.indicator (1 : Ω → ℝ) ω := indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hexp := exp_pos (-(c * a ^ 2 / r))
    by_cases hωA : ω ∈ A
    · rw [indicator_of_mem hωA, Pi.one_apply]
      linarith [hle ω]
    by_cases hωB : ω ∈ B
    · rw [indicator_of_mem hωB, Pi.one_apply]
      linarith [hle ω]
    have h1 : ‖S ω‖ < r := not_le.1 hωA
    have h2 : a < |⟪e, S ω⟫| := not_le.1 hωB
    have h3 : 0 < ‖S ω‖ := norm_pos_iff.2 fun h0 ↦ by
      rw [h0, inner_zero_right, abs_zero] at h2
      exact h2.not_ge ha
    refine le_add_of_nonneg_of_le (by positivity) (exp_le_exp.2 (neg_le_neg ?_))
    rw [← sq_abs ⟪e, S ω⟫]
    gcongr
  have hint : Integrable (fun ω ↦ exp (-(c * ⟪e, S ω⟫ ^ 2 / ‖S ω‖))) P := by
    refine .of_bound (measurable_exp.comp_aemeasurable
      (((hSe.pow_const 2).const_mul c).div hS.norm).neg).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le]
    exact hle ω
  have hiA : Integrable (A.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator₀ hA
  have hiB : Integrable (B.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator₀ hB
  refine (integral_mono hint ((hiA.add hiB).add (integrable_const _)) hpt).trans_eq ?_
  have e1 := integral_add (hiA.add hiB) (integrable_const (exp (-(c * a ^ 2 / r))))
  have e2 := integral_add hiA hiB
  simp only [Pi.add_apply] at e1 e2 ⊢
  rw [e1, e2]
  simp [integral_indicator₀ hA, integral_indicator₀ hB]

/-- The square of `n ^ (1/4) * (log n) ^ (3/4)` is `√(n * log n) * log n`. -/
private lemma rpow_mul_log_rpow_sq {N : ℝ} (hN : 1 < N) :
    (N ^ (1 / 4 : ℝ) * log N ^ (3 / 4 : ℝ)) ^ 2 = √(N * log N) * log N := by
  have hN0 : 0 < N := by positivity
  have hL0 : 0 < log N := log_pos hN
  rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hN0.le, ← rpow_mul hL0.le,
    sqrt_mul hN0.le, sqrt_eq_rpow, sqrt_eq_rpow, mul_assoc]
  congr 1
  · norm_num
  · nth_rw 3 [← rpow_one (log N)]
    rw [← rpow_add hL0]
    norm_num

/-- The last term of `integral_exp_neg_mul_sq_inner_div_norm_le_add`, for `r` of order
`√(n * log n)` and `a` of order `n ^ (1/4) * (log n) ^ (3/4)`. -/
private lemma exp_neg_mul_sq_div_le_rpow {N b c r : ℝ} (hN : 1 < N) (hb : 0 ≤ b) (hc : 0 < c)
    (hr : 0 < r) (hr2 : r ≤ 2 * b * √(N * log N)) :
    exp (-(c * (√(b / (2 * c)) * (N ^ (1 / 4 : ℝ) * log N ^ (3 / 4 : ℝ))) ^ 2 / r)) ≤
      N ^ (-(1 / 4) : ℝ) := by
  have hL0 : 0 < log N := log_pos hN
  have h1 : c * (√(b / (2 * c)) * (N ^ (1 / 4 : ℝ) * log N ^ (3 / 4 : ℝ))) ^ 2 =
      b / 2 * (√(N * log N) * log N) := by
    rw [mul_pow, rpow_mul_log_rpow_sq hN, sq_sqrt (by positivity)]
    field_simp
  have h2 : log N * (1 / 4) ≤ b / 2 * (√(N * log N) * log N) / r := by
    rw [le_div_iff₀ hr]
    calc log N * (1 / 4) * r ≤ log N * (1 / 4) * (2 * b * √(N * log N)) := by gcongr
      _ = b / 2 * (√(N * log N) * log N) := by ring
  rw [h1, rpow_def_of_pos (by positivity)]
  exact exp_le_exp.2 (by linarith)

/-- The sum of the three terms of `integral_exp_neg_mul_sq_inner_div_norm_le_add`, for the
thresholds of `exp_neg_mul_sq_div_le_rpow`, is of order `n ^ (-1/4) * (log n) ^ (3/4)`. -/
private lemma inv_sqrt_add_div_add_rpow_le {N k b σ : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ log N) (hb : 0 ≤ b)
    (hσ : 0 < σ) :
    (√N)⁻¹ + 6 * (k * (N ^ (1 / 4 : ℝ) * log N ^ (3 / 4 : ℝ)) + b) / (σ * √N) +
        N ^ (-(1 / 4) : ℝ) ≤
      (2 + 6 * (k + b) / σ) * (N ^ (-(1 / 4) : ℝ) * log N ^ (3 / 4 : ℝ)) := by
  have hN0 : 0 < N := by positivity
  set p := N ^ (-(1 / 4) : ℝ) with hp
  set l := log N ^ (3 / 4 : ℝ)
  have hpl : p ≤ p * l := le_mul_of_one_le_right (by positivity) (one_le_rpow hL (by norm_num))
  have hsqrt : (√N)⁻¹ ≤ p * l := by
    refine le_trans ?_ hpl
    rw [sqrt_eq_rpow, ← rpow_neg hN0.le]
    exact rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hpN : N ^ (1 / 4 : ℝ) / √N = p := by
    rw [sqrt_eq_rpow, ← rpow_sub hN0, hp]
    norm_num
  calc _ = (√N)⁻¹ + 6 / σ * (k * (p * l) + b * (√N)⁻¹) + p := by
        rw [← hpN]
        field_simp
    _ ≤ p * l + 6 / σ * (k * (p * l) + b * (p * l)) + p * l := by gcongr
    _ = _ := by ring

/-- **An exponential moment of a component of a sum of independent vectors**, relative to the norm
of the sum. Let the random vectors `X i`, `i ∈ s`, of a separable Hilbert space be independent and
centered, with `‖X i‖ ≤ b` almost surely and `n = |s| ≥ 3`, and let the variances of their
components in the direction of a vector `e` with `‖e‖ ≤ 1` sum to at least `n * σ ^ 2` for some
`σ > 0`. Then, for `c > 0` and `S = ∑ i ∈ s, X i`, the mean of `exp (- c * ⟪e, S⟫ ^ 2 / ‖S‖)` is
at most `C * n ^ (-1/4) * (log n) ^ (3/4)`, with `C = 2 + 6 * (√(b / (2 * c)) + b) / σ`. -/
theorem iIndepFun.integral_exp_neg_mul_sq_inner_div_norm_sum_le [CompleteSpace E]
    [SecondCountableTopology E] (hX : iIndepFun (s.restrict X) P)
    (hXm : ∀ i ∈ s, AEMeasurable (X i) P) {b σ c : ℝ} (hXb : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b)
    (hmean : ∀ i ∈ s, P[X i] = 0) (hs : 3 ≤ s.card) {e : E} (he : ‖e‖ ≤ 1) (hσ : 0 < σ)
    (hvar : s.card * σ ^ 2 ≤ ∑ i ∈ s, Var[fun ω ↦ ⟪e, X i ω⟫; P]) (hc : 0 < c) :
    ∫ ω, exp (-(c * ⟪e, ∑ i ∈ s, X i ω⟫ ^ 2 / ‖∑ i ∈ s, X i ω‖)) ∂P ≤
      (2 + 6 * (√(b / (2 * c)) + b) / σ) *
        ((s.card : ℝ) ^ (-(1 / 4) : ℝ) * log s.card ^ (3 / 4 : ℝ)) := by
  have := hX.isProbabilityMeasure
  set N : ℝ := (s.card : ℝ)
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hs
  have hN0 : 0 < N := by positivity
  have hL1 : 1 ≤ log N := (le_log_iff_exp_le hN0).2 (exp_one_lt_three.le.trans hN3)
  -- the vectors are not all equal to `0`, since the variance is positive
  have hb : 0 < b := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
    refine lt_of_le_of_ne (TauCeti.nonneg_of_ae_abs_le
      ((hXb i hi).mono fun _ h ↦ (abs_norm _).trans_le h)) fun hb ↦ ?_
    have h (j) (hj : j ∈ s) : Var[fun ω ↦ ⟪e, X j ω⟫; P] ≤ 0 := by
      have h0 : (fun ω ↦ ⟪e, X j ω⟫) =ᵐ[P] 0 := by
        filter_upwards [hXb j hj] with ω hω
        rw [norm_le_zero_iff.1 (hω.trans hb.ge), inner_zero_right, Pi.zero_apply]
      rw [variance_congr h0, variance_zero]
    exact ((by positivity : 0 < N * σ ^ 2).trans_le (hvar.trans (Finset.sum_nonpos h))).false
  -- the thresholds, for the component and for the norm
  set a := √(b / (2 * c)) * (N ^ (1 / 4 : ℝ) * log N ^ (3 / 4 : ℝ))
  have ha0 : 0 ≤ a := by positivity
  set r := √(∑ _i ∈ s, b ^ 2) + b * √(N * log N) with hr
  have hsum : ∑ _i ∈ s, b ^ 2 = N * b ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hr2 : r ≤ 2 * b * √(N * log N) := by
    have h1 : √N ≤ √(N * log N) := sqrt_le_sqrt (le_mul_of_one_le_right hN0.le hL1)
    rw [hr, hsum, sqrt_mul hN0.le, sqrt_sq hb.le]
    nlinarith
  have hA : P.real {ω | r ≤ ‖∑ i ∈ s, X i ω‖} ≤ (√N)⁻¹ := by
    refine (hX.measureReal_sqrt_add_le_norm_sum_le hXm hXb hmean (by positivity)).trans_eq ?_
    have h1 : -(b * √(N * log N)) ^ 2 / (2 * ∑ _i ∈ s, b ^ 2) = log N * (-(1 / 2)) := by
      rw [hsum, mul_pow, sq_sqrt (by positivity)]
      field_simp
    rw [h1, exp_mul, exp_log hN0, sqrt_eq_rpow, rpow_neg hN0.le]
  have hB : P.real {ω | |⟪e, ∑ i ∈ s, X i ω⟫| ≤ a} ≤ 6 * (a + b) / (σ * √N) := by
    have h := (indepFun_const_left (e, (0 : ℝ)) _).measureReal_abs_inner_sum_sub_le_le hX hXm
      aemeasurable_const aemeasurable_const (c := 0) (by simpa using hXb) (ae_of_all _ fun _ ↦ he)
      (by positivity : 0 < N * σ ^ 2) (ae_of_all _ fun _ ↦ hvar) ha0
    simpa only [sub_zero, sqrt_mul hN0.le, sqrt_sq hσ.le, mul_comm (√N)] using h
  calc _ ≤ _ := integral_exp_neg_mul_sq_inner_div_norm_le_add (r := r)
        (Finset.aemeasurable_fun_sum s hXm) e ha0 hc.le
    _ ≤ (√N)⁻¹ + 6 * (a + b) / (σ * √N) + N ^ (-(1 / 4) : ℝ) := by
        gcongr
        exact exp_neg_mul_sq_div_le_rpow (by linarith) hb.le hc (by positivity) hr2
    _ ≤ _ := inv_sqrt_add_div_add_rpow_le (by linarith) hL1 hb.le hσ

end ProbabilityTheory
