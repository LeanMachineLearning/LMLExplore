/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LMLExplore.SequentialLearning.Algorithm
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.Stopping
import LMLExplore.MeasureTheory.Function.ConvergenceInMeasure
import LMLExplore.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import LMLExplore.Probability.Distributions.Gaussian.HasGaussianLaw.ConvergenceInDistribution
import LMLExplore.Probability.Martingale.PrincipleOfConditioning
import LMLExplore.Probability.Process.StoppedValue
import LMLExplore.Probability.Process.Stopping
import LMLExplore.SequentialLearning.Bandit.Feedback

/-!
# The central limit theorem for the noise of a bandit run

Along a run of any algorithm against the stochastic bandit `ν` with finitely many arms, let `f a` be
a square integrable function of the feedback of the arm `a`, centered under `ν a`. The sum
`∑ s < τ, f (A s, Y s)` over the rounds before a stopping time `τ` of `filtrationAction` is the
noise of the run. This file proves central limit theorems for the noise, for a sequence of runs.

* With weights: the sum `∑ s < τ n, θ n s * f (A s, Y s)`, where the weight `θ n s` is known when
  the action of round `s` is chosen, converges in distribution to a centered Gaussian law of
  variance `v` if the largest weight tends to `0` in probability and
  `∑ s < τ n, θ n s ^ 2 * Var(f (A s))` converges to `v` in probability.
* Without weights: if the proportions `N_a(τ n) / T n` of the rounds at which the arms are played
  converge in probability to constants `w a`, the noise divided by `√(T n)` converges in
  distribution to a Gaussian law of variance `∑ a, w a Var(f a)`. The feedbacks of the played arms
  are not independent of the number of times these arms are played: only the limits of the
  proportions matter.

The algorithms, the runs and the probability spaces may change with `n`, for example when the
algorithm depends on a horizon or on a confidence level. The stopping times need not be bounded.

## Main statements

* `Learning.tendsto_integral_exp_sum_range_mul_mul_I_bandit`: the limit of the characteristic
  functions of the weighted noise, along any filter.
* `Learning.tendsto_integral_exp_sum_range_mul_I_bandit`: the limit of the characteristic functions
  of the noise divided by `√(T i)`, along any filter.
* `Learning.tendstoInDistribution_sum_range_smul_bandit`: the central limit theorem for the noise
  with weights in a finite-dimensional inner product space.
* `Learning.tendstoInDistribution_inv_sqrt_mul_sum_range_bandit`: the central limit theorem for real
  functions of the feedbacks.
* `Learning.tendstoInDistribution_inv_sqrt_smul_sum_range_bandit`: the central limit theorem for
  functions of the feedbacks with values in a finite-dimensional inner product space.

## Implementation notes

The hypotheses are convergences in probability, written with the measures of the events
`{δ ≤ |N_a(τ n) / T n - w a|}` since the probability space depends on `n`. Convergence in mean
implies it, by `MeasureTheory.tendsto_measure_le_norm_of_tendsto_lintegral_enorm`.

A weight that depends on the arm of the round is a special case: for numbers `c n s a`, the weight
`θ n s = c n s (A s)` is known when the action of round `s` is chosen.

The two vector-valued theorems apply to the noises of the arms jointly. Let the real functions `g a`
of the feedback be square integrable and centered under `ν a`, let `T n → ∞` and let the proportions
`N_a(τ n) / T n` converge in probability to `w a`. Let `e` be the orthonormal basis of
`EuclideanSpace ℝ 𝓐`. Take the function `f (a, y) = g a y • e a` in the theorem without weights, or
the function `f (a, y) = g a y` and the weights `θ n s = (√(T n))⁻¹ • e (A s)` in the theorem with
weights. In both cases, the coordinate `a` of the normalized sum is the sum of the `g a (Y s)` over
the rounds `s < τ n` at which `a` is played, divided by `√(T n)`. The theorem then gives the
convergence in distribution to any centered Gaussian vector `Z` whose coordinates are independent,
with variances `w a Var(g a)`. The vector `Z` is a hypothesis of the theorem: its existence is not
proved here.

The proof applies the principle of conditioning,
`ProbabilityTheory.tendsto_integral_prod_range_stoppingTime`: given the past and the action `a` of a
round, the characteristic function of `f (a, Y)` at the weight `θ` of the round is close to
`exp (-θ ^ 2 Var(f a) / 2)`, with an error small compared with `θ ^ 2 Var(f a)`. So the product of
these conditional characteristic functions is close to the exponential of minus half the sum of the
conditional variances.

Adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/BanditCentralLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the stopping times are at most `C * T n`,
the proportions converge in mean and the conclusion is the limit of the characteristic functions,
and from `EValuesResearch/Results/SecondOrderIdentification/PlugInAverage.lean` there, which has
deterministic weights and Gaussian arms.

## References

* A. Jakubowski, *Principle of conditioning in limit theorems for sums of random variables*,
  Ann. Probab. 14 (1986).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset

open scoped ENNReal Topology RealInnerProductSpace

namespace Learning

variable {𝓐 𝓨 : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {ν : Kernel 𝓐 𝓨} [IsMarkovKernel ν]

section CharFun

/-- Along a run against the stochastic bandit `ν`, let `s` be a real random variable known when the
action of round `n` is chosen. The conditional expectation of `exp (i s f (A n, Y n))` given the
past and the action of round `n` is the characteristic function at `s` of the law of `f (a, ·)`
under `ν a`, at the arm `a = A n`. -/
private lemma IsAlgEnvSeq.condExp_exp_mul_I_bandit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {alg : Algorithm Unit 𝓐 𝓨} {O : ℕ → Ω → Unit}
    {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    {f : 𝓐 × 𝓨 → ℝ} (hf : Measurable f) {n : ℕ} {s : Ω → ℝ}
    (hs : Measurable[h.filtrationAction n] s) :
    P[fun ω ↦ Complex.exp ((s ω * f (A n ω, Y n ω) : ℝ) * Complex.I) | h.filtrationAction n]
      =ᵐ[P] fun ω ↦ charFun ((ν (A n ω)).map fun y ↦ f (A n ω, y)) (s ω) := by
  have hF : Measurable[(h.filtrationAction n).prod m𝓨] (Function.uncurry fun ω y ↦
      Complex.exp ((s ω * f (A n ω, y) : ℝ) * Complex.I)) := by
    refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((hs.comp measurable_fst).mul (hf.comp ?_))).mul_const _)
    exact ((h.adapted_action_filtrationAction n).comp measurable_fst).prodMk measurable_snd
  have hint : Integrable (fun ω ↦ Complex.exp ((s ω * f (A n ω, Y n ω) : ℝ) * Complex.I)) P := by
    refine .of_bound (hF.comp ((measurable_id'' (h.filtrationAction.le n)).prodMk
      (h.measurable_feedback n))).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  refine (h.condExp_comp_feedback_bandit hF.stronglyMeasurable hint).trans (.of_forall fun ω ↦ ?_)
  simp only
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  simp

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} {A : ∀ i, ℕ → Ω i → 𝓐} {f : 𝓐 × 𝓨 → ℝ}

/-- Let `f (a, ·)` be square integrable and centered under `ν a` for finitely many arms `a`, and let
`φ a` be the characteristic function of its law. Let `N i` be random numbers of rounds, `A i t`
actions and `θ i t` real weights, such that the largest weight before `N i` tends to `0` in
probability, and `∑ t < N i, θ i t ^ 2 Var(f (A i t))` tends to `v` in probability. Then
the product of the numbers `φ (A i t) (θ i t)`, `t < N i`, converges in probability to
`exp (-v / 2)`. -/
private lemma tendsto_measure_le_norm_prod_charFun_sub [Finite 𝓐] (hf : Measurable f)
    (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a)) (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0)
    {N : ∀ i, Ω i → ℕ} {θ : ∀ i, ℕ → Ω i → ℝ}
    (hθ : ∀ ε > 0, Tendsto (fun i ↦ P i {ω | ∃ t < N i ω, ε ≤ |θ i t ω|}) l (𝓝 0)) {v : ℝ}
    (hv : ∀ δ > 0, Tendsto (fun i ↦ P i {ω | δ ≤ |∑ t ∈ range (N i ω),
      θ i t ω ^ 2 * Var[fun y ↦ f (A i t ω, y); ν (A i t ω)] - v|}) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P i {ω | δ ≤ ‖∏ t ∈ range (N i ω),
      charFun ((ν (A i t ω)).map fun y ↦ f (A i t ω, y)) (θ i t ω) -
        Complex.exp (-v / 2 : ℝ)‖}) l (𝓝 0) := by
  have hfa (a : 𝓐) : Measurable fun y ↦ f (a, y) := by fun_prop
  -- the number `exp (-x / 2)` is close to `exp (-v / 2)` for `x` close to `v`
  obtain ⟨κ, hκ, hκ'⟩ := Metric.continuous_iff.1
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-x / 2 : ℝ)) v (δ / 2) (half_pos hδ)
  -- the product is close to `exp (-V / 2)` if the weights are small, with `V` the sum of the
  -- variances
  obtain ⟨ρ, hρ, hρ'⟩ := exists_forall_norm_prod_charFun_sub_exp_le
    (μ := fun a ↦ (ν a).map fun y ↦ f (a, y))
    (fun a ↦ (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 (hf2 a))
    (fun a ↦ by rw [integral_map (by fun_prop) (by fun_prop)]; exact h0 a)
    (show 0 < δ / (2 * (|v| + 1)) by positivity)
  have hvar (a : 𝓐) : ∫ x, x ^ 2 ∂((ν a).map fun y ↦ f (a, y)) = Var[fun y ↦ f (a, y); ν a] := by
    rw [variance_of_integral_eq_zero (hfa a).aemeasurable (h0 a),
      integral_map (by fun_prop) (by fun_prop)]
  simp only [hvar] at hρ'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hv (min κ 1) (by positivity)).add (hθ ρ hρ)) (fun _ ↦ zero_le) fun i ↦
      (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_contra! hcon
  obtain ⟨⟨hVκ, hV1⟩, hsmall⟩ := hcon
  set V := ∑ t ∈ range (N i ω), θ i t ω ^ 2 * Var[fun y ↦ f (A i t ω, y); ν (A i t ω)]
  have hV : V ≤ |v| + 1 := by
    linarith [(abs_lt.1 hV1).2, le_abs_self v]
  have h1 := hρ' (N i ω) (A i · ω) (θ i · ω) hsmall
  have h2 : ‖Complex.exp (-V / 2 : ℝ) - Complex.exp (-v / 2 : ℝ)‖ < δ / 2 := by
    rw [← dist_eq_norm]
    exact hκ' _ hVκ
  have h3 : δ / (2 * (|v| + 1)) * V ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by field_simp)
  rw [Set.mem_ofPred_eq] at hω
  linarith [norm_sub_le_norm_sub_add_norm_sub (∏ t ∈ range (N i ω),
    charFun ((ν (A i t ω)).map fun y ↦ f (A i t ω, y)) (θ i t ω)) (Complex.exp (-V / 2 : ℝ))
      (Complex.exp (-v / 2 : ℝ))]

/-- If the proportions `N_a(τ i) / T i` of the rounds at which the arms are played converge in
probability to `w a`, with `T i → ∞`, the sums `∑ t < τ i, (1 / √(T i)) ^ 2 g (A t)` converge
in probability to `∑ a, w a * g a`. -/
private lemma tendsto_measure_le_abs_sum_inv_sqrt_sq_mul_sub [Fintype 𝓐] [DecidableEq 𝓐]
    {N : ∀ i, Ω i → ℕ} {T : ι → ℝ} (hT : Tendsto T l atTop) {w : 𝓐 → ℝ}
    (hw : ∀ a, ∀ δ > 0,
      Tendsto (fun i ↦ P i {ω | δ ≤ |pullCount (A i) a (N i ω) ω / T i - w a|}) l (𝓝 0))
    (g : 𝓐 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P i {ω | δ ≤ |∑ t ∈ range (N i ω), (√(T i))⁻¹ ^ 2 * g (A i t ω) -
      ∑ a, w a * g a|}) l (𝓝 0) := by
  refine (tendsto_measure_le_dist_comp_pi (P := P)
    (X := fun i ω a ↦ (pullCount (A i) a (N i ω) ω : ℝ) / T i)
    (by simpa only [Real.dist_eq] using hw)
    (by fun_prop : Continuous fun u : 𝓐 → ℝ ↦ ∑ a, u a * g a).continuousAt hδ).congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0] with i hi
  simp_rw [Real.dist_eq, inv_pow, Real.sq_sqrt hi.le, ← mul_sum,
    ← sum_pullCount_mul (A := A i) _ g, mul_sum, div_mul_eq_mul_div, div_eq_inv_mul]

variable [∀ i, IsProbabilityMeasure (P i)] {alg : ι → Algorithm Unit 𝓐 𝓨} {O : ∀ i, ℕ → Ω i → Unit}
  {Y : ∀ i, ℕ → Ω i → 𝓨} {τ : ∀ i, Ω i → WithTop ℕ}

/-- **The characteristic functions of the weighted noise of a bandit run.** Along runs of algorithms
against the stochastic bandit `ν` with finitely many arms, one for each index `i` of a filter `l`,
let `τ i` be an almost surely finite stopping time, and let `θ i t` be real weights, known when the
action of round `t` is chosen, such that the largest weight before `τ i`, in absolute value, tends
to `0` in probability. Let `f (a, ·)` be square integrable and centered under `ν a` for every arm
`a`. If `∑ t < τ i, θ i t ^ 2 Var(f (A t))` converges in probability to `v`, the characteristic
function at `1` of `∑ t < τ i, θ i t f (A t, Y t)` converges to `exp (-v / 2)`. -/
theorem tendsto_integral_exp_sum_range_mul_mul_I_bandit [Finite 𝓐]
    (h : ∀ i, IsAlgEnvSeq (O i) (A i) (Y i) (alg i) (Environment.bandit ν) (P i))
    (hτ : ∀ i, IsStoppingTime (h i).filtrationAction (τ i))
    (hτ_top : ∀ i, ∀ᵐ ω ∂(P i), τ i ω ≠ ⊤) {θ : ∀ i, ℕ → Ω i → ℝ}
    (hθm : ∀ i, Adapted (h i).filtrationAction (θ i))
    (hθ : ∀ ε > 0, Tendsto (fun i ↦ P i {ω | ∃ t < ENat.toNat (τ i ω), ε ≤ |θ i t ω|}) l (𝓝 0))
    (hf : Measurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) {v : ℝ}
    (hv : ∀ δ > 0, Tendsto (fun i ↦ P i {ω | δ ≤ |∑ t ∈ range (ENat.toNat (τ i ω)),
      θ i t ω ^ 2 * Var[fun y ↦ f (A i t ω, y); ν (A i t ω)] - v|}) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ ω, Complex.exp ((∑ t ∈ range (ENat.toNat (τ i ω)),
        θ i t ω * f (A i t ω, Y i t ω) : ℝ) * Complex.I) ∂(P i)) l
      (𝓝 (Complex.exp (-v / 2 : ℝ))) := by
  refine (tendsto_integral_prod_range_stoppingTime
    (e := fun i t ω ↦ Complex.exp ((θ i t ω * f (A i t ω, Y i t ω) : ℝ) * Complex.I))
    (fun i t ↦ Measurable.stronglyMeasurable ?_) (fun i t ↦ .of_forall fun ω ↦ ?_)
    (fun i t ↦ (h i).condExp_exp_mul_I_bandit hf (hθm i t)) hτ hτ_top (Complex.exp_ne_zero _)
    fun δ hδ ↦ tendsto_measure_le_norm_prod_charFun_sub hf hf2 h0 hθ hv hδ).congr fun i ↦
      integral_congr_ae (.of_forall fun ω ↦ ?_)
  · have h1 : Measurable[(h i).filtrationAction (t + 1)] (θ i t) :=
      (hθm i t).mono ((h i).filtrationAction.mono t.le_succ) le_rfl
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (h1.mul (hf.comp
      ((h i).measurable_action_feedback_filtrationAction_of_lt t.lt_succ_self)))).mul_const _)
  · rw [Complex.norm_exp_ofReal_mul_I]
  · simp only
    rw [← Complex.exp_sum, ← sum_mul, Complex.ofReal_sum]

/-- **The characteristic functions of the noise of a bandit run.** Along runs of algorithms against
the stochastic bandit `ν`, one for each index `i` of a filter `l`, let `τ i` be an almost surely
finite stopping time and `T i → ∞` a normalization such that `N_a(τ i) / T i` converges in
probability to `w a` for every arm `a`. If `f (a, ·)` is square integrable and centered under `ν a`
for every arm `a`, the characteristic function at `1` of `(∑ t < τ i, f (A t, Y t)) / √(T i)`
converges to `exp (-(∑ a, w a Var(f a)) / 2)`. -/
theorem tendsto_integral_exp_sum_range_mul_I_bandit [Fintype 𝓐] [DecidableEq 𝓐]
    (h : ∀ i, IsAlgEnvSeq (O i) (A i) (Y i) (alg i) (Environment.bandit ν) (P i))
    (hτ : ∀ i, IsStoppingTime (h i).filtrationAction (τ i))
    (hτ_top : ∀ i, ∀ᵐ ω ∂(P i), τ i ω ≠ ⊤) {T : ι → ℝ} (hT : Tendsto T l atTop) {w : 𝓐 → ℝ}
    (hw : ∀ a, ∀ δ > 0, Tendsto (fun i ↦
      P i {ω | δ ≤ |pullCount (A i) a (ENat.toNat (τ i ω)) ω / T i - w a|}) l (𝓝 0))
    (hf : Measurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) :
    Tendsto (fun i ↦ ∫ ω, Complex.exp (((√(T i))⁻¹ *
        ∑ t ∈ range (ENat.toNat (τ i ω)), f (A i t ω, Y i t ω) : ℝ) * Complex.I) ∂(P i)) l
      (𝓝 (Complex.exp (-((∑ a, w a * Var[fun y ↦ f (a, y); ν a]) / 2 : ℝ)))) := by
  simp_rw [mul_sum]
  rw [← Complex.ofReal_neg, ← neg_div]
  refine tendsto_integral_exp_sum_range_mul_mul_I_bandit h hτ hτ_top (θ := fun i _ _ ↦ (√(T i))⁻¹)
    (fun i t ↦ measurable_const) (fun ε hε ↦ ?_) hf hf2 h0 fun δ hδ ↦
      tendsto_measure_le_abs_sum_inv_sqrt_sq_mul_sub hT hw (fun a ↦ Var[fun y ↦ f (a, y); ν a]) hδ
  -- the weights tend to zero
  simpa only [Real.norm_eq_abs] using tendsto_measure_exists_lt_le_norm_of_norm_le (P := P)
    (N := fun i ω ↦ ENat.toNat (τ i ω)) (X := fun i _ _ ↦ (√(T i))⁻¹)
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hT))
    (.of_forall fun i ↦ .of_forall fun ω t _ ↦ (Real.norm_of_nonneg (by positivity)).le) hε

end CharFun

section Distribution

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {alg : ℕ → Algorithm Unit 𝓐 𝓨} {O : ∀ n, ℕ → Ω n → Unit} {A : ∀ n, ℕ → Ω n → 𝓐}
  {Y : ∀ n, ℕ → Ω n → 𝓨} {τ : ∀ n, Ω n → WithTop ℕ} {T : ℕ → ℝ} {w : 𝓐 → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The central limit theorem for the noise of a bandit run with vector weights.** Along runs of
algorithms `alg n` against the stochastic bandit `ν` with finitely many arms, let `τ n` be almost
surely finite stopping times, and let `θ n t` be weights in a finite-dimensional inner product
space, known when the action of round `t` is chosen, such that the largest norm of a weight before
`τ n` tends to `0` in probability. Let `f (a, ·)` be a real function, square integrable and centered
under `ν a` for every arm `a`, and let `Z` be a centered Gaussian vector. If for every `u` the sums
`∑ t < τ n, ⟪u, θ n t⟫ ^ 2 Var(f (A t))` converge in probability to the variance of `⟪u, Z⟫`, then
`∑ t < τ n, f (A t, Y t) θ n t` converges in distribution to `Z`. -/
theorem tendstoInDistribution_sum_range_smul_bandit [Finite 𝓐]
    (h : ∀ n, IsAlgEnvSeq (O n) (A n) (Y n) (alg n) (Environment.bandit ν) (P n))
    (hτ : ∀ n, IsStoppingTime (h n).filtrationAction (τ n))
    (hτ_top : ∀ n, ∀ᵐ ω ∂(P n), τ n ω ≠ ⊤) {θ : ∀ n, ℕ → Ω n → E}
    (hθm : ∀ n, Adapted (h n).filtrationAction (θ n))
    (hθ : ∀ ε > 0,
      Tendsto (fun n ↦ P n {ω | ∃ t < ENat.toNat (τ n ω), ε ≤ ‖θ n t ω‖}) atTop (𝓝 0))
    {f : 𝓐 × 𝓨 → ℝ} (hf : Measurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) {Z : Ω' → E} (hZ : HasGaussianLaw Z P')
    (hZ0 : ∫ ω, Z ω ∂P' = 0)
    (hZ2 : ∀ u : E, ∀ δ > 0, Tendsto (fun n ↦ P n {ω | δ ≤ |∑ t ∈ range (ENat.toNat (τ n ω)),
      ⟪u, θ n t ω⟫ ^ 2 * Var[fun y ↦ f (A n t ω, y); ν (A n t ω)] -
        Var[fun ω ↦ ⟪u, Z ω⟫; P']|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦
      ∑ t ∈ range (ENat.toNat (τ n ω)), f (A n t ω, Y n t ω) • θ n t ω) atTop Z P P' := by
  refine hZ.tendstoInDistribution_of_tendsto_integral_exp_inner hZ0 (fun n ↦ ?_) fun u ↦ ?_
  · exact (measurable_sum_range_apply (fun t ↦ (hf.comp (((h n).measurable_action t).prodMk
      ((h n).measurable_feedback t))).smul ((hθm n t).mono ((h n).filtrationAction.le t) le_rfl))
      (hτ n).measurable_toNat).aemeasurable
  · have hsum (n : ℕ) (ω : Ω n) : ⟪u, ∑ t ∈ range (ENat.toNat (τ n ω)), f (A n t ω, Y n t ω) •
        θ n t ω⟫ = ∑ t ∈ range (ENat.toNat (τ n ω)), ⟪u, θ n t ω⟫ * f (A n t ω, Y n t ω) := by
      rw [inner_sum]
      exact sum_congr rfl fun t _ ↦ by rw [inner_smul_right, mul_comm]
    simp_rw [hsum]
    refine tendsto_integral_exp_sum_range_mul_mul_I_bandit h hτ hτ_top
      (θ := fun n t ω ↦ ⟪u, θ n t ω⟫) (fun n t ↦ ?_) (fun ε hε ↦ ?_) hf hf2 h0 (hZ2 u)
    · exact (by fun_prop : Measurable fun x : E ↦ ⟪u, x⟫).comp (hθm n t)
    · -- the weights `⟪u, θ⟫` are small
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hθ (ε / (‖u‖ + 1)) (by positivity)) (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
      rintro ω ⟨t, ht, h1⟩
      refine ⟨t, ht, (div_le_iff₀ (by positivity)).2 (h1.trans ((abs_real_inner_le_norm _ _).trans
        ?_))⟩
      rw [mul_comm]
      gcongr
      linarith

/-- **The central limit theorem for the vector-valued noise of a bandit run.** Along runs of
algorithms `alg n` against the stochastic bandit `ν` with finitely many arms, let `τ n` be almost
surely finite stopping times and `T n → ∞` a normalization such that `N_a(τ n) / T n` converges in
probability to `w a` for every arm `a`. Let `f (a, ·)`, with values in a finite-dimensional inner
product space, be square integrable and centered under `ν a` for every arm `a`, and let `Z` be
a centered Gaussian vector such that `⟪u, Z⟫` has variance `∑ a, w a Var(⟪u, f a⟫)` for every `u`.
Then `(∑ t < τ n, f (A t, Y t)) / √(T n)` converges in distribution to `Z`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_range_bandit [Fintype 𝓐] [DecidableEq 𝓐]
    (h : ∀ n, IsAlgEnvSeq (O n) (A n) (Y n) (alg n) (Environment.bandit ν) (P n))
    (hτ : ∀ n, IsStoppingTime (h n).filtrationAction (τ n))
    (hτ_top : ∀ n, ∀ᵐ ω ∂(P n), τ n ω ≠ ⊤) (hT : Tendsto T atTop atTop)
    (hw : ∀ a, ∀ δ > 0, Tendsto (fun n ↦
      P n {ω | δ ≤ |pullCount (A n) a (ENat.toNat (τ n ω)) ω / T n - w a|}) atTop (𝓝 0))
    {f : 𝓐 × 𝓨 → E} (hf : Measurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) {Z : Ω' → E} (hZ : HasGaussianLaw Z P')
    (hZ0 : ∫ ω, Z ω ∂P' = 0)
    (hZ2 : ∀ u : E, Var[fun ω ↦ ⟪u, Z ω⟫; P'] = ∑ a, w a * Var[fun y ↦ ⟪u, f (a, y)⟫; ν a]) :
    TendstoInDistribution (fun n ω ↦
      (√(T n))⁻¹ • ∑ t ∈ range (ENat.toNat (τ n ω)), f (A n t ω, Y n t ω)) atTop Z P P' := by
  refine hZ.tendstoInDistribution_of_tendsto_integral_exp_inner hZ0 (fun n ↦ ?_) fun u ↦ ?_
  · exact ((measurable_sum_range_apply (fun t ↦ hf.comp (((h n).measurable_action t).prodMk
      ((h n).measurable_feedback t))) (hτ n).measurable_toNat).const_smul _).aemeasurable
  · -- the characteristic functions at `u` are those of the real sums for `⟪u, f⟫` at `1`
    simp_rw [inner_smul_right, inner_sum, hZ2, neg_div, Complex.ofReal_neg]
    exact tendsto_integral_exp_sum_range_mul_I_bandit h hτ hτ_top hT hw (f := fun p ↦ ⟪u, f p⟫)
      (by fun_prop) (fun a ↦ (hf2 a).const_inner u) fun a ↦ by
        rw [integral_inner ((hf2 a).integrable one_le_two), h0, inner_zero_right]

/-- **The central limit theorem for the noise of a bandit run.** Along runs of algorithms `alg n`
against the stochastic bandit `ν` with finitely many arms, let `τ n` be almost surely finite
stopping times and `T n → ∞` a normalization such that `N_a(τ n) / T n` converges in probability to
`w a` for every arm `a`. If `f (a, ·)` is square integrable and centered under `ν a` for every arm
`a`, then `(∑ t < τ n, f (A t, Y t)) / √(T n)` converges in distribution to the Gaussian law with
mean zero and variance `∑ a, w a Var(f a)`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_range_bandit [Fintype 𝓐] [DecidableEq 𝓐]
    (h : ∀ n, IsAlgEnvSeq (O n) (A n) (Y n) (alg n) (Environment.bandit ν) (P n))
    (hτ : ∀ n, IsStoppingTime (h n).filtrationAction (τ n))
    (hτ_top : ∀ n, ∀ᵐ ω ∂(P n), τ n ω ≠ ⊤) (hT : Tendsto T atTop atTop)
    (hw : ∀ a, ∀ δ > 0, Tendsto (fun n ↦
      P n {ω | δ ≤ |pullCount (A n) a (ENat.toNat (τ n ω)) ω / T n - w a|}) atTop (𝓝 0))
    {f : 𝓐 × 𝓨 → ℝ} (hf : Measurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (∑ a, w a * Var[fun y ↦ f (a, y); ν a]).toNNReal) P') :
    TendstoInDistribution (fun n ω ↦
      (√(T n))⁻¹ * ∑ t ∈ range (ENat.toNat (τ n ω)), f (A n t ω, Y n t ω)) atTop Z P P' := by
  have hw0 (a : 𝓐) : 0 ≤ w a :=
    isClosed_Ici.mem_of_tendsto_measure_le_dist (P := P)
      (X := fun n ω ↦ (pullCount (A n) a (ENat.toNat (τ n ω)) ω : ℝ) / T n)
      ((hT.eventually_gt_atTop 0).mono fun n hn ↦ .of_forall fun ω ↦ Set.mem_Ici.2 (by positivity))
      (by simpa only [Real.dist_eq] using hw a)
  have hv : 0 ≤ ∑ a, w a * Var[fun y ↦ f (a, y); ν a] :=
    sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (variance_nonneg _ _)
  refine tendstoInDistribution_inv_sqrt_smul_sum_range_bandit h hτ hτ_top hT hw hf hf2 h0
    ⟨hZ.aemeasurable, by rw [hZ.map_eq]; infer_instance⟩ ?_ fun u ↦ ?_
  · rw [hZ.integral_eq, integral_id_gaussianReal]
  · simp only [RCLike.inner_apply, conj_trivial]
    simp_rw [variance_mul_const, hZ.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv,
      ← mul_assoc, ← sum_mul]

end Distribution

end Learning
