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
import LMLExplore.Probability.Martingale.PrincipleOfConditioning
import LMLExplore.Probability.Process.StoppedValue
import LMLExplore.Probability.Process.Stopping
import LMLExplore.SequentialLearning.Bandit.Feedback
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The central limit theorem for the noise of a bandit run

Along a run of any algorithm against the stochastic bandit `ν` with finitely many arms, let `f a` be
a square integrable function of the feedback of the arm `a`, centered under `ν a`. The sum
`∑ s < τ, f (A s, Y s)` over the rounds before a stopping time `τ` of `filtrationAction` is the
noise of the run. This file proves a central limit theorem for the noise, for a sequence of runs: if
the proportions `N_a(τ n) / T n` of the rounds at which the arms are played converge in
probability to constants `w a`, the noise divided by `√(T n)` converges in distribution to a
Gaussian law of variance `∑ a, w a Var(f a)`. The feedbacks of the played arms are not independent
of the number of times these arms are played: only the limits of the proportions matter.

The algorithms, the runs and the probability spaces may change with `n`, for example when the
algorithm depends on a horizon or on a confidence level. The stopping times need not be bounded.

## Main statements

* `Learning.tendsto_integral_exp_sum_range_mul_I_bandit`: the limit of the characteristic functions,
  along any filter.
* `Learning.tendstoInDistribution_inv_sqrt_mul_sum_range_bandit`: the central limit theorem for real
  functions of the feedbacks.
* `Learning.tendstoInDistribution_inv_sqrt_smul_sum_range_bandit`: the central limit theorem for
  functions of the feedbacks with values in a finite-dimensional inner product space.

## Implementation notes

The hypothesis on the proportions is convergence in probability, written with the measures of the
events `{δ ≤ |N_a(τ n) / T n - w a|}` since the probability space depends on `n`. Convergence in
mean implies it, by `MeasureTheory.tendsto_measure_le_norm_of_tendsto_lintegral_enorm`.

The vector-valued theorem applies to the noises of the arms jointly: for real functions `g a` of the
feedback, take the function `f (a, y) = g a y • e a`, where `e` is the orthonormal basis of
`EuclideanSpace ℝ 𝓐`. The coordinate `a` of the sum is the sum of the `g a (Y s)` over the rounds
`s < τ n` at which `a` is played. The theorem then gives the convergence in distribution to any
centered Gaussian vector `Z` whose coordinates are independent, with variances `w a Var(g a)`. The
vector `Z` is a hypothesis of the theorem: its existence is not proved here.

The proof applies the principle of conditioning,
`ProbabilityTheory.tendsto_integral_prod_range_stoppingTime`: given the past and the action `a` of a
round, the characteristic function of `f (a, Y)` is a function of `a`, so that the product of these
conditional characteristic functions is a function of the numbers of plays of the arms.

Adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/BanditCentralLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the stopping times are at most `C * T n`,
the proportions converge in mean and the conclusion is the limit of the characteristic functions.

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

/-- Along a run against the stochastic bandit `ν`, the conditional expectation of
`exp (i s f (A n, Y n))` given the past and the action of round `n` is the characteristic function
at `s` of the law of `f (a, ·)` under `ν a`, at the arm `a = A n`. -/
private lemma IsAlgEnvSeq.condExp_exp_mul_I_bandit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {alg : Algorithm Unit 𝓐 𝓨} {O : ℕ → Ω → Unit}
    {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    {f : 𝓐 × 𝓨 → ℝ} (hf : Measurable f) (s : ℝ) (n : ℕ) :
    P[fun ω ↦ Complex.exp (s * f (A n ω, Y n ω) * Complex.I) | h.filtrationAction n] =ᵐ[P]
      fun ω ↦ charFun ((ν (A n ω)).map fun y ↦ f (A n ω, y)) s := by
  have hg : Measurable fun p : 𝓐 × 𝓨 ↦ Complex.exp (s * f p * Complex.I) := by fun_prop
  have hint : Integrable (fun ω ↦ Complex.exp (s * f (A n ω, Y n ω) * Complex.I)) P := by
    refine .of_bound (hg.comp ((h.measurable_action n).prodMk
      (h.measurable_feedback n))).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  refine (h.condExp_comp_action_feedback_bandit n hg.stronglyMeasurable hint).trans
    (.of_forall fun ω ↦ ?_)
  simp only
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]

variable [Fintype 𝓐] [DecidableEq 𝓐]

/-- For nonzero complex numbers `φ a` and `t ≠ 0`, the product of `φ` over the actions played before
`n` is `exp (∑ a, (N_a / t) (t log (φ a)))`, where `N_a` is the number of rounds before `n` at which
`a` is played. -/
private lemma prod_range_eq_exp_sum_pullCount {Ω : Type*} (A : ℕ → Ω → 𝓐) {φ : 𝓐 → ℂ}
    (hφ : ∀ a, φ a ≠ 0) {t : ℝ} (ht : t ≠ 0) (n : ℕ) (ω : Ω) :
    ∏ k ∈ range n, φ (A k ω) =
      Complex.exp (∑ a, ((pullCount A a n ω / t : ℝ) : ℂ) * (t * Complex.log (φ a))) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  calc ∏ k ∈ range n, φ (A k ω) = Complex.exp (∑ k ∈ range n, Complex.log (φ (A k ω))) := by
        rw [Complex.exp_sum]
        exact prod_congr rfl fun k _ ↦ (Complex.exp_log (hφ _)).symm
    _ = Complex.exp (∑ a, ((pullCount A a n ω / t : ℝ) : ℂ) * (t * Complex.log (φ a))) := by
        rw [← sum_pullCount_mul (A := A) ω (fun a ↦ Complex.log (φ a)) n]
        congr 1
        refine sum_congr rfl fun a _ ↦ ?_
        push_cast
        field_simp

/-- Along runs indexed by `i`, with a normalization `T i → ∞`, let `N i` be random numbers of rounds
such that the proportions `N_a / T i` of plays of the arms before `N i` converge in probability to
`w a`, and let `φ i a` be nonzero numbers with `T i log (φ i a) → L a`. Then the product of `φ i`
over the actions played before `N i` converges in probability to `exp (∑ a, w a * L a)`. -/
private lemma tendsto_measure_le_norm_prod_range_sub {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {A : ∀ i, ℕ → Ω i → 𝓐}
    {N : ∀ i, Ω i → ℕ} {T : ι → ℝ} (hT : Tendsto T l atTop) {w : 𝓐 → ℝ}
    (hw : ∀ a, ∀ δ > 0,
      Tendsto (fun i ↦ P i {ω | δ ≤ |pullCount (A i) a (N i ω) ω / T i - w a|}) l (𝓝 0))
    {φ : ι → 𝓐 → ℂ} (hφ : ∀ᶠ i in l, ∀ a, φ i a ≠ 0) {L : 𝓐 → ℂ}
    (hL : ∀ a, Tendsto (fun i ↦ (T i : ℂ) * Complex.log (φ i a)) l (𝓝 (L a))) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun i ↦ P i {ω | δ ≤ ‖∏ k ∈ range (N i ω), φ i (A i k ω) -
      Complex.exp (∑ a, (w a : ℂ) * L a)‖}) l (𝓝 0) := by
  -- the product is a function of the proportions, which converges as they tend to `w`
  have hg : Tendsto (fun p : ι × (𝓐 → ℝ) ↦
      Complex.exp (∑ a, (p.2 a : ℂ) * (T p.1 * Complex.log (φ p.1 a)))) (l ×ˢ 𝓝 w)
      (𝓝 (Complex.exp (∑ a, (w a : ℂ) * L a))) :=
    (Complex.continuous_exp.tendsto _).comp (tendsto_finsetSum _ fun a _ ↦
      (((by fun_prop : Continuous fun u : 𝓐 → ℝ ↦ (u a : ℂ)).tendsto w).comp tendsto_snd).mul
        ((hL a).comp tendsto_fst))
  have hX (η : ℝ) (hη : 0 < η) : Tendsto (fun i ↦
      P i {ω | η ≤ dist (fun a ↦ pullCount (A i) a (N i ω) ω / T i) w}) l (𝓝 0) :=
    tendsto_measure_le_dist_pi (by simpa only [Real.dist_eq] using hw) hη
  refine (tendsto_measure_le_dist_comp hX
    (g := fun i u ↦ Complex.exp (∑ a, (u a : ℂ) * (T i * Complex.log (φ i a)))) hg hδ).congr' ?_
  filter_upwards [hφ, hT.eventually_gt_atTop 0] with i hi hTi
  simp_rw [prod_range_eq_exp_sum_pullCount (A i) hi hTi.ne', dist_eq_norm]

/-- **The characteristic functions of the noise of a bandit run.** Along runs of algorithms against
the stochastic bandit `ν`, one for each index `i` of a filter `l`, let `τ i` be an almost surely
finite stopping time and `T i → ∞` a normalization such that `N_a(τ i) / T i` converges in
probability to `w a` for every arm `a`. If `f (a, ·)` is square integrable and centered under `ν a`
for every arm `a`, the characteristic function at `1` of `(∑ t < τ i, f (A t, Y t)) / √(T i)`
converges to `exp (-(∑ a, w a Var(f a)) / 2)`. -/
theorem tendsto_integral_exp_sum_range_mul_I_bandit {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {alg : ι → Algorithm Unit 𝓐 𝓨} {O : ∀ i, ℕ → Ω i → Unit}
    {A : ∀ i, ℕ → Ω i → 𝓐} {Y : ∀ i, ℕ → Ω i → 𝓨}
    (h : ∀ i, IsAlgEnvSeq (O i) (A i) (Y i) (alg i) (Environment.bandit ν) (P i))
    {τ : ∀ i, Ω i → WithTop ℕ} (hτ : ∀ i, IsStoppingTime (h i).filtrationAction (τ i))
    (hτ_top : ∀ i, ∀ᵐ ω ∂(P i), τ i ω ≠ ⊤) {T : ι → ℝ} (hT : Tendsto T l atTop) {w : 𝓐 → ℝ}
    (hw : ∀ a, ∀ δ > 0, Tendsto (fun i ↦
      P i {ω | δ ≤ |pullCount (A i) a (ENat.toNat (τ i ω)) ω / T i - w a|}) l (𝓝 0))
    {f : 𝓐 × 𝓨 → ℝ} (hf : Measurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) :
    Tendsto (fun i ↦ ∫ ω, Complex.exp (((√(T i))⁻¹ *
        ∑ t ∈ range (ENat.toNat (τ i ω)), f (A i t ω, Y i t ω) : ℝ) * Complex.I) ∂(P i)) l
      (𝓝 (Complex.exp (-((∑ a, w a * Var[fun y ↦ f (a, y); ν a]) / 2 : ℝ)))) := by
  have hfa (a : 𝓐) : Measurable fun y ↦ f (a, y) := by fun_prop
  -- `φ i a` is the conditional characteristic function of a round at which `a` is played
  set φ : ι → 𝓐 → ℂ := fun i a ↦ charFun ((ν a).map fun y ↦ f (a, y)) (√(T i))⁻¹
  -- Step 1: `T log φ → -Var / 2`, and `φ` does not vanish eventually
  have hL (a : 𝓐) : Tendsto (fun i ↦ (T i : ℂ) * Complex.log (φ i a)) l
      (𝓝 (-(Var[fun y ↦ f (a, y); ν a] / 2 : ℝ))) := by
    rw [variance_of_integral_eq_zero (hfa a).aemeasurable (h0 a)]
    have hlog := (tendsto_mul_log_charFun_inv_sqrt (μ := (ν a).map fun y ↦ f (a, y))
      ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 (hf2 a))
      (by rw [integral_map (by fun_prop) (by fun_prop)]; exact h0 a)).comp hT
    rwa [integral_map (by fun_prop) (by fun_prop)] at hlog
  have hφ0 : ∀ᶠ i in l, ∀ a, φ i a ≠ 0 := by
    refine eventually_all.2 fun a ↦ ?_
    have hlim := ((continuous_charFun (μ := (ν a).map fun y ↦ f (a, y))).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hT))
    exact hlim.eventually_ne (by simp)
  -- Step 2: the products of the conditional characteristic functions converge in probability
  have hc : Complex.exp (-((∑ a, w a * Var[fun y ↦ f (a, y); ν a]) / 2 : ℝ)) =
      Complex.exp (∑ a, (w a : ℂ) * (-(Var[fun y ↦ f (a, y); ν a] / 2 : ℝ) : ℂ)) := by
    congr 1
    push_cast
    rw [sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  have hprod (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun i ↦ P i {ω | δ ≤
      ‖∏ k ∈ range (ENat.toNat (τ i ω)), φ i (A i k ω) -
        Complex.exp (-((∑ a, w a * Var[fun y ↦ f (a, y); ν a]) / 2 : ℝ))‖}) l (𝓝 0) := by
    rw [hc]
    exact tendsto_measure_le_norm_prod_range_sub hT hw hφ0 hL hδ
  -- Step 3: the principle of conditioning
  refine (tendsto_integral_prod_range_stoppingTime
    (e := fun i k ω ↦ Complex.exp ((√(T i))⁻¹ * f (A i k ω, Y i k ω) * Complex.I))
    (fun i k ↦ ?_) (fun i k ↦ .of_forall fun ω ↦ ?_)
    (fun i k ↦ (h i).condExp_exp_mul_I_bandit hf (√(T i))⁻¹ k)
    hτ hτ_top (Complex.exp_ne_zero _) hprod).congr fun i ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
  · exact ((by fun_prop : Measurable fun p : 𝓐 × 𝓨 ↦
      Complex.exp ((√(T i))⁻¹ * f p * Complex.I)).comp
        ((h i).measurable_action_feedback_filtrationAction_of_lt k.lt_succ_self)).stronglyMeasurable
  · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  · simp only
    rw [← Complex.exp_sum]
    push_cast
    rw [mul_sum, sum_mul]

end CharFun

section Distribution

variable [Fintype 𝓐] [DecidableEq 𝓐] {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {alg : ℕ → Algorithm Unit 𝓐 𝓨} {O : ∀ n, ℕ → Ω n → Unit} {A : ∀ n, ℕ → Ω n → 𝓐}
  {Y : ∀ n, ℕ → Ω n → 𝓨} {τ : ∀ n, Ω n → WithTop ℕ} {T : ℕ → ℝ} {w : 𝓐 → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The central limit theorem for the vector-valued noise of a bandit run.** Along runs of
algorithms `alg n` against the stochastic bandit `ν` with finitely many arms, let `τ n` be almost
surely finite stopping times and `T n → ∞` a normalization such that `N_a(τ n) / T n` converges in
probability to `w a` for every arm `a`. Let `f (a, ·)`, with values in a finite-dimensional inner
product space, be square integrable and centered under `ν a` for every arm `a`, and let `Z` be
a centered Gaussian vector such that `⟪u, Z⟫` has variance `∑ a, w a Var(⟪u, f a⟫)` for every `u`.
Then `(∑ t < τ n, f (A t, Y t)) / √(T n)` converges in distribution to `Z`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_range_bandit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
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
  -- the sums are measurable
  have hm (n : ℕ) : Measurable fun ω ↦
      (√(T n))⁻¹ • ∑ t ∈ range (ENat.toNat (τ n ω)), f (A n t ω, Y n t ω) := by
    refine Measurable.const_smul (measurable_apply_of_countable
      (u := fun m ω ↦ ∑ t ∈ range m, f (A n t ω, Y n t ω)) (fun m ↦ ?_) (hτ n).measurable_toNat) _
    exact Finset.measurable_fun_sum _ fun t _ ↦
      hf.comp (((h n).measurable_action t).prodMk ((h n).measurable_feedback t))
  refine .of_tendsto_charFun (fun n ↦ (hm n).aemeasurable) hZ.aemeasurable fun u ↦ ?_
  -- the characteristic functions at `u` are those of the real sums for `⟪u, f⟫` at `1`
  have hu := tendsto_integral_exp_sum_range_mul_I_bandit h hτ hτ_top hT hw
    (f := fun p ↦ ⟪u, f p⟫) (by fun_prop) (fun a ↦ (hf2 a).const_inner u) fun a ↦ by
      rw [integral_inner ((hf2 a).integrable one_le_two), h0, inner_zero_right]
  rw [hZ.charFun_map_eq, integral_inner hZ.integrable, hZ0, inner_zero_right, hZ2]
  convert! hu using 2 with n
  · rw [charFun_apply, integral_map (hm n).aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [real_inner_comm u, inner_smul_right, inner_sum]
  · simp

/-- **The central limit theorem for the noise of a bandit run.** Along runs of algorithms `alg n`
against the stochastic bandit `ν` with finitely many arms, let `τ n` be almost surely finite
stopping times and `T n → ∞` a normalization such that `N_a(τ n) / T n` converges in probability to
`w a` for every arm `a`. If `f (a, ·)` is square integrable and centered under `ν a` for every arm
`a`, then `(∑ t < τ n, f (A t, Y t)) / √(T n)` converges in distribution to the Gaussian law with
mean zero and variance `∑ a, w a Var(f a)`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_range_bandit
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
  have hw0 (a : 𝓐) : 0 ≤ w a := by
    by_contra! hneg
    -- if `w a < 0`, the event `-w a ≤ |N_a / T - w a|` is certain as soon as `0 < T`
    refine zero_ne_one (tendsto_nhds_unique (hw a (-w a) (neg_pos.2 hneg))
      (tendsto_const_nhds.congr' ?_))
    filter_upwards [hT.eventually_gt_atTop 0] with n hn
    have huniv : {ω | -w a ≤ |pullCount (A n) a (ENat.toNat (τ n ω)) ω / T n - w a|} = .univ := by
      ext ω
      have hN : 0 ≤ (pullCount (A n) a (ENat.toNat (τ n ω)) ω : ℝ) / T n := by positivity
      simpa using le_abs.2 (.inl (by linarith))
    rw [huniv, measure_univ]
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
