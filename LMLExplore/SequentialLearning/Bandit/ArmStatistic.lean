/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Mean
public import LMLExplore.Probability.Process.BernsteinIncrements
public import LMLExplore.SequentialLearning.ArmStatistic
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
import LMLExplore.Analysis.InnerProductSpace.Orthonormal.Basis
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.SubExponential
import LMLExplore.SequentialLearning.Bandit.Feedback
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The noise and the empirical means of the statistics of the arms in a stochastic bandit

Consider a run of an algorithm against a stochastic bandit with finitely many arms, and for each arm
`a` a statistic `T a` of its feedback, with values in a finite-dimensional real inner product space
`E a`. The noise of the statistics (`Learning.statNoise`) is the vector `M(n)` of the sums, over the
pulls of the arms, of the centered statistics `T a - m a`. If all the variables `⟪u, T a - m a⟫`,
`‖u‖ = 1`, are sub-exponential under the law of the arm `a`, with the same parameters `(V, b)`, then
the increments of the noise have Bernstein tails given the past
(`LMLExplore.HasBernsteinIncrements`): with `D` the sum of the dimensions of the spaces `E a`, or
`1` if this sum is `0`, for all the times `u` and `N`, every event `F` known when the action of
round `u` is chosen, and every `v ≥ 0`,
`P(F ∩ {∃ n ≤ N, v ≤ ‖M(u + n) - M(u)‖}) ≤ 2 D exp (-min (v ^ 2 / N) v / (2 D max V b)) P(F)`,
where the norm of a vector of the product of the `E a` is the largest norm of its coordinates. The
bound does not depend on the algorithm.

Under the same condition, the linear combinations of the coordinates of the noise are martingales,
and the empirical means of the statistics (`Learning.statMean`) concentrate around the means `m a`.
If the sampling rule explores, in the sense that every arm has at least `√k / 2` pulls after `k`
rounds, as for D-tracking, then the time after which the empirical means stay in a ball around `m`
has a bounded expectation.

For arms in exponential families, with natural parameters in the interiors of the sets of integrable
exponential moments, the statistics centered at their means satisfy this condition, with parameters
that are uniform on the compact sets of natural parameters. Gaussian and other sub-Gaussian
statistics satisfy it with `b = 0`.

## Main statements

* `Learning.IsAlgEnvSeq.hasBernsteinIncrements_statNoise_bandit`: the increments of the noise of
  sub-exponential statistics have Bernstein tails given the past.
* `Learning.exists_forall_hasBernsteinIncrements_statNoise_exponentialFamilyMeasure`: for arms in
  exponential families, with natural parameters in compact sets.
* `Learning.IsAlgEnvSeq.martingale_sum_apply_statNoise_bandit`: for sub-exponential statistics and
  continuous linear forms `G a`, the process `∑ a, G a (M(n) a)` is a martingale.
* `Learning.IsAlgEnvSeq.measure_exists_le_mul_inner_statNoise_sub_le_bandit`: if `⟪u, T a - m a⟫` is
  sub-exponential with the parameters `(V, b)` under the law of the arm `a` and `b |l| ≤ 1`, then
  `P(∃ n, x ≤ l ⟪u, M(n) a⟫ - V l² / 2 N_a(n)) ≤ exp (-x)`.
* `Learning.IsAlgEnvSeq.measure_exists_le_pullCount_and_lt_inner_statMean_sub_le_bandit`,
  `Learning.IsAlgEnvSeq.measure_exists_le_pullCount_and_lt_norm_statMean_sub_le_bandit`:
  exponential bounds on the probability that, after at least `x` pulls of the arm `a`, the error of
  the empirical mean is more than `η ≥ 0` in a direction `u` such that `⟪u, T a - m a⟫` is
  sub-exponential, and that its norm is more than `ε > 0` if this holds for all unit vectors `u`.
* `Learning.exists_forall_tsum_measure_exists_notMem_closedBall_statMean_le_bandit`: if moreover
  every arm has at least `√k / 2` pulls after every number `k ≥ k₀` of rounds, then the last time at
  which the vector of the empirical means is outside the ball of radius `ε > 0` around `m` has an
  expectation bounded by a constant that does not depend on the algorithm, on the laws of the arms
  or on `m`.

## Implementation notes

The maximal inequality is adapted from
`EValuesResearch/Results/SecondOrderIdentification/ExpFamilyNoise.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the condition on the statistics is
`∫ exp ⟪u, T a - m a⟫ ∂(ν a) ≤ exp (C ‖u‖ ^ 2)` for `‖u‖ ≤ s₀`. This is the condition here with
`V = 2 C` and `b = 1 / s₀`. The martingales and the concentration of the empirical means are adapted
from the same file at commit `5f516c4`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Sections 5 and 8.
-/

public section

open MeasureTheory ProbabilityTheory Finset LMLExplore Module TauCeti

open scoped ENNReal NNReal RealInnerProductSpace

namespace Learning

variable {α 𝓨 : Type*} [Fintype α] [DecidableEq α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {m𝓨 : MeasurableSpace 𝓨} {E : α → Type*}
  [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [∀ a, FiniteDimensional ℝ (E a)] [∀ a, MeasurableSpace (E a)] [∀ a, BorelSpace (E a)]
  {T : (a : α) → 𝓨 → E a} {m : (a : α) → E a}

/-- **The increments of the noise of the statistics of the arms have Bernstein tails given the
past.** Along a run, under a finite measure, of any algorithm against the stochastic bandit
`Environment.bandit ν` with finitely many arms, let `T a` be measurable statistics with values in
finite-dimensional real inner product spaces `E a`. If `⟪u, T a - m a⟫` is sub-exponential with the
parameters `(V, b)` under `ν a` for every arm `a` and every unit vector `u`, then the increments of
the noise `statNoise T m A Y` have Bernstein tails given the past and the action of the current
round, with the constants `2 D` and `1 / (2 D max V b)`, where `D` is the maximum of `1` and the sum
of the dimensions of the spaces `E a`. -/
theorem IsAlgEnvSeq.hasBernsteinIncrements_statNoise_bandit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨} {ν : Kernel α 𝓨}
    [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hT : ∀ a, Measurable (T a)) {V b : ℝ}
    (hTV : ∀ a u, ‖u‖ = 1 → HasSubexponentialMGF (fun y ↦ ⟪u, T a y - m a⟫) V b (ν a)) :
    HasBernsteinIncrements h.filtrationAction (statNoise T m A Y)
      ((max 1 (∑ a, finrank ℝ (E a)) : ℕ) * 2)
      ((2 * max V b)⁻¹ / (max 1 (∑ a, finrank ℝ (E a)) : ℕ)) P := by
  -- the parameter `V` can be replaced by its positive part
  wlog hV : 0 ≤ V generalizing V
  · replace hV := (not_le.1 hV).le
    refine (this (V := 0) (fun a u hu ↦ (hTV a u hu).mono hV le_rfl) le_rfl).mono le_rfl ?_
    gcongr ?_ / _
    rcases le_or_gt b 0 with hb | hb
    · exact (inv_nonpos.2 (by linarith [max_le hV hb])).trans (by positivity)
    · rw [max_eq_right hb.le, max_eq_right (hV.trans hb.le)]
  have key := HasBernsteinIncrements.of_forall_inner (ℱ := h.filtrationAction) (μ := P)
    (M := statNoise T m A Y) (fun a ↦ stdOrthonormalBasis ℝ (E a)) (A := 2) (c := (2 * max V b)⁻¹)
    one_le_two (by positivity) fun a i ↦ ?_
  · simpa only [Fintype.card_fin] using key
  -- each coordinate of the noise is a sum over the rounds of a function of the arm and the feedback
  set e := stdOrthonormalBasis ℝ (E a) i
  set f : α → 𝓨 → ℝ := fun c y ↦ if c = a then ⟪e, T a y - m a⟫ else 0
  have hf : Measurable (Function.uncurry f) :=
    .ite (measurable_fst (measurableSet_singleton a))
      ((((hT a).sub_const (m a)).const_inner (c := e)).comp measurable_snd) measurable_const
  have hfV (c : α) : HasSubexponentialMGF (f c) V b (ν c) := by
    rcases eq_or_ne c a with rfl | hc
    · simpa [f] using hTV c e ((stdOrthonormalBasis ℝ (E c)).norm_eq_one i)
    · simpa [f, hc] using HasSubexponentialMGF.fun_zero.mono hV le_rfl
  convert h.hasBernsteinIncrements_sum_bandit hf hfV using 3 with n ω
  simp only [statNoise_apply, sumRewards, inner_sum, f, apply_ite (⟪e, ·⟫), inner_zero_right]

/-- **The increments of the noise of a bandit with arms in exponential families have Bernstein tails
given the past, uniformly on compact sets.** Let the statistics `T a` of finitely many arms be
measurable, with values in finite-dimensional real inner product spaces `E a`, and let `K a` be
compact sets of natural parameters in the interiors of `naturalParameterSpace (ρ a) (T a)`. There is
a constant `c > 0` such that, along every run, under a finite measure, of any algorithm against a
stochastic bandit whose arms have the laws of natural parameters `η a ∈ K a`, the increments of the
noise of the statistics, centered at their means, have Bernstein tails given the past and the action
of the current round, with the constants `2 D` and `c`, where `D` is the maximum of `1` and the sum
of the dimensions of the spaces `E a`. -/
theorem exists_forall_hasBernsteinIncrements_statNoise_exponentialFamilyMeasure {ρ : α → Measure 𝓨}
    (hT : ∀ a, Measurable (T a)) {K : (a : α) → Set (E a)} (hK : ∀ a, IsCompact (K a))
    (hKρ : ∀ a, K a ⊆ interior (naturalParameterSpace (ρ a) (T a))) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      (alg : Algorithm Unit α 𝓨) (ν : Kernel α 𝓨) [IsMarkovKernel ν] (O : ℕ → Ω → Unit)
      (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨) (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
      (η : (a : α) → E a),
      (∀ a, η a ∈ K a) → (∀ a, ν a = exponentialFamilyMeasure (ρ a) (T a) (η a)) →
        HasBernsteinIncrements h.filtrationAction
          (statNoise T (fun a ↦ (ρ a).vecMeanMap (T a) (η a)) A Y)
          ((max 1 (∑ a, finrank ℝ (E a)) : ℕ) * 2) c P := by
  obtain ⟨V, hV, b, hb, hTV⟩ :=
    Measure.exists_forall_forall_hasSubexponentialMGF_inner_sub_vecMeanMap hK hKρ
  refine ⟨(2 * max V b)⁻¹ / (max 1 (∑ a, finrank ℝ (E a)) : ℕ), by positivity, ?_⟩
  intro Ω _ P _ alg ν _ O A Y h η hη hν
  exact h.hasBernsteinIncrements_statNoise_bandit hT fun a u hu ↦ by
    simpa only [hν a] using hTV a (η a) (hη a) u hu

/-! ### The linear combinations of the noise -/

/-- **The linear combinations of the noise of the statistics are martingales.** Along a run, under a
finite measure, of any algorithm against the stochastic bandit `Environment.bandit ν` with finitely
many arms, let `T a` be measurable statistics with values in finite-dimensional real inner product
spaces `E a`. If `⟪u, T a - m a⟫` is sub-exponential with the parameters `(V, b)` under `ν a` for
every arm `a` and every unit vector `u`, then for all continuous linear forms `G a` on `E a`, the
process `∑ a, G a (M(n) a)`, for the noise `M = statNoise T m A Y`, is a martingale for the
filtration of the past and the action of the current round. -/
theorem IsAlgEnvSeq.martingale_sum_apply_statNoise_bandit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨} {ν : Kernel α 𝓨}
    [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (hT : ∀ a, Measurable (T a)) {V b : ℝ}
    (hTV : ∀ a u, ‖u‖ = 1 → HasSubexponentialMGF (fun y ↦ ⟪u, T a y - m a⟫) V b (ν a))
    (G : (a : α) → E a →L[ℝ] ℝ) :
    Martingale (fun n ω ↦ ∑ a, G a (statNoise T m A Y n ω a)) h.filtrationAction P := by
  -- the centered statistics are integrable with mean zero, since their coordinates are
  have hTV' (a : α) (i : Fin (finrank ℝ (E a))) :=
    hTV a _ ((stdOrthonormalBasis ℝ (E a)).norm_eq_one i)
  have hsum (a : α) := funext fun y ↦ ((stdOrthonormalBasis ℝ (E a)).sum_repr' (T a y - m a)).symm
  have hint (a : α) : Integrable (fun y ↦ T a y - m a) (ν a) := by
    rw [hsum a]
    exact integrable_finsetSum _ fun i _ ↦ (hTV' a i).integrable.smul_const _
  have hzero (a : α) : ∫ y, (T a y - m a) ∂(ν a) = 0 := by
    rw [hsum a, integral_finsetSum _ fun i _ ↦ (hTV' a i).integrable.smul_const _]
    exact sum_eq_zero fun i _ ↦ by rw [integral_smul_const, (hTV' a i).integral_eq_zero, zero_smul]
  have key := h.martingale_sum_comp_action_feedback_bandit (g := fun p ↦ G p.1 (T p.1 p.2 - m p.1))
    (measurable_from_prod_countable_right fun a ↦
      (G a).measurable.comp ((hT a).sub_const (m a))).stronglyMeasurable
    (fun a ↦ (G a).integrable_comp (hint a)) fun a ↦ by
      rw [(G a).integral_comp_comm (hint a), hzero, map_zero]
  convert key using 3 with n ω
  exact sum_apply_statNoise fun a ↦ (G a : E a →+ ℝ)

/-! ### Concentration of the empirical means -/

omit [Fintype α] [∀ a, FiniteDimensional ℝ (E a)] in
/-- **An exponential inequality for a linear form of the noise of an arm.** Along a run, under a
finite measure, of any algorithm against the stochastic bandit `Environment.bandit ν`, let `T a` be
a measurable statistic of the arm `a`, and let `u` be a vector such that `⟪u, T a - m a⟫` is
sub-exponential with the parameters `(V, b)` under `ν a`. If `b |l| ≤ 1`, then the probability that
`l ⟪u, M(n) a⟫ ≥ V l² / 2 N_a(n) + x` for some `n`, where `M = statNoise T m A Y` is the noise and
`N_a(n)` the number of pulls of `a`, is at most `exp (-x)`, up to the mass of the measure. -/
lemma IsAlgEnvSeq.measure_exists_le_mul_inner_statNoise_sub_le_bandit {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨}
    {ν : Kernel α 𝓨} [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {a : α} (hT : Measurable (T a)) {u : E a}
    {V b l : ℝ} (hTV : HasSubexponentialMGF (fun y ↦ ⟪u, T a y - m a⟫) V b (ν a))
    (hl : b * |l| ≤ 1) (x : ℝ) :
    P {ω | ∃ n, x ≤ l * ⟪u, statNoise T m A Y n ω a⟫ - V * l ^ 2 / 2 * pullCount A a n ω} ≤
      ENNReal.ofReal (Real.exp (-x)) * P Set.univ := by
  have hu : Measurable fun y ↦ ⟪u, T a y - m a⟫ :=
    (innerSL ℝ u).measurable.comp (hT.sub_const (m a))
  set f : α → 𝓨 → ℝ := fun c y ↦ if c = a then l * ⟪u, T a y - m a⟫ - V * l ^ 2 / 2 else 0
  have hf : Measurable (Function.uncurry f) :=
    .ite (measurable_fst (measurableSet_singleton a))
      (((hu.comp measurable_snd).const_mul l).sub_const _) measurable_const
  have hf1 (c : α) : ∫⁻ y, ENNReal.ofReal (Real.exp (f c y)) ∂(ν c) ≤ 1 := by
    rcases eq_or_ne c a with rfl | hc
    · simpa [f] using (hasMGFBound_iff_lintegral_exp_mul_sub_le_one hu.aemeasurable).1
        (hasMGFBound_iff_hasSubexponentialMGF.2 hTV) l hl
    · simp [f, hc]
  have key := h.measure_inter_exists_le_sum_le_bandit hf hf1 (u := 0) .univ x
  have hsum (n : ℕ) (ω : Ω) : ∑ k ∈ range n, f (A k ω) (Y k ω) =
      l * ⟪u, statNoise T m A Y n ω a⟫ - V * l ^ 2 / 2 * pullCount A a n ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, statNoise_add_one, pullCount_add_one, Pi.add_apply, inner_add_right]
      by_cases hA : A n ω = a
      · obtain rfl := hA
        simp only [f, ite_true, Pi.single_eq_same]
        push_cast
        ring
      · simp [f, hA]
  simpa only [zero_add, Set.univ_inter, hsum] using key

omit [Fintype α] [∀ a, FiniteDimensional ℝ (E a)] in
/-- **Concentration of a coordinate of the empirical mean of a statistic.** Along a run, under a
finite measure, of any algorithm against the stochastic bandit `Environment.bandit ν`, let `T a` be
a measurable statistic of the arm `a`, and let `u` be a vector such that `⟪u, T a - m a⟫` is
sub-exponential with the parameters `V > 0` and `b > 0` under `ν a`. For `η ≥ 0`, the probability
that after some number of rounds the arm has at least `x` pulls and the error of its empirical mean
in the direction `u` is more than `η` is at most `exp (-min (η² / V) (η / b) x / 2)`, up to the mass
of the measure. The bound does not depend on the algorithm. -/
theorem IsAlgEnvSeq.measure_exists_le_pullCount_and_lt_inner_statMean_sub_le_bandit {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨}
    {ν : Kernel α 𝓨} [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {a : α} (hT : Measurable (T a)) {u : E a}
    {V b η : ℝ} (hV : 0 < V) (hb : 0 < b)
    (hTV : HasSubexponentialMGF (fun y ↦ ⟪u, T a y - m a⟫) V b (ν a)) (hη : 0 ≤ η) (x : ℝ) :
    P {ω | ∃ n, x ≤ pullCount A a n ω ∧ η < ⟪u, statMean T A Y n ω a - m a⟫} ≤
      ENNReal.ofReal (Real.exp (-(min (η ^ 2 / V) (η / b) * x / 2))) * P Set.univ := by
  -- the parameter of the exponential inequality
  set l := min (η / V) (1 / b)
  have hl : 0 ≤ l := by positivity
  have hbl : b * l ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans_eq
    (mul_one_div_cancel hb.ne')
  have hVl : V * l ≤ η := (mul_le_mul_of_nonneg_left (min_le_left _ _) hV.le).trans_eq
    (mul_div_cancel₀ η hV.ne')
  have hlη : min (η ^ 2 / V) (η / b) = l * η := by
    rw [min_mul_of_nonneg _ _ hη]
    congr 1 <;> ring
  have key := h.measure_exists_le_mul_inner_statNoise_sub_le_bandit hT hTV (l := l)
    (by rwa [abs_of_nonneg hl]) (l * η * x / 2)
  rw [hlη]
  refine le_trans (measure_mono ?_) key
  rintro ω ⟨n, hn, hlt⟩
  refine ⟨n, ?_⟩
  rw [← pullCount_smul_statMean_sub, inner_smul_right]
  have hN : (0 : ℝ) ≤ pullCount A a n ω := Nat.cast_nonneg _
  calc l * η * x / 2
  _ ≤ l * η * pullCount A a n ω / 2 := by gcongr
  _ = l * (pullCount A a n ω * η) - η * l / 2 * pullCount A a n ω := by ring
  _ ≤ l * (pullCount A a n ω * ⟪u, statMean T A Y n ω a - m a⟫) -
      V * l * l / 2 * pullCount A a n ω := by gcongr
  _ = _ := by ring

omit [Fintype α] in
/-- **Concentration of the empirical mean of a statistic.** Along a run, under a finite measure, of
any algorithm against the stochastic bandit `Environment.bandit ν`, let `T a` be a measurable
statistic of the arm `a`, with values in a real inner product space of dimension `d`, such that
`⟪u, T a - m a⟫` is sub-exponential with the parameters `V > 0` and `b > 0` under `ν a` for every
unit vector `u`. For `ε > 0`, the probability that after some number of rounds the arm has at least
`x` pulls and its empirical mean is at a distance more than `ε` of `m a` is at most
`2 d exp (-min (η² / V) (η / b) x / 2)`, with `η = ε / √d`, up to the mass of the measure. The bound
does not depend on the algorithm. -/
theorem IsAlgEnvSeq.measure_exists_le_pullCount_and_lt_norm_statMean_sub_le_bandit {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨}
    {ν : Kernel α 𝓨} [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {a : α} (hT : Measurable (T a)) {V b : ℝ}
    (hV : 0 < V) (hb : 0 < b)
    (hTV : ∀ u, ‖u‖ = 1 → HasSubexponentialMGF (fun y ↦ ⟪u, T a y - m a⟫) V b (ν a)) {ε : ℝ}
    (hε : 0 < ε) (x : ℝ) :
    P {ω | ∃ n, x ≤ pullCount A a n ω ∧ ε < ‖statMean T A Y n ω a - m a‖} ≤
      2 * finrank ℝ (E a) * ENNReal.ofReal (Real.exp (-(min ((ε / √(finrank ℝ (E a))) ^ 2 / V)
        (ε / √(finrank ℝ (E a)) / b) * x / 2))) * P Set.univ := by
  set d := finrank ℝ (E a)
  set η := ε / √d
  set e := stdOrthonormalBasis ℝ (E a)
  set S : ℝ → Fin d → Set Ω := fun s i ↦
    {ω | ∃ n, x ≤ pullCount A a n ω ∧ η < ⟪s • e i, statMean T A Y n ω a - m a⟫}
  have hS {s : ℝ} (hs : |s| = 1) (i : Fin d) : P (S s i) ≤
      ENNReal.ofReal (Real.exp (-(min (η ^ 2 / V) (η / b) * x / 2))) * P Set.univ :=
    h.measure_exists_le_pullCount_and_lt_inner_statMean_sub_le_bandit hT hV hb
      (hTV _ (by rw [norm_smul, Real.norm_eq_abs, hs, e.norm_eq_one, one_mul])) (by positivity) x
  calc P {ω | ∃ n, x ≤ pullCount A a n ω ∧ ε < ‖statMean T A Y n ω a - m a‖}
  _ ≤ P (⋃ i, (S 1 i ∪ S (-1) i)) := by
    refine measure_mono fun ω ⟨n, hn, hlt⟩ ↦ ?_
    obtain ⟨i, hi⟩ := e.exists_div_sqrt_card_lt_norm_inner hε.le hlt
    rw [Fintype.card_fin, Real.norm_eq_abs, lt_abs] at hi
    exact Set.mem_iUnion.2 ⟨i, hi.imp (fun hi ↦ ⟨n, hn, by rwa [one_smul]⟩)
      fun hi ↦ ⟨n, hn, by rwa [neg_one_smul, inner_neg_left]⟩⟩
  _ ≤ ∑ i, (P (S 1 i) + P (S (-1) i)) :=
    (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun i _ ↦ measure_union_le _ _)
  _ ≤ ∑ _i : Fin d, 2 *
      (ENNReal.ofReal (Real.exp (-(min (η ^ 2 / V) (η / b) * x / 2))) * P Set.univ) :=
    sum_le_sum fun i _ ↦ (add_le_add (hS abs_one i) (hS (by simp) i)).trans_eq (two_mul _).symm
  _ = _ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **The empirical means of the statistics stay near the means after forced exploration.** Let
`T a` be measurable statistics of finitely many arms, with values in finite-dimensional real inner
product spaces `E a`, and let `b, ε > 0`. There is a constant `K` such that, along every run of any
algorithm against a stochastic bandit `Environment.bandit ν`, if `⟪u, T a - m a⟫` is sub-exponential
with the parameters `(V, b)` under `ν a` for every arm `a` and every unit vector `u`, and if every
arm has at least `√k / 2` pulls after every number `k ≥ k₀` of rounds, almost surely, then the sum
over `n` of the probabilities that the vector of the empirical means is at a distance more than `ε`
of `m` after some number `k ≥ n` of rounds is at most `K`. The distance is the one of the product,
the largest distance of a coordinate. -/
theorem exists_forall_tsum_measure_exists_notMem_closedBall_statMean_le_bandit (V : ℝ) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (k₀ : ℕ) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {alg : Algorithm Unit α 𝓨} {ν : Kernel α 𝓨} [IsMarkovKernel ν] {O : ℕ → Ω → Unit}
      {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {T : (a : α) → 𝓨 → E a} {m : (a : α) → E a},
      IsAlgEnvSeq O A Y alg (Environment.bandit ν) P → (∀ a, Measurable (T a)) →
      (∀ a u, ‖u‖ = 1 → HasSubexponentialMGF (fun y ↦ ⟪u, T a y - m a⟫) V b (ν a)) →
      (∀ᵐ ω ∂P, ∀ k ≥ k₀, ∀ a, √(k : ℝ) / 2 ≤ pullCount A a k ω) →
      ∑' n, P {ω | ∃ k ≥ n, statMean T A Y k ω ∉ Metric.closedBall m ε} ≤ K := by
  set c : α → ℝ := fun a ↦ min ((ε / √(finrank ℝ (E a))) ^ 2 / max V 1)
    (ε / √(finrank ℝ (E a)) / b)
  set g : ℕ → ℝ≥0∞ := fun n ↦ ∑ a, 2 * finrank ℝ (E a) *
    ENNReal.ofReal (Real.exp (-(c a * (√(n : ℝ) / 2) / 2)))
  have hg : ∑' n, g n ≠ ∞ := by
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine ENNReal.sum_ne_top.2 fun a _ ↦ ?_
    rw [ENNReal.tsum_mul_left]
    rcases eq_or_ne (finrank ℝ (E a)) 0 with hd | hd
    · simp [hd]
    have hc : 0 < c a := by
      have := Nat.pos_of_ne_zero hd
      positivity
    have h := Real.summable_exp_neg_mul_rpow (c := c a / 4) (by positivity) one_half_pos
    refine ENNReal.mul_ne_top (by finiteness) ?_
    convert h.tsum_ofReal_ne_top using 5 with n
    rw [← Real.sqrt_eq_rpow]
    ring
  refine ⟨(k₀ + ∑' n, g n).toNNReal, ?_⟩
  intro Ω _ P _ alg ν _ O A Y T m h hT hTV hN
  rw [ENNReal.coe_toNNReal (by finiteness),
    ← CompleteLattice.summable.sum_add_tsum_nat_add' (k := k₀)]
  refine add_le_add ((sum_le_sum fun _ _ ↦ prob_le_one).trans_eq (by simp)) ?_
  refine (tsum_le_tsum fun n ↦ ?_).trans (tsum_comp_le_tsum_of_injective (add_left_injective k₀) g)
  have hconc (a : α) := h.measure_exists_le_pullCount_and_lt_norm_statMean_sub_le_bandit (hT a)
    (lt_max_of_lt_right one_pos) hb (fun u hu ↦ (hTV a u hu).mono (le_max_left V 1) le_rfl) hε
    (√((n + k₀ : ℕ) : ℝ) / 2)
  simp only [measure_univ, mul_one] at hconc
  refine le_trans (measure_mono_ae ?_) ((measure_iUnion_fintype_le P _).trans
    (sum_le_sum fun a _ ↦ hconc a))
  filter_upwards [hN] with ω hω ⟨k, hk, hball⟩
  obtain ⟨a, ha⟩ : ∃ a, ε < ‖statMean T A Y k ω a - m a‖ := by
    by_contra! hcon
    exact hball (mem_closedBall_iff_norm.2 ((pi_norm_le_iff_of_nonneg hε.le).2 hcon))
  refine Set.mem_iUnion.2 ⟨a, k, le_trans ?_ (hω k ((Nat.le_add_left _ _).trans hk) a), ha⟩
  gcongr

end Learning
