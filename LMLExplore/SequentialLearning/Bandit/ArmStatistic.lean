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
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.SubExponential
import LMLExplore.SequentialLearning.Bandit.Feedback
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The noise of the statistics of the arms in a stochastic bandit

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

For arms in exponential families, with natural parameters in the interiors of the sets of integrable
exponential moments, the statistics centered at their means satisfy this condition, with parameters
that are uniform on the compact sets of natural parameters. Gaussian and other sub-Gaussian
statistics satisfy it with `b = 0`.

## Main statements

* `Learning.IsAlgEnvSeq.hasBernsteinIncrements_statNoise_bandit`: the increments of the noise of
  sub-exponential statistics have Bernstein tails given the past.
* `Learning.exists_forall_hasBernsteinIncrements_statNoise_exponentialFamilyMeasure`: for arms in
  exponential families, with natural parameters in compact sets.

## Implementation notes

The maximal inequality is adapted from
`EValuesResearch/Results/SecondOrderIdentification/ExpFamilyNoise.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the condition on the statistics is
`∫ exp ⟪u, T a - m a⟫ ∂(ν a) ≤ exp (C ‖u‖ ^ 2)` for `‖u‖ ≤ s₀`. This is the condition here with
`V = 2 C` and `b = 1 / s₀`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 8.
-/

public section

open MeasureTheory ProbabilityTheory Finset LMLExplore Module TauCeti

open scoped RealInnerProductSpace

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

end Learning
