/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LMLExplore.SequentialLearning.Algorithm

import LMLExplore.Probability.Martingale.Hoeffding

/-!
# Deviations of the actions of a run from the policies

Along a run of an algorithm against any environment, the action `A k` of round `k` has, given the
past (the history of the first `k` rounds and the observation of round `k`), the law
`alg.policy k (past)`. A bounded function `g k (past, A k)` of the past and of the action therefore
has conditional mean `∫ x, g k (past, x) ∂(alg.policy k (past))`, and its deviations from these
conditional means are martingale differences, whose sum the Azuma–Hoeffding inequality bounds.

For the indicator of an arm `c`, the sum of the functions is the number of pulls `N_c(n)` of `c`
before round `n`, and the sum of the conditional means is the cumulative probability
`Ψ_c(n) = ∑ k < n, P(A k = c | past)` of playing `c`: the pull counts concentrate around the
cumulative probabilities of playing the arms, at the scale `√n`, whatever the algorithm. This is how
the analyses of randomized sampling rules, such as the Top Two rules of best arm identification,
pass from the probabilities of playing the arms, which the rule controls, to the pull counts.

## Main statements

* `Learning.IsAlgEnvSeq.measureReal_le_abs_sum_integral_policy_sub_le`: for `g k` with values in
  `[a k, b k]`, the Azuma–Hoeffding bound
  `P(ε ≤ |∑ k < n, (∫ x, g k (past, x) ∂(alg.policy k (past)) - g k (past, A k))|)
    ≤ 2 exp (-2 ε ^ 2 / ∑ k < n, (b k - a k) ^ 2)`.
* `Learning.IsAlgEnvSeq.measureReal_le_abs_pullCount_sub_sum_policy_le`: for an arm `c`,
  `P(ε ≤ |N_c(n) - ∑ k < n, P(A k = c | past)|) ≤ 2 exp (-2 ε ^ 2 / n)`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real

namespace Learning

variable {𝓞 𝓐 𝓨 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {alg : Algorithm 𝓞 𝓐 𝓨}
  {env : Environment 𝓞 𝓐 𝓨} {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → 𝓞}
  {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- **Azuma–Hoeffding inequality for the actions of a run.** Along a run of an algorithm against
any environment, let `g k` be measurable functions of the past (the history of the first `k` rounds
and the observation of round `k`) and of an action, with values in `[a k, b k]`. Then for `ε ≥ 0`,
the sum of the deviations of `g k (past, A k)` from their conditional means
`∫ x, g k (past, x) ∂(alg.policy k (past))` satisfies
`P(ε ≤ |∑ k < n, (∫ x, g k (past, x) ∂(alg.policy k (past)) - g k (past, A k))|)
  ≤ 2 exp (-2 ε ^ 2 / ∑ k < n, (b k - a k) ^ 2)`. -/
theorem IsAlgEnvSeq.measureReal_le_abs_sum_integral_policy_sub_le [StandardBorelSpace 𝓐]
    [Nonempty 𝓐] (h : IsAlgEnvSeq O A Y alg env P)
    {g : (k : ℕ) → (Hist 𝓞 𝓐 𝓨 k × 𝓞) × 𝓐 → ℝ} (hg : ∀ k, Measurable (g k)) {a b : ℕ → ℝ}
    (hgab : ∀ k z, g k z ∈ Set.Icc (a k) (b k)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ k ∈ range n,
        (∫ x, g k ((history O A Y k ω, O k ω), x) ∂(alg.policy k (history O A Y k ω, O k ω)) -
          g k ((history O A Y k ω, O k ω), A k ω))|} ≤
      2 * exp (-2 * ε ^ 2 / ∑ k ∈ range n, (b k - a k) ^ 2) := by
  -- the past and the action of round `k` are known when the action of round `k` is chosen, hence
  -- at the start of round `k + 1`
  have hpast (k : ℕ) : Measurable[h.filtrationAction k]
      fun ω ↦ ((history O A Y k ω, O k ω), A k ω) := by
    rw [h.filtrationAction_eq_comap]
    exact measurable_iff_comap_le.2 le_rfl
  have hX (k : ℕ) : Measurable[h.filtrationObs (k + 1)]
      fun ω ↦ g k ((history O A Y k ω, O k ω), A k ω) :=
    ((hg k).comp (hpast k)).mono
      ((h.filtrationAction_le_filtration k).trans (h.filtration_le_filtrationObs_succ k)) le_rfl
  have hce (k : ℕ) : P[fun ω ↦ g k ((history O A Y k ω, O k ω), A k ω) | h.filtrationObs k]
      =ᵐ[P] fun ω ↦ ∫ x, g k ((history O A Y k ω, O k ω), x)
        ∂(alg.policy k (history O A Y k ω, O k ω)) :=
    h.condExp_comp_action k (hg k).stronglyMeasurable
      (.of_mem_Icc (a k) (b k) ((hX k).mono (h.filtrationObs.le _) le_rfl).aemeasurable
        (.of_forall fun ω ↦ hgab k _))
  have hset : {ω | ε ≤ |∑ k ∈ range n,
        (P[fun ω ↦ g k ((history O A Y k ω, O k ω), A k ω) | h.filtrationObs k] ω -
          g k ((history O A Y k ω, O k ω), A k ω))|} =ᵐ[P]
      {ω | ε ≤ |∑ k ∈ range n,
        (∫ x, g k ((history O A Y k ω, O k ω), x) ∂(alg.policy k (history O A Y k ω, O k ω)) -
          g k ((history O A Y k ω, O k ω), A k ω))|} := by
    filter_upwards [ae_all_iff.2 hce] with ω hω
    rw [sum_congr rfl fun k _ ↦ congrArg (· - g k ((history O A Y k ω, O k ω), A k ω)) (hω k)]
  rw [← measureReal_congr hset]
  exact LMLExplore.measureReal_le_abs_sum_condExp_sub_le hX n
    (fun k _ ↦ .of_forall fun ω ↦ hgab k _) hε

/-- **Concentration of the pull counts around the cumulative probabilities of playing an arm.**
Along a run of an algorithm against any environment, for an arm `c`, the number of pulls `N_c(n)`
of `c` before round `n` and the cumulative probability `∑ k < n, P(A k = c | past)` of playing `c`,
where `P(A k = c | past)` is the mass of `{c}` under the policy of round `k` at the past of round
`k`, satisfy `P(ε ≤ |N_c(n) - ∑ k < n, P(A k = c | past)|) ≤ 2 exp (-2 ε ^ 2 / n)` for `ε ≥ 0`. -/
theorem IsAlgEnvSeq.measureReal_le_abs_pullCount_sub_sum_policy_le [DecidableEq 𝓐]
    [MeasurableSingletonClass 𝓐] [StandardBorelSpace 𝓐] [Nonempty 𝓐]
    (h : IsAlgEnvSeq O A Y alg env P) (c : 𝓐) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(pullCount A c n ω : ℝ) -
        ∑ k ∈ range n, (alg.policy k (history O A Y k ω, O k ω)).real {c}|} ≤
      2 * exp (-2 * ε ^ 2 / n) := by
  -- the indicator of `c`, as a function of the past and the action
  set g : (k : ℕ) → (Hist 𝓞 𝓐 𝓨 k × 𝓞) × 𝓐 → ℝ := fun _ z ↦ ({c} : Set 𝓐).indicator 1 z.2
  have hg (k : ℕ) : Measurable (g k) :=
    (measurable_one.indicator (measurableSet_singleton c)).comp measurable_snd
  have hgab (k : ℕ) (z : (Hist 𝓞 𝓐 𝓨 k × 𝓞) × 𝓐) : g k z ∈ Set.Icc 0 1 := by
    by_cases hz : z.2 = c <;> simp [g, hz]
  have h_eq (ω : Ω) : ∑ k ∈ range n,
      (∫ x, g k ((history O A Y k ω, O k ω), x) ∂(alg.policy k (history O A Y k ω, O k ω)) -
        g k ((history O A Y k ω, O k ω), A k ω)) =
      ∑ k ∈ range n, (alg.policy k (history O A Y k ω, O k ω)).real {c} -
        (pullCount A c n ω : ℝ) := by
    rw [sum_sub_distrib, pullCount_eq_sum]
    push_cast
    congr 1
    · exact sum_congr rfl fun k _ ↦ integral_indicator_one (measurableSet_singleton c)
    · exact sum_congr rfl fun k _ ↦ by by_cases hk : A k ω = c <;> simp [g, hk]
  have h_bound := h.measureReal_le_abs_sum_integral_policy_sub_le hg hgab n hε
  simp only [h_eq, abs_sub_comm, sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one] at h_bound
  exact h_bound

end Learning
