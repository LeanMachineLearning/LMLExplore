/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Optimality
public import LMLExplore.MarkovDecisionProcess.StateMatrix
import LMLExplore.MarkovDecisionProcess.MarkovPolicy

/-!
# Sensitive discount optimality and Blackwell optimality

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP. The discounted criterion depends on the discount factor `γ`, and
when the future matters more and more, `γ ↑ 1`, it is natural to ask for policies that remain
optimal, or nearly so, for all discount factors close to `1`. These criteria refine the
average-reward criterion: on a finite state space, the discounted value of a stationary policy
grows like `(1 - γ)⁻¹` times its gain, and the finer criteria also compare the lower-order terms
of its Laurent expansion.

* An algorithm `alg` is **`n`-discount optimal**, for an integer `n`, if for every algorithm
  `alg'` and every initial state `s`,
  `liminf_{γ ↑ 1} (1 - γ) ^ (-n) (v^alg_γ s - v^alg'_γ s) ≥ 0`, where `v^alg_γ s` is the
  discounted value of the runs of `alg` from `s`. We state the `liminf` in the equivalent form:
  for every `ε > 0`, eventually as `γ ↑ 1`, `(1 - γ) ^ (-n) (v^alg_γ s - v^alg'_γ s) ≥ -ε`.
  An `n`-discount optimal algorithm is `m`-discount optimal for every `m ≤ n`.
* An algorithm is **Blackwell optimal** if it is optimal for every discount factor in a left
  neighbourhood of `1`: eventually as `γ ↑ 1`, its discounted value from every state is at least
  that of every algorithm. A Blackwell optimal algorithm is `n`-discount optimal for every `n`.

The main result is Blackwell's theorem: an MDP with finitely many states and actions and bounded
rewards has a Blackwell optimal deterministic stationary policy. For every `γ < 1` some
deterministic stationary policy is optimal. There are finitely many such policies, and as
`γ ↑ 1` their values at each state compare in a fixed way, because they are rational functions of
`γ` (`Learning.MDP.eventually_trichotomy_value`). A policy optimal at one discount factor close
enough to `1` is therefore optimal at all of them.

## Main definitions

* `Learning.MDP.IsNDiscountOptimal M n alg`: `alg` is `n`-discount optimal [P, (10.1.1)].
* `Learning.MDP.IsBlackwellOptimal M alg`: `alg` is Blackwell optimal [P, §10.1].

## Main statements

* `Learning.MDP.IsNDiscountOptimal.mono`: an `n`-discount optimal algorithm is `m`-discount
  optimal for `m ≤ n` [P, Proposition 10.1.1].
* `Learning.MDP.IsBlackwellOptimal.isNDiscountOptimal`: a Blackwell optimal algorithm is
  `n`-discount optimal for every `n` [P, Theorem 10.1.5].
* `Learning.MDP.isBlackwellOptimal_iff_eventually_runValue_eq_optValue`: with bounded rewards, an
  algorithm is Blackwell optimal if and only if its value from every state is the optimal value
  for all discount factors close to `1`.
* `Learning.MDP.isBlackwellOptimal_markov_const_iff`: with bounded rewards, a stationary policy
  is Blackwell optimal if and only if its value is the optimal value for all discount factors
  close to `1`.
* `Learning.MDP.exists_isBlackwellOptimal`: with finitely many states, measurable singletons,
  finitely many actions, at least one action and bounded rewards, there is a Blackwell optimal
  measurable deterministic stationary policy [P, Theorem 10.1.4].

## Implementation notes

[P] states these criteria for policies that may depend on the history, which are LML's
algorithms here, and for `n ≥ -1`; the definition of `n`-discount optimality makes sense for every
integer `n`. The discounted value of an algorithm from the state `s` is
`M.runValue γ alg (Measure.dirac s)`.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], §10.1
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Learning
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [Nonempty 𝓢]
  {M : MDP 𝓢 𝓐 ℝ} {alg : Algorithm 𝓢 𝓐 ℝ} {m n : ℤ} {C : ℝ}

variable (M) in
/-- **`n`-discount optimality** [P, (10.1.1)]: for every algorithm `alg'`, every state `s` and
every `ε > 0`, eventually as `γ ↑ 1`,
`(1 - γ) ^ (-n) (v^alg_γ s - v^alg'_γ s) ≥ -ε`, where `v^alg_γ s` is the discounted value of the
runs of `alg` from `s`. This is
`liminf_{γ ↑ 1} (1 - γ) ^ (-n) (v^alg_γ s - v^alg'_γ s) ≥ 0`. -/
def IsNDiscountOptimal (n : ℤ) (alg : Algorithm 𝓢 𝓐 ℝ) : Prop :=
  ∀ (alg' : Algorithm 𝓢 𝓐 ℝ) (s : 𝓢) (ε : ℝ), 0 < ε → ∀ᶠ γ : ℝ≥0 in 𝓝[<] 1,
    -ε ≤ (1 - (γ : ℝ)) ^ (-n) *
      (M.runValue γ alg (Measure.dirac s) - M.runValue γ alg' (Measure.dirac s))

lemma isNDiscountOptimal_iff : M.IsNDiscountOptimal n alg ↔
    ∀ (alg' : Algorithm 𝓢 𝓐 ℝ) (s : 𝓢) (ε : ℝ), 0 < ε → ∀ᶠ γ : ℝ≥0 in 𝓝[<] 1,
      -ε ≤ (1 - (γ : ℝ)) ^ (-n) *
        (M.runValue γ alg (Measure.dirac s) - M.runValue γ alg' (Measure.dirac s)) :=
  Iff.rfl

variable (M) in
/-- **Blackwell optimality** [P, §10.1]: eventually as the discount factor `γ` increases to `1`,
the discounted value of `alg` from every state is at least that of every algorithm. -/
def IsBlackwellOptimal (alg : Algorithm 𝓢 𝓐 ℝ) : Prop :=
  ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), ∀ (alg' : Algorithm 𝓢 𝓐 ℝ) (s : 𝓢),
    M.runValue γ alg' (Measure.dirac s) ≤ M.runValue γ alg (Measure.dirac s)

lemma isBlackwellOptimal_iff : M.IsBlackwellOptimal alg ↔
    ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), ∀ (alg' : Algorithm 𝓢 𝓐 ℝ) (s : 𝓢),
      M.runValue γ alg' (Measure.dirac s) ≤ M.runValue γ alg (Measure.dirac s) :=
  Iff.rfl

/-- An `n`-discount optimal algorithm is `m`-discount optimal for every `m ≤ n`
[P, Proposition 10.1.1]. -/
theorem IsNDiscountOptimal.mono (h : M.IsNDiscountOptimal n alg) (hmn : m ≤ n) :
    M.IsNDiscountOptimal m alg := fun alg' s ε hε ↦ by
  filter_upwards [h alg' s ε hε, self_mem_nhdsWithin] with γ hγ hγ₁
  -- `(1 - γ) ^ (-m) = (1 - γ) ^ (n - m) (1 - γ) ^ (-n)`, with `0 ≤ (1 - γ) ^ (n - m) ≤ 1`
  have h₀ : 0 < 1 - (γ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 (Set.mem_Iio.1 hγ₁))
  have h₁ : (1 - (γ : ℝ)) ^ (n - m) ≤ 1 :=
    zpow_le_one₀ h₀ (sub_le_self 1 γ.coe_nonneg) (sub_nonneg.2 hmn)
  have h₂ : 0 ≤ (1 - (γ : ℝ)) ^ (n - m) := zpow_nonneg h₀.le _
  rw [show -m = (n - m) + -n by ring, zpow_add₀ h₀.ne', mul_assoc]
  nlinarith [mul_nonneg h₂ (neg_le_iff_add_nonneg.1 hγ), mul_nonneg (sub_nonneg.2 h₁) hε.le]

/-- A Blackwell optimal algorithm is `n`-discount optimal for every integer `n`
[P, Theorem 10.1.5]. -/
theorem IsBlackwellOptimal.isNDiscountOptimal (h : M.IsBlackwellOptimal alg) (n : ℤ) :
    M.IsNDiscountOptimal n alg := fun alg' s ε hε ↦ by
  filter_upwards [h, self_mem_nhdsWithin] with γ hγ hγ₁
  have h₀ : 0 ≤ 1 - (γ : ℝ) := sub_nonneg.2 (NNReal.coe_le_one.2 (Set.mem_Iio.1 hγ₁).le)
  exact (neg_nonpos.2 hε.le).trans (mul_nonneg (zpow_nonneg h₀ _) (sub_nonneg.2 (hγ alg' s)))

/-- With bounded rewards, an algorithm is Blackwell optimal if and only if, eventually as `γ ↑ 1`,
its discounted value from every state `s` is the optimal value `v*_γ s`. -/
theorem isBlackwellOptimal_iff_eventually_runValue_eq_optValue
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.IsBlackwellOptimal alg ↔
      ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), ∀ s, M.runValue γ alg (Measure.dirac s) = M.optValue γ s := by
  -- the law `alg.policyZero s` of the first action is a probability measure, so there are actions
  have : Nonempty 𝓐 := nonempty_of_isProbabilityMeasure (alg.policyZero (Classical.arbitrary 𝓢))
  rw [isBlackwellOptimal_iff]
  refine eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ : γ < 1 := Set.mem_Iio.1 hγ
  exact ⟨fun h s ↦ le_antisymm (runValue_le_optValue hγ hR alg s)
      ((optValue_le_iff hγ hR).2 fun alg' ↦ h alg' s),
    fun h alg' s ↦ (runValue_le_optValue hγ hR alg' s).trans_eq (h s).symm⟩

/-- With bounded rewards, the stationary policy `π` is Blackwell optimal if and only if,
eventually as `γ ↑ 1`, its value `v^π_γ` is the optimal value `v*_γ`. -/
theorem isBlackwellOptimal_markov_const_iff (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    {π : Kernel 𝓢 𝓐} [IsMarkovKernel π] :
    M.IsBlackwellOptimal (Algorithm.markov fun _ ↦ π) ↔
      ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), M.value γ π = M.optValue γ := by
  rw [isBlackwellOptimal_iff_eventually_runValue_eq_optValue hR]
  refine eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  simp_rw [runValue_markov_const_dirac (Set.mem_Iio.1 hγ) hR, funext_iff]

/-- **Existence of a Blackwell optimal policy** [P, Theorem 10.1.4]: an MDP with finitely many
states, with measurable singletons, a finite nonempty action set and bounded rewards has a
Blackwell optimal measurable deterministic stationary policy. -/
theorem exists_isBlackwellOptimal [Finite 𝓢] [MeasurableSingletonClass 𝓢] [Finite 𝓐]
    [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    ∃ (d : 𝓢 → 𝓐) (hd : Measurable d), M.IsBlackwellOptimal (policyAlg d hd) := by
  -- Step 1: eventually as `γ ↑ 1`, each strict comparison between the values of two measurable
  -- deterministic stationary policies at a state that holds eventually holds at `γ`.
  have hE : ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), ∀ (d d' : {d : 𝓢 → 𝓐 // Measurable d}) (s : 𝓢),
      (∀ᶠ γ' in 𝓝[<] (1 : ℝ≥0), M.value γ' (Kernel.deterministic d d.property) s <
        M.value γ' (Kernel.deterministic d' d'.property) s) →
      M.value γ (Kernel.deterministic d d.property) s <
        M.value γ (Kernel.deterministic d' d'.property) s :=
    -- there are finitely many policies and states, and the premise does not depend on `γ`
    eventually_all.2 fun _ ↦ eventually_all.2 fun _ ↦ eventually_all.2 fun _ ↦
      eventually_imp_distrib_left.2 id
  -- Step 2: take such a `γ₁ < 1` and a policy `d` optimal for `γ₁`.
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨γ₁, hγ₁E, hγ₁⟩ := (hE.and self_mem_nhdsWithin).exists
  obtain ⟨d, hd⟩ := (isGreatest_value (Set.mem_Iio.1 hγ₁) hR).1
  refine ⟨d, d.property, ?_⟩
  rw [policyAlg_eq_markov, isBlackwellOptimal_markov_const_iff hR]
  -- Step 3: eventually, the value of `d` is at least that of every other policy, since otherwise
  -- some policy would be eventually strictly better than `d`, hence strictly better at `γ₁`.
  have hle : ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), ∀ (d' : {d : 𝓢 → 𝓐 // Measurable d}) (s : 𝓢),
      M.value γ (Kernel.deterministic d' d'.property) s ≤
        M.value γ (Kernel.deterministic d d.property) s := by
    simp only [eventually_all]
    intro d' s
    rcases M.eventually_trichotomy_value (Kernel.deterministic d d.property)
      (Kernel.deterministic d' d'.property) s with h | h | h
    · exact absurd (hγ₁E d d' s h) (not_lt.2
        ((value_le_optValue (Set.mem_Iio.1 hγ₁) hR s).trans_eq (congrFun hd s).symm))
    · filter_upwards [h] with γ hγ using hγ.ge
    · filter_upwards [h] with γ hγ using hγ.le
  -- Step 4: since some deterministic stationary policy is optimal for each `γ < 1`, `d` is.
  filter_upwards [hle, self_mem_nhdsWithin] with γ hγ hγ₁
  obtain ⟨d', hd'⟩ := (isGreatest_value (Set.mem_Iio.1 hγ₁) hR).1
  exact le_antisymm (value_le_optValue (Set.mem_Iio.1 hγ₁) hR)
    fun s ↦ (congrFun hd' s).symm.trans_le (hγ d' s)

end Learning.MDP
