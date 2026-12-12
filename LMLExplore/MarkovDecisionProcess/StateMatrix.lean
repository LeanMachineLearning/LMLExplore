/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Matrix.Operator
public import LMLExplore.LinearAlgebra.Matrix.Charpoly.Resolvent
public import LMLExplore.MarkovDecisionProcess.Value
public import LMLExplore.Probability.Kernel.Matrix
import LMLExplore.Topology.Instances.NNReal.Lemmas
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# The transition matrix of a stationary policy

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with a finite state space and `π` a stationary policy. The states
of a run of `π` form a Markov chain, whose transition matrix `P_π` is the real matrix of the state
kernel `M.stateKernel π`. This file gives its basic API: its entries, its action on functions and
that of its powers by integration against the state kernel, and its row-stochasticity. It then
writes the discounted value as the resolvent `v^π_γ = (1 - γ P_π)⁻¹ r_π` of `P_π` applied to the
mean reward `r_π = M.policyReward π`.

By Cramer's rule, `γ ↦ v^π_γ s` is therefore a rational function of the discount factor on
`[0, 1)`, whose denominator `det (1 - γ P_π)` does not vanish there. Two such functions agree on
all of `[0, 1)` or only at finitely many of its points, so as `γ ↑ 1` the values of two stationary
policies at a state compare in a fixed way. This is what makes a single policy optimal for all
discount factors close to `1` (Blackwell optimality).

## Main definitions

* `Learning.MDP.stateMatrix M π`: the transition matrix `P_π` of the states under `π`.

## Main statements

* `Learning.MDP.stateMatrix_mulVec_apply`, `Learning.MDP.stateMatrix_pow_mulVec_apply`: `P_π`
  and its powers act on functions by integration against the state kernel and its powers.
* `Learning.MDP.stateMatrix_mem_rowStochastic`: `P_π` is row-stochastic.
* `Learning.MDP.value_eq_inv_mulVec`: the discounted value is `v^π_γ = (1 - γ P_π)⁻¹ r_π`.
* `Learning.MDP.exists_value_apply_eq_div`: `γ ↦ v^π_γ s` is, on `[0, 1)`, the quotient of a
  polynomial of degree at most `card 𝓢 - 1` by a polynomial of degree at most `card 𝓢` that does
  not vanish there [P, Lemma 10.1.3].
* `Learning.MDP.eventually_trichotomy_value`: as `γ ↑ 1`, of the values at `s` of two stationary
  policies, one is eventually strictly below the other, or they eventually agree.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], Lemma 10.1.3
-/

public section

open MeasureTheory ProbabilityTheory Matrix LMLExplore Learning Filter Topology Polynomial
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} (M : MDP 𝓢 𝓐 ℝ)
  (π : Kernel 𝓢 𝓐)

/-- The transition matrix `P_π` of the states of a run of the stationary policy `π`: the real
transition matrix of the state kernel `M.stateKernel π`, with entries
`P_π s s' = (M.stateKernel π s).real {s'}` (`Learning.MDP.stateMatrix_apply`). -/
noncomputable def stateMatrix : Matrix 𝓢 𝓢 ℝ :=
  (M.stateKernel π).toMatrix.map ((↑) : ℝ≥0 → ℝ)

lemma stateMatrix_def : M.stateMatrix π = (M.stateKernel π).toMatrix.map ((↑) : ℝ≥0 → ℝ) :=
  (rfl)

@[simp]
lemma stateMatrix_apply (s s' : 𝓢) : M.stateMatrix π s s' = (M.stateKernel π s).real {s'} := by
  rw [stateMatrix_def, Kernel.toMatrix_map_coe_apply]

variable [IsMarkovKernel π]

variable [Fintype 𝓢] [MeasurableSingletonClass 𝓢]

/-- `P_π` acts on functions by integration against the state kernel. -/
lemma stateMatrix_mulVec_apply (f : 𝓢 → ℝ) (s : 𝓢) :
    (M.stateMatrix π *ᵥ f) s = ∫ s', f s' ∂(M.stateKernel π s) := by
  rw [stateMatrix_def, Kernel.toMatrix_map_coe_mulVec]

variable [DecidableEq 𝓢]

/-- `P_π ^ n` acts on functions by integration against the `n`-th power of the state kernel. -/
lemma stateMatrix_pow_mulVec_apply (n : ℕ) (f : 𝓢 → ℝ) (s : 𝓢) :
    (M.stateMatrix π ^ n *ᵥ f) s = ∫ s', f s' ∂((M.stateKernel π ^ n) s) := by
  rw [stateMatrix_def, ← Kernel.toMatrix_map_coe_pow, Kernel.toMatrix_map_coe_mulVec]

/-- The transition matrix of a stationary policy is row-stochastic. -/
lemma stateMatrix_mem_rowStochastic : M.stateMatrix π ∈ rowStochastic ℝ 𝓢 := by
  rw [stateMatrix_def]
  exact Kernel.toMatrix_map_coe_mem_rowStochastic _

/-- The discounted value is the resolvent of the transition matrix applied to the reward:
`v^π_γ = (1 - γ P_π)⁻¹ r_π` for `γ < 1`. -/
theorem value_eq_inv_mulVec {γ : ℝ≥0} (hγ : γ < 1) :
    M.value γ π = (1 - (γ : ℝ) • M.stateMatrix π)⁻¹ *ᵥ M.policyReward π := by
  ext s
  have hsum := hasSum_pow_smul_pow (M.stateMatrix_mem_rowStochastic π) (γ := γ)
    (by rwa [NNReal.abs_eq, NNReal.coe_lt_one])
  have hv := Pi.hasSum.1 (hsum.map (mulVec.addMonoidHomLeft (M.policyReward π))
    (continuous_id.matrix_mulVec continuous_const)) s
  simp only [Function.comp_def, mulVec.addMonoidHomLeft_apply, smul_mulVec, Pi.smul_apply,
    smul_eq_mul, stateMatrix_pow_mulVec_apply] at hv
  rw [value_def, hv.tsum_eq]

omit [DecidableEq 𝓢] in
/-- **The value is a rational function of the discount factor** [P, Lemma 10.1.3]: there are
polynomials `p` and `q`, of degrees at most `card 𝓢 - 1` and `card 𝓢`, such that for every
`γ < 1`, `q` does not vanish at `γ` and `v^π_γ s = p (γ) / q (γ)`. -/
theorem exists_value_apply_eq_div (s : 𝓢) :
    ∃ p q : ℝ[X], p.natDegree ≤ Fintype.card 𝓢 - 1 ∧ q.natDegree ≤ Fintype.card 𝓢 ∧
      ∀ γ : ℝ≥0, γ < 1 → q.eval (γ : ℝ) ≠ 0 ∧ M.value γ π s = p.eval (γ : ℝ) / q.eval (γ : ℝ) := by
  classical
  -- `q = det (1 - X • P_π)` and `p` is the coordinate `s` of its adjugate applied to `r_π`
  refine ⟨_, _, (M.stateMatrix π).natDegree_adjugate_charmatrixRev_mulVec_apply_le _ s,
    (M.stateMatrix π).natDegree_charpolyRev_le, fun γ hγ ↦
    ⟨eval_charpolyRev_ne_zero fun i ↦ ?_, by
      rw [M.value_eq_inv_mulVec π hγ, inv_one_sub_smul_mulVec_apply]⟩⟩
  -- every row of `γ • P_π` has `ℓ¹`-norm `γ < 1`
  rw [sum_norm_row_of_mem_rowStochastic (M.stateMatrix_mem_rowStochastic π), mul_one]
  simpa using hγ

omit [Fintype 𝓢] [DecidableEq 𝓢] in
/-- **Values compare eventually in a fixed way**: as the discount factor `γ` increases to `1`, of
the values `v^π_γ s` and `v^π'_γ s` of two stationary policies at a state `s`, one is eventually
strictly below the other, or they eventually agree. -/
theorem eventually_trichotomy_value [Finite 𝓢] (π' : Kernel 𝓢 𝓐) [IsMarkovKernel π'] (s : 𝓢) :
    (∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), M.value γ π s < M.value γ π' s) ∨
      (∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), M.value γ π s = M.value γ π' s) ∨
      (∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), M.value γ π' s < M.value γ π s) := by
  have := Fintype.ofFinite 𝓢
  classical
  have ht : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[<] 1) (𝓝[<] 1) := by
    simpa using NNReal.tendsto_coe_nhdsLT 1
  have hv (π'' : Kernel 𝓢 𝓐) [IsMarkovKernel π''] : ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0),
      M.value γ π'' s = ((1 - (γ : ℝ) • M.stateMatrix π'')⁻¹ *ᵥ M.policyReward π'') s := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [M.value_eq_inv_mulVec π'' (Set.mem_Iio.1 hγ)]
  have hrow (π'' : Kernel 𝓢 𝓐) [IsMarkovKernel π''] (i : 𝓢) :
      ∑ j, ‖M.stateMatrix π'' i j‖ ≤ 1 :=
    (sum_norm_row_of_mem_rowStochastic (M.stateMatrix_mem_rowStochastic π'') i).le
  -- a relation that holds eventually between the resolvents holds eventually between the values
  have key {R : ℝ → ℝ → Prop} (h : ∀ᶠ γ : ℝ in 𝓝[<] 1,
      R (((1 - γ • M.stateMatrix π)⁻¹ *ᵥ M.policyReward π) s)
        (((1 - γ • M.stateMatrix π')⁻¹ *ᵥ M.policyReward π') s)) :
      ∀ᶠ γ in 𝓝[<] (1 : ℝ≥0), R (M.value γ π s) (M.value γ π' s) := by
    filter_upwards [ht.eventually h, hv π, hv π'] with γ hγ h₁ h₂
    rwa [h₁, h₂]
  rcases eventually_trichotomy_inv_one_sub_smul_mulVec_apply (hrow π) (hrow π')
    (M.policyReward π) (M.policyReward π') s with h | h | h
  exacts [Or.inl (key h), Or.inr (Or.inl (key h)), Or.inr (Or.inr (key (R := fun a b ↦ b < a) h))]

end Learning.MDP
