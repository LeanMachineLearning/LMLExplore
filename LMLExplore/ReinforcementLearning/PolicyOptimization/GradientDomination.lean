/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.ReinforcementLearning.PolicyOptimization.ConservativePolicyIteration
public import LMLExplore.ReinforcementLearning.PolicyOptimization.DirectPolicy
public import LMLExplore.ReinforcementLearning.PolicyOptimization.PolicyGradient

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gradient domination for the direct parametrization

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards on finite state and action spaces with measurable
singletons, the state space being nonempty, let `0 ≤ γ < 1` and let `μ` be a probability measure on
the states. In the **direct parametrization**
of policies [AKLM21, §4], the parameter of a stationary policy is its table of action
probabilities `p : 𝓢 → 𝓐 → ℝ`, which ranges over the product of simplices
`Δ = Set.univ.pi fun _ ↦ simplex 𝓐`, and the policy of `p ∈ Δ` is `directPolicy p`. Every
stationary policy `π` is the direct policy of its action probabilities `p_π s a = π (a | s)`.

**The gradient.** By the policy gradient theorem, the value `V(p) = ∫ v^{directPolicy p} dμ` has,
within `Δ` at `p_π`, the derivative with partial derivatives
`∂V / ∂p (s, a) = (1 - γ)⁻¹ * d^π_μ {s} * Q^π (s, a)` [AKLM21, §4], where `d^π_μ` is the state
marginal of the occupancy measure of `π` from `μ`. Since `Δ` has empty interior, derivatives
within `Δ` are not unique, but they all agree on the directions `q - p_π` with `q ∈ Δ`, along
which `V` can be differentiated: in such a direction, the derivative is
`(1 - γ)⁻¹ * 𝔸_π(directPolicy q)`, where `𝔸_π(π') = ∫ (∫ A^π (s, ·) dπ' s) dd^π_μ (s)` is the
policy advantage of `π'` over `π` from `μ` [KL02, §4] (`Learning.MDP.policyAdvantage`).

**Gradient domination** [AKLM21, Lemma 4.1]. The largest of these directional derivatives,
`max_{q ∈ Δ} ∇V(p_π) (q - p_π)`, is `(1 - γ)⁻¹ * ∫ (⨆ a, A^π (s, a)) dd^π_μ (s)`, attained by the
greedy policy for `A^π`. By the bound of Kakade and Langford on suboptimality in terms of the
greedy advantage, for every stationary policy `σ` and every probability measure `ρ` such that
`d^σ_ρ ≤ D • μ`,

`∫ v^σ dρ - ∫ v^π dρ ≤ D / (1 - γ) * max_{q ∈ Δ} ∇V(p_π) (q - p_π)`.

For an optimal policy `σ = π*`, the left-hand side is the suboptimality of `π` from `ρ` and the
smallest such `D` is the mismatch coefficient `‖d^{π*}_ρ / μ‖_∞`. Hence if `p_π` is a first-order
stationary point of `V` on `Δ`, that is, if the maximum on the right-hand side is zero, then
`∫ v^{π*} dρ ≤ ∫ v^π dρ` for every `ρ` such that `d^{π*}_ρ ≤ D • μ` for some `D`: the policy `π` is
optimal from each such initial law `ρ`.

## Main statements

* `LMLExplore.ReinforcementLearning.hasFDerivWithinAt_integral_value_directPolicy`: the gradient
  of the value in the direct parametrization.
* `LMLExplore.ReinforcementLearning.apply_sub_eq_inv_mul_policyAdvantage`: every derivative
  within `Δ`, in the direction `q - p_π` with `q ∈ Δ`, is `(1 - γ)⁻¹` times the policy advantage
  of `directPolicy q` over `π`.
* `LMLExplore.ReinforcementLearning.iSup_apply_sub_eq_inv_mul_integral_iSup_advantage`: the
  largest directional derivative within `Δ` is `(1 - γ)⁻¹` times the mean greedy advantage of `π`.
* `LMLExplore.ReinforcementLearning.integral_value_sub_integral_value_le_mul_iSup_apply_sub`:
  gradient domination [AKLM21, Lemma 4.1].

## References

* [A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, JMLR 22 (2021), arXiv:1908.00261][AKLM21],
  §4 and Lemma 4.1
* [S. Kakade and J. Langford, *Approximately optimal approximate reinforcement learning*,
  ICML 2002][KL02], §§4 and 6
-/

public section

open MeasureTheory ProbabilityTheory Learning Learning.MDP
open scoped NNReal

namespace LMLExplore.ReinforcementLearning

variable {𝓢 𝓐 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓐] [Nonempty 𝓢]
  [MeasurableSingletonClass 𝓢] [Fintype 𝓐] [MeasurableSingletonClass 𝓐] {M : MDP 𝓢 𝓐 ℝ}
  {γ : ℝ≥0} {C : ℝ} {μ : Measure 𝓢} [IsProbabilityMeasure μ] {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

/-- **The gradient of the value in the direct parametrization** [AKLM21, §4]: on finite state and
action spaces, with bounded rewards and `γ < 1`, the value `p ↦ ∫ v^{directPolicy p} dμ` has, within
the product of simplices, at the action probabilities `p_π s a = π (a | s)` of a stationary policy
`π`, the derivative whose partial derivative in the coordinate `(s, a)` is
`(1 - γ)⁻¹ * d^π_μ {s} * Q^π (s, a)`, where `d^π_μ` is the state marginal of the occupancy
measure of `π` from `μ`. -/
theorem hasFDerivWithinAt_integral_value_directPolicy [Fintype 𝓢] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    HasFDerivWithinAt (fun p ↦ ∫ s, M.value γ (directPolicy p) s ∂μ)
      ((1 - γ : ℝ)⁻¹ • ∫ s, ∑ a, M.qValue γ π (s, a) •
          (ContinuousLinearMap.proj a : (𝓐 → ℝ) →L[ℝ] ℝ).comp
            (ContinuousLinearMap.proj s : (𝓢 → 𝓐 → ℝ) →L[ℝ] 𝓐 → ℝ)
        ∂(M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst)
      (Set.univ.pi fun _ ↦ simplex 𝓐) (fun s a ↦ (π s).real {a}) := by
  classical
  set Δ := Set.univ.pi fun _ : 𝓢 ↦ simplex 𝓐
  -- a family of Markov kernels that agrees with the direct policies on `Δ`
  set κ : (𝓢 → 𝓐 → ℝ) → Kernel 𝓢 𝓐 := fun p ↦ if p ∈ Δ then directPolicy p else π
  have hκ (p : 𝓢 → 𝓐 → ℝ) : IsMarkovKernel (κ p) := by
    by_cases hp : p ∈ Δ
    · simpa [κ, hp] using isMarkovKernel_directPolicy fun s ↦ hp s trivial
    · simpa [κ, hp] using inferInstanceAs (IsMarkovKernel π)
  have hκΔ {p : 𝓢 → 𝓐 → ℝ} (hp : p ∈ Δ) : κ p = directPolicy p := by simp [κ, hp]
  have hπΔ : (fun s a ↦ (π s).real {a}) ∈ Δ := measureReal_singleton_mem_pi_simplex π
  have hκπ : κ (fun s a ↦ (π s).real {a}) = π := by
    rw [hκΔ hπΔ, directPolicy_measureReal_singleton]
  -- on `Δ`, the action probabilities of `κ p` are the coordinates of `p`
  have hcoord (s : 𝓢) (a : 𝓐) : HasFDerivWithinAt (fun p ↦ (κ p s).real {a})
      ((ContinuousLinearMap.proj a : (𝓐 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj s : (𝓢 → 𝓐 → ℝ) →L[ℝ] 𝓐 → ℝ)) Δ
      (fun s a ↦ (π s).real {a}) := by
    refine ContinuousLinearMap.hasFDerivWithinAt _ |>.congr (fun p hp ↦ ?_) ?_
    · rw [hκΔ hp, measureReal_directPolicy_singleton (mem_simplex_iff.1 (hp s trivial)).1]
      simp
    · simp [hκπ]
  have h := hasFDerivWithinAt_integral_value (μ := μ) (M := M) hγ hR hcoord
  refine (h.congr (fun p hp ↦ by rw [hκΔ hp]) (by rw [hκΔ hπΔ])).congr_fderiv ?_
  congr 3 <;> simp only [hκπ]

variable [Finite 𝓢]

/-- **Directional derivatives in the direct parametrization**: on finite state and action spaces,
with bounded rewards and `γ < 1`, let `L` be a derivative of the value
`p ↦ ∫ v^{directPolicy p} dμ` within the product of simplices at the action probabilities `p_π` of
a stationary policy `π`. For every `q` in the product of simplices, `L (q - p_π)` is
`(1 - γ)⁻¹ * 𝔸_π(directPolicy q)`, where `𝔸_π(π')` is the policy advantage of `π'` over `π` from
the starting law `μ`. -/
theorem apply_sub_eq_inv_mul_policyAdvantage (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {L : (𝓢 → 𝓐 → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (fun p ↦ ∫ s, M.value γ (directPolicy p) s ∂μ) L
      (Set.univ.pi fun _ ↦ simplex 𝓐) (fun s a ↦ (π s).real {a}))
    {q : 𝓢 → 𝓐 → ℝ} (hq : q ∈ Set.univ.pi fun _ ↦ simplex 𝓐) :
    L (q - fun s a ↦ (π s).real {a}) =
      (1 - γ : ℝ)⁻¹ * M.policyAdvantage γ π (directPolicy q) μ := by
  have := Fintype.ofFinite 𝓢
  have := isMarkovKernel_directPolicy fun s ↦ hq s trivial
  have := isProbabilityMeasure_occupancy (M := M) (alg := Algorithm.markov fun _ ↦ π) (μ := μ) hγ
  -- `q - p_π` is tangent to the product of simplices, where all the derivatives agree
  have h_tan := mem_tangentConeAt_of_segment_subset
    ((convex_pi fun _ _ ↦ convex_simplex 𝓐).segment_subset
      (measureReal_singleton_mem_pi_simplex π) hq)
  rw [hL.unique_on (hasFDerivWithinAt_integral_value_directPolicy hγ hR) h_tan,
    smul_apply, ContinuousLinearMap.integral_apply Integrable.of_finite,
    smul_eq_mul, policyAdvantage_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  beta_reduce
  rw [integral_advantage_eq_sum hγ hR _ s 0]
  simp [measureReal_weightedMeasure_singleton_of_mem_simplex (hq s trivial), mul_comm]

/-- **The largest directional derivative in the direct parametrization**: on finite state and
action spaces, with bounded rewards and `γ < 1`, let `L` be a derivative of the value
`p ↦ ∫ v^{directPolicy p} dμ` within the product of simplices `Δ` at the action probabilities `p_π`
of a stationary policy `π`. Then `⨆ q : Δ, L (q - p_π)` is
`(1 - γ)⁻¹ * ∫ (⨆ a, A^π (s, a)) dd^π_μ (s)`, the mean greedy advantage of `π` along the state
marginal `d^π_μ` of the occupancy measure of `π` from `μ`. -/
theorem iSup_apply_sub_eq_inv_mul_integral_iSup_advantage (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {L : (𝓢 → 𝓐 → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (fun p ↦ ∫ s, M.value γ (directPolicy p) s ∂μ) L
      (Set.univ.pi fun _ ↦ simplex 𝓐) (fun s a ↦ (π s).real {a})) :
    ⨆ q : Set.univ.pi fun _ : 𝓢 ↦ simplex 𝓐, L (q - fun s a ↦ (π s).real {a}) =
      (1 - γ : ℝ)⁻¹ * ∫ s, ⨆ a, M.advantage γ π (s, a)
        ∂(M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst := by
  classical
  have : Nonempty 𝓐 := (π (Classical.arbitrary 𝓢)).nonempty_of_neZero
  have := isProbabilityMeasure_occupancy (M := M) (alg := Algorithm.markov fun _ ↦ π) (μ := μ) hγ
  have : Nonempty (Set.univ.pi fun _ : 𝓢 ↦ simplex 𝓐) :=
    ⟨⟨_, measureReal_singleton_mem_pi_simplex π⟩⟩
  -- every direction is at most the greedy advantage
  have hle (q : Set.univ.pi fun _ : 𝓢 ↦ simplex 𝓐) : L (q - fun s a ↦ (π s).real {a}) ≤
      (1 - γ : ℝ)⁻¹ * ∫ s, ⨆ a, M.advantage γ π (s, a)
        ∂(M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst := by
    have := isMarkovKernel_directPolicy fun s ↦ q.property s trivial
    rw [apply_sub_eq_inv_mul_policyAdvantage hγ hR hL q.property, policyAdvantage_def]
    refine mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite
      fun s ↦ integral_advantage_le_iSup hγ hR s _) (inv_nonneg.2 (one_sub_coe_pos hγ).le)
  -- the greedy policy for `A^π` attains it
  choose g hg using fun s ↦ Finite.exists_max fun a ↦ M.advantage γ π (s, a)
  have hq : (fun s ↦ Pi.single (g s) 1) ∈ Set.univ.pi fun _ : 𝓢 ↦ simplex 𝓐 := fun s _ ↦
    single_mem_simplex (g s)
  refine le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hle⟩ ⟨_, hq⟩ ?_)
  rw [apply_sub_eq_inv_mul_policyAdvantage hγ hR hL hq, policyAdvantage_def]
  refine le_of_eq (congrArg _ (integral_congr_ae (ae_of_all _ fun s ↦ ?_)))
  beta_reduce
  rw [integral_directPolicy (p := fun s ↦ Pi.single (g s) 1) (s := s)
    (mem_simplex_iff.1 (hq s trivial)).1]
  simpa [Pi.single_apply] using le_antisymm (ciSup_le (hg s))
    (le_ciSup (Finite.bddAbove_range fun a ↦ M.advantage γ π (s, a)) (g s))

/-- **Gradient domination for the direct parametrization** [AKLM21, Lemma 4.1]: on finite state
and action spaces, with bounded rewards and `γ < 1`, let `L` be a derivative of the value
`p ↦ ∫ v^{directPolicy p} dμ` within the product of simplices `Δ` at the action probabilities `p_π`
of a stationary policy `π`. For every stationary policy `σ`, every probability measure `ρ` and
every `D` with `d^σ_ρ ≤ D • μ`, for the state marginal `d^σ_ρ` of the occupancy measure of `σ`
from `ρ`, `∫ v^σ dρ - ∫ v^π dρ ≤ D / (1 - γ) * ⨆ q : Δ, L (q - p_π)`. For an optimal policy `σ`,
the left-hand side is the suboptimality of `π` from `ρ`. -/
theorem integral_value_sub_integral_value_le_mul_iSup_apply_sub (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {L : (𝓢 → 𝓐 → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (fun p ↦ ∫ s, M.value γ (directPolicy p) s ∂μ) L
      (Set.univ.pi fun _ ↦ simplex 𝓐) (fun s a ↦ (π s).real {a}))
    (σ : Kernel 𝓢 𝓐) [IsMarkovKernel σ] {ρ : Measure 𝓢} [IsProbabilityMeasure ρ] {D : ℝ≥0}
    (hD : (M.occupancy γ (Algorithm.markov fun _ ↦ σ) ρ).fst ≤ D • μ) :
    ∫ s, M.value γ σ s ∂ρ - ∫ s, M.value γ π s ∂ρ ≤
      D / (1 - γ) * ⨆ q : Set.univ.pi fun _ : 𝓢 ↦ simplex 𝓐, L (q - fun s a ↦ (π s).real {a}) := by
  have : Nonempty 𝓐 := (π (Classical.arbitrary 𝓢)).nonempty_of_neZero
  have h1γ := (one_sub_coe_pos hγ).ne'
  rw [iSup_apply_sub_eq_inv_mul_integral_iSup_advantage hγ hR hL]
  refine (integral_value_sub_integral_value_le_mul_integral_iSup_advantage hγ hR σ hD).trans_eq ?_
  field_simp

end LMLExplore.ReinforcementLearning
