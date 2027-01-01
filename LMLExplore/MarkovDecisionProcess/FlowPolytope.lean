/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Occupancy
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import LMLExplore.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The flow polytope of a discounted Markov decision process

The discounted state-action occupancy measure `x` of an algorithm run in an MDP `M` from the initial
law `μ` satisfies the flow equation
`x.fst = (1 - γ) • μ + γ • (M.P ∘ₘ x)`,
where `x.fst` is the state marginal of `x` and `M.P` the transition kernel. This file studies the
set `M.flowPolytope γ μ` of all the finite measures on `𝓢 × 𝓐` that satisfy this equation. It is
defined by linear constraints: for finite spaces, by one equation for each state and the
nonnegativity of the masses `x {(s, a)}`.

For `γ < 1` the flow equation characterizes the occupancy measures. A solution `x` that
disintegrates along a stationary policy `π` is the occupancy measure of `π`, and every solution
disintegrates along some policy when the action space is standard Borel. Hence
`M.flowPolytope γ μ` is the set of the occupancy measures of all algorithms, and already of the
stationary policies: with respect to every discounted criterion, stationary randomized policies do
as well as history-dependent algorithms. As the flow equation is linear, this set is convex.

The extreme points of the flow polytope are the occupancy measures of the deterministic stationary
policies, for a countable state space. In one direction, a flow measure below a multiple of the
occupancy measure of a deterministic policy `d` is carried by the graph of `d`, hence is the
occupancy measure of `d`. In the other direction, let a stationary policy `π` randomize at a state
`s₀` that it visits, and write `π s₀` as a mixture of two laws. The occupancy measure of `π` is then
a mixture of the occupancy measures of the two policies that play these laws at `s₀` and follow `π`
elsewhere, and these two differ.

## Main definitions

* `Learning.MDP.flowPolytope M γ μ`: the finite measures on the state-action pairs that satisfy the
  flow equation of the initial law `μ`.

## Main statements

* `Learning.MDP.mem_flowPolytope_iff_prod_univ`, `Learning.MDP.mem_flowPolytope_iff_of_countable`:
  the flow equation at every measurable set of states and, for a countable state space with
  measurable singletons, at every state.
* `Learning.MDP.eq_occupancy_of_isCondKernel`: for `γ < 1`, a flow measure that disintegrates along
  a stationary policy is its occupancy measure [P, Theorem 6.9.1].
* `Learning.MDP.range_occupancy`: for `γ < 1` and a nonempty standard Borel action space, the flow
  polytope is the set of the occupancy measures of all algorithms [AJKS, Proposition 1.15].
* `Learning.MDP.occupancy_markov_condKernel`, `Learning.MDP.runValue_markov_condKernel`: for
  `γ < 1`, every algorithm has the occupancy measure, and for bounded rewards the value, of the
  stationary policy that disintegrates its occupancy measure [P, Corollary 6.9.2].
* `Learning.MDP.convex_flowPolytope`: the flow polytope is convex.
* `Learning.MDP.occupancy_mem_openSegment`: for `γ < 1` and a state space with measurable
  singletons, splitting the action law of a stationary policy at a state that it visits splits its
  occupancy measure.
* `Learning.MDP.extremePoints_flowPolytope`: for `γ < 1`, a countable state space with measurable
  singletons and a nonempty standard Borel action space, the extreme points of the flow polytope are
  the occupancy measures of the measurable deterministic stationary policies
  [P, Proposition 6.9.3].

## Implementation notes

The sources work with finite spaces and with the vectors `(x {(s, a)})`. Here the flow polytope is a
set of measures, for which Mathlib's `Convex` and `Set.extremePoints` are taken over the semiring
`ℝ≥0`. On infinite spaces it is not a polytope.

## References

* [P] M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  Wiley, 1994, §6.9.
* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Proposition 1.15.
-/

public section

open MeasureTheory ProbabilityTheory Learning Set
open scoped NNReal ENNReal

namespace Learning.MDP

variable {𝓢 𝓐 𝓡 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓡 : MeasurableSpace 𝓡} {M : MDP 𝓢 𝓐 𝓡} {γ : ℝ≥0} {μ : Measure 𝓢} {x : Measure (𝓢 × 𝓐)}

/-! ### Definition -/

variable (M γ μ) in
/-- The flow polytope of the MDP `M` for the discount `γ` and the initial law `μ`: the finite
measures `x` on the state-action pairs with `x.fst = (1 - γ) • μ + γ • (M.P ∘ₘ x)`. For `γ < 1`, a
probability measure `μ` and a nonempty standard Borel action space, they are the discounted
occupancy measures of the algorithms from `μ` (`Learning.MDP.range_occupancy`). -/
def flowPolytope : Set (Measure (𝓢 × 𝓐)) :=
  {x | IsFiniteMeasure x ∧ x.fst = (1 - γ) • μ + γ • (M.P ∘ₘ x)}

lemma mem_flowPolytope_iff :
    x ∈ M.flowPolytope γ μ ↔ IsFiniteMeasure x ∧ x.fst = (1 - γ) • μ + γ • (M.P ∘ₘ x) :=
  (Iff.rfl)

/-- The right-hand side of the flow equation at a measurable set of states. -/
private lemma flow_apply {B : Set 𝓢} (hB : MeasurableSet B) :
    ((1 - γ) • μ + γ • (M.P ∘ₘ x)) B = (1 - γ : ℝ≥0∞) * μ B + γ * ∫⁻ p, M.P p B ∂x := by
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.bind_apply hB M.P.aemeasurable, ENNReal.coe_sub, ENNReal.coe_one]

/-- The flow equation, setwise: a finite measure `x` is in the flow polytope if and only if
`x (B ×ˢ univ) = (1 - γ) * μ B + γ * ∫⁻ p, M.P p B ∂x` for every measurable set `B` of states. -/
lemma mem_flowPolytope_iff_prod_univ :
    x ∈ M.flowPolytope γ μ ↔ IsFiniteMeasure x ∧ ∀ B, MeasurableSet B →
      x (B ×ˢ univ) = (1 - γ : ℝ≥0∞) * μ B + γ * ∫⁻ p, M.P p B ∂x := by
  rw [mem_flowPolytope_iff, Measure.ext_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun B hB ↦ ?_
  rw [Measure.fst_apply hB, ← prod_univ, flow_apply hB]

/-- The flow equation, pointwise: on a countable state space with measurable singletons, a finite
measure `x` is in the flow polytope if and only if
`x ({s} ×ˢ univ) = (1 - γ) * μ {s} + γ * ∫⁻ p, M.P p {s} ∂x` for every state `s`. -/
lemma mem_flowPolytope_iff_of_countable [Countable 𝓢] [MeasurableSingletonClass 𝓢] :
    x ∈ M.flowPolytope γ μ ↔ IsFiniteMeasure x ∧ ∀ s,
      x ({s} ×ˢ univ) = (1 - γ : ℝ≥0∞) * μ {s} + γ * ∫⁻ p, M.P p {s} ∂x := by
  rw [mem_flowPolytope_iff, Measure.ext_iff_singleton]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
  have hs := measurableSet_singleton s
  rw [Measure.fst_apply hs, ← prod_univ, flow_apply hs]

/-- For `γ < 1` and a probability measure `μ`, the elements of the flow polytope are probability
measures. -/
theorem isProbabilityMeasure_of_mem_flowPolytope [IsProbabilityMeasure μ] (hγ : γ < 1)
    (hx : x ∈ M.flowPolytope γ μ) : IsProbabilityMeasure x := by
  obtain ⟨_, hx⟩ := mem_flowPolytope_iff_prod_univ.1 hx
  have h := congr(ENNReal.toReal $(hx univ .univ))
  rw [univ_prod_univ] at h
  have h1 : (1 - γ : ℝ) ≠ 0 := (one_sub_coe_pos hγ).ne'
  have h2 : (1 - γ : ℝ≥0∞).toReal = 1 - γ := by
    simp [ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.2 hγ.le)]
  rw [ENNReal.toReal_add (by finiteness) (by simp; finiteness)] at h
  simp only [measure_univ, mul_one, lintegral_one, ENNReal.toReal_mul, h2, ENNReal.coe_toReal] at h
  refine isProbabilityMeasure_iff_real.2 (mul_left_cancel₀ h1 ?_)
  rw [measureReal_def]
  linarith

/-- The flow polytope is convex. By `Learning.MDP.range_occupancy`, for `γ < 1` and a nonempty
standard Borel action space, it is the set of the occupancy measures of the algorithms from the
probability measure `μ`, which is therefore convex. -/
theorem convex_flowPolytope : Convex ℝ≥0 (M.flowPolytope γ μ) := by
  intro x hx y hy a b _ _ hab
  obtain ⟨_, hx⟩ := mem_flowPolytope_iff.1 hx
  obtain ⟨_, hy⟩ := mem_flowPolytope_iff.1 hy
  refine mem_flowPolytope_iff.2 ⟨inferInstance, ?_⟩
  simp only [Measure.fst_add, Measure.fst_smul, hx, hy, Measure.comp_add,
    Measure.bind_smul _ _ M.P.aemeasurable]
  calc _ = (a + b) • (1 - γ) • μ + γ • (a • (M.P ∘ₘ x) + b • (M.P ∘ₘ y)) := by module
    _ = _ := by rw [hab, one_smul]

/-! ### Flow measures are occupancy measures -/

variable [Nonempty 𝓢] [IsProbabilityMeasure μ]

/-- The occupancy measure of every algorithm from the probability measure `μ` is in the flow
polytope of `μ`. -/
theorem occupancy_mem_flowPolytope (alg : Algorithm 𝓢 𝓐 𝓡) :
    M.occupancy γ alg μ ∈ M.flowPolytope γ μ :=
  mem_flowPolytope_iff.2 ⟨inferInstance, occupancy_fst⟩

/-- **A flow measure is the occupancy measure of the policy along which it disintegrates**
[P, Theorem 6.9.1]: for `γ < 1`, if the finite measure `x` satisfies the flow equation of the
probability measure `μ` and the stationary policy `π` is a conditional kernel of `x` given the
state, then `x` is the occupancy measure of `π` from `μ`. -/
theorem eq_occupancy_of_isCondKernel {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]
    [x.IsCondKernel π] (hγ : γ < 1) (hx : x ∈ M.flowPolytope γ μ) :
    x = M.occupancy γ (Algorithm.markov fun _ ↦ π) μ := by
  obtain ⟨_, hx⟩ := mem_flowPolytope_iff.1 hx
  have h_flow : x = (1 - γ : ℝ≥0∞) • (μ ⊗ₘ π) + (γ : ℝ≥0∞) • (M.saKernel π ∘ₘ x) := by
    conv_lhs => rw [← x.disintegrate π, hx]
    simp [← Measure.coe_nnreal_smul, Measure.compProd_add_left, Measure.compProd_smul_left,
      saKernel_comp_eq_compProd, ENNReal.coe_sub, -saKernel_apply]
  rw [occupancy_markov_const, ← Measure.comp_smul]
  exact Measure.eq_resolvent_comp_of_eq_add hγ h_flow

section StandardBorel

variable [StandardBorelSpace 𝓐] [Nonempty 𝓐]

/-- **The flow equation characterizes occupancy measures** [AJKS, Proposition 1.15]: for `γ < 1`
and a nonempty standard Borel action space, the occupancy measures of the algorithms from the
probability measure `μ` are the elements of the flow polytope. Each of them is the occupancy
measure of a stationary policy (`Learning.MDP.occupancy_markov_condKernel`). -/
theorem range_occupancy (hγ : γ < 1) :
    range (fun alg : Algorithm 𝓢 𝓐 𝓡 ↦ M.occupancy γ alg μ) = M.flowPolytope γ μ := by
  refine Subset.antisymm (range_subset_iff.2 occupancy_mem_flowPolytope) fun x hx ↦ ?_
  have : IsFiniteMeasure x := (mem_flowPolytope_iff.1 hx).1
  exact ⟨_, (eq_occupancy_of_isCondKernel (π := x.condKernel) hγ hx).symm⟩

/-- **Stationary policies realize all occupancy measures** [P, Corollary 6.9.2]: for `γ < 1` and a
nonempty standard Borel action space, every algorithm has from the probability measure `μ` the
occupancy measure of the stationary policy that disintegrates it. -/
theorem occupancy_markov_condKernel (hγ : γ < 1) (alg : Algorithm 𝓢 𝓐 𝓡) :
    M.occupancy γ (Algorithm.markov fun _ ↦ (M.occupancy γ alg μ).condKernel) μ =
      M.occupancy γ alg μ :=
  (eq_occupancy_of_isCondKernel hγ (occupancy_mem_flowPolytope alg)).symm

/-- **Stationary policies realize all discounted values**: for bounded rewards, `γ < 1` and a
nonempty standard Borel action space, every algorithm has from the probability measure `μ` the
discounted value of the stationary policy that disintegrates its occupancy measure. -/
theorem runValue_markov_condKernel {M : MDP 𝓢 𝓐 ℝ} {C : ℝ} (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ) :
    M.runValue γ (Algorithm.markov fun _ ↦ (M.occupancy γ alg μ).condKernel) μ =
      M.runValue γ alg μ := by
  rw [runValue_eq_integral_occupancy hγ hR, occupancy_markov_condKernel hγ,
    runValue_eq_integral_occupancy hγ hR]

end StandardBorel

/-! ### Extreme points -/

section Splitting

variable {π ρ ρ₁ ρ₂ : Kernel 𝓢 𝓐} [IsMarkovKernel π] [IsMarkovKernel ρ] [IsMarkovKernel ρ₁]
  [IsMarkovKernel ρ₂] {s₀ : 𝓢}

/-- Whether a stationary policy visits a state `s₀` with positive probability does not depend on
its actions at `s₀`: for `γ < 1`, if `ρ` agrees with `π` except at `s₀` and the occupancy measure of
`π` from `μ` charges `s₀`, then so does that of `ρ`. -/
theorem occupancy_fst_singleton_ne_zero_of_forall_ne (hγ : γ < 1) (hρ : ∀ s ≠ s₀, ρ s = π s)
    (h : (M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst {s₀} ≠ 0) :
    (M.occupancy γ (Algorithm.markov fun _ ↦ ρ) μ).fst {s₀} ≠ 0 := by
  contrapose h
  set y := M.occupancy γ (Algorithm.markov fun _ ↦ ρ) μ
  have h_ae : ρ =ᵐ[y.fst] π := (measure_eq_zero_iff_ae_notMem.1 h).mono fun s hs ↦ hρ s hs
  have : y.IsCondKernel π := .congr h_ae
  rwa [← eq_occupancy_of_isCondKernel (x := y) hγ (occupancy_mem_flowPolytope _)]

/-- **Splitting a randomized action**: for `γ < 1` and a state space with measurable singletons, let
the stationary policies `ρ₁` and `ρ₂` agree with `π` except at a state `s₀` charged by the occupancy
measure of `π` from `μ`. If `π s₀ = p₁ • ρ₁ s₀ + p₂ • ρ₂ s₀` with positive weights, then the
occupancy measure of `π` is a mixture with positive weights of those of `ρ₁` and `ρ₂`. -/
theorem occupancy_mem_openSegment [MeasurableSingletonClass 𝓢] (hγ : γ < 1)
    (hs₀ : (M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst {s₀} ≠ 0)
    (hρ₁ : ∀ s ≠ s₀, ρ₁ s = π s) (hρ₂ : ∀ s ≠ s₀, ρ₂ s = π s) {p₁ p₂ : ℝ≥0} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hπ : π s₀ = p₁ • ρ₁ s₀ + p₂ • ρ₂ s₀) :
    M.occupancy γ (Algorithm.markov fun _ ↦ π) μ ∈
      openSegment ℝ≥0 (M.occupancy γ (Algorithm.markov fun _ ↦ ρ₁) μ)
        (M.occupancy γ (Algorithm.markov fun _ ↦ ρ₂) μ) := by
  have hp : p₁ + p₂ = 1 := by
    have h := congr($hπ univ)
    simp only [measure_univ, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  have hm₁ := occupancy_fst_singleton_ne_zero_of_forall_ne hγ hρ₁ hs₀
  have hm₂ := occupancy_fst_singleton_ne_zero_of_forall_ne hγ hρ₂ hs₀
  obtain ⟨c₁, c₂, hc₁, hc₂, hc, h_cond⟩ :=
    Measure.exists_isCondKernel_smul_add_smul hρ₁ hρ₂ hm₁ hm₂ hp₁ hp₂ hp hπ
  refine ⟨c₁, c₂, hc₁, hc₂, hc, eq_occupancy_of_isCondKernel hγ ?_⟩
  exact convex_flowPolytope (occupancy_mem_flowPolytope _) (occupancy_mem_flowPolytope _)
    hc₁.le hc₂.le hc

end Splitting

/-- For `γ < 1` and an action space with measurable diagonal, the occupancy measure of a measurable
deterministic stationary policy is an extreme point of the flow polytope (one direction of
[P, Proposition 6.9.3]). -/
theorem occupancy_policyAlg_mem_extremePoints [MeasurableEq 𝓐] (hγ : γ < 1) {d : 𝓢 → 𝓐}
    (hd : Measurable d) :
    M.occupancy γ (policyAlg d hd) μ ∈ (M.flowPolytope γ μ).extremePoints ℝ≥0 := by
  rw [policyAlg_eq_markov]
  set x := M.occupancy γ (Algorithm.markov fun _ ↦ Kernel.deterministic d hd) μ
  refine mem_extremePoints_iff_left.2 ⟨occupancy_mem_flowPolytope _, fun y hy z _ hyz ↦ ?_⟩
  obtain ⟨a, b, ha, -, -, h_eq⟩ := hyz
  have : IsFiniteMeasure y := (mem_flowPolytope_iff.1 hy).1
  have h_le : a • y ≤ x := (Measure.le_add_right le_rfl).trans_eq h_eq
  have h_ae : ∀ᵐ p ∂y, p.2 = d p.1 := by
    have h : ∀ᵐ p ∂x, p.2 = d p.1 :=
      (Measure.isCondKernel_deterministic_iff hd).1 isCondKernel_occupancy_markov_const
    exact (Measure.ae_smul_measure_iff ha.ne').1 (ae_mono h_le h)
  have : y.IsCondKernel (Kernel.deterministic d hd) :=
    (Measure.isCondKernel_deterministic_iff hd).2 h_ae
  exact eq_occupancy_of_isCondKernel hγ hy

/-- For `γ < 1` and a state space with measurable singletons, if the occupancy measure of a
stationary policy `π` from `μ` is an extreme point of the flow polytope, then `π` does not randomize
at a state `s₀` charged by its occupancy measure: `π s₀` takes only the values `0` and `1`. -/
theorem isZeroOneMeasure_of_occupancy_mem_extremePoints [MeasurableSingletonClass 𝓢]
    {π : Kernel 𝓢 𝓐} [IsMarkovKernel π] {s₀ : 𝓢} (hγ : γ < 1)
    (hx : M.occupancy γ (Algorithm.markov fun _ ↦ π) μ ∈ (M.flowPolytope γ μ).extremePoints ℝ≥0)
    (hs₀ : (M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst {s₀} ≠ 0) :
    IsZeroOneMeasure (π s₀) := by
  classical
  refine ⟨fun B hB ↦ or_iff_not_imp_left.2 fun hB₀ ↦ ?_⟩
  by_contra hB₁
  have hBc : π s₀ Bᶜ ≠ 0 := by rwa [Ne, prob_compl_eq_zero_iff hB]
  have := cond_isProbabilityMeasure hB₀
  have := cond_isProbabilityMeasure hBc
  -- `ρ C` plays at `s₀` an action of law `π s₀` conditioned on `C`, and `π` elsewhere
  let ρ (C : Set 𝓐) : Kernel 𝓢 𝓐 :=
    Kernel.piecewise (measurableSet_singleton s₀) (Kernel.const _ (cond (π s₀) C)) π
  have hρ (C : Set 𝓐) (s : 𝓢) (hs : s ≠ s₀) : ρ C s = π s := by simp [ρ, Kernel.piecewise_apply, hs]
  have hρ₀ (C : Set 𝓐) : ρ C s₀ = cond (π s₀) C := by simp [ρ, Kernel.piecewise_apply]
  have h_mem := occupancy_mem_openSegment (ρ₁ := ρ B) (ρ₂ := ρ Bᶜ) hγ hs₀ (hρ B) (hρ Bᶜ)
    (p₁ := (π s₀ B).toNNReal) (p₂ := (π s₀ Bᶜ).toNNReal)
    (ENNReal.toNNReal_pos hB₀ (measure_ne_top _ _)) (ENNReal.toNNReal_pos hBc (measure_ne_top _ _))
    (by
      rw [hρ₀, hρ₀, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
        ENNReal.coe_toNNReal (measure_ne_top _ _), ENNReal.coe_toNNReal (measure_ne_top _ _)]
      ext t -
      simpa [mul_comm] using (cond_add_cond_compl_eq (t := t) hB (π s₀)).symm)
  have h_eq := (mem_extremePoints_iff_left.1 hx).2 _ (occupancy_mem_flowPolytope _) _
    (occupancy_mem_flowPolytope _) h_mem
  set x := M.occupancy γ (Algorithm.markov fun _ ↦ π) μ
  have : x.IsCondKernel (ρ B) := by
    rw [← h_eq]
    exact isCondKernel_occupancy_markov_const
  have h : π s₀ B = ρ B s₀ B := by
    rw [Measure.IsCondKernel.apply_of_ne_zero x π hs₀,
      Measure.IsCondKernel.apply_of_ne_zero x (ρ B) hs₀]
  exact hB₁ (by rw [h, hρ₀, cond_apply_self hB₀ (measure_ne_top _ _)])

/-- **The extreme points of the flow polytope are the occupancy measures of the deterministic
stationary policies** [P, Proposition 6.9.3]: this holds for `γ < 1`, a countable state space with
measurable singletons, a nonempty standard Borel action space and every initial probability measure
`μ`. -/
theorem extremePoints_flowPolytope [Countable 𝓢] [MeasurableSingletonClass 𝓢]
    [StandardBorelSpace 𝓐] [Nonempty 𝓐] (hγ : γ < 1) :
    (M.flowPolytope γ μ).extremePoints ℝ≥0 =
      range fun d : {d : 𝓢 → 𝓐 // Measurable d} ↦ M.occupancy γ (policyAlg d d.property) μ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (range_subset_iff.2 fun d ↦ occupancy_policyAlg_mem_extremePoints hγ d.property)
  have hx_mem := extremePoints_subset hx
  have : IsFiniteMeasure x := (mem_flowPolytope_iff.1 hx_mem).1
  have hx_eq := eq_occupancy_of_isCondKernel (π := x.condKernel) hγ hx_mem
  have h_dirac (s : 𝓢) : ∃ a, x.fst {s} ≠ 0 → x.condKernel s = Measure.dirac a := by
    by_cases hs : x.fst {s} = 0
    · exact ⟨Classical.arbitrary 𝓐, fun h ↦ absurd hs h⟩
    · have := isZeroOneMeasure_of_occupancy_mem_extremePoints (π := x.condKernel) (s₀ := s) hγ
        (by rwa [← hx_eq]) (by rwa [← hx_eq])
      exact (IsZeroOneMeasure.exists_eq_dirac (μ := x.condKernel s)).imp fun a ha _ ↦ ha
  choose d hd using h_dirac
  have h_ae : x.condKernel =ᵐ[x.fst] Kernel.deterministic d .of_discrete :=
    (ae_iff_of_countable).2 fun s hs ↦ by rw [hd s hs, Kernel.deterministic_apply]
  have : x.IsCondKernel (Kernel.deterministic d .of_discrete) := .congr h_ae
  refine ⟨⟨d, .of_discrete⟩, ?_⟩
  simpa only [policyAlg_eq_markov] using (eq_occupancy_of_isCondKernel hγ hx_mem).symm

end Learning.MDP
