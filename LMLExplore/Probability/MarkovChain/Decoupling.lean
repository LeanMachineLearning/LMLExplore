/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
public import LMLExplore.Probability.Kernel.MixingTime
public import TauCeti.Probability.MarkovChain.MarkovProperty

import LMLExplore.Probability.MarkovChain.MarkovProperty

/-!
# Decoupling the past and the far future of a Markov chain

Let `X` be a homogeneous Markov chain with transition kernel `κ`, started from any initial law
`ν`. Its *past* up to time `t` is the prefix `(X 0, …, X t)`, and its *future* from time `t + τ`
is the path `(X (t + τ + k))ₖ`. Their joint law is within `2 * δ(κ ^ τ)` in total variation of
the product of their marginals, where `δ` is the Dobrushin coefficient: the past and the future
`τ` steps later are nearly independent once `κ ^ τ` contracts. This is the β-mixing bound of a
Markov chain, and it is the step at which analyses of algorithms along a single trajectory, such
as temporal-difference learning with Markovian observations, replace a sample by an independent
copy. When the chain starts from an invariant law `ν`, the bound improves to `2 * d(τ)`, with the
distance to stationarity `d(τ) = ⨆ x, tvDist ((κ ^ τ) x) ν / 2`, which is at most `δ(κ ^ τ)`.

## Main statements

* `MeasureTheory.Measure.tvDist_map_prefix_shift_iterate_markovChainLaw_le`: under
  `markovChainLaw ν κ`, the joint law of the prefix up to time `t` and of the path from time
  `t + τ` is within `2 * δ(κ ^ τ)` of the product of their laws.
* `ProbabilityTheory.HasLaw.tvDist_map_prefix_processShift_le`: the same for a process whose path
  has law `markovChainLaw ν κ`.
* `ProbabilityTheory.HasLaw.abs_integral_prefix_processShift_sub_integral_prod_le`: the
  test-function form, for a real function `f` of the past and the future whose values differ by
  at most `c`: the mean of `f` changes by at most `c * δ(κ ^ τ)` when the future is replaced by
  an independent copy.
* From an invariant initial law `ν`, the same three bounds with `d(τ)` in place of `δ(κ ^ τ)`:
  - `Measure.tvDist_map_prefix_shift_iterate_markovChainLaw_le_two_mul_tvToStationary`;
  - `HasLaw.tvDist_map_prefix_processShift_le_two_mul_tvToStationary`;
  - `HasLaw.abs_integral_prefix_processShift_sub_integral_prod_le_mul_tvToStationary`.

## Implementation notes

By the Markov property at time `t`
(`MeasureTheory.Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd`), the joint law is
`π ⊗ₘ ρ`, with `π` the law of the prefix and `ρ` the kernel that runs `τ` steps of `κ` from the
last state of a prefix and then the chain. The decoupling bound
`MeasureTheory.tvDist_compProd_prod_comp_le_two_mul_tvContraction`,
`tvDist (π ⊗ₘ ρ) (π.prod (ρ ∘ₘ π)) ≤ 2 * δ(ρ)`, and the submultiplicativity of the Dobrushin
coefficient give the bound `2 * δ(ρ) ≤ 2 * δ(κ ^ τ)`. From an invariant law `ν`, the law of the
future path is the chain started from `ν`, and comparing `ρ` with it from each prefix
(`MeasureTheory.tvDist_compProd_right_le` and the data processing inequality) gives `2 * d(τ)`.

## References

* [J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning
  with linear function approximation*, 2018][BRS18], Lemma 9: the test-function form, with
  `δ(κ ^ τ)`, or `d(τ)` from an invariant law, in place of the uniform mixing bound `m * ρ ^ τ` of
  the source
* [D. A. Levin, Y. Peres and E. L. Wilmer, *Markov chains and mixing times*, 2nd edition,
  2017][LPW17], §4.5
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
  (κ : Kernel α α) [IsMarkovKernel κ]

/-- **The Markov property at time `t`, as a joint law**: under `markovChainLaw ν κ`, the pair of
the past `(X 0, …, X t)` and the future path `(X (t + τ + k))ₖ` has law `π ⊗ₘ ρ`, where `π` is the
law of the past and `ρ` runs `τ` steps of `κ` from the last state of a prefix, then the chain. -/
private lemma map_prefix_shift_iterate_markovChainLaw_eq_compProd (t τ : ℕ) :
    (markovChainLaw ν κ).map
        (fun x ↦ ((fun i : Fin (t + 1) ↦ x i.val), (shift α)^[t + τ] x)) =
      ((markovChainLaw ν κ).map fun x (i : Fin (t + 1)) ↦ x i.val) ⊗ₘ
        (κ.markovChainKernel ∘ₖ (κ ^ τ).comap (fun w : Fin (t + 1) → α ↦ w (Fin.last t))
          (measurable_pi_apply _)) := by
  have hpre : Measurable fun (x : ℕ → α) (i : Fin (t + 1)) ↦ x i.val := by fun_prop
  have hfun : (fun x : ℕ → α ↦ ((fun i : Fin (t + 1) ↦ x i.val), (shift α)^[t + τ] x)) =
      Prod.map id (shift α)^[τ] ∘ fun x ↦ ((fun i : Fin (t + 1) ↦ x i.val), (shift α)^[t] x) := by
    funext x
    rw [add_comm t τ, Function.comp_apply, Prod.map_apply, id_eq, Function.iterate_add_apply]
  have hρ : (κ.markovChainKernel.comap _ (measurable_pi_apply (Fin.last t))).map (shift α)^[τ] =
      κ.markovChainKernel ∘ₖ (κ ^ τ).comap (fun w : Fin (t + 1) → α ↦ w (Fin.last t))
        (measurable_pi_apply _) := by
    rw [← Kernel.comap_map_comm _ _ (measurable_shift_iterate τ),
      Kernel.markovChainKernel_map_shift_iterate, ← Kernel.comp_deterministic_eq_comap,
      Kernel.comp_assoc, Kernel.comp_deterministic_eq_comap]
  rw [hfun, ← Measure.map_map (measurable_id.prodMap (measurable_shift_iterate τ))
    (hpre.prodMk (measurable_shift_iterate t)),
    markovChainLaw_map_prefix_shift_iterate_eq_compProd, ← Measure.compProd_map
      (measurable_shift_iterate τ), hρ]

/-- **The β-mixing bound of a Markov chain**: under `markovChainLaw ν κ`, the joint law of the
past `(X 0, …, X t)` and of the future path `(X (t + τ + k))ₖ` is within `2 * δ(κ ^ τ)` in total
variation of the product of their laws. -/
theorem tvDist_map_prefix_shift_iterate_markovChainLaw_le (t τ : ℕ) :
    tvDist ((markovChainLaw ν κ).map
        fun x ↦ ((fun i : Fin (t + 1) ↦ x i.val), (shift α)^[t + τ] x))
      (((markovChainLaw ν κ).map fun x (i : Fin (t + 1)) ↦ x i.val).prod
        ((markovChainLaw ν κ).map (shift α)^[t + τ])) ≤
      2 * Kernel.tvContraction (κ ^ τ) := by
  have hpre : Measurable fun (x : ℕ → α) (i : Fin (t + 1)) ↦ x i.val := by fun_prop
  have hlast : Measurable fun w : Fin (t + 1) → α ↦ w (Fin.last t) := measurable_pi_apply _
  set π := (markovChainLaw ν κ).map fun x (i : Fin (t + 1)) ↦ x i.val
  -- the kernel from a prefix to the future path: `τ` steps of `κ` from its last state, then the
  -- chain
  set ρ := κ.markovChainKernel ∘ₖ (κ ^ τ).comap _ hlast
  -- Step 1: the Markov property at time `t` gives the joint law `π ⊗ₘ ρ`
  have hjoint := map_prefix_shift_iterate_markovChainLaw_eq_compProd ν κ t τ
  -- Step 2: its second marginal is the law of the future path
  have hsnd : (markovChainLaw ν κ).map (shift α)^[t + τ] = ρ ∘ₘ π := by
    rw [← Measure.snd_compProd, ← hjoint, Measure.snd_map_prodMk hpre
      (measurable_shift_iterate _)]
  -- Step 3: decouple, and bound the Dobrushin coefficient of `ρ` by that of `κ ^ τ`
  rw [hjoint, hsnd]
  exact (tvDist_compProd_prod_comp_le_two_mul_tvContraction ρ).trans
    (mul_le_mul_of_nonneg_left ((Kernel.tvContraction_comp_le_right _ _).trans
      (Kernel.tvContraction_comap_le hlast)) zero_le_two)

/-- **The β-mixing bound of a stationary Markov chain**: if `ν` is invariant for `κ`, under
`markovChainLaw ν κ` the joint law of the past `(X 0, …, X t)` and of the future path
`(X (t + τ + k))ₖ` is within `2 * d(τ)` in total variation of the product of their laws, where
`d` is the distance to stationarity from `ν`. -/
theorem tvDist_map_prefix_shift_iterate_markovChainLaw_le_two_mul_tvToStationary
    (hκ : κ.Invariant ν) (t τ : ℕ) :
    tvDist ((markovChainLaw ν κ).map
        fun x ↦ ((fun i : Fin (t + 1) ↦ x i.val), (shift α)^[t + τ] x))
      (((markovChainLaw ν κ).map fun x (i : Fin (t + 1)) ↦ x i.val).prod
        ((markovChainLaw ν κ).map (shift α)^[t + τ])) ≤
      2 * Kernel.tvToStationary κ ν τ := by
  -- Step 1: from the invariant law, the future path is the chain started from `ν`
  have hfut : (markovChainLaw ν κ).map (shift α)^[t + τ] = κ.markovChainKernel ∘ₘ ν := by
    rw [markovChainLaw_map_shift_iterate, (hκ.pow (t + τ)).def, markovChainLaw_eq_comp]
  rw [map_prefix_shift_iterate_markovChainLaw_eq_compProd, hfut, ← Measure.compProd_const]
  -- Step 2: from a prefix ending at `x`, the future path is the chain started from `(κ ^ τ) x`,
  -- within `tvDist ((κ ^ τ) x) ν ≤ 2 * d(τ)` of the chain started from `ν`
  refine (tvDist_compProd_right_le (ε := 2 * Kernel.tvToStationary κ ν τ)
    (ae_of_all _ fun w ↦ ?_)).trans_eq (by simp)
  rw [Kernel.const_apply, Kernel.comp_apply, Kernel.comap_apply]
  refine (tvDist_comp_le _ _ _).trans ?_
  linarith [κ.tvDist_pow_apply_div_two_le_tvToStationary_of_isFiniteKernel (π := ν) (t := τ)
    (w (Fin.last t))]

end MeasureTheory.Measure

namespace ProbabilityTheory.HasLaw

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {ν : Measure α}
  [IsProbabilityMeasure ν] {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure Ω} {X : ℕ → Ω → α}

omit [IsProbabilityMeasure ν] in
/-- The joint law of the past and the future of a process whose path has law
`markovChainLaw ν κ` is at the same total variation distance from the product of their laws as
for the canonical process. -/
private lemma tvDist_map_prefix_processShift_eq
    (h : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ) (t τ : ℕ) :
    tvDist (μ.map fun ω ↦ ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω))
      ((μ.map fun ω (i : Fin (t + 1)) ↦ X i ω).prod (μ.map (processShift X (t + τ)))) =
      tvDist ((markovChainLaw ν κ).map
          fun x ↦ ((fun i : Fin (t + 1) ↦ x i.val), (shift α)^[t + τ] x))
        (((markovChainLaw ν κ).map fun x (i : Fin (t + 1)) ↦ x i.val).prod
          ((markovChainLaw ν κ).map (shift α)^[t + τ])) := by
  have hpre : Measurable fun (x : ℕ → α) (i : Fin (t + 1)) ↦ x i.val := by fun_prop
  -- each law is the image of the path law
  have h₁ := ((hasLaw_map (hpre.prodMk (measurable_shift_iterate (t + τ))).aemeasurable).comp
    h).map_eq
  have h₂ := ((hasLaw_map hpre.aemeasurable).comp h).map_eq
  have h₃ := ((hasLaw_map (measurable_shift_iterate (α := α) (t + τ)).aemeasurable).comp h).map_eq
  rw [processShift_eq_shift_iterate]
  -- `Function.comp` unfolds to the pointwise forms of the statement
  simp only [Function.comp_def] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

/-- **The β-mixing bound for a process with the law of a Markov chain**: if the path of `X` has
law `markovChainLaw ν κ`, the joint law of the past `(X 0, …, X t)` and of the future path
`processShift X (t + τ)` is within `2 * δ(κ ^ τ)` in total variation of the product of their
laws. -/
theorem tvDist_map_prefix_processShift_le (h : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ)
    (t τ : ℕ) :
    tvDist (μ.map fun ω ↦ ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω))
      ((μ.map fun ω (i : Fin (t + 1)) ↦ X i ω).prod (μ.map (processShift X (t + τ)))) ≤
      2 * Kernel.tvContraction (κ ^ τ) :=
  (tvDist_map_prefix_processShift_eq h t τ).trans_le
    (Measure.tvDist_map_prefix_shift_iterate_markovChainLaw_le ν κ t τ)

/-- **The β-mixing bound for a stationary process with the law of a Markov chain**: if `ν` is
invariant for `κ` and the path of `X` has law `markovChainLaw ν κ`, the joint law of the past
`(X 0, …, X t)` and of the future path `processShift X (t + τ)` is within `2 * d(τ)` in total
variation of the product of their laws, where `d` is the distance to stationarity from `ν`. -/
theorem tvDist_map_prefix_processShift_le_two_mul_tvToStationary (hκ : κ.Invariant ν)
    (h : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ) (t τ : ℕ) :
    tvDist (μ.map fun ω ↦ ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω))
      ((μ.map fun ω (i : Fin (t + 1)) ↦ X i ω).prod (μ.map (processShift X (t + τ)))) ≤
      2 * Kernel.tvToStationary κ ν τ :=
  (tvDist_map_prefix_processShift_eq h t τ).trans_le
    (Measure.tvDist_map_prefix_shift_iterate_markovChainLaw_le_two_mul_tvToStationary ν κ hκ t τ)

/-- The test-function form of a bound `2 * ε` on the total variation distance between the joint
law of the past and the future and the product of their laws: the mean of a function `f` whose
values differ by at most `c` moves by at most `c * ε`. -/
private lemma abs_integral_prefix_processShift_sub_integral_prod_le_of_tvDist_le
    (h : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ) (t τ : ℕ)
    {f : (Fin (t + 1) → α) × (ℕ → α) → ℝ} (hf : Measurable f) {c : ℝ} (hfc : ∀ p q, f p - f q ≤ c)
    {ε : ℝ}
    (hε : tvDist (μ.map fun ω ↦ ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω))
      ((μ.map fun ω (i : Fin (t + 1)) ↦ X i ω).prod (μ.map (processShift X (t + τ)))) ≤ 2 * ε) :
    |∫ ω, f ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω) ∂μ -
        ∫ p, f p ∂((μ.map fun ω (i : Fin (t + 1)) ↦ X i ω).prod
          (μ.map (processShift X (t + τ))))| ≤ c * ε := by
  have hpre : Measurable fun (x : ℕ → α) (i : Fin (t + 1)) ↦ x i.val := by fun_prop
  have hpair : AEMeasurable (fun ω ↦ ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω))
      μ := by
    rw [processShift_eq_shift_iterate]
    exact (hpre.prodMk (measurable_shift_iterate (t + τ))).comp_aemeasurable h.aemeasurable
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_iff.2 inferInstance
  obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure
    (μ.map fun ω ↦ ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω))
  have hc : 0 ≤ c := by simpa using hfc p p
  rw [← integral_map hpair hf.aestronglyMeasurable]
  refine (abs_integral_sub_integral_le_mul_tvDist_of_forall_sub_le (by simp)
    hf.aestronglyMeasurable hf.aestronglyMeasurable hfc).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hε hc]

/-- **Decoupling the past and the future of a Markov chain**, a form of [BRS18, Lemma 9] with
`δ(κ ^ τ)` in place of its uniform mixing bound: if the path of `X` has law `markovChainLaw ν κ`
and `f` is a measurable real function of a prefix and a path whose values differ by at most `c`,
the mean of `f` at the past `(X 0, …, X t)` and the future path `processShift X (t + τ)` differs
by at most `c * δ(κ ^ τ)` from its integral against the product of the laws of the past and the
future. -/
theorem abs_integral_prefix_processShift_sub_integral_prod_le
    (h : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ) (t τ : ℕ)
    {f : (Fin (t + 1) → α) × (ℕ → α) → ℝ} (hf : Measurable f) {c : ℝ} (hfc : ∀ p q, f p - f q ≤ c) :
    |∫ ω, f ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω) ∂μ -
        ∫ p, f p ∂((μ.map fun ω (i : Fin (t + 1)) ↦ X i ω).prod
          (μ.map (processShift X (t + τ))))| ≤
      c * Kernel.tvContraction (κ ^ τ) :=
  abs_integral_prefix_processShift_sub_integral_prod_le_of_tvDist_le h t τ hf hfc
    (tvDist_map_prefix_processShift_le h t τ)

/-- **Decoupling the past and the future of a stationary Markov chain** [BRS18, Lemma 9], with
the distance to stationarity `d(τ)` in place of its uniform mixing bound `m * ρ ^ τ`: if `ν` is
invariant for `κ`, the path of `X` has law `markovChainLaw ν κ` and `f` is a measurable real
function of a prefix and a path whose values differ by at most `c`, the mean of `f` at the past
`(X 0, …, X t)` and the future path `processShift X (t + τ)` differs by at most `c * d(τ)` from
its integral against the product of the laws of the past and the future. -/
theorem abs_integral_prefix_processShift_sub_integral_prod_le_mul_tvToStationary
    (hκ : κ.Invariant ν) (h : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ) (t τ : ℕ)
    {f : (Fin (t + 1) → α) × (ℕ → α) → ℝ} (hf : Measurable f) {c : ℝ} (hfc : ∀ p q, f p - f q ≤ c) :
    |∫ ω, f ((fun i : Fin (t + 1) ↦ X i ω), processShift X (t + τ) ω) ∂μ -
        ∫ p, f p ∂((μ.map fun ω (i : Fin (t + 1)) ↦ X i ω).prod
          (μ.map (processShift X (t + τ))))| ≤
      c * Kernel.tvToStationary κ ν τ :=
  abs_integral_prefix_processShift_sub_integral_prod_le_of_tvDist_le h t τ hf hfc
    (tvDist_map_prefix_processShift_le_two_mul_tvToStationary hκ h t τ)

end ProbabilityTheory.HasLaw
