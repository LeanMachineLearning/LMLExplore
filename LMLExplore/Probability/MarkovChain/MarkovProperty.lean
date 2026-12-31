/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.Kernel.Operator
public import Mathlib.Probability.HasCondDistrib
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.MarkovProperty

import LMLExplore.Probability.HasCondDistrib
import TauCeti.Probability.MarkovChain.Filtered.Path

/-!
# Means and conditional laws of the states of a Markov chain

Let `X` be the coordinate process on path space `ℕ → α` under the law `markovChainLaw ν κ` of the
homogeneous Markov chain with initial law `ν` and transition kernel `κ`, with its natural filtration
`MeasureTheory.Filtration.piLE`. This file expresses the mean of a bounded measurable function of
`X n`, for the chain started at a point, through the action `κ.integralCLM` of `κ` on bounded
measurable functions, and states the law of the next state given the past as a conditional
distribution. The Markov property in conditional-expectation form,
`E[f (X (n + 1)) | X 0, …, X n] = ∫ f dκ (X n)` for bounded measurable `f`, is Tau Ceti's
`TauCeti.Probability.isMarkovChain_markovChainLaw` (field `IsMarkovChain.condExp_eq`, and
`IsMarkovChain.condExp_add` for `k` steps); this file adds the version for a function of two
successive states. On a countable space, the chain almost surely makes only transitions of nonzero
probability, and on a finite space the mean of a function of its first states is a finite sum.

## Main statements

* `ProbabilityTheory.Kernel.integral_eval_markovChainKernel`: started from `x`, the mean of
  `g (X n)` is `κ ^ n g x`.
* `ProbabilityTheory.Kernel.markovChainKernel_map_prodMk_eval_zero`: started from `x`, the chain
  is at `x` at time `0`, in the form of a joint law: the pair `(X 0, X)` has law
  `(Kernel.id ×ₖ κ.markovChainKernel) x`. Unlike an almost sure equality `X 0 = x`, this needs no
  measurable singletons.
* `ProbabilityTheory.Kernel.markovChainKernel_map_shift_iterate`: started from `x`, the path
  shifted by `n` steps is the chain started from the law `(κ ^ n) x`.
* `ProbabilityTheory.Kernel.Invariant.markovChainLaw_map_eval`: if the initial law is invariant,
  every state has this law.
* `MeasureTheory.Measure.lintegral_markovChainLaw`: the integral of a function `f ≥ 0` of the path
  is the integral over the initial law of its integrals for the chains started at fixed states.
* `MeasureTheory.Measure.hasCondDistrib_eval_succ_markovChainLaw`: given `X 0, …, X n`, the next
  state `X (n + 1)` has conditional law `κ (X n)`.
  `MeasureTheory.Measure.hasCondDistrib_eval_succ_eval_markovChainLaw`: the same holds given `X n`
  only.
* `MeasureTheory.Measure.ae_forall_singleton_ne_zero_markovChainLaw`: on a countable space, the
  chain almost surely makes only transitions of nonzero probability.
* `MeasureTheory.Measure.ae_forall_eq_imp_shift_iterate`: a property that holds almost surely for
  the paths started from a state `z` holds almost surely for the path after each visit to `z`.
* `TauCeti.Probability.markovChainLaw_univ`: the law of the chain has the mass of the initial
  measure.
* `TauCeti.Probability.IsMarkovChain.condExp_pair_succ`: given the past up to time `n`, the mean of
  `F (X n) (X (n + 1))` is `∫ y, F (X n) y ∂κ (X n)`, for a bounded measurable `F`.
* `TauCeti.Probability.integral_prefix_markovChainLaw`: on a finite space, the expectation of a
  function of the first states, as a sum.
-/

public section

open MeasureTheory LMLExplore TauCeti.Probability
open scoped ENNReal lp

namespace ProbabilityTheory.Kernel

variable {α : Type*} {mα : MeasurableSpace α} {κ : Kernel α α} [IsMarkovKernel κ]

/-- Started from `x`, the chain is at time `n` distributed as `(κ ^ n) x`
(`ProbabilityTheory.Kernel.markovChainKernel_map_eval`), so that the mean of `g` at time `n` is
the action of `κ ^ n` on `g` at `x`. -/
theorem integral_eval_markovChainKernel (g : boundedMeasurable α) (n : ℕ) (x : α) :
    ∫ y, (g : ℓ^∞(α, ℝ)) (y n) ∂κ.markovChainKernel x =
      ((κ ^ n).integralCLM g : ℓ^∞(α, ℝ)) x := by
  rw [integralCLM_apply, ← markovChainKernel_map_eval, Kernel.map_apply _ (measurable_pi_apply n),
    integral_map (measurable_pi_apply n).aemeasurable
      (boundedMeasurable.measurable g).aestronglyMeasurable]

/-- Started from `x`, the chain is at `x` at time `0`: the pair `(X 0, X)` has the law of `(x, X)`.
This is the joint-law form of `X 0 = x` almost surely, which would need measurable singletons. It
is the Markov property `Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd` at time `0`
from a Dirac initial law. -/
theorem markovChainKernel_map_prodMk_eval_zero :
    κ.markovChainKernel.map (fun z ↦ (z 0, z)) = Kernel.id ×ₖ κ.markovChainKernel := by
  ext x : 1
  have h := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac x) κ 0
  simp only [Function.iterate_zero, id_eq] at h
  have hpre : (markovChainLaw (Measure.dirac x) κ).map (fun z (i : Fin 1) ↦ z i.val) =
      Measure.dirac (fun _ ↦ x) := by
    have hc : (fun (z : ℕ → α) (i : Fin 1) ↦ z i.val) = (fun a _ ↦ a) ∘ fun z ↦ z 0 := by
      funext z i
      rw [Fin.fin_one_eq_zero i]
      rfl
    have hm : Measurable fun (a : α) (_ : Fin 1) ↦ a := Measurable.of_eval fun _ ↦ measurable_id
    rw [hc, ← Measure.map_map hm (measurable_pi_apply 0), markovChainLaw_map_eval_zero,
      Measure.map_dirac' hm]
  rw [hpre, Measure.compProd_eq_comp_prod, Measure.dirac_bind (Kernel.measurable _),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.comap_apply,
    markovChainKernel_apply] at h
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    markovChainKernel_apply]
  have h2 := congrArg (Measure.map fun p : (Fin 1 → α) × (ℕ → α) ↦ (p.1 0, p.2)) h
  rwa [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    at h2

/-- Started from `x`, the path shifted by `n` steps is the chain started from the law `(κ ^ n) x`
(`Measure.markovChainLaw_map_shift_iterate` from a Dirac initial law). -/
theorem markovChainKernel_map_shift_iterate (n : ℕ) :
    κ.markovChainKernel.map (shift α)^[n] = κ.markovChainKernel ∘ₖ (κ ^ n) := by
  ext x : 1
  rw [Kernel.map_apply _ (measurable_shift.iterate n), markovChainKernel_apply,
    Measure.markovChainLaw_map_shift_iterate, Measure.dirac_bind (Kernel.measurable _),
    Kernel.comp_apply, Measure.markovChainLaw_eq_comp]

/-- **The states of a stationary chain.** If the initial measure `π` is invariant for the Markov
kernel `κ`, the state at every time `n` has law `π`. -/
theorem Invariant.markovChainLaw_map_eval {π : Measure α} (hπ : κ.Invariant π) (n : ℕ) :
    (markovChainLaw π κ).map (fun ω ↦ ω n) = π := by
  rw [Measure.markovChainLaw_map_eval, hπ.pow_comp]

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open ProbabilityTheory Kernel

variable {α : Type*} {mα : MeasurableSpace α} {κ : Kernel α α} [IsMarkovKernel κ]
  {ν : Measure α} [IsProbabilityMeasure ν]

/-- The integral of a function `f ≥ 0` of the path of the chain with initial law `ν` is the integral
over `ν` of its integrals for the chains started at fixed states. The initial measure `ν` is
arbitrary. -/
theorem lintegral_markovChainLaw (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]
    {f : (ℕ → α) → ℝ≥0∞} (hf : AEMeasurable f (markovChainLaw ν κ)) :
    ∫⁻ ω, f ω ∂markovChainLaw ν κ = ∫⁻ x, ∫⁻ ω, f ω ∂markovChainLaw (Measure.dirac x) κ ∂ν := by
  rw [Measure.markovChainLaw_eq_comp] at hf ⊢
  simpa only [markovChainKernel_apply] using
    Measure.lintegral_bind κ.markovChainKernel.aemeasurable hf

/-- The next state of the chain has conditional law `κ` from the last state, given the prefix of
the path, for an s-finite initial measure: the conditional-distribution form of
`TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd`. -/
theorem hasCondDistrib_eval_succ_markovChainLaw {ν : Measure α} [SFinite ν] (n : ℕ) :
    HasCondDistrib (fun ω : ℕ → α ↦ ω (n + 1)) (initSeg (n + 1))
      (κ.comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) (measurable_pi_apply _))
      (markovChainLaw ν κ) where
  aemeasurable := by fun_prop
  map_eq := by
    simpa only [initSeg_def] using markovChainLaw_map_prefix_succ_eq_compProd ν κ n

/-- The next state of the chain has conditional law `κ` given the last state, for an s-finite
initial measure: the conditional-distribution form of
`TauCeti.Probability.markovChainLaw_map_pair_succ`. -/
theorem hasCondDistrib_eval_succ_eval_markovChainLaw {ν : Measure α} [SFinite ν] (n : ℕ) :
    HasCondDistrib (fun ω : ℕ → α ↦ ω (n + 1)) (fun ω ↦ ω n) κ (markovChainLaw ν κ) where
  aemeasurable := by fun_prop
  map_eq := markovChainLaw_map_pair_succ ν κ n

/-- Almost surely, a Markov chain on a countable space only makes transitions of nonzero
probability. -/
theorem ae_forall_singleton_ne_zero_markovChainLaw {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (ν : Measure α) [SFinite ν] (κ : Kernel α α)
    [IsMarkovKernel κ] : ∀ᵐ x ∂markovChainLaw ν κ, ∀ n, κ (x n) {x (n + 1)} ≠ 0 :=
  ae_all_iff.2 fun n ↦ (hasCondDistrib_eval_succ_eval_markovChainLaw n).ae_apply_singleton_ne_zero

/-- **The Markov property at the visits of a state**: a property of the path that is almost sure for
the chain started at `z` holds almost surely, for every initial measure, for the path from any time
at which it is at `z`. -/
theorem ae_forall_eq_imp_shift_iterate {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) {κ : Kernel α α} [IsMarkovKernel κ] {z : α} {p : (ℕ → α) → Prop}
    (hp : ∀ᵐ x ∂markovChainLaw (dirac z) κ, p x) :
    ∀ᵐ x ∂markovChainLaw ν κ, ∀ n, x n = z → p ((shift α)^[n] x) := by
  obtain ⟨B, hB, hBm, hBp⟩ := hp.exists_measurable_mem
  have hm : MeasurableSet {x : ℕ → α | x 0 = z → x ∈ B} :=
    ((measurable_pi_apply 0) (measurableSet_singleton z)).imp hBm
  -- it suffices to treat the chain started at a state `w`, and one time `n`
  suffices h : ∀ᵐ x ∂markovChainLaw ν κ, ∀ n, x n = z → (shift α)^[n] x ∈ B by
    filter_upwards [h] with x hx n hn using hBp _ (hx n hn)
  refine ae_all_iff.2 fun n ↦ ?_
  have hmn : MeasurableSet {x : ℕ → α | x n = z → (shift α)^[n] x ∈ B} :=
    ((measurable_pi_apply n) (measurableSet_singleton z)).imp (measurable_shift_iterate n hBm)
  rw [markovChainLaw_eq_comp]
  refine ae_comp_of_ae_ae hmn (ae_of_all _ fun w ↦ ?_)
  -- the path from the time `n` on is the chain started from the law of the state at the time `n`
  have hn : ∀ᵐ x ∂(markovChainLaw (dirac w) κ).map (shift α)^[n], x 0 = z → x ∈ B := by
    rw [markovChainLaw_map_shift_iterate, markovChainLaw_eq_comp]
    refine ae_comp_of_ae_ae hm (ae_of_all _ fun v ↦ ?_)
    rw [markovChainKernel_apply]
    rcases eq_or_ne v z with rfl | hv
    · filter_upwards [hB] with x hx _ using hx
    · filter_upwards [markovChainLaw_dirac_ae_apply_zero κ v] with x hx h0
      exact absurd (hx.symm.trans h0) hv
  rw [markovChainKernel_apply]
  filter_upwards [ae_of_ae_map (measurable_shift_iterate n).aemeasurable hn] with x hx hxn
  exact hx (by rw [shift_iterate_apply, zero_add, hxn])

end MeasureTheory.Measure

namespace TauCeti.Probability

open ProbabilityTheory

/-- The law of a Markov chain, as a measure on the paths, has the mass of the initial measure. -/
@[simp]
lemma markovChainLaw_univ {α : Type*} [MeasurableSpace α] (ν : Measure α) (κ : Kernel α α)
    [IsMarkovKernel κ] : markovChainLaw ν κ Set.univ = ν Set.univ := by
  conv_rhs => rw [← markovChainLaw_map_eval_zero ν κ]
  rw [Measure.map_apply (measurable_pi_apply 0) .univ, Set.preimage_univ]

/-- **The conditional mean of a function of two successive states of a Markov chain**: for a bounded
measurable `F`, `E[F (X n) (X (n + 1)) | ℱ n] = ∫ y, F (X n) y ∂κ (X n)` almost everywhere. -/
theorem IsMarkovChain.condExp_pair_succ {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]
    (h : IsMarkovChain ℱ X κ μ) (n : ℕ) {F : α → α → ℝ} (hF : Measurable (Function.uncurry F))
    (hFb : ∃ C : ℝ, ∀ x y, ‖F x y‖ ≤ C) :
    μ[fun ω ↦ F (X n ω) (X (n + 1) ω) | ℱ n] =ᵐ[μ] fun ω ↦ ∫ y, F (X n ω) y ∂κ (X n ω) := by
  obtain ⟨C, hC⟩ := hFb
  have hm : Measurable fun w : ℕ → α ↦ (w 0, w 1) := by fun_prop
  -- the first two states of the chain started at `x` have the law `δ_x ⊗ κ`
  have hint (x : α) : ∫ w, F (w 0) (w 1) ∂markovChainLaw (Measure.dirac x) κ =
      ∫ y, F x y ∂κ x := by
    have hi : Integrable (Function.uncurry F) (Measure.dirac x ⊗ₘ κ) :=
      .of_bound hF.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC p.1 p.2)
    have hlaw := markovChainLaw_map_pair_succ (ν := Measure.dirac x) (κ := κ) 0
    rw [markovChainLaw_map_eval_zero] at hlaw
    refine (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm.trans ?_
    rw [hlaw, Measure.integral_compProd hi]
    exact integral_dirac' _ x hF.stronglyMeasurable.integral_kernel_prod_right
  have := h.isFiniteMeasure
  simpa [hint] using h.condExp_processShift n (f := fun w ↦ F (w 0) (w 1))
    (.of_bound (hF.comp hm).aestronglyMeasurable C (ae_of_all _ fun w ↦ hC _ _))

/-- **Expectations of functions of the first states of a Markov chain on a finite space**: the
expectation of a function of the first `n + 1` states is its sum over the words `v` of length
`n + 1`, weighted by `ν {v 0} * ∏ i < n, κ (v i) {v (i + 1)}`. -/
theorem integral_prefix_markovChainLaw {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] (n : ℕ) (F : (Fin (n + 1) → α) → ℝ) :
    ∫ w, F (fun i ↦ w i) ∂markovChainLaw ν κ =
      ∑ v, (ν.real {v 0} * ∏ i : Fin n, (κ (v i.castSucc)).real {v i.succ}) * F v := by
  classical
  have hm : Measurable fun (w : ℕ → α) (i : Fin (n + 1)) ↦ w i :=
    .of_eval fun i ↦ measurable_pi_apply _
  rw [← integral_map (φ := fun (w : ℕ → α) (i : Fin (n + 1)) ↦ w i) hm.aemeasurable
    (measurable_of_finite F).aestronglyMeasurable, integral_fintype .of_finite]
  simp_rw [measureReal_def, markovChainLaw_map_prefix_apply_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_prod, smul_eq_mul]

end TauCeti.Probability
