/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Dynamics.PrefixProd
public import LMLExplore.Probability.Process.WordProb
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.Kernel.Posterior
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Hidden Markov laws and the forward recursion

A hidden Markov model has a Markov chain of hidden states, with initial law `μ` and transition
kernel `T`, and an observation for each of them, drawn from an emission kernel `B`. The spaces of
the states and of the observations are arbitrary measurable spaces. The observation `t` is emitted
by the state `t`, for `t = 0, 1, …`: the first observation is emitted by the initial state, of law
`μ`, before any transition.

Suppose that the emission laws have densities with respect to a σ-finite measure `ν`,
`B s = ν.withDensity (g s)` with `g` jointly measurable. The **forward recursion** computes from the
observations `y` the measures `α 0, α 1, …` on the states, with

`α 0 (ds) = g s (y 0) μ(ds)` and `α (n + 1) (ds') = g s' (y (n + 1)) ∫ T s (ds') α n (ds)`.

The joint law of the first `n + 1` observations and of the hidden state at time `n` is then
`α n (ds) ν(dy 0) ⋯ ν(dy n)`, and the joint density of the first `n + 1` observations is the total
mass of `α n`. On a countable alphabet, with `ν` the counting measure, this total mass is the
probability of the word `y`.

## Main definitions

* `ProbabilityTheory.hiddenMarkovJointLaw μ T B`: the law of the sequence of the pairs of a hidden
  state and of its observation, on `ℕ → S × A`.
* `ProbabilityTheory.hiddenMarkovLaw μ T B`: the law of the sequence of the observations, on
  `ℕ → A`.
* `ProbabilityTheory.hiddenMarkovForward μ T g n y`: the measure `α n` of the forward recursion, for
  the emission densities `g` and the observations `y : Fin (n + 1) → A`.
* `ProbabilityTheory.hiddenMarkovMatrix t b a`: the matrix with entries `b s a * t s s'` of a letter
  `a`, for a transition matrix `t` and an emission matrix `b`.

## Main statements

* `ProbabilityTheory.hiddenMarkovJointLaw_map_fst`: the hidden states are the Markov chain of
  initial law `μ` and kernel `T`.
* `ProbabilityTheory.hiddenMarkovLaw_deterministic`: if the observation is a function of the hidden
  state, the law of the observations is the image of the law of the hidden chain.
* `ProbabilityTheory.lintegral_hiddenMarkovJointLaw_eq_lintegral_hiddenMarkovForward`: the joint law
  of the first `n + 1` observations and of the hidden state at time `n`, by the forward recursion.
* `ProbabilityTheory.hiddenMarkovLaw_map_initSeg`: the first `n + 1` observations have the density
  `y ↦ hiddenMarkovForward μ T g n y univ` with respect to the product of `n + 1` copies of `ν`.
* `ProbabilityTheory.wordProb_hiddenMarkovLaw`: on a countable alphabet, the probability of a word,
  by the forward recursion.
* `ProbabilityTheory.hiddenMarkovForward_succ_singleton`: the forward recursion on a countable space
  of states, as a sum over the previous state.
* `ProbabilityTheory.lintegral_hiddenMarkovForward_eq_tsum`,
  `ProbabilityTheory.wordProb_hiddenMarkovLaw_eq_tsum`: on a countable space of states, the forward
  recursion and the probability of a word as sums over the hidden paths.
* `ProbabilityTheory.wordProb_hiddenMarkovLaw_eq_sum`: on a finite space of states and a countable
  alphabet, the probability of a word by the product of the matrices of its letters.

## Implementation notes

The definition of `hiddenMarkovLaw`, `hiddenMarkovLaw_deterministic` and the sum over the hidden
paths are adapted from `EValuesResearch/ForLMLExplore/Probability/MarkovChain/HiddenMarkov.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the space of states is finite in the sum.
There the sum is derived from the mass of the paths of the chain of the pairs, and here from the
forward recursion.

The joint law is stated for integrals and not as a composition-product `Measure.pi _ ⊗ₘ κ`, which
would need the forward measures as a kernel `κ` with an `IsSFiniteKernel` instance. Mathlib's
`ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity` does not give this instance directly: it
assumes a density that is finite everywhere, and `g` may take the value `∞`.

## References

* [Rab89] L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proceedings of the IEEE 77(2), 1989, Section III.A (finite spaces).
* [CMR05] O. Cappé, E. Moulines and T. Rydén, *Inference in hidden Markov models*, Springer, 2005,
  Chapter 3 (general spaces).
-/

public section

open LMLExplore MeasureTheory Function TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {A S : Type*} [MeasurableSpace S] {μ : Measure S} {T : Kernel S S} {n : ℕ}

/-! ### The laws of the hidden states and of the observations -/

section Laws

variable [MeasurableSpace A] {B : Kernel S A}

/-- The **joint law of the hidden states and of the observations** of a hidden Markov model with
initial law `μ`, transition kernel `T` on the hidden states and emission kernel `B`. It is the law
of a Markov chain on `S × A`, which starts from a state `s` of law `μ` and an observation of law
`B s`, and which from `(s, a)` draws the next hidden state `s'` from `T s` and then its observation
from `B s'`. -/
noncomputable def hiddenMarkovJointLaw (μ : Measure S) (T : Kernel S S) [IsMarkovKernel T]
    (B : Kernel S A) [IsMarkovKernel B] : Measure (ℕ → S × A) :=
  markovChainLaw (μ ⊗ₘ B) ((T ⊗ₖ B.prodMkLeft S).comap Prod.fst measurable_fst)

/-- The **law of the observations of a hidden Markov model** with initial law `μ`, transition kernel
`T` on the hidden states and emission kernel `B`. The observation `t` is emitted by the hidden state
`t`, so that the first one is emitted by the initial state, of law `μ`. -/
noncomputable def hiddenMarkovLaw (μ : Measure S) (T : Kernel S S) [IsMarkovKernel T]
    (B : Kernel S A) [IsMarkovKernel B] : Measure (ℕ → A) :=
  (hiddenMarkovJointLaw μ T B).map fun ω t ↦ (ω t).2

variable [IsMarkovKernel T] [IsMarkovKernel B]

/-- Unfolding lemma for `hiddenMarkovJointLaw`. -/
lemma hiddenMarkovJointLaw_def : hiddenMarkovJointLaw μ T B =
    markovChainLaw (μ ⊗ₘ B) ((T ⊗ₖ B.prodMkLeft S).comap Prod.fst measurable_fst) := (rfl)

/-- Unfolding lemma for `hiddenMarkovLaw`. -/
lemma hiddenMarkovLaw_def :
    hiddenMarkovLaw μ T B = (hiddenMarkovJointLaw μ T B).map fun ω t ↦ (ω t).2 := (rfl)

instance [IsFiniteMeasure μ] : IsFiniteMeasure (hiddenMarkovJointLaw μ T B) := by
  rw [hiddenMarkovJointLaw_def]
  infer_instance

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (hiddenMarkovJointLaw μ T B) := by
  rw [hiddenMarkovJointLaw_def]
  infer_instance

instance [IsFiniteMeasure μ] : IsFiniteMeasure (hiddenMarkovLaw μ T B) := by
  rw [hiddenMarkovLaw_def]
  infer_instance

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (hiddenMarkovLaw μ T B) := by
  rw [hiddenMarkovLaw_def]
  have : Measurable fun (ω : ℕ → S × A) (t : ℕ) ↦ (ω t).2 := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff this.aemeasurable).2 inferInstance

/-- The hidden states of a hidden Markov model with an s-finite initial law `μ` are the Markov chain
of initial law `μ` and transition kernel `T`. -/
lemma hiddenMarkovJointLaw_map_fst [SFinite μ] :
    (hiddenMarkovJointLaw μ T B).map (fun ω t ↦ (ω t).1) = markovChainLaw μ T := by
  rw [hiddenMarkovJointLaw_def, Measure.markovChainLaw_map_comp _ _ T measurable_fst fun p ↦ ?_]
  · rw [← Measure.fst, Measure.fst_compProd]
  · rw [Kernel.comap_apply, ← Kernel.fst_apply, Kernel.fst_compProd]

/-- If the observation is a measurable function `f` of the hidden state, the law of the observations
is the image of the law of the hidden chain by `f`, applied to each state, for an s-finite initial
law. -/
lemma hiddenMarkovLaw_deterministic [SFinite μ] {f : S → A} (hf : Measurable f) :
    hiddenMarkovLaw μ T (Kernel.deterministic f hf) =
      (markovChainLaw μ T).map fun ω t ↦ f (ω t) := by
  rw [hiddenMarkovLaw_def, hiddenMarkovJointLaw_def, Measure.compProd_deterministic,
    ← Measure.markovChainLaw_map_comp μ T _ (f := fun s ↦ (s, f s)) (by fun_prop) fun s ↦ ?_,
    Measure.map_map (by fun_prop) (by fun_prop)]
  · simp only [Function.comp_def]
  · rw [Kernel.comap_apply, Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.sectR_prodMkLeft, ← Measure.compProd_deterministic hf]

/-- The initial state has law `μ` and its observation the law `B s` given the state `s`, for an
s-finite `μ`. -/
lemma lintegral_hiddenMarkovJointLaw_zero [SFinite μ] {f : S × A → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω 0) ∂hiddenMarkovJointLaw μ T B = ∫⁻ s, ∫⁻ a, f (s, a) ∂B s ∂μ := by
  rw [← lintegral_map hf (measurable_pi_apply 0), hiddenMarkovJointLaw_def,
    markovChainLaw_map_eval_zero, Measure.lintegral_compProd hf]

/-- The law of the observations has the total mass of the initial law, for an s-finite one. -/
@[simp]
lemma hiddenMarkovLaw_univ [SFinite μ] : hiddenMarkovLaw μ T B Set.univ = μ Set.univ := by
  have h := lintegral_hiddenMarkovJointLaw_zero (μ := μ) (T := T) (B := B) (f := 1) measurable_one
  rw [hiddenMarkovLaw_def, Measure.map_apply (by fun_prop) .univ]
  simpa using h

/-- Given the hidden states and the observations up to time `n`, the hidden state at time `n + 1`
is drawn from `T` at the state at time `n`, and then its observation from `B`. -/
lemma lintegral_hiddenMarkovJointLaw_succ {f : (Fin (n + 1) → S × A) → S × A → ℝ≥0∞}
    (hf : Measurable (uncurry f)) :
    ∫⁻ ω, f (fun i ↦ ω i) (ω (n + 1)) ∂hiddenMarkovJointLaw μ T B =
      ∫⁻ ω, ∫⁻ s, ∫⁻ a, f (fun i ↦ ω i) (s, a) ∂B s ∂T (ω n).1 ∂hiddenMarkovJointLaw μ T B := by
  have h_inner (w : Fin (n + 1) → S × A) :
      ∫⁻ q, f w q ∂((T ⊗ₖ B.prodMkLeft S).comap Prod.fst measurable_fst).comap
          (fun w : Fin (n + 1) → S × A ↦ w (Fin.last n)) (measurable_pi_apply _) w =
        ∫⁻ s, ∫⁻ a, f w (s, a) ∂B s ∂T (w (Fin.last n)).1 := by
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.lintegral_compProd _ _ _ hf.of_uncurry_left]
    simp only [Kernel.prodMkLeft_apply]
  calc ∫⁻ ω, f (fun i ↦ ω i) (ω (n + 1)) ∂hiddenMarkovJointLaw μ T B
  _ = ∫⁻ p, uncurry f p ∂(hiddenMarkovJointLaw μ T B).map
        fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i), ω (n + 1)) := by
    rw [lintegral_map hf (by fun_prop)]
    simp only [uncurry_apply_pair]
  _ = ∫⁻ ω, ∫⁻ s, ∫⁻ a, f (fun i ↦ ω i) (s, a) ∂B s ∂T (ω n).1 ∂hiddenMarkovJointLaw μ T B := by
    rw [hiddenMarkovJointLaw_def, markovChainLaw_map_prefix_succ_eq_compProd,
      Measure.lintegral_compProd hf, lintegral_map ?_ (by fun_prop)]
    · simp only [uncurry_apply_pair, h_inner, Fin.val_last]
    · exact hf.lintegral_kernel_prod_right'

end Laws

/-! ### The forward recursion -/

section Forward

variable {g : S → A → ℝ≥0∞}

/-- The **forward recursion** of a hidden Markov model with initial law `μ`, transition kernel `T`
and emission densities `g`, along the observations `y`: the measure on the states which has the
density `s ↦ g s (y 0)` with respect to `μ` for `n = 0`, and at `n + 1` the density
`s ↦ g s (y (n + 1))` with respect to the image by `T` of the measure at `n`.

If the emission law of the state `s` has the density `g s` with respect to `ν`, it is the joint
density of the observations `y` and law of the hidden state at time `n`
(`lintegral_hiddenMarkovJointLaw_eq_lintegral_hiddenMarkovForward`). -/
noncomputable def hiddenMarkovForward (μ : Measure S) (T : Kernel S S) (g : S → A → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → A) → Measure S
  | 0, y => μ.withDensity fun s ↦ g s (y 0)
  | n + 1, y => (T ∘ₘ hiddenMarkovForward μ T g n (Fin.init y)).withDensity
      fun s ↦ g s (y (Fin.last (n + 1)))

/-- The forward recursion starts from the initial law, weighted by the density of the first
observation. -/
@[simp]
lemma hiddenMarkovForward_zero (y : Fin 1 → A) :
    hiddenMarkovForward μ T g 0 y = μ.withDensity fun s ↦ g s (y 0) := (rfl)

/-- A step of the forward recursion: a transition of the hidden state, and then the density of the
new observation as a weight. -/
@[simp]
lemma hiddenMarkovForward_succ (y : Fin (n + 2) → A) :
    hiddenMarkovForward μ T g (n + 1) y =
      (T ∘ₘ hiddenMarkovForward μ T g n (Fin.init y)).withDensity
        fun s ↦ g s (y (Fin.last (n + 1))) := (rfl)

instance [SFinite μ] [IsSFiniteKernel T] (y : Fin (n + 1) → A) :
    SFinite (hiddenMarkovForward μ T g n y) := by
  induction n with
  | zero => rw [hiddenMarkovForward_zero]; infer_instance
  | succ n ih =>
    have := ih (Fin.init y)
    rw [hiddenMarkovForward_succ]
    infer_instance

/-- A step of the forward recursion, for the integral of a measurable function. -/
lemma lintegral_hiddenMarkovForward_succ {y : Fin (n + 2) → A}
    (hg : Measurable fun s ↦ g s (y (Fin.last (n + 1)))) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂hiddenMarkovForward μ T g (n + 1) y =
      ∫⁻ s, ∫⁻ s', g s' (y (Fin.last (n + 1))) * f s' ∂T s
        ∂hiddenMarkovForward μ T g n (Fin.init y) := by
  rw [hiddenMarkovForward_succ, lintegral_withDensity_eq_lintegral_mul _ hg hf,
    Measure.lintegral_bind T.aemeasurable (hg.mul hf).aemeasurable]
  simp only [Pi.mul_apply]

/-- **The forward recursion on a countable space of states**, with measurable singletons: the mass
of the state `s'` at `n + 1` is the density of the new observation at `s'` times the sum over the
previous state `s` of `T s {s'}` times the mass of `s` at `n`. -/
lemma hiddenMarkovForward_succ_singleton [Countable S] [MeasurableSingletonClass S]
    (y : Fin (n + 2) → A) (s' : S) :
    hiddenMarkovForward μ T g (n + 1) y {s'} =
      g s' (y (Fin.last (n + 1))) *
        ∑' s, T s {s'} * hiddenMarkovForward μ T g n (Fin.init y) {s} := by
  rw [hiddenMarkovForward_succ, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, Measure.bind_apply (measurableSet_singleton _) T.aemeasurable,
    lintegral_countable']

/-- On a countable space of states with measurable singletons, the integral of a function `f` for
the forward recursion is the sum over the hidden paths `s 0, …, s n` of the product of the mass of
`s 0`, of the probabilities of the transitions, of the densities of the observations and of
`f (s n)`. -/
lemma lintegral_hiddenMarkovForward_eq_tsum [Countable S] [MeasurableSingletonClass S]
    (y : Fin (n + 1) → A) (f : S → ℝ≥0∞) :
    ∫⁻ s, f s ∂hiddenMarkovForward μ T g n y =
      ∑' s : Fin (n + 1) → S, μ {s 0} * (∏ i : Fin n, T (s i.castSucc) {s i.succ}) *
        (∏ i, g (s i) (y i)) * f (s (Fin.last n)) := by
  induction n generalizing f with
  | zero =>
    rw [hiddenMarkovForward_zero, lintegral_withDensity_eq_lintegral_mul _ .of_discrete
      .of_discrete, lintegral_countable', ← (Equiv.funUnique (Fin 1) S).tsum_eq]
    refine tsum_congr fun s ↦ ?_
    simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Pi.mul_apply, Fin.prod_univ_zero,
      Fin.prod_univ_succ, mul_one, Fin.last_zero]
    ring
  | succ n ih =>
    -- a path of length `n + 2` is a path of length `n + 1` followed by a state
    rw [lintegral_hiddenMarkovForward_succ .of_discrete .of_discrete, ih, eq_comm,
      ← (Fin.snocEquiv fun _ ↦ S).tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun s ↦ ?_
    rw [lintegral_countable', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun s' ↦ ?_
    have h_snoc (i : Fin n) : Fin.snoc (α := fun _ ↦ S) s s' i.castSucc.succ = s i.succ := by
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.snoc_apply_zero, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.prod_univ_castSucc, Fin.succ_last, Nat.succ_eq_add_one, Fin.init, h_snoc]
    ring

variable [MeasurableSpace A]

/-- For jointly measurable emission densities, an s-finite initial law and an s-finite transition
kernel, the integral for the forward recursion of a function `f x` that depends measurably on a
parameter `x`, as do the observations, is a measurable function of `x`. -/
lemma measurable_lintegral_hiddenMarkovForward [SFinite μ] [IsSFiniteKernel T]
    (hg : Measurable (uncurry g)) {X : Type*} [MeasurableSpace X] {y : X → Fin (n + 1) → A}
    (hy : Measurable y) {f : X → S → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun x ↦ ∫⁻ s, f x s ∂hiddenMarkovForward μ T g n (y x) := by
  induction n generalizing f with
  | zero =>
    have h (x : X) : ∫⁻ s, f x s ∂hiddenMarkovForward μ T g 0 (y x) =
        ∫⁻ s, g s (y x 0) * f x s ∂μ := by
      rw [hiddenMarkovForward_zero]
      exact lintegral_withDensity_eq_lintegral_mul _ hg.of_uncurry_right hf.of_uncurry_left
    simp_rw [h]
    refine Measurable.lintegral_prod_right' (f := fun p : X × S ↦ g p.2 (y p.1 0) * f p.1 p.2) ?_
    fun_prop
  | succ n ih =>
    simp_rw [lintegral_hiddenMarkovForward_succ hg.of_uncurry_right hf.of_uncurry_left]
    refine ih (y := fun x ↦ Fin.init (y x)) (by fun_prop)
      (f := fun x s ↦ ∫⁻ s', g s' (y x (Fin.last (n + 1))) * f x s' ∂T s) ?_
    refine Measurable.lintegral_kernel_prod_right' (κ := T.prodMkLeft X)
      (f := fun p : (X × S) × S ↦ g p.2 (y p.1.1 (Fin.last (n + 1))) * f p.1.1 p.2) ?_
    fun_prop

/-- For jointly measurable emission densities, an s-finite initial law and an s-finite transition
kernel, the measures of the forward recursion depend measurably on the observations. -/
@[fun_prop]
lemma measurable_hiddenMarkovForward [SFinite μ] [IsSFiniteKernel T]
    (hg : Measurable (uncurry g)) : Measurable (hiddenMarkovForward μ T g n) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [← lintegral_indicator_one hs]
  exact measurable_lintegral_hiddenMarkovForward hg measurable_id (f := fun _ ↦ s.indicator 1)
    ((measurable_one.indicator hs).comp measurable_snd)

end Forward

/-! ### The density of the observations -/

section Density

variable [MeasurableSpace A] {B : Kernel S A} [IsMarkovKernel T] [IsMarkovKernel B] [SFinite μ]

section Dominated

variable {ν : Measure A} [SigmaFinite ν] {g : S → A → ℝ≥0∞}

/-- **The joint law of the observations and of the hidden state, by the forward recursion.** For an
s-finite initial law `μ` and emission laws `B s` of densities `g s` with respect to a σ-finite
measure `ν`, with `g` jointly measurable, the joint law of the first `n + 1` observations `y` and of
the hidden state at time `n` is the measure `hiddenMarkovForward μ T g n y` in the state,
integrated over the product of `n + 1` copies of `ν` in `y`. -/
theorem lintegral_hiddenMarkovJointLaw_eq_lintegral_hiddenMarkovForward
    (hg : Measurable (uncurry g)) (hB : ∀ s, B s = ν.withDensity (g s)) (n : ℕ)
    {f : (Fin (n + 1) → A) → S → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    ∫⁻ ω, f (fun i ↦ (ω i).2) (ω n).1 ∂hiddenMarkovJointLaw μ T B =
      ∫⁻ y, ∫⁻ s, f y s ∂hiddenMarkovForward μ T g n y ∂Measure.pi fun _ ↦ ν := by
  induction n with
  | zero =>
    -- the initial state and its observation, integrated in the other order
    calc ∫⁻ ω, f (fun i : Fin 1 ↦ (ω i).2) (ω 0).1 ∂hiddenMarkovJointLaw μ T B
    _ = ∫⁻ s, ∫⁻ a, f (fun _ ↦ a) s ∂B s ∂μ := by
      rw [← lintegral_hiddenMarkovJointLaw_zero (T := T) (f := fun p ↦ f (fun _ ↦ p.2) p.1)
        (by fun_prop)]
      simp only [Fin.val_eq_zero]
    _ = ∫⁻ a, ∫⁻ s, f (fun _ ↦ a) s ∂hiddenMarkovForward μ T g 0 (fun _ ↦ a) ∂ν := by
      simp only [hiddenMarkovForward_zero]
      exact lintegral_lintegral_eq_lintegral_withDensity hg (ae_of_all _ hB) (by fun_prop)
    _ = ∫⁻ y, ∫⁻ s, f y s ∂hiddenMarkovForward μ T g 0 y ∂Measure.pi fun _ ↦ ν := by
      rw [← (measurePreserving_funUnique ν (Fin 1)).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
      refine lintegral_congr fun y ↦ ?_
      have hy : (fun _ : Fin 1 ↦ MeasurableEquiv.funUnique (Fin 1) A y) = y := by
        funext i
        rw [MeasurableEquiv.funUnique_apply, Subsingleton.elim i default]
      rw [hy]
  | succ n ih =>
    -- a step of the chain of the pairs, the induction hypothesis for the first `n + 1`
    -- observations, the last observation integrated before the last state, and a tuple of
    -- observations split at its last entry
    have h_emit : Measurable fun p : (Fin (n + 1) → A) × S ↦
        ∫⁻ a, f (Fin.snoc p.1 a) p.2 ∂B p.2 :=
      Measurable.lintegral_kernel_prod_right' (κ := B.prodMkLeft _)
        (f := fun p : ((Fin (n + 1) → A) × S) × A ↦ f (Fin.snoc p.1.1 p.2) p.1.2) (by fun_prop)
    calc ∫⁻ ω, f (fun i : Fin (n + 2) ↦ (ω i).2) (ω (n + 1)).1 ∂hiddenMarkovJointLaw μ T B
    _ = ∫⁻ ω, ∫⁻ s, ∫⁻ a, f (Fin.snoc (fun i : Fin (n + 1) ↦ (ω i).2) a) s ∂B s ∂T (ω n).1
          ∂hiddenMarkovJointLaw μ T B := by
      rw [← lintegral_hiddenMarkovJointLaw_succ
        (f := fun w p ↦ f (Fin.snoc (fun i ↦ (w i).2) p.2) p.1) (by fun_prop)]
      refine lintegral_congr fun ω ↦ congrArg₂ f (funext fun i ↦ ?_) rfl
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    _ = ∫⁻ y, ∫⁻ s, ∫⁻ s', ∫⁻ a, f (Fin.snoc y a) s' ∂B s' ∂T s ∂hiddenMarkovForward μ T g n y
          ∂Measure.pi fun _ ↦ ν :=
      ih (f := fun y s ↦ ∫⁻ s', ∫⁻ a, f (Fin.snoc y a) s' ∂B s' ∂T s)
        (Measurable.lintegral_kernel_prod_right' (κ := T.prodMkLeft _)
          (h_emit.comp (by fun_prop : Measurable fun p : ((Fin (n + 1) → A) × S) × S ↦
            (p.1.1, p.2))))
    _ = ∫⁻ y, ∫⁻ a, ∫⁻ s, f (Fin.snoc y a) s ∂hiddenMarkovForward μ T g (n + 1) (Fin.snoc y a) ∂ν
          ∂Measure.pi fun _ ↦ ν := by
      refine lintegral_congr fun y ↦ ?_
      rw [← Measure.lintegral_bind T.aemeasurable,
        lintegral_lintegral_eq_lintegral_withDensity hg (ae_of_all _ hB)
          (f := fun s a ↦ f (Fin.snoc y a) s) (by fun_prop)]
      · simp
      · exact (h_emit.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ y, ∫⁻ s, f y s ∂hiddenMarkovForward μ T g (n + 1) y ∂Measure.pi fun _ ↦ ν := by
      rw [← (measurePreserving_finSuccProd ν (n + 1)).symm.lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _), lintegral_prod]
      · simp
      · simp only [MeasurableEquiv.finSuccProd_symm_apply]
        exact (measurable_lintegral_hiddenMarkovForward hg (by fun_prop) (by fun_prop)).aemeasurable

/-- **The joint density of the first observations, by the forward recursion.** For an s-finite
initial law `μ` and emission laws `B s` of densities `g s` with respect to a σ-finite measure `ν`,
with `g` jointly measurable, the law of the first `n + 1` observations of the hidden Markov model
has the density `y ↦ hiddenMarkovForward μ T g n y univ` with respect to the product of `n + 1`
copies of `ν`. -/
theorem hiddenMarkovLaw_map_initSeg (hg : Measurable (uncurry g))
    (hB : ∀ s, B s = ν.withDensity (g s)) (n : ℕ) :
    (hiddenMarkovLaw μ T B).map (initSeg (n + 1)) =
      (Measure.pi fun _ ↦ ν).withDensity fun y ↦ hiddenMarkovForward μ T g n y Set.univ := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have h_meas : Measurable fun y ↦ hiddenMarkovForward μ T g n y Set.univ :=
    (Measure.measurable_coe .univ).comp (measurable_hiddenMarkovForward hg)
  rw [lintegral_map hf (measurable_initSeg _), hiddenMarkovLaw_def,
    lintegral_map (f := fun ω ↦ f (initSeg (n + 1) ω)) (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ h_meas hf]
  simp only [initSeg_def]
  rw [lintegral_hiddenMarkovJointLaw_eq_lintegral_hiddenMarkovForward hg hB n
    (f := fun y _ ↦ f y) (by fun_prop)]
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_const, mul_comm, Pi.mul_apply]

end Dominated

variable [Countable A] [MeasurableSingletonClass A]

/-- **The probability of a word of a hidden Markov model, by the forward recursion.** On a countable
alphabet with measurable singletons and for an s-finite initial law `μ`, the probability of the
first `n + 1` letters of `ω` is the total mass of the forward recursion with the emission
probabilities `B s {a}`. -/
theorem wordProb_hiddenMarkovLaw (n : ℕ) (ω : ℕ → A) :
    wordProb (hiddenMarkovLaw μ T B) (n + 1) ω =
      hiddenMarkovForward μ T (fun s a ↦ B s {a}) n (initSeg (n + 1) ω) Set.univ := by
  have hg : Measurable (uncurry fun (s : S) (a : A) ↦ B s {a}) :=
    measurable_from_prod_countable_left fun a ↦ B.measurable_coe (measurableSet_singleton a)
  have hB (s : S) : B s = Measure.count.withDensity fun a ↦ B s {a} := by
    rw [count_withDensity, Measure.sum_smul_dirac]
  rw [wordProb_eq_map, hiddenMarkovLaw_map_initSeg hg hB,
    withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, Measure.pi_singleton]
  simp

/-- **The probability of a word as a sum over the hidden paths.** On a countable alphabet and a
countable space of states, both with measurable singletons, the probability of the first `n + 1`
letters of `ω` is the sum over the hidden paths `s 0, …, s n` of the product of the mass of `s 0`
under `μ`, of the probabilities of the transitions and of the emission probabilities of the
letters. -/
theorem wordProb_hiddenMarkovLaw_eq_tsum [Countable S] [MeasurableSingletonClass S] (n : ℕ)
    (ω : ℕ → A) :
    wordProb (hiddenMarkovLaw μ T B) (n + 1) ω =
      ∑' s : Fin (n + 1) → S, μ {s 0} * (∏ i : Fin n, T (s i.castSucc) {s i.succ}) *
        ∏ i, B (s i) {ω i} := by
  rw [wordProb_hiddenMarkovLaw, ← setLIntegral_one, setLIntegral_univ,
    lintegral_hiddenMarkovForward_eq_tsum _ fun _ ↦ 1]
  simp only [mul_one, initSeg_apply]

end Density

/-! ### The probability of a word as a product of matrices -/

section Matrix

variable [Fintype S]

/-- The matrix of a letter `a` in a hidden Markov model with transition matrix `t` and emission
matrix `b`: its entry `(s, s')` is `b s a * t s s'`, the probability that the state `s` emits `a`
and that the next state is `s'`. -/
def hiddenMarkovMatrix (t : Matrix S S ℝ≥0) (b : Matrix S A ℝ≥0) (a : A) : Matrix S S ℝ≥0 :=
  .of fun s s' ↦ b s a * t s s'

omit [MeasurableSpace S] [Fintype S] in
/-- The entries of the matrix of a letter. -/
@[simp]
lemma hiddenMarkovMatrix_apply (t : Matrix S S ℝ≥0) (b : Matrix S A ℝ≥0) (a : A) (s s' : S) :
    hiddenMarkovMatrix t b a s s' = b s a * t s s' := (rfl)

omit [MeasurableSpace S] [Fintype S] in
/-- The matrices of the letters depend continuously on the transition and emission matrices. -/
@[fun_prop]
lemma continuous_hiddenMarkovMatrix :
    Continuous fun p : Matrix S S ℝ≥0 × Matrix S A ℝ≥0 ↦ hiddenMarkovMatrix p.1 p.2 :=
  continuous_pi fun a ↦ continuous_matrix fun s s' ↦ by
    simp only [hiddenMarkovMatrix_apply]
    fun_prop

variable [DecidableEq S] [MeasurableSingletonClass S] [MeasurableSpace A] {B : Kernel S A}
  [IsMarkovKernel T] [IsMarkovKernel B]

/-- The forward recursion on a finite space of states, along the first `n + 1` letters of `ω`: the
mass of the state `s'` is the emission probability of the letter `n` at `s'`, times the mass of `s'`
under `μ` multiplied on the right by the product of the matrices of the first `n` letters. -/
lemma hiddenMarkovForward_singleton_eq_mul_sum (n : ℕ) (ω : ℕ → A) (s' : S) :
    hiddenMarkovForward μ T (fun s a ↦ B s {a}) n (initSeg (n + 1) ω) {s'} =
      B s' {ω n} * ∑ s, μ {s} *
        prefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω s s' := by
  induction n generalizing s' with
  | zero =>
    simp only [hiddenMarkovForward_zero, withDensity_apply _ (measurableSet_singleton _),
      lintegral_singleton, initSeg_apply, Fin.val_zero, prefixProd_zero, Matrix.one_apply]
    simp [apply_ite ((↑) : ℝ≥0 → ℝ≥0∞)]
  | succ n ih =>
    rw [hiddenMarkovForward_succ_singleton, tsum_fintype]
    have h_init : Fin.init (initSeg (n + 2) ω) = initSeg (n + 1) ω := by
      rw [initSeg_succ, Fin.init_snoc]
    simp only [h_init, ih, prefixProd_succ, Matrix.mul_apply, hiddenMarkovMatrix_apply,
      Fin.val_last, initSeg_apply, ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul,
      Kernel.coe_toMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
    ring

/-- **The probability of a word as a product of matrices.** For a finite space of states and a
countable alphabet, both with measurable singletons, and an s-finite initial law `μ`, the
probability of the first `n` letters of `ω` is the sum over the initial state `s` of `μ {s}` times
the sum of the row `s` of the product of the matrices `B s {a} * T s {s'}` of these letters `a`. -/
theorem wordProb_hiddenMarkovLaw_eq_sum [Countable A] [MeasurableSingletonClass A] [SFinite μ]
    (n : ℕ) (ω : ℕ → A) :
    wordProb (hiddenMarkovLaw μ T B) n ω = ∑ s, μ {s} *
      ((∑ s', prefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω s s' : ℝ≥0) : ℝ≥0∞) := by
  cases n with
  | zero => simp [Matrix.one_apply]
  | succ n =>
    -- the sum of the entries of a row of the product, over the last state: the transitions to it
    -- have total mass one
    have h_row (s : S) :
        ((∑ s', prefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) (n + 1) ω s s' : ℝ≥0) :
          ℝ≥0∞) = ∑ s', prefixProd (hiddenMarkovMatrix T.toMatrix B.toMatrix) n ω s s' *
            B s' {ω n} := by
      simp only [prefixProd_succ, Matrix.mul_apply, hiddenMarkovMatrix_apply,
        ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, Kernel.coe_toMatrix_apply, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum]
    rw [wordProb_hiddenMarkovLaw, ← Finset.coe_univ, ← sum_measure_singleton]
    simp only [hiddenMarkovForward_singleton_eq_mul_sum, h_row, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    ring

end Matrix

end ProbabilityTheory
