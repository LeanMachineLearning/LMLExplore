/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Basic
public import LMLExplore.Probability.Kernel.Composition.Comp
public import LMLExplore.SequentialLearning.Algorithms.Markov
import Mathlib.Probability.UniformOn

/-!
# Markov policies of a Markov decision process and their state-action marginals

A Markov policy `π : ℕ → Kernel 𝓢 𝓐` of an MDP `M` chooses the action of round `n` from `π n s`,
where `s` is the current state; it is run as `Algorithm.markov π`. A stationary policy is a Markov
kernel `π : Kernel 𝓢 𝓐`, run as the constant Markov policy.

Under a Markov policy, the laws of the state-action pairs `(S n, A n)` of every run are determined
by the initial law `μ`: the law of `S n` is the measure `stateMarginal (fun _ ↦ M.P) π μ n`
defined by `μ₀ = μ` and `μₙ₊₁ = M.P ∘ₘ (μₙ ⊗ₘ π n)`, and the law of `(S n, A n)` is
`μₙ ⊗ₘ π n`. The state marginals `stateMarginal P π μ` are defined once, for a sequence of
transition kernels `P : ℕ → Kernel (𝓢 × 𝓐) 𝓢`: those of an MDP are the case of the constant
sequence `fun _ ↦ M.P`, and those of an episodic MDP the case of its transition kernels. In
particular the expected mean reward of every round depends only on `π` and `μ`. Under a stationary
policy `π`, these marginals are given by powers of two kernels:
* the state kernel `M.stateKernel π = M.P ∘ₖ (Kernel.id ×ₖ π)`, which draws an action from `π s`
  and then a next state from `M.P (s, a)`; the state of round `n` has law
  `(M.stateKernel π ^ n) ∘ₘ μ`;
* the state-action kernel `M.saKernel π = (Kernel.id ×ₖ π) ∘ₖ M.P`, which draws a next state from
  `M.P (s, a)` and then an action from `π`; the state-action pair of round `n` has law
  `(M.saKernel π ^ n) ∘ₘ (μ ⊗ₘ π)`.

Integrating a function against `M.stateKernel π s` averages over the actions `a` of `π s` its
integral against `M.P (s, a)` (`integral_stateKernel`, and `integral_stateKernel_eq_sum` for
finitely many actions); integrating a function against `M.saKernel π p` integrates over `M.P p`
its average over the actions of `π` (`integral_saKernel`), and for a deterministic policy its value
at the action of the policy (`integral_saKernel_deterministic`). The state kernel of a deterministic
stationary policy `d` is `s ↦ M.P (s, d s)` (`stateKernel_deterministic_apply`).

The deterministic stationary policies `policyAlg π hπ` are Markov policies
(`policyAlg_eq_markov`).

Conversely, every history-dependent policy has the state-action marginals of a Markov policy. Let
`O`, `A` be the states and actions of a run of an algorithm in `M.env μ`, from a probability
measure `μ` and with a nonempty standard Borel action space. The Markov policy playing at round `n`
the conditional law `condDistrib (A n) (O n) P` of the action given the state has the state
marginals `stateMarginal (fun _ ↦ M.P) _ μ n = law (O n)`, and all its runs have the laws of
`O n` and `(O n, A n)`. This
policy is randomized even when the algorithm is deterministic, and randomization cannot be
avoided: a deterministic algorithm can have state-action marginals that no deterministic Markov
policy reproduces (`exists_isDeterministic_forall_exists_map_ne`).

## Main definitions

* `Learning.MDP.stateKernel M π`: the transition kernel of the states under the stationary policy
  `π`.
* `Learning.MDP.saKernel M π`: the transition kernel of the state-action pairs under the
  stationary policy `π`.
* `Learning.MDP.stateMarginal P π μ n`: the state marginal of round `n` of the Markov policy `π`
  for the transition kernels `P`, from the initial law `μ`.

## Main statements

* `Learning.MDP.stateMarginal_congr`: the state marginal of round `n` depends on the policy only
  through its decisions before round `n`.
* `Learning.MDP.integral_stateMarginal_le_of_forall`: a bound on the integral of `u` against the law
  of the state-action pair of round `n`, valid for every Markov policy, still holds when the action
  of round `n` is chosen by a deterministic policy.

For every run `IsAlgEnvSeq O A Y (Algorithm.markov π) (M.env μ) P` from a probability measure `μ`:
* `Learning.MDP.hasLaw_obs_markov`: the state `O n` has law
  `stateMarginal (fun _ ↦ M.P) π μ n`;
* `Learning.MDP.hasLaw_obs_action_markov`: the pair `(O n, A n)` has law
  `stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n`;
* `Learning.MDP.hasLaw_obs_markov_const`, `Learning.MDP.hasLaw_obs_action_markov_const`: for a
  stationary policy, these laws are `(M.stateKernel π ^ n) ∘ₘ μ` and
  `(M.saKernel π ^ n) ∘ₘ (μ ⊗ₘ π)`.

For every run `IsAlgEnvSeq O A Y alg (M.env μ) P` of an algorithm `alg` from a probability measure
`μ`, with a nonempty standard Borel action space:
* `Learning.MDP.stateMarginal_condDistrib`: the state marginals of the Markov policy
  `fun n ↦ condDistrib (A n) (O n) P` are the laws of the states `O n`;
* `Learning.MDP.hasLaw_obs_markov_condDistrib`,
  `Learning.MDP.hasLaw_obs_action_markov_condDistrib`: in every run of that Markov policy, the
  state and the state-action pair of round `n` have the laws of `O n` and `(O n, A n)`
  [P, Theorem 5.5.1, Corollary 5.5.2].

Moreover, `Learning.MDP.exists_isDeterministic_forall_exists_map_ne`: there are an MDP with two
states and two actions, an initial law and a deterministic algorithm whose state-action marginals
no deterministic Markov policy reproduces.

## Implementation notes

Puterman states the reduction to Markov policies for countable state and action spaces and a
starting state; here the state space is a measurable space, the action space is standard Borel,
which gives the conditional laws `condDistrib`, and the initial law is a probability measure.

## References

* [P] M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  Wiley, 1994, Chapter 2 and §5.5.
-/

public section

open MeasureTheory ProbabilityTheory Learning

namespace Learning.MDP

variable {𝓢 𝓐 𝓡 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓡 : MeasurableSpace 𝓡}

/-- The deterministic stationary policy `π` is the Markov policy playing the deterministic kernel
of `π` at every round. -/
lemma policyAlg_eq_markov (π : 𝓢 → 𝓐) (hπ : Measurable π) :
    (policyAlg π hπ : Algorithm 𝓢 𝓐 𝓡) = Algorithm.markov fun _ ↦ Kernel.deterministic π hπ := by
  ext n : 2
  ext p : 1
  simp [Kernel.deterministic_apply]

/-! ### The state and state-action kernels of a stationary policy -/

section Kernels

variable (M : MDP 𝓢 𝓐 𝓡) (π : Kernel 𝓢 𝓐)

/-- The transition kernel of the states under the stationary policy `π`: from the state `s`, draw
an action `a` from `π s`, then the next state from `M.P (s, a)`. -/
noncomputable def stateKernel : Kernel 𝓢 𝓢 :=
  M.P ∘ₖ (Kernel.id ×ₖ π)

lemma stateKernel_def : M.stateKernel π = M.P ∘ₖ (Kernel.id ×ₖ π) :=
  (rfl)

instance [IsMarkovKernel π] : IsMarkovKernel (M.stateKernel π) := by
  rw [stateKernel_def]
  infer_instance

/-- The transition kernel of the state-action pairs under the stationary policy `π`: from the
pair `p`, draw the next state `s` from `M.P p`, then the next action from `π s`. -/
noncomputable def saKernel : Kernel (𝓢 × 𝓐) (𝓢 × 𝓐) :=
  (Kernel.id ×ₖ π) ∘ₖ M.P

lemma saKernel_def : M.saKernel π = (Kernel.id ×ₖ π) ∘ₖ M.P :=
  (rfl)

instance [IsMarkovKernel π] : IsMarkovKernel (M.saKernel π) := by
  rw [saKernel_def]
  infer_instance

variable [IsSFiniteKernel π]

/-- Composing a measure `μ` with the state kernel of `π` draws a state from `μ`, an action from
`π`, and a next state from `M.P`. -/
lemma stateKernel_comp_eq_comp_compProd (μ : Measure 𝓢) [SFinite μ] :
    M.stateKernel π ∘ₘ μ = M.P ∘ₘ (μ ⊗ₘ π) := by
  rw [stateKernel_def, ← Measure.comp_assoc, ← Measure.compProd_eq_comp_prod]

lemma stateKernel_apply (s : 𝓢) : M.stateKernel π s = M.P ∘ₘ (Measure.dirac s ⊗ₘ π) := by
  rw [← stateKernel_comp_eq_comp_compProd, Measure.dirac_bind (Kernel.measurable _)]

/-- The state kernel of the deterministic stationary policy `d` draws the next state from
`M.P (s, d s)`. -/
@[simp]
lemma stateKernel_deterministic_apply {d : 𝓢 → 𝓐} (hd : Measurable d) (s : 𝓢) :
    M.stateKernel (Kernel.deterministic d hd) s = M.P (s, d s) := by
  rw [stateKernel_def, Kernel.comp_id_prod_deterministic_apply]

/-- Composing a measure `ν` on state-action pairs with the state-action kernel of `π` draws a
next state from `M.P ∘ₘ ν`, then an action from `π`. -/
lemma saKernel_comp_eq_compProd (ν : Measure (𝓢 × 𝓐)) [SFinite ν] :
    M.saKernel π ∘ₘ ν = (M.P ∘ₘ ν) ⊗ₘ π := by
  rw [saKernel_def, ← Measure.comp_assoc, ← Measure.compProd_eq_comp_prod]

variable {M π} in
/-- Integrating against the state kernel of `π` from `s` averages over the actions `a` of `π s`
the integral against `M.P (s, a)`. -/
lemma integral_stateKernel {s : 𝓢} {v : 𝓢 → ℝ} (hv : Integrable v (M.stateKernel π s)) :
    ∫ s', v s' ∂(M.stateKernel π s) = ∫ a, ∫ s', v s' ∂(M.P (s, a)) ∂(π s) :=
  Kernel.integral_comp_id_prod_apply M.P π hv

omit [IsSFiniteKernel π] in
variable {M π} in
/-- For finitely many actions, integrating against the state kernel of `π` from `s` is the average
over the actions `a`, with the weights `π(a | s)`, of the integrals against `M.P (s, a)`. -/
lemma integral_stateKernel_eq_sum [Fintype 𝓐] [MeasurableSingletonClass 𝓐] [IsFiniteKernel π]
    {s : 𝓢} {v : 𝓢 → ℝ} (hv : Integrable v (M.stateKernel π s)) :
    ∫ s', v s' ∂(M.stateKernel π s) = ∑ a, (π s).real {a} * ∫ s', v s' ∂(M.P (s, a)) := by
  rw [integral_stateKernel hv, integral_fintype .of_finite]
  simp only [smul_eq_mul]

@[simp]
lemma saKernel_apply (p : 𝓢 × 𝓐) : M.saKernel π p = M.P p ⊗ₘ π := by
  rw [saKernel_def, Kernel.comp_apply, Measure.compProd_eq_comp_prod]

variable {M π} in
/-- Integrating against the state-action kernel of `π` from `p` integrates over the next state `s`
drawn from `M.P p` the average over the actions `a` of `π s`. -/
lemma integral_saKernel {p : 𝓢 × 𝓐} {f : 𝓢 × 𝓐 → ℝ} (hf : Integrable f (M.saKernel π p)) :
    ∫ q, f q ∂(M.saKernel π p) = ∫ s, ∫ a, f (s, a) ∂(π s) ∂(M.P p) := by
  rw [saKernel_apply] at hf ⊢
  exact Measure.integral_compProd hf

variable {M} in
/-- Integrating against the state-action kernel of a deterministic stationary policy `d` from `p`
evaluates the integrand at the next state `s` drawn from `M.P p` and the action `d s`. -/
lemma integral_saKernel_deterministic [MeasurableSingletonClass 𝓐] {d : 𝓢 → 𝓐}
    (hd : Measurable d) {p : 𝓢 × 𝓐} {f : 𝓢 × 𝓐 → ℝ}
    (hf : Integrable f (M.saKernel (Kernel.deterministic d hd) p)) :
    ∫ q, f q ∂(M.saKernel (Kernel.deterministic d hd) p) = ∫ s, f (s, d s) ∂(M.P p) := by
  rw [integral_saKernel hf]
  simp [Kernel.deterministic_apply, integral_dirac]

end Kernels

/-! ### State marginals of a Markov policy -/

section StateMarginal

variable (M : MDP 𝓢 𝓐 𝓡) (P : ℕ → Kernel (𝓢 × 𝓐) 𝓢) (π : ℕ → Kernel 𝓢 𝓐) (μ : Measure 𝓢)

/-- The state marginals of the Markov policy `π` for the sequence of transition kernels `P`, from
the initial law `μ`: `μ₀ = μ` and `μₙ₊₁ = P n ∘ₘ (μₙ ⊗ₘ π n)`. The laws of the states of the
runs of `π` in an MDP `M` are the case `fun _ ↦ M.P` (`hasLaw_obs_markov`), and the state
marginals of an episodic MDP `M` are the case `M.trans`. -/
noncomputable def stateMarginal : ℕ → Measure 𝓢
  | 0 => μ
  | n + 1 => P n ∘ₘ (stateMarginal n ⊗ₘ π n)

@[simp]
lemma stateMarginal_zero : stateMarginal P π μ 0 = μ :=
  (rfl)

lemma stateMarginal_add_one (n : ℕ) :
    stateMarginal P π μ (n + 1) = P n ∘ₘ (stateMarginal P π μ n ⊗ₘ π n) :=
  (rfl)

variable {P π μ} in
/-- The state marginal of round `n` depends on the policy only through its decisions before
round `n`. -/
lemma stateMarginal_congr {π' : ℕ → Kernel 𝓢 𝓐} {n : ℕ} (h : ∀ m < n, π m = π' m) :
    stateMarginal P π μ n = stateMarginal P π' μ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stateMarginal_add_one, stateMarginal_add_one, ih fun m hm ↦ h m (by lia), h n (by lia)]

instance [SFinite μ] [∀ n, IsSFiniteKernel (P n)] (n : ℕ) : SFinite (stateMarginal P π μ n) := by
  induction n with
  | zero => rwa [stateMarginal_zero]
  | succ n ih => rw [stateMarginal_add_one]; infer_instance

instance [IsProbabilityMeasure μ] [∀ n, IsMarkovKernel (P n)] [∀ n, IsMarkovKernel (π n)]
    (n : ℕ) : IsProbabilityMeasure (stateMarginal P π μ n) := by
  induction n with
  | zero => rwa [stateMarginal_zero]
  | succ n ih => rw [stateMarginal_add_one]; infer_instance

variable {P μ} in
/-- If the measurable function `u` has integral at most `W` against the law of the state-action pair
of round `n` of every Markov policy, then this holds as well when the action of round `n` is chosen
by a measurable deterministic policy `e`: the integral of `s ↦ u (s, e s)` against the state
marginal of round `n` of every Markov policy is at most `W`. -/
lemma integral_stateMarginal_le_of_forall [SFinite μ] [∀ n, IsSFiniteKernel (P n)]
    {u : 𝓢 × 𝓐 → ℝ} {W : ℝ} (hu : Measurable u) (n : ℕ)
    (h : ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) →
      ∫ p, u p ∂(stateMarginal P π μ n ⊗ₘ π n) ≤ W)
    {e : 𝓢 → 𝓐} (he : Measurable e) (π : ℕ → Kernel 𝓢 𝓐) [∀ n, IsMarkovKernel (π n)] :
    ∫ s, u (s, e s) ∂(stateMarginal P π μ n) ≤ W := by
  -- the policy following `π` before round `n`, then `e`
  have h_markov (m : ℕ) : IsMarkovKernel (if m < n then π m else Kernel.deterministic e he) := by
    split_ifs <;> infer_instance
  have h' := h _ h_markov
  rwa [stateMarginal_congr (π' := π) fun m hm ↦ ite_eq_left hm, ite_eq_right (lt_irrefl n),
    Measure.compProd_deterministic, integral_map (by fun_prop) hu.aestronglyMeasurable] at h'

/-- Under a stationary policy `π`, the law of the state of round `n` is
`(M.stateKernel π ^ n) ∘ₘ μ`. -/
lemma stateMarginal_const (π : Kernel 𝓢 𝓐) [IsSFiniteKernel π] [SFinite μ] (n : ℕ) :
    stateMarginal (fun _ ↦ M.P) (fun _ ↦ π) μ n = (M.stateKernel π ^ n) ∘ₘ μ := by
  induction n with
  | zero => rw [stateMarginal_zero, pow_zero, Kernel.one_def, Measure.id_comp]
  | succ n ih =>
    rw [stateMarginal_add_one, ← stateKernel_comp_eq_comp_compProd, ih, Measure.comp_assoc,
      pow_succ', Kernel.mul_eq_comp]

/-- Under a stationary policy `π`, the law of the state-action pair of round `n` is
`(M.saKernel π ^ n) ∘ₘ (μ ⊗ₘ π)`. -/
lemma stateMarginal_const_compProd (π : Kernel 𝓢 𝓐) [IsSFiniteKernel π] (n : ℕ) :
    stateMarginal (fun _ ↦ M.P) (fun _ ↦ π) μ n ⊗ₘ π = (M.saKernel π ^ n) ∘ₘ (μ ⊗ₘ π) := by
  induction n with
  | zero => rw [stateMarginal_zero, pow_zero, Kernel.one_def, Measure.id_comp]
  | succ n ih =>
    rw [stateMarginal_add_one, ← saKernel_comp_eq_compProd, ih, Measure.comp_assoc, pow_succ',
      Kernel.mul_eq_comp]

end StateMarginal

/-! ### Laws of the runs of a Markov policy -/

section Runs

variable [Nonempty 𝓢] {M : MDP 𝓢 𝓐 𝓡} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → 𝓢} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓡} {μ : Measure 𝓢}
  [IsProbabilityMeasure μ]

section Markov

variable {π : ℕ → Kernel 𝓢 𝓐} [∀ n, IsMarkovKernel (π n)]

/-- In a run of the Markov policy `π` in the environment of an MDP started from the probability
measure `μ`, the state of round `n` has law `stateMarginal (fun _ ↦ M.P) π μ n`. -/
theorem hasLaw_obs_markov (h : IsAlgEnvSeq O A Y (Algorithm.markov π) (M.env μ) P) (n : ℕ) :
    HasLaw (O n) (stateMarginal (fun _ ↦ M.P) π μ n) P := by
  induction n with
  | zero => rw [stateMarginal_zero]; exact hasLaw_obs_zero h
  | succ n ih =>
    rw [stateMarginal_add_one, ← (ih.prodMk_of_hasCondDistrib
      (h.hasCondDistrib_action_markov n)).map_eq]
    exact hasLaw_obs_add_one h n

/-- In a run of the Markov policy `π` in the environment of an MDP started from the probability
measure `μ`, the state-action pair of round `n` has law
`stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n`. -/
theorem hasLaw_obs_action_markov (h : IsAlgEnvSeq O A Y (Algorithm.markov π) (M.env μ) P)
    (n : ℕ) :
    HasLaw (fun ω ↦ (O n ω, A n ω)) (stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n) P :=
  (hasLaw_obs_markov h n).prodMk_of_hasCondDistrib (h.hasCondDistrib_action_markov n)

end Markov

/-! ### Reduction of history-dependent policies to Markov policies -/

section Reduction

variable [StandardBorelSpace 𝓐] [Nonempty 𝓐] {alg : Algorithm 𝓢 𝓐 𝓡}

/-- Let `O`, `A` be the states and actions of a run of an algorithm `alg` in the environment of an
MDP started from the probability measure `μ`, with a nonempty standard Borel action space. The
state marginals of the Markov policy playing at
round `n` the conditional law `condDistrib (A n) (O n) P` of the action given the state are the
laws of the states `O n` of the run. -/
theorem stateMarginal_condDistrib (h : IsAlgEnvSeq O A Y alg (M.env μ) P) (n : ℕ) :
    stateMarginal (fun _ ↦ M.P) (fun n ↦ condDistrib (A n) (O n) P) μ n = P.map (O n) := by
  induction n with
  | zero => rw [stateMarginal_zero, (hasLaw_obs_zero h).map_eq]
  | succ n ih =>
    rw [stateMarginal_add_one, ih, compProd_map_condDistrib (h.measurable_obs n).aemeasurable
      (h.measurable_action n).aemeasurable, (hasLaw_obs_add_one h n).map_eq]

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {O' : ℕ → Ω' → 𝓢} {A' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓡}

/-- **Reduction to Markov policies**, for the states. Let `O`, `A` be the states and actions of a
run of an algorithm `alg` in the environment of an MDP started from the probability measure `μ`,
with a nonempty standard Borel action space. In every run of the Markov policy playing at round
`n` the conditional law `condDistrib (A n) (O n) P` of the action given the state, the state of
round `n` has the law of `O n`. -/
theorem hasLaw_obs_markov_condDistrib (h : IsAlgEnvSeq O A Y alg (M.env μ) P)
    (h' : IsAlgEnvSeq O' A' Y' (Algorithm.markov fun n ↦ condDistrib (A n) (O n) P) (M.env μ) P')
    (n : ℕ) :
    HasLaw (O' n) (P.map (O n)) P' := by
  rw [← stateMarginal_condDistrib h]
  exact hasLaw_obs_markov h' n

/-- **Reduction to Markov policies** [P, Theorem 5.5.1, Corollary 5.5.2]. Let `O`, `A` be the
states and actions of a run of an algorithm `alg` in the environment of an MDP started from the
probability measure `μ`, with a nonempty standard Borel action space. In every run of the Markov
policy playing at round `n` the conditional law `condDistrib (A n) (O n) P` of the action given
the state, the state-action pair of round `n` has the law of `(O n, A n)`. -/
theorem hasLaw_obs_action_markov_condDistrib (h : IsAlgEnvSeq O A Y alg (M.env μ) P)
    (h' : IsAlgEnvSeq O' A' Y' (Algorithm.markov fun n ↦ condDistrib (A n) (O n) P) (M.env μ) P')
    (n : ℕ) :
    HasLaw (fun ω ↦ (O' n ω, A' n ω)) (P.map fun ω ↦ (O n ω, A n ω)) P' := by
  rw [← compProd_map_condDistrib (h.measurable_obs n).aemeasurable
    (h.measurable_action n).aemeasurable, ← stateMarginal_condDistrib h]
  exact hasLaw_obs_action_markov h' n

end Reduction

variable {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

/-- In a run of the stationary policy `π` in the environment of an MDP started from the
probability measure `μ`, the state of round `n` has law `(M.stateKernel π ^ n) ∘ₘ μ`. -/
theorem hasLaw_obs_markov_const
    (h : IsAlgEnvSeq O A Y (Algorithm.markov fun _ ↦ π) (M.env μ) P) (n : ℕ) :
    HasLaw (O n) ((M.stateKernel π ^ n : Kernel 𝓢 𝓢) ∘ₘ μ) P := by
  rw [← stateMarginal_const]
  exact hasLaw_obs_markov h n

/-- In a run of the stationary policy `π` in the environment of an MDP started from the
probability measure `μ`, the state-action pair of round `n` has law
`(M.saKernel π ^ n) ∘ₘ (μ ⊗ₘ π)`. -/
theorem hasLaw_obs_action_markov_const
    (h : IsAlgEnvSeq O A Y (Algorithm.markov fun _ ↦ π) (M.env μ) P) (n : ℕ) :
    HasLaw (fun ω ↦ (O n ω, A n ω))
      ((M.saKernel π ^ n : Kernel (𝓢 × 𝓐) (𝓢 × 𝓐)) ∘ₘ (μ ⊗ₘ π)) P := by
  rw [← stateMarginal_const_compProd]
  exact hasLaw_obs_action_markov h n

end Runs

/-! ### Deterministic Markov policies do not suffice -/

section Example

/-- The action rule of a history-dependent deterministic policy: at round `0` play the current
state, and at every later round the state of round `0`. -/
private def firstStateRule : (n : ℕ) → Hist Bool Bool ℝ n × Bool → Bool
  | 0, p => p.2
  | _ + 1, p => (p.1 0).obs

private lemma measurable_firstStateRule (n : ℕ) : Measurable (firstStateRule n) := by
  cases n with
  | zero => exact measurable_snd
  | succ n => exact Round.measurable_obs.comp ((measurable_pi_apply 0).comp measurable_fst)

/-- A deterministic history-dependent policy can have state-action marginals that no deterministic
Markov policy reproduces: there are an MDP with two states and two actions, a probability measure
`μ` on its states and a deterministic algorithm such that, for every sequence `d` of deterministic
decision rules, the laws of the runs from `μ` of the Markov policy playing `d n` at round `n` and
of the algorithm differ in the law of the state-action pair of some round. -/
theorem exists_isDeterministic_forall_exists_map_ne :
    ∃ (M : MDP Bool Bool ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (alg : Algorithm Bool Bool ℝ), alg.IsDeterministic ∧ ∀ d : ℕ → Bool → Bool, ∃ n,
        (trajMeasure (Algorithm.markov fun n ↦ Kernel.deterministic (d n) .of_discrete)
            (M.env μ)).map (fun ω ↦ (IT.obs n ω, IT.action n ω)) ≠
          (trajMeasure alg (M.env μ)).map (fun ω ↦ (IT.obs n ω, IT.action n ω)) := by
  -- the MDP whose next state is always `true`, started from the uniform law; the algorithm plays
  -- at round `1` the state of round `0`, which is uniform, while the state of round `1` is `true`
  let M : MDP Bool Bool ℝ := ofDet (Kernel.const _ (.dirac true)) (fun _ ↦ 0) measurable_const
  let μ : Measure Bool := uniformOn .univ
  let alg : Algorithm Bool Bool ℝ := .deterministic firstStateRule measurable_firstStateRule
  refine ⟨M, μ, inferInstance, alg, inferInstance, fun d ↦ ⟨1, fun h_eq ↦ ?_⟩⟩
  -- Step 1: the state-action pair of round `1` of the Markov policy is `(true, d 1 true)`
  have h' := IT.isAlgEnvSeq_trajMeasure
    (Algorithm.markov fun n ↦ Kernel.deterministic (d n) .of_discrete) (M.env μ)
  have h_markov : stateMarginal (fun _ ↦ M.P)
      (fun n ↦ Kernel.deterministic (d n) .of_discrete) μ 1 = .dirac true := by
    rw [stateMarginal_add_one, stateMarginal_zero, ofDet_P, Measure.const_comp, measure_univ,
      one_smul]
  rw [(hasLaw_obs_action_markov h' 1).map_eq, h_markov, Measure.compProd_deterministic,
    Measure.map_dirac' .of_discrete] at h_eq
  -- Step 2: the state-action pair of round `1` of the algorithm is `(true, S 0)`
  have h := IT.isAlgEnvSeq_trajMeasure alg (M.env μ)
  have h_obs : IT.obs 1 =ᵐ[trajMeasure alg (M.env μ)] fun _ ↦ true := by
    have h_law := (hasLaw_obs_add_one h 0).map_eq
    rw [ofDet_P, Measure.const_comp, measure_univ, one_smul] at h_law
    have h_ae : ∀ᵐ s ∂((trajMeasure alg (M.env μ)).map (IT.obs 1)), s = true := by
      rw [h_law]
      exact (ae_dirac_iff .of_discrete).2 rfl
    exact ae_of_ae_map (h.measurable_obs 1).aemeasurable h_ae
  have h_action : IT.action 1 =ᵐ[trajMeasure alg (M.env μ)] IT.obs 0 := by
    filter_upwards [h.action_ae_eq_nextAction 1] with ω hω
    simp [hω, alg, firstStateRule, history_apply]
  have h_alg : (trajMeasure alg (M.env μ)).map (fun ω ↦ (IT.obs 1 ω, IT.action 1 ω)) =
      μ.map fun s ↦ (true, s) := by
    rw [Measure.map_congr (h_obs.prodMk h_action)]
    -- the pair `(true, S 0)` is the composition of `s ↦ (true, s)` with `S 0`
    exact (Measure.map_map .of_discrete (h.measurable_obs 0)).symm.trans
      (by rw [(hasLaw_obs_zero h).map_eq])
  -- Step 3: the two laws differ at `(true, !d 1 true)`
  have h_eval := congrArg (· {(true, !d 1 true)}) (h_eq.trans h_alg)
  have h_pre : (fun s ↦ (true, s)) ⁻¹' {(true, !d 1 true)} = {!d 1 true} := by
    ext
    simp
  rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp),
    Measure.map_apply .of_discrete (measurableSet_singleton _), h_pre] at h_eval
  exact (uniformOn_eq_zero_iff Set.finite_univ).not.2 (by simp) h_eval.symm

end Example

end Learning.MDP
