/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.MarkovPolicy
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import LMLExplore.MarkovDecisionProcess.Optimality
import LMLExplore.Probability.MarkovChain.HittingTime
import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Communicating Markov decision processes and the diameter

Let `M` be an MDP with states `𝓢`, actions `𝓐` and transition kernel `P`. A stationary policy `π`
turns the states into a Markov chain, with transition kernel `M.stateKernel π`. The MDP is
*communicating* if, for every pair of states `s` and `s'`, the chain of some deterministic
stationary policy goes from `s` to `s'` with positive probability. The policy may depend on `s` and
`s'`, and the chain of each policy may have transient states or several recurrent classes.

The *diameter* `D(M)` measures how fast the states can be reached from each other: it is the
supremum over the pairs `(s, s')` of the infimum, over the deterministic stationary policies, of the
mean time at which the chain started at `s` hits `s'`. It is an element of `[0, ∞]`, and the pairs
with `s = s'` contribute `0`. For finitely many states and actions, the diameter is finite if and
only if the MDP is communicating.

Finiteness relies on a policy that serves all the initial states at once. For a measurable set `A`
of states and finitely many actions, one deterministic stationary policy reaches `A` with positive
probability from every state from which some stationary policy, deterministic or not, does. Hence,
in a communicating MDP, for every state `s'` a single policy reaches `s'` from every state, and on
a finite state space its mean hitting times of `s'` are finite.

A finite diameter controls the functions of the states whose expected increase in one step is at
most `c ≥ 0` at every state-action pair: such a bounded measurable `v` satisfies
`v s' - v s ≤ c * D(M)` for all `s` and `s'`. The optimal values of discounted MDPs and the
solutions of the average-reward optimality equation are such functions.

## Main definitions

* `Learning.MDP.IsCommunicating M`: every state can be reached from every state under some
  measurable deterministic stationary policy.
* `Learning.MDP.diameter M`: the diameter of `M`, in `[0, ∞]`.

## Main statements

Except for `Learning.MDP.exists_deterministic_forall_exists_pow_apply_pos` and
`Learning.MDP.exists_meanHittingTime_le_diameter`, these statements assume that the singletons of
states are measurable.

* `Learning.MDP.exists_deterministic_forall_exists_pow_apply_pos`: for finitely many actions, one
  deterministic stationary policy reaches a measurable set of states from every state from which
  some stationary policy does.
* `Learning.MDP.isCommunicating_iff_exists_forall_reaches`: for finitely many actions, `M` is
  communicating if and only if, for every state `s'`, one deterministic stationary policy reaches
  `s'` from every state.
* `Learning.MDP.isCommunicating_iff_exists_isMarkovKernel`: for finitely many actions, randomized
  stationary policies give the same notion; `Learning.MDP.isCommunicating_of_isIrreducible`: in
  particular, `M` is communicating if the chain of some stationary policy is irreducible.
* `Learning.MDP.diameter_ne_top_iff`: for finitely many states and actions, the diameter is finite
  if and only if `M` is communicating.
* `Learning.MDP.exists_meanHittingTime_le_diameter`: for finitely many states and actions, every
  state is reached from every state in mean time at most the diameter, by some deterministic
  stationary policy.
* `Learning.MDP.sub_le_mul_toReal_diameter`: if the diameter is finite, the bound
  `v s' - v s ≤ c * D(M)` on the bounded measurable functions with expected increase at most `c ≥ 0`
  in one step.

## Implementation notes

The policy that serves all the initial states is an optimal policy of the discounted MDP with the
transitions of `M` and the reward `1` in the states of `A`, `0` in the others: the value of a policy
from `s` is positive if and only if its chain started at `s` is in `A` at some time with positive
probability, and some deterministic stationary policy maximizes the values from all the states.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], §8.3.1
* [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, 2020][LS], Definition 38.1
-/

public section

open Filter Learning LMLExplore MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Learning.MDP

variable {𝓢 𝓐 𝓡 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓡 : MeasurableSpace 𝓡} {M : MDP 𝓢 𝓐 𝓡}

/-! ### One policy for all the initial states -/

/-- For the reward `1` in the states of `A` and `0` in the others, the discounted value of a
stationary policy from `s` is positive if and only if its chain started at `s` is in `A` at some
time with positive probability. -/
private lemma value_ofDet_indicator_pos_iff {A : Set 𝓢} (hA : MeasurableSet A) {γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ : γ < 1) {r : 𝓢 × 𝓐 → ℝ} (hr : Measurable r)
    (hr1 : ∀ p, |r p| ≤ 1) (hrA : ∀ p, r p = A.indicator 1 p.1) (π : Kernel 𝓢 𝓐)
    [IsMarkovKernel π] (s : 𝓢) :
    0 < (ofDet M.P r hr).value γ π s ↔ ∃ n : ℕ, 0 < (M.stateKernel π ^ n) s A := by
  have hR := ae_abs_ofDet_R_le M.P hr hr1
  have hK : (ofDet M.P r hr).stateKernel π = M.stateKernel π := by
    rw [stateKernel_def, stateKernel_def, ofDet_P]
  have hrπ : (ofDet M.P r hr).policyReward π = A.indicator 1 := by
    ext s'
    simp [policyReward_def, hrA]
  have hsum := hasSum_value (π := π) hγ hR s
  simp only [hrπ, hK, integral_indicator_one hA] at hsum
  have hnn (n : ℕ) : 0 ≤ (γ : ℝ) ^ n * ((M.stateKernel π ^ n) s).real A := by positivity
  rw [(hsum.nonneg hnn).lt_iff_ne', ne_eq]
  have h0 : (ofDet M.P r hr).value γ π s = 0 ↔
      (fun n ↦ (γ : ℝ) ^ n * ((M.stateKernel π ^ n) s).real A) = 0 :=
    ⟨fun h ↦ (hasSum_zero_iff_of_nonneg hnn).1 (h ▸ hsum),
      fun h ↦ hsum.unique ((hasSum_zero_iff_of_nonneg hnn).2 h)⟩
  simp [h0, funext_iff, hγ0.ne', measureReal_eq_zero_iff, pos_iff_ne_zero]

variable (M) in
/-- **One policy reaches a set from all the states from which it can be reached.** For finitely many
actions and a measurable set `A` of states, there is a measurable deterministic stationary policy
`d` such that, from every state `s` from which some stationary policy is in `A` at some time with
positive probability, the policy `d` is in `A` at some time with positive probability. -/
theorem exists_deterministic_forall_exists_pow_apply_pos [Finite 𝓐] [Nonempty 𝓐] {A : Set 𝓢}
    (hA : MeasurableSet A) :
    ∃ (d : 𝓢 → 𝓐) (hd : Measurable d), ∀ (π : Kernel 𝓢 𝓐) [IsMarkovKernel π] (s : 𝓢),
      (∃ n : ℕ, 0 < (M.stateKernel π ^ n) s A) →
        ∃ n : ℕ, 0 < (M.stateKernel (Kernel.deterministic d hd) ^ n) s A := by
  rcases isEmpty_or_nonempty 𝓢 with h𝓢 | h𝓢
  · exact ⟨h𝓢.elim, measurable_of_empty _, fun _ _ s ↦ h𝓢.elim s⟩
  have hr : Measurable fun p : 𝓢 × 𝓐 ↦ A.indicator (1 : 𝓢 → ℝ) p.1 :=
    (measurable_one.indicator hA).comp measurable_fst
  have hr1 (p : 𝓢 × 𝓐) : |A.indicator (1 : 𝓢 → ℝ) p.1| ≤ 1 := by
    by_cases hp : p.1 ∈ A <;> simp [hp]
  have hR := ae_abs_ofDet_R_le M.P hr hr1
  have h0 : (0 : ℝ≥0) < 1 / 2 := by positivity
  have h1 : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  obtain ⟨⟨d, hd⟩, hopt⟩ := (isGreatest_value h1 hR).1
  refine ⟨d, hd, fun π _ s hπ ↦ ?_⟩
  rw [← value_ofDet_indicator_pos_iff hA h0 h1 hr hr1 fun _ ↦ rfl] at hπ ⊢
  exact hπ.trans_le ((value_le_optValue h1 hR s).trans_eq (congrFun hopt s).symm)

/-! ### Communicating MDPs -/

variable (M) in
/-- An MDP is **communicating** if, for every pair of states `s` and `s'`, there is a measurable
deterministic stationary policy under which `s'` is reached from `s` at some time with positive
probability [P, §8.3.1]. -/
def IsCommunicating : Prop :=
  ∀ s s', ∃ (d : 𝓢 → 𝓐) (hd : Measurable d),
    (M.stateKernel (Kernel.deterministic d hd)).Reaches s s'

lemma isCommunicating_def : M.IsCommunicating ↔ ∀ s s', ∃ (d : 𝓢 → 𝓐) (hd : Measurable d),
    (M.stateKernel (Kernel.deterministic d hd)).Reaches s s' :=
  Iff.rfl

variable [MeasurableSingletonClass 𝓢]

/-- For finitely many actions, an MDP is communicating if and only if, for every pair of states,
some stationary policy, deterministic or not, reaches the second from the first. -/
theorem isCommunicating_iff_exists_isMarkovKernel [Finite 𝓐] :
    M.IsCommunicating ↔ ∀ s s', ∃ (π : Kernel 𝓢 𝓐) (_ : IsMarkovKernel π),
      (M.stateKernel π).Reaches s s' := by
  refine ⟨fun h s s' ↦ ?_, fun h s s' ↦ ?_⟩
  · obtain ⟨d, hd, hds⟩ := h s s'
    exact ⟨_, inferInstance, hds⟩
  · obtain ⟨π, _, hπ⟩ := h s s'
    have : Nonempty 𝓐 := nonempty_of_isProbabilityMeasure (π s)
    obtain ⟨d, hd, hd'⟩ :=
      M.exists_deterministic_forall_exists_pow_apply_pos (measurableSet_singleton s')
    exact ⟨d, hd, (Kernel.reaches_def _ _).2 (hd' π s ((Kernel.reaches_def _ _).1 hπ))⟩

/-- For finitely many actions, an MDP is communicating if and only if, for every state `s'`, a
single measurable deterministic stationary policy reaches `s'` from every state. -/
theorem isCommunicating_iff_exists_forall_reaches [Finite 𝓐] :
    M.IsCommunicating ↔ ∀ s', ∃ (d : 𝓢 → 𝓐) (hd : Measurable d), ∀ s,
      (M.stateKernel (Kernel.deterministic d hd)).Reaches s s' := by
  refine ⟨fun h s' ↦ ?_, fun h s s' ↦ ?_⟩
  · have : Nonempty 𝓐 := have ⟨d, _⟩ := h s' s'; ⟨d s'⟩
    obtain ⟨d, hd, hd'⟩ :=
      M.exists_deterministic_forall_exists_pow_apply_pos (measurableSet_singleton s')
    refine ⟨d, hd, fun s ↦ ?_⟩
    obtain ⟨d₀, hd₀, hs⟩ := h s s'
    exact (Kernel.reaches_def _ _).2 (hd' _ s ((Kernel.reaches_def _ _).1 hs))
  · obtain ⟨d, hd, hds⟩ := h s'
    exact ⟨d, hd, hds s⟩

/-- For finitely many actions, an MDP is communicating if the chain of some stationary policy is
irreducible. -/
theorem isCommunicating_of_isIrreducible [Finite 𝓐] (π : Kernel 𝓢 𝓐) [IsMarkovKernel π]
    [Kernel.IsIrreducible Measure.count (M.stateKernel π)] : M.IsCommunicating :=
  isCommunicating_iff_exists_isMarkovKernel.2 fun s s' ↦
    ⟨π, inferInstance, (Kernel.reaches_def _ _).2 (Kernel.exists_pos_pow_apply_singleton s s')⟩

/-! ### The diameter -/

omit [MeasurableSingletonClass 𝓢]

variable (M) in
/-- The **diameter** of an MDP [LS, Definition 38.1]: the supremum over the pairs of states
`(s, s')` of the infimum, over the measurable deterministic stationary policies, of the mean time at
which the chain started at `s` hits `s'`. It is `∞` if some state cannot be reached from some other
state. -/
noncomputable def diameter : ℝ≥0∞ :=
  ⨆ (s : 𝓢) (s' : 𝓢), ⨅ d : {d : 𝓢 → 𝓐 // Measurable d},
    (M.stateKernel (Kernel.deterministic d d.property)).meanHittingTime (.dirac s) {s'}

variable (M) in
lemma diameter_def :
    M.diameter = ⨆ (s : 𝓢) (s' : 𝓢), ⨅ d : {d : 𝓢 → 𝓐 // Measurable d},
      (M.stateKernel (Kernel.deterministic d d.property)).meanHittingTime (.dirac s) {s'} :=
  (rfl)

/-- The infimum over the policies of the mean hitting times of `s'` from `s` is at most the
diameter. -/
lemma iInf_meanHittingTime_le_diameter (s s' : 𝓢) :
    ⨅ d : {d : 𝓢 → 𝓐 // Measurable d},
      (M.stateKernel (Kernel.deterministic d d.property)).meanHittingTime (.dirac s) {s'} ≤
        M.diameter := by
  rw [diameter_def]
  exact le_iSup₂ (f := fun s s' : 𝓢 ↦ ⨅ d : {d : 𝓢 → 𝓐 // Measurable d},
    (M.stateKernel (Kernel.deterministic d d.property)).meanHittingTime (.dirac s) {s'}) s s'

/-- The diameter is at most `c` if every state is reached from every state in mean time at most `c`
by some measurable deterministic stationary policy. -/
lemma diameter_le {c : ℝ≥0∞} (h : ∀ s s', ∃ (d : 𝓢 → 𝓐) (hd : Measurable d),
    (M.stateKernel (Kernel.deterministic d hd)).meanHittingTime (.dirac s) {s'} ≤ c) :
    M.diameter ≤ c := by
  rw [diameter_def]
  refine iSup₂_le fun s s' ↦ ?_
  obtain ⟨d, hd, hdc⟩ := h s s'
  exact iInf_le_of_le ⟨d, hd⟩ hdc

/-- Every state is reached from every state in mean time less than any number larger than the
diameter, by some measurable deterministic stationary policy. -/
lemma exists_meanHittingTime_lt_of_diameter_lt {c : ℝ≥0∞} (hc : M.diameter < c) (s s' : 𝓢) :
    ∃ (d : 𝓢 → 𝓐) (hd : Measurable d),
      (M.stateKernel (Kernel.deterministic d hd)).meanHittingTime (.dirac s) {s'} < c := by
  obtain ⟨⟨d, hd⟩, hdc⟩ := iInf_lt_iff.1 ((iInf_meanHittingTime_le_diameter s s').trans_lt hc)
  exact ⟨d, hd, hdc⟩

/-- An MDP with at least one state and finite diameter has at least one action. -/
lemma nonempty_action_of_diameter_ne_top [Nonempty 𝓢] (hM : M.diameter ≠ ∞) : Nonempty 𝓐 :=
  have s := Classical.arbitrary 𝓢
  have ⟨d, _⟩ := exists_meanHittingTime_lt_of_diameter_lt hM.lt_top s s
  ⟨d s⟩

/-- For finitely many states and actions, every state is reached from every state in mean time at
most the diameter, by some deterministic stationary policy. -/
theorem exists_meanHittingTime_le_diameter [Finite 𝓢] [Finite 𝓐] [Nonempty 𝓐] (s s' : 𝓢) :
    ∃ (d : 𝓢 → 𝓐) (hd : Measurable d),
      (M.stateKernel (Kernel.deterministic d hd)).meanHittingTime (.dirac s) {s'} ≤
        M.diameter := by
  have : Nonempty {d : 𝓢 → 𝓐 // Measurable d} := ⟨fun _ ↦ Classical.arbitrary 𝓐, measurable_const⟩
  obtain ⟨⟨d, hd⟩, h⟩ := exists_eq_ciInf_of_finite (f := fun d : {d : 𝓢 → 𝓐 // Measurable d} ↦
    (M.stateKernel (Kernel.deterministic d d.property)).meanHittingTime (.dirac s) {s'})
  exact ⟨d, hd, h.trans_le (iInf_meanHittingTime_le_diameter s s')⟩

variable [MeasurableSingletonClass 𝓢]

/-- An MDP with finite diameter is communicating. -/
theorem isCommunicating_of_diameter_ne_top (hM : M.diameter ≠ ∞) :
    M.IsCommunicating := fun s s' ↦ by
  obtain ⟨d, hd, h⟩ := exists_meanHittingTime_lt_of_diameter_lt hM.lt_top s s'
  exact ⟨d, hd, (Kernel.reaches_def _ _).2
    (Kernel.exists_pow_apply_pos_of_meanHittingTime_ne_top (measurableSet_singleton s') h.ne)⟩

/-- **The diameter is finite exactly for communicating MDPs**, for finitely many states and
actions. -/
theorem diameter_ne_top_iff [Finite 𝓢] [Finite 𝓐] : M.diameter ≠ ∞ ↔ M.IsCommunicating := by
  refine ⟨isCommunicating_of_diameter_ne_top, fun h ↦ ?_⟩
  have := Fintype.ofFinite 𝓢
  have hfin (s s' : 𝓢) : ⨅ d : {d : 𝓢 → 𝓐 // Measurable d},
      (M.stateKernel (Kernel.deterministic d d.property)).meanHittingTime (.dirac s) {s'} ≠ ∞ := by
    obtain ⟨d, hd, hd'⟩ := isCommunicating_iff_exists_forall_reaches.1 h s'
    exact ne_top_of_le_ne_top (Kernel.meanHittingTime_dirac_ne_top
      (fun x ↦ (Kernel.reaches_def _ _).1 (hd' x)) s) (iInf_le_of_le ⟨d, hd⟩ le_rfl)
  rw [diameter_def]
  exact iSup_ne_top fun s ↦ iSup_ne_top (hfin s)

/-! ### Functions with bounded expected increase -/

/-- **The diameter bounds the variations of the functions with bounded expected increase.** Let `v`
be a bounded measurable function of the states, with expected increase `∫ v dP (s, a) - v s` at most
`c ≥ 0` at every state-action pair. If the diameter is finite, then `v s' - v s ≤ c * D(M)` for all
states `s` and `s'`. -/
theorem sub_le_mul_toReal_diameter {v : 𝓢 → ℝ} {B c : ℝ} (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (hc : 0 ≤ c) (hstep : ∀ p, ∫ s, v s ∂(M.P p) ≤ v p.1 + c)
    (hM : M.diameter ≠ ∞) (s s' : 𝓢) : v s' - v s ≤ c * M.diameter.toReal := by
  -- the infima over the policies need not be attained: compare with `D(M) + ε`, and let `ε → 0`
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ c * (M.diameter.toReal + ε)) (𝓝[>] 0)
      (𝓝 (c * M.diameter.toReal)) := by
    have : Continuous fun ε : ℝ≥0 ↦ c * (M.diameter.toReal + ε) := by fun_prop
    exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hlt : M.diameter < M.diameter + ε := ENNReal.lt_add_right hM (by exact_mod_cast hε.ne')
  obtain ⟨d, hd, h⟩ := exists_meanHittingTime_lt_of_diameter_lt hlt s s'
  refine (Kernel.sub_le_mul_toReal_meanHittingTime (measurableSet_singleton s') hv hvB hc
    (by simp) (fun y _ ↦ ?_) h.ne_top).trans ?_
  · simpa using hstep (y, d y)
  · gcongr
    simpa [ENNReal.toReal_add hM] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hM, ENNReal.coe_ne_top⟩) h.le

end Learning.MDP
