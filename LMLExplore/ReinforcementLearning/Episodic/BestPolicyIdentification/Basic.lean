/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Episodic.EpisodeEnv
public import LMLExplore.MarkovDecisionProcess.Episodic.Optimal
import LMLExplore.Identification.Correctness.Basic

/-!
# Best policy identification in episodic MDPs

A best policy identification algorithm (`BPIAlg`) for the horizon `H` plays an `H`-step policy at
each episode, observes the state sequence of the episode, stops after a random number of episodes,
and outputs an `H`-step policy. It is meant to output a policy that is nearly optimal in the unknown
MDP, whatever the transition kernels are. The learner knows the deterministic reward function `r` of
the MDP, the horizon `H` and the initial law `μ`: only the transition kernels are unknown. Given
`r` and `μ`, the algorithm is `(ε, δ)`-PAC if, in every episodic MDP with the reward function `r`,
the policy that it outputs is `ε`-optimal from `μ` (`EpisodicMDP.IsEpsOptimal`) with probability at
least `1 - δ`.

This is LML's PAC property `IdentAlg.IsPAC`, for the family of the environments `M.statesEnv H μ`
of the MDPs `M` with the reward function `r`. It does not require that the algorithm stops almost
surely, so that a lower bound on the sample complexity of all `(ε, δ)`-PAC algorithms also applies
to those that do.

## Main definitions

* `Learning.MDP.Episodic.BPIAlg.IsEpsDeltaPAC A r μ ε δ`: the algorithm `A` is `(ε, δ)`-PAC for the
  reward function `r` and the initial law `μ`.

## Main statements

* `Learning.MDP.Episodic.BPIAlg.isEpsDeltaPAC_iff`: the property on the law of the output.
* `Learning.MDP.Episodic.BPIAlg.IsEpsDeltaPAC.mono`: it is monotone in `ε` and in `δ`.
* `Learning.MDP.Episodic.BPIAlg.IsEpsDeltaPAC.one_sub_le_measureReal_of_isRun`: along every run of
  an `(ε, δ)`-PAC algorithm, the output is `ε`-optimal with probability at least `1 - δ`.

## References

* [DMKV21] O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning
  in finite MDPs: minimax lower bounds revisited*, ALT 2021, arXiv:2010.03531.
-/

public section

open MeasureTheory ProbabilityTheory Learning

namespace Learning.MDP.Episodic.BPIAlg

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  [Nonempty 𝓢] [Finite 𝓢] [MeasurableSingletonClass 𝓢]
  [Nonempty 𝓐] [Countable 𝓐] [MeasurableSingletonClass 𝓐] {H : ℕ}

/-- The best policy identification algorithm `A` is **`(ε, δ)`-PAC** for the reward function `r` and
the initial law `μ`: in every episodic MDP with the deterministic rewards `r`, its output is not
`ε`-optimal from `μ` with probability at most `δ`. -/
def IsEpsDeltaPAC (A : BPIAlg 𝓢 𝓐 H) (r : ℕ → 𝓢 → 𝓐 → ℝ) (μ : Measure 𝓢)
    (ε δ : ℝ) : Prop :=
  A.IsPAC (fun M : {M : EpisodicMDP 𝓢 𝓐 // M.HasRewardFn r} ↦ M.val.statesEnv H μ)
    (fun M π ↦ ¬ M.val.IsEpsOptimal H μ ε (π.toKernel fun _ ↦ measurable_of_countable _)) δ

variable {A : BPIAlg 𝓢 𝓐 H} {r : ℕ → 𝓢 → 𝓐 → ℝ} {μ : Measure 𝓢}
  {ε ε' δ δ' : ℝ}

/-- An algorithm is `(ε, δ)`-PAC iff the law of its output in every MDP with the reward function `r`
gives mass at most `δ` to the policies that are not `ε`-optimal. -/
lemma isEpsDeltaPAC_iff : A.IsEpsDeltaPAC r μ ε δ ↔ ∀ M : EpisodicMDP 𝓢 𝓐, M.HasRewardFn r →
    (A.outputMeasure (M.statesEnv H μ)).real
      {π | ¬ M.IsEpsOptimal H μ ε (π.toKernel fun _ ↦ measurable_of_countable _)} ≤ δ :=
  Subtype.forall

/-- An `(ε, δ)`-PAC algorithm is `(ε', δ')`-PAC for `ε' ≥ ε` and `δ' ≥ δ`. -/
lemma IsEpsDeltaPAC.mono (hA : A.IsEpsDeltaPAC r μ ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    A.IsEpsDeltaPAC r μ ε' δ' :=
  (IdentAlg.IsPAC.mono_bad hA fun _ _ hπ h ↦ hπ (h.mono hε)).mono hδ

/-- Along every run of an `(ε, δ)`-PAC algorithm in an MDP with the reward function `r`, the output
is `ε`-optimal with probability at least `1 - δ`. -/
lemma IsEpsDeltaPAC.one_sub_le_measureReal_of_isRun (hA : A.IsEpsDeltaPAC r μ ε δ)
    {M : EpisodicMDP 𝓢 𝓐} (hM : M.HasRewardFn r) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → Policy 𝓢 𝓐 H}
    {Y : ℕ → Ω → Fin (H + 1) → 𝓢} {out : Ω → Policy 𝓢 𝓐 H}
    (h : A.IsRun (M.statesEnv H μ) O X Y out P) :
    1 - δ ≤ P.real
      {ω | M.IsEpsOptimal H μ ε ((out ω).toKernel fun _ ↦ measurable_of_countable _)} := by
  simpa using IdentAlg.IsPAC.one_sub_le_measureReal_of_isRun hA (θ := ⟨M, hM⟩)
    (Set.to_countable _).measurableSet h

end Learning.MDP.Episodic.BPIAlg
