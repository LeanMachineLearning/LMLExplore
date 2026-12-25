/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ProductMeasure.Blocks
public import LMLExplore.SequentialLearning.AfterHistory
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
import LeanMachineLearning.ForMathlib.Probability.Independence.Basic
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.SequentialLearning.Algorithm

/-!
# Algorithms that start again every `N` rounds

The algorithm `alg.restartEvery N` runs `alg` for `N` rounds, forgets everything and starts `alg`
again, and so on. In a stationary environment, its blocks of `N` rounds are independent and all have
the law of the first `N` rounds of `alg`. The same holds in an environment that is stationary from
some round on only, for the blocks that begin later, and also given an event of the past: if `env`
continues as a stationary environment `env'` after the first `j N` rounds, then given an event of
these rounds, the blocks `j, j + 1, …` are independent and have the law of the first `N` rounds of
`alg` in `env'`. This is how the statistics of the successive runs of `alg` after an unknown change
of the environment are analyzed.

The block `k` of `N` rounds of a run is `seqBlock N k (trajectory O A Y ω)`, the rounds
`k N, …, k N + N - 1`.

## Main definitions

* `Learning.Algorithm.restartEvery alg N`: the algorithm that starts `alg` again, without its past,
  every `N` rounds.

## Main statements

* `Learning.Algorithm.after_restartEvery`: after `j N` rounds, the algorithm `alg.restartEvery N` is
  itself.
* `Learning.IsAlgEnvSeq.hasLaw_seqBlock_restartEvery`,
  `Learning.IsAlgEnvSeq.iIndepFun_seqBlock_restartEvery`: in a stationary environment, the blocks of
  `N` rounds of `alg.restartEvery N` have the law of the first `N` rounds of `alg` and are
  independent.
* `Learning.IsAlgEnvSeq.hasLaw_seqBlock_restartEvery_cond`,
  `Learning.IsAlgEnvSeq.iIndepFun_seqBlock_restartEvery_cond`: the same for the blocks
  `j, j + 1, …`, given an event of the first `j N` rounds after which the environment is stationary.

## Implementation notes

The name differs from that of `OnlineLearner.restart s`, the online learner that starts once, at the
round `s`.

Adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/Algorithms/Restart.lean` and
`EValuesResearch/ForLMLExplore/SequentialLearning/RestartBlocks.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the blocks are those of the trajectory
measure. These algorithms are used in [EVR26, Note 61] for the detection of changes in several
streams.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 61, *The constant of the detection delay for a composite pre-change
  class*.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Learning

variable {𝓞 𝓐 𝓨 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {n N j : ℕ}

/-! ### The algorithm -/

namespace Algorithm

/-- The algorithm that runs `alg` and starts it again, without its past, every `N` rounds. For
`N = 0` it never starts again. -/
noncomputable def restartEvery (alg : Algorithm 𝓞 𝓐 𝓨) (N : ℕ) : Algorithm 𝓞 𝓐 𝓨 where
  policy n := (alg.policy (n % N)).comap
    (fun p ↦ (fun i ↦ p.1 ⟨n - n % N + i, by have := n.mod_le N; omega⟩, p.2)) (by fun_prop)

/-- At round `n`, the algorithm that starts again every `N` rounds has the policy of the round
`n % N`, for the last `n % N` rounds. -/
@[simp]
lemma policy_restartEvery_apply (alg : Algorithm 𝓞 𝓐 𝓨) (N : ℕ) (h : Hist 𝓞 𝓐 𝓨 n) (o : 𝓞) :
    (alg.restartEvery N).policy n (h, o) = alg.policy (n % N)
      (fun i ↦ h ⟨n - n % N + i, by have := n.mod_le N; omega⟩, o) :=
  (rfl)

/-- In the first `N` rounds, the policies of the algorithm that starts `alg` again every `N` rounds
are those of `alg`. -/
lemma policy_restartEvery_of_lt (alg : Algorithm 𝓞 𝓐 𝓨) (hn : n < N) :
    (alg.restartEvery N).policy n = alg.policy n := by
  refine Kernel.ext fun (h, o) ↦ ?_
  have hmod := Nat.mod_eq_of_lt hn
  rw [policy_restartEvery_apply]
  refine policy_apply_congr _ hmod (fun i ↦ congrArg h (Fin.ext ?_)) o
  simp only [Fin.val_cast]
  omega

/-- The algorithm that starts `alg` again every `0` rounds is `alg`. -/
@[simp]
lemma restartEvery_zero (alg : Algorithm 𝓞 𝓐 𝓨) : alg.restartEvery 0 = alg := by
  refine Algorithm.ext (funext fun n ↦ Kernel.ext fun (h, o) ↦ ?_)
  rw [policy_restartEvery_apply]
  refine policy_apply_congr _ n.mod_zero (fun i ↦ congrArg h (Fin.ext ?_)) o
  simp only [Fin.val_cast, Nat.mod_zero]
  omega

/-- After any history of `j N` rounds, the algorithm that starts again every `N` rounds is itself.
-/
@[simp]
lemma after_restartEvery (alg : Algorithm 𝓞 𝓐 𝓨) (N : ℕ) (x : Hist 𝓞 𝓐 𝓨 (j * N)) :
    (alg.restartEvery N).after x = alg.restartEvery N := by
  refine Algorithm.ext (funext fun n ↦ Kernel.ext fun (h, o) ↦ ?_)
  have hmod : (j * N + n) % N = n % N := Nat.mul_add_mod_self_right j N n
  have hle := n.mod_le N
  rw [policy_after_apply, policy_restartEvery_apply, policy_restartEvery_apply]
  refine policy_apply_congr _ hmod (fun i ↦ ?_) o
  rw [← Fin.append_right x h]
  refine congrArg (Fin.append x h) (Fin.ext ?_)
  simp only [Fin.val_natAdd, Fin.val_cast]
  omega

end Algorithm

/-! ### The blocks -/

variable {alg : Algorithm 𝓞 𝓐 𝓨} {env env' : Environment 𝓞 𝓐 𝓨} {P : Measure Ω}
  {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- The block `k` of `N` rounds of a process is the history of the first `N` rounds of the process
shifted by `k N` rounds. -/
private lemma seqBlock_trajectory (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨) (N k : ℕ) :
    (fun ω ↦ seqBlock N k (trajectory O A Y ω)) =
      history (fun n ↦ O (k * N + n)) (fun n ↦ A (k * N + n)) (fun n ↦ Y (k * N + n)) N := by
  funext ω l
  simp only [seqBlock_apply, trajectory, history_apply]

/-- The block `i` of `N` rounds of a process shifted by `j N` rounds is the block `j + i` of the
process. -/
private lemma seqBlock_trajectory_shift (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨)
    (N j i : ℕ) (ω : Ω) :
    seqBlock N i (trajectory (fun n ↦ O (j * N + n)) (fun n ↦ A (j * N + n))
      (fun n ↦ Y (j * N + n)) ω) = seqBlock N (j + i) (trajectory O A Y ω) := by
  funext l
  simp only [seqBlock_apply, trajectory, Nat.add_mul, Nat.add_assoc]

/-- In a stationary environment, given an event of the first `j N` rounds, the block `j` of
`alg.restartEvery N` has the law of the first `N` rounds of `alg`. -/
private lemma hasLaw_seqBlock_restartEvery_self [IsFiniteMeasure P] [env.IsStationary]
    (h : IsAlgEnvSeq O A Y (alg.restartEvery N) env P) {s : Set (Hist 𝓞 𝓐 𝓨 (j * N))}
    (hs : MeasurableSet s) (hP : P (history O A Y (j * N) ⁻¹' s) ≠ 0) :
    HasLaw (fun ω ↦ seqBlock N j (trajectory O A Y ω)) ((trajMeasure alg env).map (IT.hist N))
      P[|history O A Y (j * N) ⁻¹' s] := by
  have := cond_isProbabilityMeasure hP
  have h' := h.shift_cond hs (fun x _ ↦ alg.after_restartEvery N x) fun x _ ↦ env.after_eq_self x
  rw [seqBlock_trajectory]
  exact (h'.isAlgEnvSeqUntil_of_policy_eq fun n ↦ alg.policy_restartEvery_of_lt).hasLaw_history

/-- **The law of the blocks of an algorithm that starts again.** In a stationary environment, every
block of `N` rounds of `alg.restartEvery N` has the law of the first `N` rounds of `alg`. -/
theorem IsAlgEnvSeq.hasLaw_seqBlock_restartEvery [IsProbabilityMeasure P] [env.IsStationary]
    (h : IsAlgEnvSeq O A Y (alg.restartEvery N) env P) (i : ℕ) :
    HasLaw (fun ω ↦ seqBlock N i (trajectory O A Y ω)) ((trajMeasure alg env).map (IT.hist N))
      P := by
  simpa only [Set.preimage_univ, cond_univ] using
    hasLaw_seqBlock_restartEvery_self h (j := i) .univ (by simp)

/-- **The blocks of an algorithm that starts again are independent.** In a stationary environment,
the blocks of `N` rounds of `alg.restartEvery N` are independent. -/
theorem IsAlgEnvSeq.iIndepFun_seqBlock_restartEvery [IsProbabilityMeasure P] [env.IsStationary]
    (h : IsAlgEnvSeq O A Y (alg.restartEvery N) env P) :
    iIndepFun (fun i ω ↦ seqBlock N i (trajectory O A Y ω)) P := by
  have hm (i : ℕ) : Measurable fun ω ↦ seqBlock N i (trajectory O A Y ω) :=
    (measurable_seqBlock N i).comp h.measurable_trajectory
  refine (iIndepFun_nat_iff_forall_indepFun fun i ↦ (hm i).aemeasurable).2 fun i ↦ ?_
  -- the block `i + 1` is independent of the first `(i + 1) N` rounds
  have hind : history O A Y ((i + 1) * N) ⟂ᵢ[P]
      fun ω ↦ seqBlock N (i + 1) (trajectory O A Y ω) :=
    indepFun_of_forall_hasLaw_cond (h.measurable_history _) fun s hs hP ↦
      hasLaw_seqBlock_restartEvery_self h hs hP
  -- the previous blocks are functions of these rounds
  have hlt (k : Finset.Iic i) (l : Fin N) : k * N + l < (i + 1) * N :=
    calc k * N + l < (k + 1) * N := by rw [Nat.succ_mul]; omega
    _ ≤ (i + 1) * N := Nat.mul_le_mul_right N (Nat.succ_le_succ (Finset.mem_Iic.1 k.property))
  have hpast : (fun ω (k : Finset.Iic i) ↦ seqBlock N k (trajectory O A Y ω)) =
      (fun x (k : Finset.Iic i) (l : Fin N) ↦ x ⟨k * N + l, hlt k l⟩) ∘
        history O A Y ((i + 1) * N) := by
    funext ω k l
    simp only [seqBlock_apply, trajectory, Function.comp_apply, history_apply]
  rw [hpast]
  exact hind.symm.comp measurable_id (by fun_prop)

/-- **The law of the blocks after a change of the environment.** Consider a run of
`alg.restartEvery N` in `env`, and an event of the first `j N` rounds, of positive probability,
after which `env` continues as a stationary environment `env'`. Given this event, the blocks
`j, j + 1, …` of `N` rounds have the law of the first `N` rounds of `alg` in `env'`. -/
theorem IsAlgEnvSeq.hasLaw_seqBlock_restartEvery_cond [IsFiniteMeasure P] [env'.IsStationary]
    (h : IsAlgEnvSeq O A Y (alg.restartEvery N) env P) {s : Set (Hist 𝓞 𝓐 𝓨 (j * N))}
    (hs : MeasurableSet s) (hP : P (history O A Y (j * N) ⁻¹' s) ≠ 0)
    (henv : ∀ x ∈ s, env.after x = env') (i : ℕ) :
    HasLaw (fun ω ↦ seqBlock N (j + i) (trajectory O A Y ω))
      ((trajMeasure alg env').map (IT.hist N)) P[|history O A Y (j * N) ⁻¹' s] := by
  have := cond_isProbabilityMeasure hP
  simpa only [seqBlock_trajectory_shift] using
    (h.shift_cond hs (fun x _ ↦ alg.after_restartEvery N x) henv).hasLaw_seqBlock_restartEvery i

/-- **The blocks after a change of the environment are independent.** Consider a run of
`alg.restartEvery N` in `env`, and an event of the first `j N` rounds, of positive probability,
after which `env` continues as a stationary environment `env'`. Given this event, the blocks
`j, j + 1, …` of `N` rounds are independent. -/
theorem IsAlgEnvSeq.iIndepFun_seqBlock_restartEvery_cond [IsFiniteMeasure P] [env'.IsStationary]
    (h : IsAlgEnvSeq O A Y (alg.restartEvery N) env P) {s : Set (Hist 𝓞 𝓐 𝓨 (j * N))}
    (hs : MeasurableSet s) (hP : P (history O A Y (j * N) ⁻¹' s) ≠ 0)
    (henv : ∀ x ∈ s, env.after x = env') :
    iIndepFun (fun i ω ↦ seqBlock N (j + i) (trajectory O A Y ω))
      P[|history O A Y (j * N) ⁻¹' s] := by
  have := cond_isProbabilityMeasure hP
  simpa only [seqBlock_trajectory_shift] using
    (h.shift_cond hs (fun x _ ↦ alg.after_restartEvery N x) henv).iIndepFun_seqBlock_restartEvery

end Learning
