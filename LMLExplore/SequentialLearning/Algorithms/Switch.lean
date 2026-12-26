/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.AfterHistory
import LMLExplore.SequentialLearning.Algorithm

/-!
# Algorithms that switch to another algorithm after a given round

The algorithm `alg.switch m alg' halg'` runs `alg` for `m` rounds and then, without its past, the
algorithm `alg' x` chosen by a function `alg'` of the history `x` of these rounds. An algorithm that
explores for `m` rounds and then commits to a choice made from its observations is of this form.

Its first `m` rounds have the policies of `alg` (`Learning.Algorithm.policy_switch_of_lt`), so that
they are a run of `alg` in every environment, by LML's
`Learning.IsAlgEnvSeq.isAlgEnvSeqUntil_of_policy_eq`. After the history `x` of these rounds it
continues as `alg' x` (`Learning.Algorithm.after_switch`).

Consider a run in an environment `env`, and the event that the history of the first `m` rounds lies
in a measurable set `s` such that, for all `x ∈ s`, `alg' x` is a fixed algorithm `alg''` and `env`
continues as a fixed environment `env'`, that is, `env.after x = env'`. Given this event, the next
rounds are a run of `alg''` in `env'`, by `Learning.IsAlgEnvSeq.shift_cond`. The condition on `env`
holds for example if the kernels of `env` are those of a stationary environment `env'` from the
round `m` on (`Learning.Environment.after_eq_of_forall_ge`).

## Main definitions

* `Learning.Algorithm.switch alg m alg' halg'`: the algorithm that runs `alg` for `m` rounds and
  then the algorithm `alg' x`, where `x` is the history of these rounds.

## Main statements

* `Learning.Algorithm.after_switch`: after the history `x` of `m` rounds, the algorithm
  `alg.switch m alg' halg'` is `alg' x`.
* `Learning.Algorithm.measurable_policy_comp_of_countable`: the measurability asked of `alg'` holds
  for a choice among countably many algorithms by a measurable index.

## Implementation notes

The hypothesis `halg'` says that the policies of `alg' x` depend measurably on `x` and on the
history since the switch together. This is more than the measurability of `alg'` for the σ-algebra
that LML puts on `Learning.Algorithm`, which is only that of `x ↦ (alg' x).policy n p` for each `n`
and `p`.

Adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/Algorithms/Restart.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the algorithm is chosen among countably
many ones. These algorithms are used in [EVR26, Note 61] for the detection of changes in several
streams.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 61, *The constant of the detection delay for a composite pre-change
  class*.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Learning.Algorithm

variable {𝓞 𝓐 𝓨 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m n : ℕ}

/-- The algorithm that runs `alg` for `m` rounds and then, without its past, the algorithm `alg' x`,
where `x` is the history of the first `m` rounds. The policies of `alg' x` depend measurably on `x`
and on the history since the round `m` together. -/
noncomputable def switch (alg : Algorithm 𝓞 𝓐 𝓨) (m : ℕ) (alg' : Hist 𝓞 𝓐 𝓨 m → Algorithm 𝓞 𝓐 𝓨)
    (halg' : ∀ n, Measurable fun p : Hist 𝓞 𝓐 𝓨 m × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦
      (alg' p.1).policy n p.2) : Algorithm 𝓞 𝓐 𝓨 where
  policy n :=
    if hn : m ≤ n then
      -- the policies of the algorithms `alg' x` at round `n - m`, as one kernel
      (⟨fun p ↦ (alg' p.1).policy (n - m) p.2, halg' (n - m)⟩ :
        Kernel (Hist 𝓞 𝓐 𝓨 m × (Hist 𝓞 𝓐 𝓨 (n - m) × 𝓞)) 𝓐).comap
        (fun p ↦ (fun i ↦ p.1 (Fin.castLE hn i),
          fun i : Fin (n - m) ↦ p.1 ⟨m + i, by omega⟩, p.2)) (by fun_prop)
    else alg.policy n
  isMarkovKernel_policy n := by
    split_ifs with hn
    · refine ⟨fun p ↦ ?_⟩
      rw [Kernel.comap_apply, Kernel.coe_mk]
      infer_instance
    · infer_instance

variable {alg : Algorithm 𝓞 𝓐 𝓨} {alg' : Hist 𝓞 𝓐 𝓨 m → Algorithm 𝓞 𝓐 𝓨}
  {halg' : ∀ n, Measurable fun p : Hist 𝓞 𝓐 𝓨 m × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg' p.1).policy n p.2}

/-- Before the round `m`, the policies of the algorithm that switches after `m` rounds are those of
the first algorithm. -/
@[simp]
lemma policy_switch_of_lt (hn : n < m) : (alg.switch m alg' halg').policy n = alg.policy n := by
  simp only [switch, hn.not_ge, dite_false]

/-- From the round `m` on, the policies of the algorithm that switches after `m` rounds are those of
the algorithm chosen by the history of the first `m` rounds, for the rounds since then. -/
@[simp]
lemma policy_switch_apply_of_le (hn : m ≤ n) (h : Hist 𝓞 𝓐 𝓨 n) (o : 𝓞) :
    (alg.switch m alg' halg').policy n (h, o) =
      (alg' fun i ↦ h (Fin.castLE hn i)).policy (n - m)
        (fun i : Fin (n - m) ↦ h ⟨m + i, by omega⟩, o) := by
  simp only [switch, hn, dite_true, Kernel.comap_apply, Kernel.coe_mk]

/-- After the history `x` of the first `m` rounds, the algorithm that switches after `m` rounds is
the algorithm `alg' x` that it chooses. -/
@[simp]
lemma after_switch (x : Hist 𝓞 𝓐 𝓨 m) : (alg.switch m alg' halg').after x = alg' x := by
  refine Algorithm.ext (funext fun n ↦ Kernel.ext fun (h, o) ↦ ?_)
  have hx : (fun i ↦ Fin.append x h (Fin.castLE (Nat.le_add_right m n) i)) = x :=
    funext fun i ↦ Fin.append_left' x h i
  rw [policy_after_apply, policy_switch_apply_of_le (Nat.le_add_right m n), hx]
  refine policy_apply_congr _ (Nat.add_sub_cancel_left ..) (fun i ↦ ?_) o
  rw [← Fin.append_right x h]
  refine congrArg (Fin.append x h) (Fin.ext ?_)
  simp only [Fin.val_natAdd, Fin.val_cast]

/-- **A choice among countably many algorithms.** For a measurable index `d` with values in a
countable type, the policies of the algorithm `alg (d x)` depend measurably on `x` and on the
history together, as `Learning.Algorithm.switch` asks. -/
lemma measurable_policy_comp_of_countable {ι 𝓧 : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace 𝓧] (alg : ι → Algorithm 𝓞 𝓐 𝓨) {d : 𝓧 → ι}
    (hd : Measurable d) (n : ℕ) :
    Measurable fun p : 𝓧 × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg (d p.1)).policy n p.2 :=
  have h : Measurable fun p : ι × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg p.1).policy n p.2 :=
    measurable_from_prod_countable_right fun i ↦ ((alg i).policy n).measurable
  h.comp (hd.prodMap measurable_id)

end Learning.Algorithm
