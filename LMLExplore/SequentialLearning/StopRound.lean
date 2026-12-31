/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.StoppedHistory
import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.Process.HittingTime

/-!
# The round at which a stopping rule stops along a finite history

A stopping rule is a set `S` of histories, of any number of rounds. Along a history `h` of `n`
rounds it stops at the first prefix of `h` that belongs to `S`, if there is one. This file defines
the number of rounds of this prefix and the prefix itself, as measurable functions of `h`. Along a
sequence of rounds, they are the stopping time and the stopped history, both cut at the time `n`.

## Main definitions

* `Learning.Hist.stopRound S h`: the round at which `S` stops along the history `h` of `n` rounds,
  and `n` if it does not stop.
* `Learning.Hist.stopped S h`: the prefix of `h` with this number of rounds.

## Main statements

* `Learning.Hist.stopped_mem_iff`, `Learning.Hist.stopped_notMem_iff`: `S` stops along `h`, that is
  `h.stopped S ∈ S`, if and only if some prefix of `h` belongs to `S`, and it does not if and only
  if `h` belongs to `Learning.notStoppedSet S n`.
* `Learning.Hist.stopped_history_mem_iff`: along the first `n` rounds of a sequence, `S` stops if
  and only if its hitting time is at most `n`.
* `Learning.Hist.stopRound_history`, `Learning.Hist.stopped_history`: for the history of the first
  `n` rounds of a sequence, they are `min n τ` and the history stopped at the time `n`, for the
  hitting time `τ` of `S`.
* `Learning.Hist.stopped_congr`: two histories of `n` rounds that agree until the round at which `S`
  stops along the first one have the same stopped prefix.

## Implementation notes

This file is adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/StopRound.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Learning

variable {𝓞 𝓐 𝓨 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {O : ℕ → Ω → 𝓞} {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}
  {S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)} {n : ℕ} {h h' : Hist 𝓞 𝓐 𝓨 n}

namespace Hist

/-- The round at which the stopping rule `S` stops along the history `h` of `n` rounds: the smallest
number of rounds of a prefix of `h` that belongs to `S`, and `n` if there is none. -/
noncomputable def stopRound (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (h : Hist 𝓞 𝓐 𝓨 n) : ℕ :=
  Function.hittingBtwn (fun m ↦ truncHist m ⟨n, h⟩) S 0 n

/-- The defining formula of `Learning.Hist.stopRound`. -/
lemma stopRound_def (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (h : Hist 𝓞 𝓐 𝓨 n) :
    h.stopRound S = Function.hittingBtwn (fun m ↦ truncHist m ⟨n, h⟩) S 0 n :=
  (rfl)

/-- The prefix of the history `h` at which the stopping rule `S` stops, and `h` if there is none. -/
noncomputable def stopped (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (h : Hist 𝓞 𝓐 𝓨 n) :
    Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n :=
  truncHist (h.stopRound S) ⟨n, h⟩

/-- The defining formula of `Learning.Hist.stopped`. -/
lemma stopped_def (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (h : Hist 𝓞 𝓐 𝓨 n) :
    h.stopped S = truncHist (h.stopRound S) ⟨n, h⟩ :=
  (rfl)

lemma stopRound_le (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (h : Hist 𝓞 𝓐 𝓨 n) : h.stopRound S ≤ n := by
  rw [stopRound_def]
  exact Function.hittingBtwn_le _ _ _ _

lemma stopRound_le_of_mem {m : ℕ} (hm : truncHist m ⟨n, h⟩ ∈ S) : h.stopRound S ≤ m := by
  rcases le_total m n with hmn | hmn
  · rw [stopRound_def]
    exact Function.hittingBtwn_le_of_mem' (Nat.zero_le m) hmn hm
  · exact (stopRound_le S h).trans hmn

/-- The stopping rule `S` stops along `h` if and only if some prefix of `h` belongs to `S`. -/
lemma stopped_mem_iff : h.stopped S ∈ S ↔ ∃ m ≤ n, truncHist m ⟨n, h⟩ ∈ S := by
  rw [stopped_def]
  refine ⟨fun hS ↦ ⟨_, stopRound_le S h, hS⟩, fun ⟨m, hm, hS⟩ ↦ ?_⟩
  rw [stopRound_def]
  exact Function.hittingBtwn_mem (f := fun m ↦ truncHist m ⟨n, h⟩) ⟨m, ⟨Nat.zero_le m, hm⟩, hS⟩

/-- The stopping rule `S` does not stop along `h` if and only if `h` belongs to
`notStoppedSet S n`. -/
lemma stopped_notMem_iff : h.stopped S ∉ S ↔ h ∈ notStoppedSet S n := by
  simp only [stopped_mem_iff, mem_notStoppedSet_iff, not_exists, not_and]
  exact forall₂_congr fun m hm ↦ by rw [truncHist_mk_of_le hm]

/-- The stopping rule stops along `h`, or the round `h.stopRound S` is the last one. -/
lemma stopRound_eq_or_stopped_mem (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (h : Hist 𝓞 𝓐 𝓨 n) :
    h.stopRound S = n ∨ h.stopped S ∈ S := by
  refine (stopRound_le S h).eq_or_lt.imp_right fun hlt ↦ ?_
  rw [stopRound_def] at hlt
  rw [stopped_def, stopRound_def]
  exact Function.hittingBtwn_mem_of_hittingBtwn_lt hlt

/-- The stopped prefix of `h` has `h.stopRound S` rounds. -/
@[simp]
lemma fst_stopped (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (h : Hist 𝓞 𝓐 𝓨 n) :
    (h.stopped S).1 = h.stopRound S := by
  rw [stopped_def, fst_truncHist, min_eq_left (stopRound_le S h)]

/-- If the stopping rule does not stop along `h`, the stopped prefix is `h`. -/
lemma stopped_eq_of_notMem (hS : h.stopped S ∉ S) : h.stopped S = ⟨n, h⟩ := by
  rw [stopped_def, (stopRound_eq_or_stopped_mem S h).resolve_right hS]
  exact truncHist_of_le le_rfl

/-! ### Along a sequence of rounds -/

/-- Along the first `n` rounds of a sequence, a stopping rule stops if and only if its hitting time
is at most `n`. -/
lemma stopped_history_mem_iff {ω : Ω} :
    (history O X Y n ω).stopped S ∈ S ↔ Function.hittingAfter (sigmaHistory O X Y · ω) S 0 ≤ n := by
  rw [← not_iff_not, stopped_notMem_iff, history_mem_notStoppedSet_iff, not_le]

/-- Along the first `n` rounds of a sequence, a stopping rule stops at the time `min n τ`, for its
hitting time `τ`. -/
lemma stopRound_history (O : ℕ → Ω → 𝓞) (X : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨)
    (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (n : ℕ) (ω : Ω) :
    ((history O X Y n ω).stopRound S : WithTop ℕ) =
      min (n : WithTop ℕ) (Function.hittingAfter (sigmaHistory O X Y · ω) S 0) := by
  refine le_antisymm (le_min (WithTop.coe_le_coe.2 (stopRound_le _ _)) ?_) ?_
  · by_contra! hlt
    obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast_of_ne_top (ne_top_of_lt hlt)
    have hmem := Function.hittingAfter_mem_of_ne_top (ne_top_of_lt hlt)
    rw [hm, WithTop.untopA_natCast] at hmem
    rw [hm] at hlt
    have hmn : m < (history O X Y n ω).stopRound S := Nat.cast_lt.1 hlt
    refine hmn.not_ge (stopRound_le_of_mem ?_)
    rw [truncHist_mk_history_of_le (hmn.le.trans (stopRound_le _ _))]
    exact hmem
  · rcases stopRound_eq_or_stopped_mem S (history O X Y n ω) with h | h
    · exact (min_le_left _ _).trans_eq (by rw [h])
    · rw [stopped_def, truncHist_mk_history_of_le (stopRound_le _ _)] at h
      exact (min_le_right _ _).trans (Function.hittingAfter_le_of_mem (Nat.zero_le _) h)

/-- Along the first `n` rounds of a sequence, the prefix at which a stopping rule stops is the
stopped history, cut at the time `n`. -/
lemma stopped_history (O : ℕ → Ω → 𝓞) (X : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨)
    (S : Set (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n)) (n : ℕ) (ω : Ω) :
    (history O X Y n ω).stopped S =
      stoppedProcess (sigmaHistory O X Y)
        (fun ω ↦ Function.hittingAfter (sigmaHistory O X Y · ω) S 0) n ω := by
  rw [stopped_def, truncHist_mk_history_of_le (stopRound_le _ _), stoppedProcess]
  rw [← Nat.cast_withTop, ← stopRound_history, WithTop.untopA_natCast]

/-! ### The rounds after the stop play no role -/

/-- If the history `h'` agrees with `h` until the round at which `S` stops along `h`, then `S` stops
along `h'` at the same prefix. -/
lemma stopped_congr (heq : truncHist (h.stopRound S) ⟨n, h'⟩ = h.stopped S) :
    h'.stopped S = h.stopped S := by
  by_cases hS : h.stopped S ∈ S
  swap
  · -- the rule does not stop along `h`, so the two histories agree on the `n` rounds
    rw [(stopRound_eq_or_stopped_mem S h).resolve_right hS, stopped_eq_of_notMem hS,
      truncHist_of_le (le_refl n)] at heq
    rw [eq_of_heq (Sigma.mk.inj heq).2]
  suffices h'.stopRound S = h.stopRound S by rw [stopped_def, this, heq]
  refine le_antisymm (stopRound_le_of_mem (heq ▸ hS)) ?_
  rcases stopRound_eq_or_stopped_mem S h' with h1 | h1
  · exact (stopRound_le S h).trans_eq h1.symm
  · by_contra! hlt
    -- the prefix of `h'` at which the rule stops is a prefix of `h`
    have htrunc (x : Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) : truncHist (h'.stopRound S)
        (truncHist (h.stopRound S) x) = truncHist (h'.stopRound S) x := by
      rw [truncHist_truncHist, min_eq_left hlt.le]
    refine hlt.not_ge (stopRound_le_of_mem ?_)
    rw [← htrunc, ← stopped_def, ← heq, htrunc]
    exact h1

/-! ### Measurability -/

@[fun_prop]
lemma measurable_stopRound (hS : MeasurableSet S) :
    Measurable (stopRound S : Hist 𝓞 𝓐 𝓨 n → ℕ) :=
  measurable_hittingBtwn (fun m ↦ measurable_truncHist_mk n m) hS

@[fun_prop]
lemma measurable_stopped (hS : MeasurableSet S) :
    Measurable (stopped S : Hist 𝓞 𝓐 𝓨 n → Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) := by
  have h : Measurable fun p : ℕ × Hist 𝓞 𝓐 𝓨 n ↦ truncHist p.1 ⟨n, p.2⟩ :=
    measurable_from_prod_countable_right fun m ↦ measurable_truncHist_mk n m
  exact h.comp ((measurable_stopRound hS).prodMk measurable_id)

end Hist

end Learning
