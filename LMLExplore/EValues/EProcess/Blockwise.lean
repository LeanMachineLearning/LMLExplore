/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Process.Stopping
public import TauCeti.Probability.Process.Filtration.Comp

/-!
# Blockwise e-processes

A gambler who bets on blocks of observations, rather than on each observation, revises the wealth
only at the ends `t 0 < t 1 < ⋯` of the blocks, for a strictly increasing `t : ℕ → ℕ`. The wealth
is then a *blockwise e-process* [RR26, Definitions 2.3–2.5]: an e-process `E` for the reduced
filtration `ℱ.comp ht.monotone`, whose time `k` is the time `t k` of `ℱ` (Tau Ceti's
`MeasureTheory.Filtration.comp`). Its validity is asked only at the stopping times that take
values among the block ends.

A blockwise e-process is **lifted** to an e-process for `ℱ` by setting it to `0` off the block ends
[RR26, Definition 2.3]: the lifted process `Function.extend t E 0` is `E k` at the time `t k` and
`0` at every other time. A stopping time `τ` of `ℱ` is dominated, in value, by the first block end
after it, a stopping time of the reduced filtration, so the lifted process is an e-process. In
general the value cannot be held between the ends of the blocks instead of being set to `0`: a
gambler who sees the first observations of a block could then stop exactly when they make the bet
on that block look unfavourable.

Conversely, an e-process `E` for `ℱ` **sampled** along a monotone time map `t`, `k ↦ E (t k)`, is an
e-process for the sampled filtration: a stopping time of the sampled filtration is read on the
clock of `ℱ` (`MeasureTheory.IsStoppingTime.map`). Sampling undoes lifting: the lift of
`E`, sampled at the block ends, is `E` again. So a process is a blockwise e-process exactly when
its lift is an e-process.

## Main statements

* `ProbabilityTheory.IsEProcess.comp`: an e-process sampled along a monotone time map is an
  e-process for the sampled filtration.
* `ProbabilityTheory.IsEProcess.extend`: the lift of a blockwise e-process, `0` off the block ends,
  is an e-process [RR26, Definition 2.3].
* `ProbabilityTheory.isEProcess_extend_iff`: a process is a blockwise e-process exactly when its
  lift is an e-process.

## References

* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1,
  Definitions 2.3–2.5.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {t : ℕ → ℕ} {E : ℕ → Ω → ℝ≥0∞}

/-- **Sampling an e-process.** For a monotone time map `t`, an e-process `E` for `ℱ`, read at the
times `t k`, is an e-process for the sampled filtration `ℱ.comp ht`, whose time `k` is `ℱ (t k)`.
-/
theorem IsEProcess.comp (hE : IsEProcess E ℱ S) (ht : Monotone t) :
    IsEProcess (fun k ↦ E (t k)) (ℱ.comp ht) S where
  adapted := hE.adapted.comp ht
  isEVar_stoppedValue_of_le κ hκ N hκN := by
    have hκ_top (ω : Ω) : κ ω ≠ ⊤ := WithTop.ne_top_of_le_natCast (hκN ω)
    -- the value at `κ` is the value of `E` at the time `κ` read on the clock of `ℱ`
    have h_eq : stoppedValue (fun k ↦ E (t k)) κ = stoppedValue E fun ω ↦ (κ ω).map t :=
      funext fun ω ↦ stoppedValue_comp_of_ne_top (hκ_top ω)
    rw [h_eq]
    refine hE.isEVar_stoppedValue_of_le (hκ.map ht) (N := t N) fun ω ↦ ?_
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hκ_top ω)
    have hkN : k ≤ N := by
      have := hκN ω
      rwa [← hk, Nat.cast_withTop, WithTop.coe_le_coe] at this
    rw [← hk, WithTop.map_coe, Nat.cast_withTop, WithTop.coe_le_coe]
    exact ht hkN

/-- **Lifting a blockwise e-process** [RR26, Definition 2.3]. For a strictly increasing sequence
`t` of block ends and an e-process `E` for the reduced filtration `ℱ.comp ht.monotone`, whose time
`k` is `ℱ (t k)`, the lifted process `Function.extend t E 0`, equal to `E k` at the time `t k` and
to `0` at every other time, is an e-process for `ℱ`. Its value at a bounded stopping time `τ` of `ℱ`
is at most the value of `E` at the index of the first block end after `τ`, a stopping time of the
reduced filtration. -/
theorem IsEProcess.extend (ht : StrictMono t) (hE : IsEProcess E (ℱ.comp ht.monotone) S) :
    IsEProcess (Function.extend t E 0) ℱ S := by
  refine .of_lintegral_le_one (hE.adapted.extend ht) fun τ hτ N hτN P hP ↦ ?_
  -- the index `κ ≤ τ ≤ N` of the first block end after `τ`
  obtain ⟨κ, hκ, hκτ, hle⟩ := hτ.exists_isStoppingTime_comp_stoppedValue_extend_le ht
    fun ω ↦ WithTop.ne_top_of_le_natCast (hτN ω)
  exact (lintegral_mono (hle E)).trans
    ((hE.isEVar_stoppedValue_of_le hκ fun ω ↦
      ((hκτ ω).trans tsub_le_self).trans (hτN ω)).lintegral_le_one hP)

/-- **Blockwise e-processes are lifted e-processes.** For a strictly increasing sequence `t` of
block ends, a process `E` is an e-process for the reduced filtration `ℱ.comp ht.monotone` exactly
when its lift `Function.extend t E 0`, equal to `E k` at the time `t k` and to `0` at every other
time, is an e-process for `ℱ`. -/
theorem isEProcess_extend_iff (ht : StrictMono t) :
    IsEProcess (Function.extend t E 0) ℱ S ↔ IsEProcess E (ℱ.comp ht.monotone) S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.extend ht⟩
  convert h.comp ht.monotone with k
  exact (ht.injective.extend_apply E 0 k).symm

end ProbabilityTheory
