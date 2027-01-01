/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.OffsetBlockBet
public import LMLExplore.EValues.EDetector.AverageRunLength

import LMLExplore.EValues.EDetector.BlockRestart
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.Process.LevelCrossing
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# The alarm of one block bet

Let `G` be a bet on `m ≥ 1` observations, a function with values in `[0, ∞]`. Restart the product of
`G` over the consecutive blocks of `m` observations after every time `j`, and sum these products
over the times `j` before the present: this is the Shiryaev–Roberts process of the restarted
products `ProbabilityTheory.restartBlockProd m G j`. The alarm
`ProbabilityTheory.blockBetAlarm m G b` is raised when it reaches the level `b`.

If `G` is an e-variable for the `m`-sample null, the alarm is optional-horizon ARL-valid at the
scale `b`. Every time starts a sequence of blocks, so a change is always at the start of a block,
and the delay is at most `m` times the number of blocks after the change over which the product of
`G` reaches `b`, whatever the observations before the change are. By Wald's bound, the robust Lorden
delay under `Q` is then at most `m (log b + C) / a`, if `log G` is at most `C` and has mean at least
`a > 0` under `Q ^ m`. The delay bound does not use that `G` is an e-variable, and the validity
does not use `Q`.

## Main definitions

* `ProbabilityTheory.blockBetAlarm m G b`: the first time from `1` on at which the Shiryaev–Roberts
  process of the restarted products of `G` reaches `b`.

## Main statements

* `ProbabilityTheory.isOptionallyARLValid_blockBetAlarm`: the alarm is optional-horizon ARL-valid
  at the scale `b` if `G` is an e-variable for the `m`-sample null, `m ≠ 0`.
* `ProbabilityTheory.isAlarm_blockBetAlarm_prod`: for bets `E h` that are jointly measurable in a
  parameter `h` and in the observations, the alarm of the bet `E h` is an alarm that reads the
  auxiliary variable `h`, known at the start.
* `ProbabilityTheory.toENNReal_blockBetAlarm_appendSeq_sub_le`: the delay after any past, pathwise,
  for `m ≠ 0`.
* `ProbabilityTheory.lordenDelay_blockBetAlarm_le`: for `m ≠ 0`, `b ≥ 1` and a measurable `G` whose
  logarithm, truncated at a level `C`, has mean at least `a > 0` under `Q ^ m`, the robust Lorden
  delay under the probability measure `Q` is at most `m (log b + C) / a`.

## Implementation notes

`ProbabilityTheory.blockRestartDetector` is the mixture of these Shiryaev–Roberts processes for
countably many bets, and `ProbabilityTheory.blockShiryaevRoberts` only restarts at the ends of the
blocks of one sequence: a change inside a block then costs up to `m` more observations.

The alarm is adapted from `EValuesResearch/Results/DetectionDelay/GuessedAlarm.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the products only restart at the ends of
the blocks of one sequence, and where the bets are bounded above.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory Set
open TauCeti.Probability (shift)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {Q : Measure 𝓧} {m : ℕ}
  {G : (Fin m → 𝓧) → ℝ≥0∞} {b b' : ℝ≥0∞}

/-- **The alarm of a block bet** `G` on `m` observations, at the level `b`: the first time from `1`
on at which the Shiryaev–Roberts process `n ↦ ∑ j < n, restartBlockProd m G j n` of the products of
`G` over the blocks of `m` observations restarted after every time `j` is at least `b`. -/
noncomputable def blockBetAlarm (m : ℕ) (G : (Fin m → 𝓧) → ℝ≥0∞) (b : ℝ≥0∞) (ω : ℕ → 𝓧) :
    WithTop ℕ :=
  Function.hittingAfter (shiryaevRoberts (restartBlockProd m G) · ω) (Ici b) 1

/-- The alarm of a block bet is the first time from `1` on at which the Shiryaev–Roberts process of
the restarted products reaches the level. -/
lemma blockBetAlarm_apply (m : ℕ) (G : (Fin m → 𝓧) → ℝ≥0∞) (b : ℝ≥0∞) (ω : ℕ → 𝓧) :
    blockBetAlarm m G b ω =
      Function.hittingAfter (shiryaevRoberts (restartBlockProd m G) · ω) (Ici b) 1 :=
  (rfl)

/-- The alarm of a block bet is monotone in its level. -/
@[gcongr]
lemma blockBetAlarm_mono (hb : b ≤ b') : blockBetAlarm m G b ≤ blockBetAlarm m G b' := fun ω ↦ by
  rw [blockBetAlarm_apply, blockBetAlarm_apply]
  exact Function.hittingAfter_set_antitone _ _ (Ici_subset_Ici.2 hb)

/-- **The alarm of a block bet is valid.** For a bet `G` on `m ≠ 0` observations that is an
e-variable for the `m`-sample null of `S₁`, the alarm at the level `b` is optional-horizon ARL-valid
at the scale `b` for i.i.d. observations. -/
theorem isOptionallyARLValid_blockBetAlarm (hm : m ≠ 0) (hG : IsEVar G (sampleNull S₁ m))
    (b : ℝ≥0∞) : IsOptionallyARLValid (blockBetAlarm m G b) Filtration.piLT (iidNull S₁) b := by
  simpa only [← blockBetAlarm_apply] using (isEDetector_shiryaevRoberts fun j ↦
    isEProcessFrom_restartBlockProd hm hG j).isOptionallyARLValid_hittingAfter b

/-- **The alarm of a bet that depends on a parameter.** If the bets `E h` on `m` observations are
jointly measurable in the parameter `h` and in the observations, the alarm of the bet `E h` is an
alarm that reads `h` as an auxiliary variable known at the start. -/
theorem isAlarm_blockBetAlarm_prod {𝓗 : Type*} {m𝓗 : MeasurableSpace 𝓗}
    {E : 𝓗 → (Fin m → 𝓧) → ℝ≥0∞} (hE : Measurable (Function.uncurry E)) (b : ℝ≥0∞) :
    IsAlarm (fun p : 𝓗 × (ℕ → 𝓧) ↦ blockBetAlarm m (E p.1) b p.2)
      ((⊤ : Filtration ℕ m𝓗).prod Filtration.piLT) := by
  classical
  have h (j : ℕ) : Adapted ((⊤ : Filtration ℕ m𝓗).prod (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)))
      fun n p ↦ restartBlockProd m (E p.1) j n p.2 := fun n ↦ by
    rw [Filtration.prod_apply, Filtration.top_apply]
    by_cases hn : ∃ k, j + k * m = n
    · -- at a block end, a product over blocks of the first `n` observations
      have h_eq : (fun p : 𝓗 × (ℕ → 𝓧) ↦ restartBlockProd m (E p.1) j n p.2) =
          fun p ↦ ∏ i ∈ Finset.range hn.choose, E p.1 (seqBlock m i ((shift 𝓧)^[j] p.2)) := by
        ext p
        rw [restartBlockProd_def, Function.extend_def, dite_eq_left hn, seqBlockProd_def]
      simp only [h_eq]
      refine Finset.measurable_prod _ fun i hi ↦ hE.comp (measurable_fst.prodMk ?_)
      refine ((measurable_piLT_seqBlock m i).comp
        (measurable_piLT_shift_iterate ?_)).comp measurable_snd
      calc j + (i + 1) * m
      _ ≤ j + hn.choose * m := by
        gcongr
        exact Finset.mem_range.1 hi
      _ = n := hn.choose_spec
    · simp only [restartBlockProd_eq_zero _ hn, Pi.zero_apply]
      exact measurable_const
  simpa only [blockBetAlarm_apply, shiryaevRoberts_apply] using
    isAlarm_hittingAfter (adapted_shiryaevRoberts h) (measurableSet_Ici (a := b))

/-- **The delay of the alarm of a block bet, pathwise.** After any `k` observations `x`, the alarm
of a bet `G` on `m ≠ 0` observations at the level `b` is raised at most `m * N` observations later,
where `N ≥ 1` is the first number of blocks of the next observations `y` over which the product of
`G` is at least `b`. -/
theorem toENNReal_blockBetAlarm_appendSeq_sub_le (hm : m ≠ 0) (G : (Fin m → 𝓧) → ℝ≥0∞)
    (b : ℝ≥0∞) {k : ℕ} (x : Fin k → 𝓧) (y : ℕ → 𝓧) :
    ENat.toENNReal (blockBetAlarm m G b (appendSeq x y)) - k ≤
      m * ENat.toENNReal (Function.hittingAfter (seqBlockProd m G · y) (Ici b) 1) := by
  rw [← ENat.toENNReal_withTop_natCast k, ← ENat.toENNReal_withTop_sub]
  refine Function.toENNReal_le_mul_toENNReal_hittingAfter hm fun q hq hqb ↦ tsub_le_iff_left.2 ?_
  have hqm : 1 ≤ k + q * m := le_add_left (Nat.mul_pos hq (Nat.pos_of_ne_zero hm))
  -- the `q` blocks after the observations `x` are the first `q` blocks of `y`
  have hb : b ≤ shiryaevRoberts (restartBlockProd m G) (k + q * m) (appendSeq x y) := by
    have h := seqBlockProd_le_shiryaevRoberts_restartBlockProd hm G k
      (Nat.one_le_iff_ne_zero.1 hq) (appendSeq x y)
    rw [shift_iterate_appendSeq] at h
    exact (mem_Ici.1 hqb).trans h
  rw [blockBetAlarm_apply]
  exact (Function.hittingAfter_le_of_mem hqm (mem_Ici.2 hb)).trans_eq (Nat.cast_add _ _)

/-- **The delay of the alarm of a block bet.** Let `G` be a measurable bet on `m ≠ 0` observations
whose logarithm, truncated at a level `C`, has mean at least `a > 0` under `Q ^ m`, for a
probability measure `Q`. Then the alarm at the level `b ≥ 1` has a robust Lorden delay at most
`m (log b + C) / a` under `Q`, for any set of laws before the change. For a bet at most `exp C`, the
truncated logarithm is the logarithm. -/
theorem lordenDelay_blockBetAlarm_le (hm : m ≠ 0) (hG : Measurable G) (S₁ : Set (Measure 𝓧))
    [IsProbabilityMeasure Q] {a C : ℝ} (ha : 0 < a)
    (haG : (a : EReal) ≤ ∫ᵉ x, min (ENNReal.log (G x)) C ∂Measure.pi fun _ : Fin m ↦ Q) {b : ℝ}
    (hb : 1 ≤ b) :
    lordenDelay (blockBetAlarm m G (ENNReal.ofReal b)) S₁ Q ≤
      ENNReal.ofReal (m * (Real.log b + C) / a) := by
  refine (lordenDelay_le_lintegral fun k x y ↦
    toENNReal_blockBetAlarm_appendSeq_sub_le hm G _ x y).trans ?_
  simp only [seqBlockProd_def]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m), mul_div_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  gcongr
  -- Wald's bound for the values of `G` on the blocks, which are i.i.d.
  refine ((iIndepFun_seqBlock (fun _ ↦ Q) m).comp (fun _ ↦ G)
    fun _ ↦ hG).lintegral_hittingAfter_prod_le_of_le_eintegral_min
      (fun k ↦ hG.comp (measurable_seqBlock m k)) ha (fun k ↦ haG.trans_eq ?_) hb
  exact ((measurePreserving_seqBlock (fun _ ↦ Q) m k).hasLaw.eintegral_comp
    (hG.ennreal_log.min measurable_const).aemeasurable).symm

end ProbabilityTheory
