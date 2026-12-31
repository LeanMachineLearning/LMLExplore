/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.Probability.Process.Stopping
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Independence.Basic
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
public import TauCeti.Probability.Process.Filtration.Comp
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.Process.LevelCrossing

/-!
# E-detectors along blocks of observations

A statistician who bets on blocks of observations, rather than on each observation, knows the result
of a bet only at the end of its block. Let `t 0 < t 1 < ⋯` be the ends of the blocks, for a strictly
increasing `t : ℕ → ℕ`: the block `k` consists of the observations from the time `t k` to the time
`t (k + 1)`, and the first block starts at the time `t 0`. An e-detector `M` along the blocks is an
e-detector for the reduced filtration `ℱ.comp ht.monotone`, whose time `k` is `ℱ (t k)`. Its
validity is asked only at the stopping times with values among the ends of the blocks.

As for e-processes (`ProbabilityTheory.IsEProcess.extend`), `M` is **lifted** to `ℱ` by setting it
to `0` off the ends of the blocks: the lifted process `Function.extend t M 0` is `M k` at the time
`t k` and `0` at every other time. It is an e-detector for `ℱ`, and it gains nothing before the
time `t 0`: its expectation at a stopping time `τ` is at most `𝔼 (τ - t 0)⁺`. The alarm at a level
`c ≠ 0`, the first time from `1` on at which the lift is at least `c`, is therefore optional-horizon
valid at the scale `t 0 + c`, and its average run length is at least `t 0 + c`.

The main case is the **Shiryaev–Roberts statistic along blocks**, `R k = ∑ j < k, ∏ i ∈ [j, k), F i`
for a bet `F k` settled at the end `t (k + 1)` of the block `k`, with the recursion
`R (k + 1) = (R k + 1) * F k` (`ProbabilityTheory.shiryaevRoberts_prod_Ico_succ`). At the end of a
block, it is at least the product of the bets on the last blocks, whatever the previous bets are. If
the bets from the block `j` on are independent and their logarithms, truncated at `C`, have means at
least `a > 0`, then the level `b ≥ 1` is reached after at most `(log b + C) / a` more blocks in
expectation. This is the tool for the detection delays of [EVR26, Note 61].

The null is an arbitrary set of measures. With the restrictions `P.restrict A` of laws `P` to an
event `A` known at the time `t 0`, the statements hold for bets that depend on the data before `t 0`
and that are valid on `A` only.

## Main definitions

* `ProbabilityTheory.blockShiryaevRoberts t F`: the Shiryaev–Roberts statistic along the blocks with
  ends `t k`, for the factors `F k`.

## Main statements

* `ProbabilityTheory.IsEDetector.extend`: the lift of an e-detector along blocks is an e-detector.
* `ProbabilityTheory.IsEDetector.lintegral_stoppedValue_extend_le`: its expectation at a finite
  stopping time `τ` is at most `𝔼 (τ - t 0)⁺`.
* `ProbabilityTheory.IsEDetector.mul_measure_hittingAfter_extend_le_lintegral_sub`: the first time
  `T` at which the lift reaches a level `c` satisfies `c * P {T ≤ σ, T < ⊤} ≤ 𝔼 (σ - t 0)⁺` at every
  stopping time `σ` of `ℱ`.
* `ProbabilityTheory.IsEDetector.isOptionallyARLValid_hittingAfter_extend`: for `c ≠ 0`, this alarm
  is optional-horizon valid at the scale `t 0 + c`.
* `ProbabilityTheory.isEDetector_blockShiryaevRoberts`,
  `ProbabilityTheory.isOptionallyARLValid_hittingAfter_blockShiryaevRoberts`: for conditional
  e-variables `F k`, the Shiryaev–Roberts statistic along blocks is an e-detector, and its alarm at
  a level `c ≠ 0` is optional-horizon valid at the scale `t 0 + c`.
* `ProbabilityTheory.prod_Ico_le_blockShiryaevRoberts`: at the end of a block, the statistic is at
  least the product of the factors of the last blocks.
* `ProbabilityTheory.lintegral_hittingAfter_blockShiryaevRoberts_sub_le`: for independent factors
  from the block `j` on, with truncated logarithms of means at least `a > 0`, and blocks of at most
  `m` observations after `t j`, the alarm at a level `b ≥ 1` is raised at most
  `m * (log b + C) / a` observations after `t j` in expectation.

## Implementation notes

The value of `M` cannot be held between the ends of the blocks instead of being set to `0`. A
statistician who sees the first observations of a block could stop exactly when they make the bet
on this block look unfavourable. For blocks of two observations, and bets equal to `2` or `0` with
probability `1 / 2` that are known after the first observation, stopping at the first bet equal to
`0` gives the held Shiryaev–Roberts statistic an infinite expectation at a time of finite
expectation. The threshold rules of the held process and of the lift are the same.

The statements are adapted from
`EValuesResearch/ForLMLExplore/EValues/EDetector/BlockShiryaevRoberts.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where they are for one measure and an event of
the time `t 0`, and for a statistic defined by its recursion.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, on the constant of the detection delay for a composite pre-change class.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {P : Measure Ω} {t : ℕ → ℕ} {M F : ℕ → Ω → ℝ≥0∞} {c : ℝ≥0∞}

/-! ### Lifting an e-detector from the ends of the blocks -/

namespace IsEDetector

/-- **The lift of an e-detector gains nothing before the first block.** For a strictly increasing
sequence `t` of block ends and an e-detector `M` for the reduced filtration `ℱ.comp ht.monotone`,
whose time `k` is `ℱ (t k)`, the lifted process `Function.extend t M 0`, equal to `M k` at the time
`t k` and to `0` at every other time, has expectation at most `𝔼 (τ - t 0)⁺` at every stopping time
`τ` of `ℱ` that is finite everywhere. -/
theorem lintegral_stoppedValue_extend_le (ht : StrictMono t)
    (hM : IsEDetector M (ℱ.comp ht.monotone) S) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ ω, τ ω ≠ ⊤) (hP : P ∈ S) :
    ∫⁻ ω, stoppedValue (Function.extend t M 0) τ ω ∂P ≤
      ∫⁻ ω, (ENat.toENNReal (τ ω) - t 0) ∂P := by
  -- the index `κ ≤ τ - t 0` of the first block end after `τ`
  obtain ⟨κ, hκ, hκτ, hle⟩ := hτ.exists_isStoppingTime_comp_stoppedValue_extend_le ht hτ_top
  refine (lintegral_mono (hle M)).trans ((hM.lintegral_le κ hκ (fun ω ↦
    ne_top_of_le_ne_top (hτ_top ω) ((hκτ ω).trans tsub_le_self)) P hP).trans
      (lintegral_mono fun ω ↦ ?_))
  simpa using ENat.toENNReal_le.2 (hκτ ω)

/-- **Lifting an e-detector along blocks.** For a strictly increasing sequence `t` of block ends and
an e-detector `M` for the reduced filtration `ℱ.comp ht.monotone`, whose time `k` is `ℱ (t k)`, the
lifted process `Function.extend t M 0`, equal to `M k` at the time `t k` and to `0` at every other
time, is an e-detector for `ℱ`. -/
theorem extend (ht : StrictMono t) (hM : IsEDetector M (ℱ.comp ht.monotone) S) :
    IsEDetector (Function.extend t M 0) ℱ S :=
  ⟨hM.adapted.extend ht, fun _ hτ hτ_top _ hP ↦
    (hM.lintegral_stoppedValue_extend_le ht hτ hτ_top hP).trans
      (lintegral_mono fun _ ↦ tsub_le_self)⟩

/-- **The optional-horizon inequality along blocks.** Let `M` be an e-detector for the reduced
filtration of a strictly increasing sequence `t` of block ends, and let `T` be the first time from
time `n` on at which its lift `Function.extend t M 0` reaches a level `c`. At every stopping time
`σ` of `ℱ`, whether or not its values are ends of blocks, `c * P {T ≤ σ, T < ⊤} ≤ 𝔼 (σ - t 0)⁺`
under every member `P` of the null. -/
theorem mul_measure_hittingAfter_extend_le_lintegral_sub (ht : StrictMono t)
    (hM : IsEDetector M (ℱ.comp ht.monotone) S) (hP : P ∈ S) (c : ℝ≥0∞) (n : ℕ)
    {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) :
    c * P {ω | Function.hittingAfter (Function.extend t M 0 · ω) (Ici c) n ≤ σ ω ∧
        Function.hittingAfter (Function.extend t M 0 · ω) (Ici c) n < ⊤} ≤
      ∫⁻ ω, (ENat.toENNReal (σ ω) - t 0) ∂P :=
  mul_measure_hittingAfter_le_of_forall_isStoppingTime (hM.adapted.extend ht) hσ
    (fun _ hτ ⟨_, hτN⟩ hτσ ↦ (hM.lintegral_stoppedValue_extend_le ht hτ
      (fun ω ↦ WithTop.ne_top_of_le_natCast (hτN ω)) hP).trans
        (lintegral_mono fun ω ↦ tsub_le_tsub_right (ENat.toENNReal_le.2 (hτσ ω)) _)) c n

/-- **The alarm of an e-detector along blocks is valid at the scale `t 0 + c`.** Let `M` be an
e-detector for the reduced filtration of a strictly increasing sequence `t` of block ends, and
`c ≠ 0`. The first time from time `1` on at which its lift `Function.extend t M 0` reaches `c` is
optional-horizon ARL-valid for `ℱ` at the scale `t 0 + c`. -/
theorem isOptionallyARLValid_hittingAfter_extend (ht : StrictMono t)
    (hM : IsEDetector M (ℱ.comp ht.monotone) S) (hc : c ≠ 0) :
    IsOptionallyARLValid (fun ω ↦ Function.hittingAfter (Function.extend t M 0 · ω) (Ici c) 1) ℱ S
      (t 0 + c) := by
  have hT := isAlarm_hittingAfter (hM.adapted.extend ht) (measurableSet_Ici (a := c))
  refine ⟨hT, fun σ hσ P hP ↦ ?_⟩
  set T := fun ω ↦ Function.hittingAfter (Function.extend t M 0 · ω) (Ici c) 1
  set A := {ω | T ω ≤ σ ω ∧ T ω < ⊤}
  have hA : MeasurableSet A := hT.isStoppingTime.measurableSet_le_and_lt_top hσ
  -- a finite alarm is at the end of a block, so it is not before `t 0`
  have hAσ (ω : Ω) (hω : ω ∈ A) : (t 0 : ℝ≥0∞) ≤ ENat.toENNReal (σ ω) := by
    have hTω : c ≤ Function.extend t M 0 (T ω).untopA ω :=
      Function.hittingAfter_mem_of_ne_top hω.2.ne
    obtain ⟨k, hk⟩ : ∃ k, t k = (T ω).untopA := by
      by_contra h
      rw [Function.extend_apply' _ _ _ h] at hTω
      exact hc (nonpos_iff_eq_zero.1 hTω)
    rw [← ENat.toENNReal_withTop_natCast]
    refine ENat.toENNReal_le.2 (le_trans ?_ hω.1)
    rw [← WithTop.natCast_untopA hω.2.ne, ← hk]
    exact Nat.cast_le.2 (ht.monotone k.zero_le)
  calc (t 0 + c) * P A
  _ = ∫⁻ ω, A.indicator (fun _ ↦ (t 0 : ℝ≥0∞)) ω ∂P + c * P A := by
    rw [add_mul, lintegral_indicator_const hA]
  _ ≤ ∫⁻ ω, A.indicator (fun _ ↦ (t 0 : ℝ≥0∞)) ω ∂P +
      ∫⁻ ω, (ENat.toENNReal (σ ω) - t 0) ∂P := by
    gcongr
    exact hM.mul_measure_hittingAfter_extend_le_lintegral_sub ht hP c 1 hσ
  _ = ∫⁻ ω, (A.indicator (fun _ ↦ (t 0 : ℝ≥0∞)) ω + (ENat.toENNReal (σ ω) - t 0)) ∂P :=
    (lintegral_add_left (measurable_const.indicator hA) _).symm
  _ ≤ ∫⁻ ω, ENat.toENNReal (σ ω) ∂P := by
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, add_tsub_cancel_of_le (hAσ ω hω)]
    · rw [indicator_of_notMem hω, zero_add]
      exact tsub_le_self

end IsEDetector

/-! ### The Shiryaev–Roberts statistic along blocks -/

/-- **The Shiryaev–Roberts statistic along blocks of observations**, for a sequence `t` of block
ends and factors `F k`, where `F k` is known at the end `t (k + 1)` of the block `k`. For an
injective `t`, its value at the time `t k` is the Shiryaev–Roberts process
`∑ j < k, ∏ i ∈ [j, k), F i` of the products of the factors, and it is `0` at the times that are not
ends of blocks. -/
noncomputable def blockShiryaevRoberts (t : ℕ → ℕ) (F : ℕ → Ω → ℝ≥0∞) : ℕ → Ω → ℝ≥0∞ :=
  Function.extend t (shiryaevRoberts fun j k ω ↦ ∏ i ∈ Finset.Ico j k, F i ω) 0

/-- The statistic along blocks is the lift of the Shiryaev–Roberts process of the products of the
factors. -/
lemma blockShiryaevRoberts_def (t : ℕ → ℕ) (F : ℕ → Ω → ℝ≥0∞) :
    blockShiryaevRoberts t F =
      Function.extend t (shiryaevRoberts fun j k ω ↦ ∏ i ∈ Finset.Ico j k, F i ω) 0 :=
  (rfl)

/-- At the end `t k` of a block, the statistic is the value at `k` of the Shiryaev–Roberts process
of the products of the factors. -/
lemma blockShiryaevRoberts_apply_blockEnd (ht : t.Injective) (F : ℕ → Ω → ℝ≥0∞) (k : ℕ) (ω : Ω) :
    blockShiryaevRoberts t F (t k) ω =
      shiryaevRoberts (fun j k ω ↦ ∏ i ∈ Finset.Ico j k, F i ω) k ω := by
  rw [blockShiryaevRoberts_def, ht.extend_apply]

/-- The statistic is `0` at the times that are not ends of blocks. -/
lemma blockShiryaevRoberts_of_notMem_range (F : ℕ → Ω → ℝ≥0∞) {n : ℕ} (hn : n ∉ range t) :
    blockShiryaevRoberts t F n = 0 := by
  rw [blockShiryaevRoberts_def, Function.extend_apply' _ _ _ hn, Pi.zero_apply]

/-- The statistic is `0` at the start `t 0` of the first block. -/
@[simp]
lemma blockShiryaevRoberts_blockEnd_zero (ht : t.Injective) (F : ℕ → Ω → ℝ≥0∞) :
    blockShiryaevRoberts t F (t 0) = 0 := by
  ext ω
  simp [blockShiryaevRoberts_apply_blockEnd ht]

/-- **The recursion of the statistic from one block end to the next**:
`R (t (k + 1)) = (R (t k) + 1) * F k`. -/
lemma blockShiryaevRoberts_apply_blockEnd_succ (ht : t.Injective) (F : ℕ → Ω → ℝ≥0∞) (k : ℕ)
    (ω : Ω) :
    blockShiryaevRoberts t F (t (k + 1)) ω = (blockShiryaevRoberts t F (t k) ω + 1) * F k ω := by
  simp only [blockShiryaevRoberts_apply_blockEnd ht, shiryaevRoberts_prod_Ico_succ]

/-- The Shiryaev–Roberts process of the products of the factors of the blocks is an e-detector for
the reduced filtration, whose time `k` is `ℱ (t k)`. -/
private lemma isEDetector_comp_shiryaevRoberts_prod_Ico (ht : StrictMono t)
    (hF_meas : ∀ k, Measurable[ℱ (t (k + 1))] (F k)) (hF : ∀ k, IsCondEVar (F k) (ℱ (t k)) S) :
    IsEDetector (shiryaevRoberts fun j k ω ↦ ∏ i ∈ Finset.Ico j k, F i ω)
      (ℱ.comp ht.monotone) S :=
  isEDetector_shiryaevRoberts_prod_Ico
    (fun k ↦ (ℱ.measurable_comp_iff ht.monotone _).2 (hF_meas k))
    fun k ↦ by simpa only [Filtration.comp_apply] using hF k

/-- **The Shiryaev–Roberts e-detector along blocks.** For a strictly increasing sequence `t` of
block ends and factors `F k` that are `ℱ (t (k + 1))`-measurable conditional e-variables given
`ℱ (t k)`, the Shiryaev–Roberts statistic along blocks is an e-detector for `ℱ`. -/
theorem isEDetector_blockShiryaevRoberts (ht : StrictMono t)
    (hF_meas : ∀ k, Measurable[ℱ (t (k + 1))] (F k)) (hF : ∀ k, IsCondEVar (F k) (ℱ (t k)) S) :
    IsEDetector (blockShiryaevRoberts t F) ℱ S := by
  rw [blockShiryaevRoberts_def]
  exact (isEDetector_comp_shiryaevRoberts_prod_Ico ht hF_meas hF).extend ht

/-- **The Shiryaev–Roberts alarm along blocks is valid** [EVR26, Note 61]. Let `t` be a strictly
increasing sequence of block ends, `F k` an `ℱ (t (k + 1))`-measurable conditional e-variable given
`ℱ (t k)`, and `c ≠ 0`. The first time from time `1` on at which the Shiryaev–Roberts statistic
along blocks reaches `c` is optional-horizon ARL-valid for `ℱ` at the scale `t 0 + c`. -/
theorem isOptionallyARLValid_hittingAfter_blockShiryaevRoberts (ht : StrictMono t)
    (hF_meas : ∀ k, Measurable[ℱ (t (k + 1))] (F k)) (hF : ∀ k, IsCondEVar (F k) (ℱ (t k)) S)
    (hc : c ≠ 0) :
    IsOptionallyARLValid (fun ω ↦ Function.hittingAfter (blockShiryaevRoberts t F · ω) (Ici c) 1) ℱ
      S (t 0 + c) := by
  rw [blockShiryaevRoberts_def]
  exact (isEDetector_comp_shiryaevRoberts_prod_Ico ht hF_meas
    hF).isOptionallyARLValid_hittingAfter_extend ht hc

/-- **The statistic dominates the products of the factors of the last blocks.** For `j < k`, at the
end `t k` of a block, the statistic is at least the product of the factors of the blocks
`i ∈ [j, k)`, whatever the factors of the blocks before `j` are. -/
lemma prod_Ico_le_blockShiryaevRoberts (ht : t.Injective) (F : ℕ → Ω → ℝ≥0∞) {j k : ℕ}
    (hjk : j < k) (ω : Ω) : ∏ i ∈ Finset.Ico j k, F i ω ≤ blockShiryaevRoberts t F (t k) ω := by
  rw [blockShiryaevRoberts_apply_blockEnd ht, shiryaevRoberts_apply]
  exact Finset.single_le_sum (f := fun j ↦ ∏ i ∈ Finset.Ico j k, F i ω) (fun _ _ ↦ zero_le)
    (Finset.mem_range.2 hjk)

/-- **The delay of the Shiryaev–Roberts alarm along blocks, pathwise.** Let the `i` blocks after the
time `t j` contain at most `i * m` observations, for every `i`. The alarm at the level `c` is raised
at most `m * N` observations after `t j`, where `N ≥ 1` is the first number of blocks from the block
`j` on over which the product of the factors is at least `c`. -/
theorem toENNReal_hittingAfter_blockShiryaevRoberts_sub_le (ht : StrictMono t) {m j : ℕ}
    (htm : ∀ i, t (j + i) ≤ t j + i * m) (F : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (ω : Ω) :
    ENat.toENNReal (Function.hittingAfter (blockShiryaevRoberts t F · ω) (Ici c) 1) - t j ≤
      m * ENat.toENNReal
        (Function.hittingAfter (fun n ↦ ∏ i ∈ Finset.range n, F (j + i) ω) (Ici c) 1) := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact (htm 1).not_gt (by simpa using ht j.lt_succ_self)
  rw [← ENat.toENNReal_withTop_natCast (t j), ← ENat.toENNReal_withTop_sub]
  refine Function.toENNReal_le_mul_toENNReal_hittingAfter hm fun i hi hic ↦ tsub_le_iff_left.2 ?_
  -- the statistic is at least `c` at the end `t (j + i)` of the `i` blocks
  have hc : c ≤ blockShiryaevRoberts t F (t (j + i)) ω := by
    refine le_trans ?_ (prod_Ico_le_blockShiryaevRoberts ht.injective F
      (Nat.lt_add_of_pos_right hi) ω)
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    exact hic
  exact (Function.hittingAfter_le_of_mem
    ((hi.trans (Nat.le_add_left i j)).trans ht.le_apply) hc).trans
    ((Nat.cast_le.2 (htm i)).trans_eq (Nat.cast_add _ _))

/-- **The delay of the Shiryaev–Roberts alarm along blocks** [EVR26, Note 61]. Let the factors `F k`
of the blocks `k ≥ j` be independent, and let their logarithms truncated at a level `C`,
`min (log (F k)) C`, have means at least `a > 0`. Let the `i` blocks after the time `t j` contain at
most `i * m` observations, for every `i`. Whatever the factors of the blocks before `j` are, the
alarm at the level `b ≥ 1` is raised at most `m * (log b + C) / a` observations after `t j` in
expectation. For factors at most `exp C`, the truncated logarithm is the logarithm. -/
theorem lintegral_hittingAfter_blockShiryaevRoberts_sub_le {μ : Measure Ω} (ht : StrictMono t)
    {m j : ℕ} (htm : ∀ i, t (j + i) ≤ t j + i * m) (hF : iIndepFun (fun i ↦ F (j + i)) μ)
    (hFm : ∀ i, Measurable (F (j + i))) {a C : ℝ} (ha : 0 < a)
    (haF : ∀ i, (a : EReal) ≤ ∫ᵉ ω, min (ENNReal.log (F (j + i) ω)) C ∂μ) {b : ℝ} (hb : 1 ≤ b) :
    ∫⁻ ω, (ENat.toENNReal
      (Function.hittingAfter (blockShiryaevRoberts t F · ω) (Ici (ENNReal.ofReal b)) 1)
        - t j) ∂μ ≤ ENNReal.ofReal (m * (Real.log b + C) / a) := by
  refine (lintegral_mono fun ω ↦
    toENNReal_hittingAfter_blockShiryaevRoberts_sub_le ht htm F _ ω).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m), mul_div_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  gcongr
  exact hF.lintegral_hittingAfter_prod_le_of_le_eintegral_min hFm ha haF hb

end ProbabilityTheory
