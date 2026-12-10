/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.Probability.ProductMeasure.Blocks
public import Mathlib.Probability.ProductMeasure
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.ENat.Basic
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.Probability.Process.Filtration
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.ProductMeasure

/-!
# Sequential tests whose expected number of observations attains the bipolar rate

Let `S₁` be a set of measures on `𝓧` (the null) and `Q₁` a measure on `𝓧` (the alternative). The
observations are the coordinates of `ℕ → 𝓧`, with the i.i.d. laws `Measure.infinitePi fun _ ↦ P`
and the filtration `Filtration.piLT`, so that `τ` observations have been made at a time `τ`. A
sequential test of level `α` is a stopping time `τ` with values in `WithTop ℕ` that is finite with
probability at most `α` under the i.i.d. law of every member of the null
(`ProbabilityTheory.IsLevelStoppingTime`, for the null of these i.i.d. laws).

Every such test makes at least `log (1/α) / d` observations in expectation under the i.i.d. law
of `Q₁`, where `d = bipolarRate Q₁ S₁` [EVR26, Note 01]. This file proves that the bound is
attained to first order as `α → 0` [EVR26, Note 01]: for every real `d' > 0` below `d` there are
sequential tests `τ α` of every level `α` with
`limsup_{α → 0} 𝔼[τ α] / log (1/α) ≤ 1 / d'`. The bipolar rate may be infinite, and nothing
is assumed of `S₁` or `Q₁`.

The tests bet on successive blocks of `m` observations. Since `d' < d`, some `m`-sample
e-variable has an expected logarithm above `m d'` under `Q₁ ^ m`; mixed with a small constant and
with its logarithm truncated above, it gives a bet `exp v` on `m` observations whose expectation is
at most `1` under the `m`-fold products of the members of the null, with `v` bounded and of
mean `a > m d'` under `Q₁ ^ m`. The test `τ α` stops as soon as the product of the bets over the
complete blocks reaches `α⁻¹`.

* **Level.** The blocks of an i.i.d. sequence are i.i.d., so the products of the bets over blocks
  form an e-process along the blocks, and Ville's inequality bounds the probability that they ever
  reach `α⁻¹` by `α` (`ProbabilityTheory.measure_exists_le_seqBlockProd_le`).
* **Expected number of observations.** The test stops at the latest at the end of the block where
  the sum of the values of `v` on the blocks first reaches `log (1/α)`. By Wald's argument for
  increments bounded above by `C`, the expected number of these blocks is at most
  `(log (1/α) + C) / a` (`ProbabilityTheory.lintegral_hittingAfter_sum_seqBlock_le`), so that
  `𝔼[τ α] / log (1/α) ≤ (m / a) (1 + C / log (1/α))`, which tends to `m / a < 1 / d'`.

## Main statements

* `ProbabilityTheory.exists_bounded_bet`: for a real `L` below the bipolar rate, a bet `exp v` on
  blocks of `m` observations, with `v` bounded, of expectation at most `1` under the null
  and with `v` of mean above `m L` under `Q₁ ^ m`.
* `ProbabilityTheory.exists_isLevelStoppingTime_forall_lintegral_le`: for a null of probability
  measures and a bet `exp v` on blocks of `m ≠ 0` observations, with `v ≤ C` measurable and of
  expectation at most `1` under the `m`-fold products of the members of the null, sequential tests
  `τ α` of every level `α` with, for `α ∈ (0, 1)`, `𝔼[τ α] ≤ m C / a + log (1/α) * (m / a)`
  under the i.i.d. law of every probability measure under which `v` has mean `a > 0`.
* `ProbabilityTheory.exists_isLevelStoppingTime_limsup_lintegral_div_log_le`: for every real
  `0 < d' < bipolarRate Q₁ S₁`, sequential tests `τ α` of every level `α` with
  `limsup_{α → 0} 𝔼[τ α] / log (1/α) ≤ 1 / d'`.

## Implementation notes

The tests are first built for the filtration `Filtration.piLE`, where `τ + 1` observations have
been made at a time `τ`, and shifted by one: `τ + 1` is a stopping time of `Filtration.piLT`
exactly when `τ` is one of `Filtration.piLE` (`MeasureTheory.isStoppingTime_add_one_iff`).

The bounded bet of `ProbabilityTheory.exists_bounded_bet` is the truncated logarithm of the
mixture of an e-variable with a constant,
`ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`, for the probability
measures of the null. The statements and proofs are adapted
from `EValuesResearch/Results/Numeraire.lean` and `EValuesResearch/Results/NumeraireAux.lean`
(commit `dd4072f`) in the paper project `RemyDegenne/evalues_research`, which formalize
[EVR26, Note 01], rewritten on the API of LMLExplore: the tests are Mathlib's hitting times
`hittingAfter`, their level is Ville's inequality for e-processes, and the bound on their expected
number of observations is Wald's.
`ProbabilityTheory.exists_isLevelStoppingTime_forall_lintegral_le` is adapted from
`ForLMLExplore/EValues/BlockTest.lean` (commit `2f4e03d`) in the paper project
`RemyDegenne/Ramdas2026Complete`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### A bounded bet on a block of observations -/

/-- **A bounded bet with a large expected logarithm.** For a real `L` below the bipolar rate there
are a block length `m ≠ 0` and a measurable bounded `v` on `m` observations such that the bet
`exp v` has expectation at most `1` under the `m`-fold product of every member of the null that is
a probability measure, and `v` has expectation above `m L` under `Q₁ ^ m`. -/
theorem exists_bounded_bet (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] {L : ℝ}
    (hL : (L : EReal) < bipolarRate Q₁ S₁) :
    ∃ m ≠ 0, ∃ v : (Fin m → 𝓧) → ℝ, Measurable v ∧ (∃ C, ∀ x, |v x| ≤ C) ∧
      (∀ P ∈ S₁, IsProbabilityMeasure P →
        ∫⁻ x, ENNReal.ofReal (Real.exp (v x)) ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 1) ∧
      m * L < ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁ := by
  -- an `m`-sample e-variable for the probability measures of the null with expected logarithm
  -- above `m L`, mixed with a small constant and with its logarithm truncated above
  obtain ⟨k, E, hE, hEL⟩ := exists_isEVar_lt_eintegral_of_lt_bipolarRate
    (hL.trans_le (bipolarRate_anti (Set.inter_subset_left (t := {P | IsProbabilityMeasure P}))))
  rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm] at hEL
  obtain ⟨C, v, hvm, hvC, hvP, hv⟩ := hE.exists_bounded_lt_integral_of_lt_eintegral_log _
    (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (Set.mem_ofPred.1 hP.2).measure_univ.le) _)
    hEL
  exact ⟨k + 1, k.succ_ne_zero, v, hvm, ⟨C, hvC⟩,
    fun P hP hPp ↦ hvP _ (pi_mem_sampleNull ⟨hP, Set.mem_ofPred.2 hPp⟩), hv⟩

/-! ### The sequential tests -/

/-- The test that stops when the product of the bets over the complete blocks reaches `c > 1`
makes at most `m` times as many observations as the number of blocks over which the product of the
bets first reaches `c`. -/
private lemma toENNReal_hittingAfter_add_one_le {m : ℕ} (hm : m ≠ 0) (V : (Fin m → 𝓧) → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : 1 < c) (ω : ℕ → 𝓧) :
    ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω) (Set.Ici c) 0 ω) +
        1 ≤ m * ENat.toENNReal (hittingAfter (seqBlockProd m V) (Set.Ici c) 0 ω) := by
  set N : ℕ∞ := hittingAfter (seqBlockProd m V) (Set.Ici c) 0 ω with hN
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENat.toENNReal_top, ENNReal.mul_top (by exact_mod_cast hm)]
    exact le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hNtop
  have hck : c ≤ seqBlockProd m V k ω := by
    have h := hittingAfter_mem_set_of_ne_top (u := seqBlockProd m V) (s := Set.Ici c) (n := 0)
      (ω := ω) hNtop
    rwa [← hN, ← hk] at h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (hck.trans_eq (seqBlockProd_zero m V ω)).not_gt hc
  have hmk : 1 ≤ m * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm hk0)
  -- at the time `m k - 1`, the product over the complete blocks is the product over `k` blocks
  have hτ : hittingAfter (fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω) (Set.Ici c) 0 ω ≤
      WithTop.some (m * k - 1) := by
    refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
    rw [Set.mem_Ici, Nat.sub_add_cancel hmk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm)]
    exact hck
  rw [← hk, ENat.toENNReal_coe]
  calc ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω) (Set.Ici c) 0 ω)
      + 1
  _ ≤ ((m * k - 1 : ℕ) : ℝ≥0∞) + 1 := by
    gcongr
    rw [← ENat.toENNReal_coe]
    exact ENat.toENNReal_le.2 hτ
  _ = ((m * k - 1 + 1 : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add, Nat.cast_one]
  _ = m * k := by rw [Nat.sub_add_cancel hmk, Nat.cast_mul]

/-- **Expected number of observations of a block test.** Let `v` be a measurable function on `m`
observations, bounded above by `C`, of mean `a > 0` under `Q₁ ^ m`. Under the i.i.d. law of
`Q₁`, the test that stops when the product of the bets `exp v` over the complete blocks reaches
`c = exp b > 1` makes at most `m (b + C) / a` observations in expectation. -/
private lemma lintegral_hittingAfter_add_one_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    {m : ℕ} (hm : m ≠ 0) {v : (Fin m → 𝓧) → ℝ} (hv : Measurable v) {C : ℝ} (hvC : ∀ x, v x ≤ C)
    (ha : 0 < ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁) {c : ℝ≥0∞} (hc : 1 < c) {b : ℝ}
    (hcb : ENNReal.log c = b) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m
        (fun x ↦ ENNReal.ofReal (Real.exp (v x))) ((n + 1) / m) ω) (Set.Ici c) 0 ω) + 1
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≤
      m * ENNReal.ofReal ((b + C) / ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁) := by
  -- the test stops by the end of the block at which the product over the blocks reaches `c`
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m
        (fun x ↦ ENNReal.ofReal (Real.exp (v x))) ((n + 1) / m) ω) (Set.Ici c) 0 ω) + 1
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  _ ≤ ∫⁻ ω, m * ENat.toENNReal (hittingAfter (seqBlockProd m
        fun x ↦ ENNReal.ofReal (Real.exp (v x))) (Set.Ici c) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) :=
    lintegral_mono fun ω ↦ toENNReal_hittingAfter_add_one_le hm _ hc ω
  _ = m * ∫⁻ ω, ENat.toENNReal (hittingAfter (seqBlockProd m
        fun x ↦ ENNReal.ofReal (Real.exp (v x))) (Set.Ici c) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) :=
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)
  _ ≤ m * ENNReal.ofReal ((b + C) / ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁) := by
    gcongr
    exact lintegral_hittingAfter_seqBlockProd_le Q₁ hv hvC ha hcb

/-- **Block tests with an expected number of observations bounded under every alternative.**
Let the members of the null be probability measures, and let `v` be a measurable function on
blocks of `m ≠ 0` observations, bounded above by `C`, such that the bet `exp v` has expectation at
most `1` under `P ^ m` for every member `P` of the null. There are sequential tests `τ α` of every
level `α` for the i.i.d. laws of the members of the null such that, for `α ∈ (0, 1)`,
`𝔼[τ α] ≤ m C / a + log (1/α) * (m / a)` under the i.i.d. law of every probability measure `Q₁`
under which `v` has mean `a > 0`. The tests do not depend on `Q₁`: they stop at the end of the
first complete block where the product of the bets over the blocks reaches `α⁻¹`. -/
theorem exists_isLevelStoppingTime_forall_lintegral_le (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {m : ℕ} (hm : m ≠ 0) {v : (Fin m → 𝓧) → ℝ} (hv : Measurable v) {C : ℝ} (hvC : ∀ x, v x ≤ C)
    (hvP : ∀ P ∈ S₁,
      ∫⁻ x, ENNReal.ofReal (Real.exp (v x)) ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 1) :
    ∃ τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ α, IsLevelStoppingTime (τ α) Filtration.piLT (iidNull S₁) α) ∧
      ∀ α, 0 < α → α < 1 → ∀ (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁],
        0 < ∫ x, v x ∂Measure.pi (fun _ : Fin m ↦ Q₁) →
        ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≤
          ENNReal.ofReal (m * C / ∫ x, v x ∂Measure.pi (fun _ : Fin m ↦ Q₁)) +
            (ENNReal.log α⁻¹).toENNReal *
              ENNReal.ofReal (m / ∫ x, v x ∂Measure.pi (fun _ : Fin m ↦ Q₁)) := by
  set V : (Fin m → 𝓧) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (v x))
  have hVm : Measurable V := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hv)
  -- the product of the bets over the complete blocks among the first `n + 1` observations
  set E : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω
  have hE : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧)) E := fun n ↦
    Filtration.measurable_piLE_of_dependsOn (measurable_seqBlockProd hVm _)
      ((dependsOn_seqBlockProd V _).mono (Set.Iio_subset_Iio (Nat.div_mul_le_self _ _)))
  -- the tests for `Filtration.piLE`, where `τ + 1` observations have been made at a time `τ`,
  -- shifted by one
  refine ⟨fun α ω ↦ hittingAfter E (Set.Ici α⁻¹) 0 ω + 1, fun α ↦
    (isLevelStoppingTime_add_one_iff Filtration.piLT_add_one).2
      ⟨hE.isStoppingTime_hittingAfter measurableSet_Ici, ?_⟩, fun α hα0 hα1 Q₁ _ ha ↦ ?_⟩
  · -- the level, by Ville's inequality
    refine forall_mem_iidNull.2 fun P hP ↦ ?_
    have := hS₁ P hP
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((measure_exists_le_seqBlockProd_le P hVm (hvP P hP) α⁻¹).trans_eq (inv_inv α))
    obtain ⟨n, -, hn⟩ := hittingAfter_lt_top_iff.1 hω
    exact ⟨_, hn⟩
  -- the expected number of observations is at most `m * (b + C) / a`, `b = log (1/α)`
  set a := ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁
  have hlog_top : ENNReal.log α⁻¹ ≠ ⊤ := by simpa using hα0.ne'
  have hlog_bot : ENNReal.log α⁻¹ ≠ ⊥ := by simpa using hα1.ne_top
  set b := (ENNReal.log α⁻¹).toReal
  have hb : (b : EReal) = ENNReal.log α⁻¹ := EReal.coe_toReal hlog_top hlog_bot
  have hb0 : 0 ≤ b := by
    rw [← EReal.coe_le_coe_iff, hb, EReal.coe_zero, ENNReal.zero_le_log_iff]
    exact (ENNReal.one_lt_inv.2 hα1).le
  simp only [ENat.toENNReal_add_one]
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter E (Set.Ici α⁻¹) 0 ω) + 1
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  _ ≤ m * ENNReal.ofReal ((b + C) / a) :=
    lintegral_hittingAfter_add_one_le Q₁ hm hv hvC ha (ENNReal.one_lt_inv.2 hα1) hb.symm
  _ = ENNReal.ofReal (m * C / a + b * (m / a)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  _ ≤ ENNReal.ofReal (m * C / a) + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal (m / a) := by
    rw [EReal.toENNReal_of_ne_top hlog_top, ← ENNReal.ofReal_mul hb0]
    exact ENNReal.ofReal_add_le

/-- **Sequential tests attain the bipolar rate to first order.** For every real `d' > 0` below the
bipolar rate of `Q₁` against `S₁`, there are sequential tests `τ α` of every level `α` for the
i.i.d. laws of the members of the null, stopping times of `Filtration.piLT` with
`P^ℕ (τ α < ∞) ≤ α` for every member `P` of the null, whose expected numbers of observations
`𝔼[τ α]` under the i.i.d. law of `Q₁` satisfy `limsup_{α → 0} 𝔼[τ α] / log (1/α) ≤ 1 / d'`
[DS26, Theorem 3.5]. With the lower bound `log (1/α) / d ≤ 𝔼[τ]` for every test of level `α`, where
`d` is the bipolar rate (`toENNReal_log_inv_div_bipolarRate_le_lintegral`), the optimal expected
number of observations is `log (1/α) / d` to first order. The tests bet on successive blocks of
`m` observations and stop when the product of the bets reaches `α⁻¹`. The bipolar rate may be
infinite. -/
theorem exists_isLevelStoppingTime_limsup_lintegral_div_log_le (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {d' : ℝ} (hd' : 0 < d')
    (hd'd : (d' : EReal) < bipolarRate Q₁ S₁) :
    ∃ τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ α, IsLevelStoppingTime (τ α) Filtration.piLT (iidNull S₁) α) ∧
      limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤ ENNReal.ofReal d'⁻¹ := by
  obtain ⟨m, hm, v, hv, ⟨C, hvC⟩, hvP, hmv⟩ := exists_bounded_bet Q₁ hd'd
  set a := ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁
  have ha : 0 < a := (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) hd').trans hmv
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_forall_lintegral_le hS₁ hm hv
    (fun x ↦ (le_abs_self _).trans (hvC x)) fun P hP ↦ hvP P hP (hS₁ P hP)
  -- `𝔼[τ α] ≤ m C / a + log (1/α) * (m / a)`, and `m / a < 1 / d'`
  refine ⟨τ, hτ, (ENNReal.limsup_div_toENNReal_log_inv_le ENNReal.ofReal_ne_top
    fun α hα0 hα1 ↦ hτQ α hα0 hα1 Q₁ ha).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_le_iff₀ ha, ← div_eq_inv_mul, le_div_iff₀ hd']
  linarith

end ProbabilityTheory
