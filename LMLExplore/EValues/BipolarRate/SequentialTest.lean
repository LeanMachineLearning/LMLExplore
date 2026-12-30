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
import LMLExplore.Algebra.BigOperators.Group.Finset.Defs
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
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
  `(log (1/α) + C) / a`, so that `𝔼[τ α] ≤ m (log (1/α) + C) / a`
  (`ProbabilityTheory.lintegral_toENNReal_le_of_le_sum_seqBlock`) and
  `𝔼[τ α] / log (1/α) ≤ (m / a) (1 + C / log (1/α))`, which tends to `m / a < 1 / d'`.

## Main statements

* `ProbabilityTheory.exists_bounded_bet`: for a real `L` below the bipolar rate, a bet `exp v` on
  blocks of `m` observations, with `v` bounded, of expectation at most `1` under the members of the
  null of mass at most `1`, and with `v` of mean above `m L` under `Q₁ ^ m`.
* `ProbabilityTheory.exists_isLevelStoppingTime_forall_lintegral_le`: for a null of probability
  measures and a bet `exp v` on blocks of `m ≠ 0` observations, with `v ≤ C` measurable and of
  expectation at most `1` under the `m`-fold products of the members of the null, sequential tests
  `τ α` of every level `α` with, for `α ∈ (0, 1)`, `𝔼[τ α] ≤ m C / a + log (1/α) * (m / a)`
  under the i.i.d. law of every probability measure under which `v` has mean `a > 0`.
* `ProbabilityTheory.exists_isLevelStoppingTime_forall_lintegral_le_add`: for a null of probability
  measures and every real `0 < d' < bipolarRate Q₁ S₁`, sequential tests `τ α` of every level `α`
  with `𝔼[τ α] ≤ C + log (1/α) / d'` for `α ∈ (0, 1)`, for a finite `C` independent of `α`.
* `ProbabilityTheory.exists_isLevelStoppingTime_limsup_lintegral_div_log_le`: for every real
  `0 < d' < bipolarRate Q₁ S₁`, sequential tests `τ α` of every level `α` with
  `limsup_{α → 0} 𝔼[τ α] / log (1/α) ≤ 1 / d'`.

## Implementation notes

The tests are first built for the filtration `Filtration.piLE`, where `τ + 1` observations have
been made at a time `τ`, and shifted by one: `τ + 1` is a stopping time of `Filtration.piLT`
exactly when `τ` is one of `Filtration.piLE` (`MeasureTheory.isStoppingTime_add_one_iff`).

The bounded bet of `ProbabilityTheory.exists_bounded_bet` is the truncated logarithm of the
mixture of an e-variable with a constant,
`ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`, for the members of the
null of mass at most `1`. The statements and proofs are adapted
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
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### A bounded bet on a block of observations -/

/-- **A bounded bet with a large expected logarithm.** For a real `L` below the bipolar rate there
are a block length `m ≠ 0` and a measurable bounded `v` on `m` observations such that the bet
`exp v` has expectation at most `1` under the `m`-fold product of every member of the null of mass
at most `1`, and `v` has expectation above `m L` under `Q₁ ^ m`. -/
theorem exists_bounded_bet (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] {L : ℝ}
    (hL : (L : EReal) < bipolarRate Q₁ S₁) :
    ∃ m ≠ 0, ∃ v : (Fin m → 𝓧) → ℝ, Measurable v ∧ (∃ C, ∀ x, |v x| ≤ C) ∧
      (∀ P ∈ S₁, P Set.univ ≤ 1 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (v x)) ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 1) ∧
      m * L < ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁ := by
  -- an `m`-sample e-variable for the members of the null of mass at most `1`, with expected
  -- logarithm above `m L`, mixed with a small constant and with its logarithm truncated above
  set T : Set (Measure 𝓧) := {P ∈ S₁ | P Set.univ ≤ 1}
  have hT : ∀ P ∈ T, P Set.univ ≤ 1 := fun P hP ↦ (Set.mem_sep_iff.1 hP).2
  obtain ⟨k, E, hE, hEL⟩ := exists_isEVar_lt_eintegral_of_lt_bipolarRate
    (hL.trans_le (bipolarRate_anti (Set.sep_subset S₁ _ : T ⊆ S₁)))
  rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm] at hEL
  obtain ⟨C, v, hvm, hvC, hvP, hv⟩ := hE.exists_bounded_lt_integral_of_lt_eintegral_log _
    (measure_univ_le_one_of_mem_sampleNull hT _) hEL
  exact ⟨k + 1, k.succ_ne_zero, v, hvm, ⟨C, hvC⟩,
    fun P hP hP1 ↦ hvP _ (pi_mem_sampleNull (Set.mem_sep hP hP1)), hv⟩

/-! ### The sequential tests -/

/-- The test that stops when the product of the bets `exp v` over the complete blocks reaches `c`,
with `log c = b > 0`, has made at most `k m` observations once the sum of the values of `v` over
the first `k` blocks of `m` observations reaches `b`. -/
private lemma hittingAfter_add_one_le {m : ℕ} (hm : m ≠ 0) {v : (Fin m → 𝓧) → ℝ} {c : ℝ≥0∞}
    {b : ℝ} (hb : 0 < b) (hcb : ENNReal.log c = b) {k : ℕ} {ω : ℕ → 𝓧}
    (hk : b ≤ ∑ j ∈ Finset.range k, v (seqBlock m j ω)) :
    hittingAfter (fun n ω ↦ seqBlockProd m (fun x ↦ ENNReal.ofReal (Real.exp (v x)))
      ((n + 1) / m) ω) (Set.Ici c) 0 ω + 1 ≤ (k * m : ℕ) := by
  -- the walk starts at `0 < b`, so it reaches `b` after at least one block
  have hk0 : k ≠ 0 := Finset.ne_zero_of_sum_range_ne_zero (hb.trans_le hk).ne'
  have hmk : 1 ≤ k * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk0 hm)
  -- at the time `k m - 1`, the product over the complete blocks is the product over `k` blocks
  have hτ : hittingAfter (fun n ω ↦ seqBlockProd m (fun x ↦ ENNReal.ofReal (Real.exp (v x)))
      ((n + 1) / m) ω) (Set.Ici c) 0 ω ≤ (k * m - 1 : ℕ) := by
    refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
    rw [Set.mem_Ici, Nat.cast_id, Nat.sub_add_cancel hmk,
      Nat.mul_div_cancel k (Nat.pos_of_ne_zero hm)]
    exact (le_seqBlockProd_ofReal_exp_iff hcb).2 hk
  calc hittingAfter (fun n ω ↦ seqBlockProd m (fun x ↦ ENNReal.ofReal (Real.exp (v x)))
      ((n + 1) / m) ω) (Set.Ici c) 0 ω + 1
  _ ≤ (k * m - 1 : ℕ) + 1 := by gcongr
  _ = (k * m : ℕ) := by rw [← Nat.cast_add_one, Nat.sub_add_cancel hmk]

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
  have hE : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧)) E := fun n ↦ by
    rw [← Filtration.piLT_add_one]
    exact measurable_piLT_seqBlockProd hVm (Nat.div_mul_le_self _ _)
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
  have hb0 : 0 < b := by
    rw [← EReal.coe_lt_coe_iff, hb, EReal.coe_zero, ENNReal.zero_lt_log_iff]
    exact ENNReal.one_lt_inv.2 hα1
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter E (Set.Ici α⁻¹) 0 ω + 1 : WithTop ℕ)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  _ ≤ ENNReal.ofReal (m * (b + C) / a) :=
    lintegral_toENNReal_le_of_le_sum_seqBlock (fun _ ↦ Q₁) hm hv hvC ha (fun _ ↦ le_rfl)
      fun k ω hk ↦ hittingAfter_add_one_le hm hb0 hb.symm hk
  _ = ENNReal.ofReal (m * C / a + b * (m / a)) := by
    congr 1
    ring
  _ ≤ ENNReal.ofReal (m * C / a) + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal (m / a) := by
    rw [EReal.toENNReal_of_ne_top hlog_top, ← ENNReal.ofReal_mul hb0.le]
    exact ENNReal.ofReal_add_le

/-- **Sequential tests at every rate below the bipolar rate.** For every real `d' > 0` below the
bipolar rate of `Q₁` against the set `S₁` of probability measures, there are a finite constant `C`
and sequential tests `τ α` of every level `α` for the i.i.d. laws of the members of the null, with
`𝔼[τ α] ≤ C + log (1/α) / d'` for `α ∈ (0, 1)`, under the i.i.d. law of `Q₁`. The bipolar rate may
be infinite. -/
theorem exists_isLevelStoppingTime_forall_lintegral_le_add (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {d' : ℝ} (hd' : 0 < d')
    (hd'd : (d' : EReal) < bipolarRate Q₁ S₁) :
    ∃ (C : ℝ≥0) (τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ),
      (∀ α, IsLevelStoppingTime (τ α) Filtration.piLT (iidNull S₁) α) ∧
      ∀ α, 0 < α → α < 1 →
        ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≤
          C + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal d'⁻¹ := by
  obtain ⟨m, hm, v, hv, ⟨C, hvC⟩, hvP, hmv⟩ := exists_bounded_bet Q₁ hd'd
  set a := ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁
  have ha : 0 < a := (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) hd').trans hmv
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_forall_lintegral_le hS₁ hm hv
    (fun x ↦ (le_abs_self _).trans (hvC x)) fun P hP ↦ hvP P hP (hS₁ P hP).measure_univ.le
  -- `𝔼[τ α] ≤ m C / a + log (1/α) * (m / a)`, and `m / a < 1 / d'`
  have hma : m / a ≤ d'⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ ha hd', one_mul]
    exact hmv.le
  refine ⟨(m * C / a).toNNReal, τ, hτ, fun α hα0 hα1 ↦ (hτQ α hα0 hα1 Q₁ ha).trans ?_⟩
  rw [ENNReal.ofNNReal_toNNReal]
  gcongr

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
  obtain ⟨C, τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_forall_lintegral_le_add Q₁ hS₁ hd' hd'd
  exact ⟨τ, hτ, ENNReal.limsup_div_toENNReal_log_inv_le ENNReal.coe_ne_top hτQ⟩

end ProbabilityTheory
