/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.Basic
import LMLExplore.Data.EReal.Inv
import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.IdentDistrib
import LMLExplore.Probability.Independence.FirstPassage
import LMLExplore.Probability.Independence.Wald
import LMLExplore.Probability.Process.HittingTime
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# The time for a growing process to reach a level

Let `E : ℕ → Ω → ℝ≥0∞` be a process, for instance an e-process, and let `τ α` be the first time
`E` reaches `α⁻¹`, the sequential test of level `α` obtained by thresholding an e-process
(`ProbabilityTheory.IsEProcess.isLevelStoppingTime_hittingAfter`). If the logarithm of `E` grows
at least linearly at a rate `L`, the test stops after about `log (1/α) / L` observations
[ARR26, Theorem 4.1]:

* **Pathwise.** If `c n ≤ log (E n ω)` for every `n ≥ n₀`, with `c > 0`, then
  `τ α ω ≤ n₀ + ⌈log (1/α) / c⌉`.
* **Almost surely.** If `L ≤ liminf (1/n) log (E n ω)`, then
  `limsup_{α → 0} τ α ω / log (1/α) ≤ 1 / L`. Conversely, if `limsup (1/n) log (E n ω) ≤ L` and
  every `E n ω` is finite, then `1 / L ≤ liminf_{α → 0} τ α ω / log (1/α)`, so that
  `τ α ω / log (1/α) → 1 / L` where `(1/n) log (E n ω) → L`. An infinite value `E n ω` bounds
  `τ α ω` by `n` at every level, so finiteness is needed for `L < ∞`; for `L = ∞` the bound is `0`.
* **In expectation.** If, for every rate `0 < c < L`, the first index `N ω` after which
  `c n ≤ log (E n ω)` has a finite mean under a probability measure `Q` (the integrable convergence
  of [ARR26]), then `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / L`. It is enough that the number of
  indices `n` with `log (E n ω) < c n` has a finite mean, and for a random rate `L` the bound is
  `𝔼_Q[1 / L]`, for finite measures `Q` [EVR26, Note 62]. The converse needs no
  integrability: if `limsup (1/n) log (E n) ≤ L` almost surely under a measure `Q`, for a random
  rate `L`, and the `E n` are almost surely finite, then
  `𝔼_Q[1 / L] ≤ liminf_{α → 0} 𝔼_Q[τ α] / log (1/α)`. For a constant `L` and a probability measure,
  the two bounds give `𝔼_Q[τ α] / log (1/α) → 1 / L`.

The bounds are statements about the time a sequence takes to reach a level: they hold for every
process and every filtration, and only the lower bound in expectation asks that the `E n` be
measurable. For an e-process of a null `S` growing at the rate `L = KL_inf(Q, S)` under an
alternative `Q`, the upper bound in expectation matches the lower bound
`log (1/α) / KL_inf(Q, S)` of [ARR26, Theorem 3.1] on the expected number of observations of every
sequential test of level `α` (for i.i.d. nulls,
`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral` contains it), so that
thresholding such an e-process is first-order optimal as `α → 0`. Without the integrability of the
index `N`, the expected stopping times may be infinite [ARR26, Section 4].

**Products of independent factors.** If the logarithms of independent factors `F k`, truncated at a
level `C`, have means at least `a > 0`, then the product `∏ k < n, F k` reaches a level `b ≥ 1` in
expected time at most `(log b + C) / a`, a non-asymptotic bound for factors that need not be
identically distributed.

**Products of i.i.d. factors.** For a product `∏ k < n, X k` of independent, identically
distributed factors whose logarithm has a positive mean `D = 𝔼[log (X 0)]`, possibly infinite,
the first time `τ α` at which the product reaches `α⁻¹` satisfies `𝔼[τ α] / log (1/α) → 1 / D`.
The logarithm of the product is the random walk of the increments `log (X k)`, and `τ α` is its
first passage time above `log (1/α)`, so this is the elementary renewal theorem for first passage
times (`ProbabilityTheory.iIndepFun.tendsto_lintegral_hittingAfter_sum_div`), which needs no
moment beyond the finiteness of the mean of the negative part of `log (X 0)`. Where a factor is
infinite with positive probability, `D = ∞`, and the product is infinite from the first infinite
factor on, a time of finite mean.

The rate `L` is an extended real, and `1 / L` is `L.toENNReal⁻¹`: it is `0` for `L = ⊤` and `⊤`
for `L ≤ 0`. The level `log (1/α)` is `(ENNReal.log α⁻¹).toENNReal`, as in
`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`.

`ProbabilityTheory.inv_toENNReal_le_liminf_toENNReal_hittingAfter_div_log` and
`ProbabilityTheory.tendsto_toENNReal_hittingAfter_div_log` are adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/LevelCrossing.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## Main statements

* `ProbabilityTheory.hittingAfter_Ici_inv_le_natCast`: `τ α ω ≤ k` for every time
  `k ≥ log (1/α) / c` with `c k ≤ log (E k ω)`.
* `ProbabilityTheory.hittingAfter_Ici_inv_le_add_ceil`: the pathwise bound
  `τ α ω ≤ n₀ + ⌈log (1/α) / c⌉`.
* `ProbabilityTheory.limsup_toENNReal_hittingAfter_div_log_le`: almost surely, or rather on every
  path where `L ≤ liminf (1/n) log (E n ω)`, `limsup_{α → 0} τ α ω / log (1/α) ≤ 1 / L`.
* `ProbabilityTheory.inv_toENNReal_le_liminf_toENNReal_hittingAfter_div_log`: on every path of
  finite values where `limsup (1/n) log (E n ω) ≤ L`,
  `1 / L ≤ liminf_{α → 0} τ α ω / log (1/α)`.
* `ProbabilityTheory.tendsto_toENNReal_hittingAfter_div_log`: on every path where
  `(1/n) log (E n ω) → L`, of finite values if `L ≠ ⊤`, `τ α ω / log (1/α) → 1 / L`.
* `ProbabilityTheory.lintegral_inv_toENNReal_le_liminf_lintegral_hittingAfter_div_log`: for almost
  everywhere measurable `E n`, if almost surely `limsup (1/n) log (E n) ≤ L`, for a random rate
  `L`, and the values `E n` are finite where `L ≠ ⊤`, then
  `𝔼_Q[1 / L] ≤ liminf_{α → 0} 𝔼_Q[τ α] / log (1/α)`.
* `ProbabilityTheory.toENNReal_hittingAfter_Ici_inv_le_ceil_add_encard`: the pathwise bound
  `τ α ω ≤ ⌈log (1/α) / c⌉ + N`, for the number `N` of times `k` with `log (E k ω) < c k`.
* `ProbabilityTheory.limsup_lintegral_hittingAfter_div_log_le_lintegral_inv`: if for every rate
  below `L`, a random rate, the number of times at which `E` is below this rate has a finite mean,
  then `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 𝔼_Q[1 / L]`.
* `ProbabilityTheory.limsup_lintegral_hittingAfter_div_log_le`: under the integrable convergence,
  `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / L`.
* `ProbabilityTheory.hittingAfter_prod_le_hittingAfter_sum`: a product of factors reaches a level
  `c > 1` no later than a sum of lower bounds of their logarithms reaches `log c`.
* `ProbabilityTheory.iIndepFun.lintegral_hittingAfter_prod_le_of_le_eintegral_min`: Wald's bound
  `(log b + C) / a` on the expected time for a product of independent factors to reach `b ≥ 1`,
  when their logarithms truncated at `C` have means at least `a > 0`.
* `ProbabilityTheory.iIndepFun.tendsto_lintegral_hittingAfter_prod_div_log`: for a product of
  i.i.d. factors, `𝔼[τ α] / log (1/α) → 1 / 𝔼[log (X 0)]`.

## Implementation notes

`ProbabilityTheory.iIndepFun.lintegral_hittingAfter_prod_le_of_le_eintegral_min` is adapted from
`EValuesResearch/ForLMLExplore/EValues/EDetector/BlockShiryaevRoberts.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The upper bound for a random rate,
`ProbabilityTheory.limsup_lintegral_hittingAfter_div_log_le_lintegral_inv`, is adapted from
`EValuesResearch/Results/DependentNulls/Lemmas.lean` at the same commit.

## References

* [ARR26] S. Agrawal, A. Ram and A. Ramdas, *On stopping times of power-one sequential tests:
  tight lower and upper bounds*, arXiv:2504.19952v2, Theorem 4.1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62.
* [Gut09] A. Gut, *Stopped Random Walks: Limit Theorems and Applications*, 2nd edition, Springer,
  2009, Chapter 3.
-/

public section

open MeasureTheory Filter Topology
open TauCeti.Probability (measurable_hittingAfter_coord)
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : ℕ → Ω → ℝ≥0∞}

/-- **One time at which the process is large bounds the time to reach a level.** If the logarithm of
`E k ω` is at least `c k`, with `c > 0`, at one time `k ≥ log (1/α) / c`, for `α ≠ 0`, then `E`
reaches `α⁻¹` at the latest at the time `k`. -/
theorem hittingAfter_Ici_inv_le_natCast {c : ℝ} (hc : 0 < c) {ω : Ω} {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ}
    (hk : (ENNReal.log α⁻¹).toReal / c ≤ k) (h : ((c * k : ℝ) : EReal) ≤ ENNReal.log (E k ω)) :
    Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0 ≤ k := by
  refine Function.hittingAfter_le_of_mem (Nat.zero_le k) ?_
  rw [Set.mem_Ici, ← ENNReal.log_le_log_iff]
  refine le_trans ?_ h
  exact (EReal.le_coe_toReal (by simpa using hα)).trans
    (EReal.coe_le_coe_iff.2 ((div_le_iff₀' hc).1 hk))

/-- **The pathwise bound on the time to reach a level, with the number of bad times.** For a rate
`c > 0` and `α ≠ 0`, the first time at which `E` reaches `α⁻¹` is at most `⌈log (1/α) / c⌉` plus the
number of times `k` at which the logarithm of `E k ω` is smaller than `c k`. -/
theorem toENNReal_hittingAfter_Ici_inv_le_ceil_add_encard {c : ℝ} (hc : 0 < c) {ω : Ω} {α : ℝ≥0∞}
    (hα : α ≠ 0) :
    ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ≤ ⌈(ENNReal.log α⁻¹).toReal /
      c⌉₊ +
      ENat.toENNReal {k : ℕ | ENNReal.log (E k ω) < ((c * k : ℝ) : EReal)}.encard := by
  set n₀ := ⌈(ENNReal.log α⁻¹).toReal / c⌉₊
  set B := {k : ℕ | ENNReal.log (E k ω) < ((c * k : ℝ) : EReal)}
  rcases B.finite_or_infinite with hB | hB
  swap
  · simp [hB.encard_eq]
  -- one of the `#B + 1` times from `n₀` to `n₀ + #B` is not in `B`
  obtain ⟨k, hk, hkB⟩ : ∃ k ∈ Finset.Icc n₀ (n₀ + hB.toFinset.card), k ∉ hB.toFinset := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    rw [Nat.card_Icc]
    omega
  rw [Finset.mem_Icc] at hk
  have hkE : ((c * k : ℝ) : EReal) ≤ ENNReal.log (E k ω) := by simpa [B] using hkB
  have hle : Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0 ≤ (k : WithTop ℕ) :=
    hittingAfter_Ici_inv_le_natCast hc hα ((Nat.le_ceil _).trans (by exact_mod_cast hk.1)) hkE
  calc ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0)
  _ ≤ ENat.toENNReal (k : WithTop ℕ) := ENat.toENNReal_le.2 hle
  _ = (k : ℝ≥0∞) := ENat.toENNReal_withTop_natCast k
  _ ≤ ((n₀ + hB.toFinset.card : ℕ) : ℝ≥0∞) := by exact_mod_cast hk.2
  _ = _ := by simp [hB.encard_eq_coe_toFinset_card]

/-- The pathwise bound without the rounding: `τ α ω ≤ N + 1 + log (1/α) / c`, for the number `N` of
times `k` at which the logarithm of `E k ω` is smaller than `c k`. -/
theorem toENNReal_hittingAfter_Ici_inv_le_encard_add_mul {c : ℝ} (hc : 0 < c) {ω : Ω} {α : ℝ≥0∞}
    (hα : α ≠ 0) :
    ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ≤
      ENat.toENNReal {k : ℕ | ENNReal.log (E k ω) < ((c * k : ℝ) : EReal)}.encard + 1 +
        (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal c⁻¹ := by
  refine (toENNReal_hittingAfter_Ici_inv_le_ceil_add_encard hc hα).trans ?_
  rw [add_comm, add_assoc]
  gcongr
  set b := (ENNReal.log α⁻¹).toReal
  have hB : (ENNReal.log α⁻¹).toENNReal = ENNReal.ofReal b :=
    EReal.toENNReal_of_ne_top (by simpa using hα)
  rcases le_or_gt b 0 with hb | hb
  · simp [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hb hc.le)]
  rw [hB, ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
    (by positivity), ← ENNReal.ofReal_natCast, add_comm]
  exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (by positivity)).le

/-- If the logarithm of `E k ω` is at least `c k` for every `k ≥ n₀`, there are at most `n₀` times
at which it is smaller. -/
private lemma toENNReal_encard_setOf_log_lt_le {c : ℝ} {ω : Ω} {n₀ : ℕ}
    (h : ∀ k ≥ n₀, ((c * k : ℝ) : EReal) ≤ ENNReal.log (E k ω)) :
    ENat.toENNReal {k : ℕ | ENNReal.log (E k ω) < ((c * k : ℝ) : EReal)}.encard ≤ n₀ := by
  have hsub : {k : ℕ | ENNReal.log (E k ω) < ((c * k : ℝ) : EReal)} ⊆ Finset.range n₀ :=
    fun k hk ↦ Finset.mem_coe.2 <| Finset.mem_range.2 <| not_le.1 fun hle ↦ (h k hle).not_gt hk
  refine (ENat.toENNReal_le.2 (Set.encard_le_encard hsub)).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  simp

/-- **The pathwise bound on the time to reach a level** [ARR26, proof of Theorem 4.1]. If the
logarithm of `E n ω` is at least `c n` for every `n ≥ n₀`, with `c > 0`, then `E` reaches `α⁻¹`,
for `α ≠ 0`, at the latest at the time `n₀ + ⌈log (1/α) / c⌉`. -/
theorem hittingAfter_Ici_inv_le_add_ceil {c : ℝ} (hc : 0 < c) {ω : Ω} {n₀ : ℕ}
    (h : ∀ k ≥ n₀, ((c * k : ℝ) : EReal) ≤ ENNReal.log (E k ω)) {α : ℝ≥0∞} (hα : α ≠ 0) :
    Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0 ≤ (n₀ + ⌈(ENNReal.log α⁻¹).toReal / c⌉₊ : ℕ) := by
  refine ENat.toENNReal_le.1 ?_
  rw [ENat.toENNReal_withTop_natCast]
  refine (toENNReal_hittingAfter_Ici_inv_le_ceil_add_encard hc hα).trans ?_
  rw [Nat.cast_add, add_comm]
  gcongr
  exact toENNReal_encard_setOf_log_lt_le h

/-- The pathwise bound in `ℝ≥0∞`: `τ α ω ≤ n₀ + 1 + log (1/α) / c`. -/
private lemma toENNReal_hittingAfter_le_add_mul {c : ℝ} (hc : 0 < c) {ω : Ω} {n₀ : ℕ}
    (h : ∀ k ≥ n₀, ((c * k : ℝ) : EReal) ≤ ENNReal.log (E k ω)) {α : ℝ≥0∞} (hα : α ≠ 0) :
    ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ≤
      (n₀ + 1 : ℝ≥0∞) + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal c⁻¹ := by
  refine (toENNReal_hittingAfter_Ici_inv_le_encard_add_mul hc hα).trans ?_
  gcongr
  exact toENNReal_encard_setOf_log_lt_le h

/-- **Tests thresholding a growing process stop early, pathwise** [ARR26, Theorem 4.1]. If the
logarithm of `E n ω` grows at least at the rate `L`, in the sense that
`L ≤ liminf (1/n) log (E n ω)`, then the first time `τ α ω` at which `E` reaches `α⁻¹` satisfies
`limsup_{α → 0} τ α ω / log (1/α) ≤ 1 / L`. The rate may be `⊤`, where the bound is `0`; for
`L ≤ 0` the bound is `⊤`. Applied on an almost sure event, this is the almost sure form of
[ARR26, Theorem 4.1]. -/
theorem limsup_toENNReal_hittingAfter_div_log_le {L : EReal} {ω : Ω}
    (h : L ≤ liminf (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop) :
    limsup (fun α ↦ ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) /
      (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤ L.toENNReal⁻¹ := by
  refine EReal.le_inv_toENNReal_iff.2 fun c hc hcL ↦ ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_lt_of_lt_liminf (hcL.trans_le h)).and
    (eventually_gt_atTop 0))
  refine ENNReal.limsup_div_toENNReal_log_inv_le (K := n₀ + 1) (by simp) fun α hα _ ↦
    toENNReal_hittingAfter_le_add_mul hc (fun k hk ↦ ?_) hα.ne'
  obtain ⟨hlt, hk0⟩ := hn₀ k hk
  rw [mul_comm]
  exact ((EReal.coe_lt_div_natCast_iff hk0).1 hlt).le

/-- The pathwise bound from below: if the logarithm of `E k ω` is at most `c k` for every `k ≥ n₀`,
with `c > 0`, and `E` does not reach `α⁻¹` before `n₀`, then `log (1/α) / c ≤ τ α ω`. -/
private lemma toENNReal_log_inv_mul_le_toENNReal_hittingAfter {c : ℝ} (hc : 0 < c) {ω : Ω} {n₀ : ℕ}
    (h : ∀ k ≥ n₀, ENNReal.log (E k ω) ≤ ((c * k : ℝ) : EReal)) {α : ℝ≥0∞}
    (hα : ∀ k < n₀, E k ω < α⁻¹) :
    (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal c⁻¹ ≤
      ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) := by
  by_cases htop : Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0 = ⊤
  · exact le_top.trans_eq (ENat.toENNReal_eq_top.2 htop).symm
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast_of_ne_top htop
  have hmem : α⁻¹ ≤ E n ω := by
    simpa [hn] using Function.hittingAfter_mem_of_ne_top htop
  have hn₀ : n₀ ≤ n := by
    by_contra hlt
    exact (hα n (not_le.1 hlt)).not_ge hmem
  have hlog : (ENNReal.log α⁻¹).toENNReal ≤ ENNReal.ofReal (c * n) :=
    (EReal.toENNReal_le_toENNReal ((ENNReal.log_le_log hmem).trans (h n hn₀))).trans_eq
      (EReal.real_coe_toENNReal _)
  calc (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal c⁻¹
  _ ≤ ENNReal.ofReal (c * n) * ENNReal.ofReal c⁻¹ := by gcongr
  _ = ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) := by
    rw [hn, ← ENNReal.ofReal_mul (by positivity)]
    simp [mul_right_comm, hc.ne']

/-- **A process that grows slowly reaches the levels late, pathwise.** If the logarithm of `E n ω`
grows at most at the rate `L`, in the sense that `limsup (1/n) log (E n ω) ≤ L`, and every value
`E n ω` is finite, then the first time `τ α ω` at which `E` reaches `α⁻¹` satisfies
`1 / L ≤ liminf_{α → 0} τ α ω / log (1/α)`. For `L = ⊤` the bound is `0` and the values may be
infinite; for `L ≤ 0` it is `⊤`. -/
theorem inv_toENNReal_le_liminf_toENNReal_hittingAfter_div_log {L : EReal} {ω : Ω}
    (h : limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ L)
    (hE : L ≠ ⊤ → ∀ n, E n ω ≠ ∞) :
    L.toENNReal⁻¹ ≤ liminf (fun α ↦ ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) /
      (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) := by
  refine EReal.inv_toENNReal_le_iff.2 fun c hc hLc ↦ ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_lt_of_limsup_lt (h.trans_lt hLc)).and
    (eventually_gt_atTop 0))
  refine ENNReal.le_liminf_div_toENNReal_log_inv ?_
  -- for small `α`, the finitely many finite values `E k ω`, `k < n₀`, are below `α⁻¹`
  have hsmall : ∀ᶠ α in 𝓝[>] (0 : ℝ≥0∞), ∀ k ∈ Finset.range n₀, E k ω < α⁻¹ := by
    refine (Finset.eventually_all _).2 fun k _ ↦ nhdsWithin_le_nhds ?_
    filter_upwards [gt_mem_nhds (ENNReal.inv_pos.2 (hE hLc.ne_top k))] with α hα
    exact ENNReal.lt_inv_iff_lt_inv.1 hα
  filter_upwards [hsmall] with α hα
  refine toENNReal_log_inv_mul_le_toENNReal_hittingAfter hc (fun k hk ↦ ?_)
    fun k hk ↦ hα k (Finset.mem_range.2 hk)
  obtain ⟨hlt, hk0⟩ := hn₀ k hk
  rw [mul_comm]
  exact ((EReal.div_natCast_lt_coe_iff hk0).1 hlt).le

/-- **The time to reach a level, pathwise.** If `(1/n) log (E n ω)` tends to `L`, and every value
`E n ω` is finite unless `L = ⊤`, then the first time `τ α ω` at which `E` reaches `α⁻¹` satisfies
`τ α ω / log (1/α) → 1 / L` as `α → 0`. The limit is `0` for `L = ⊤`, and `⊤` for `L ≤ 0`. -/
theorem tendsto_toENNReal_hittingAfter_div_log {L : EReal} {ω : Ω}
    (h : Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop (𝓝 L))
    (hE : L ≠ ⊤ → ∀ n, E n ω ≠ ∞) :
    Tendsto (fun α ↦ ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) /
      (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) (𝓝 L.toENNReal⁻¹) :=
  tendsto_of_le_liminf_of_limsup_le
    (inv_toENNReal_le_liminf_toENNReal_hittingAfter_div_log h.limsup_eq.le hE)
    (limsup_toENNReal_hittingAfter_div_log_le h.liminf_eq.ge)

/-- **A process that grows slowly reaches the levels late, in expectation.** Let the `E n` be almost
everywhere measurable under a measure `Q`, and `L ω` a random rate, not necessarily measurable, such
that, for almost every `ω`, `limsup (1/n) log (E n ω) ≤ L ω` and the values `E n ω` are finite
unless `L ω = ⊤`. Then the first time `τ α` at which `E` reaches `α⁻¹` satisfies
`𝔼_Q[1 / L] ≤ liminf_{α → 0} 𝔼_Q[τ α] / log (1/α)`. No integrability is assumed. For a probability
measure `Q` and a constant rate `L`, the left side is `1 / L`, the bound of
`limsup_lintegral_hittingAfter_div_log_le` on the limit superior. -/
theorem lintegral_inv_toENNReal_le_liminf_lintegral_hittingAfter_div_log {Q : Measure Ω}
    {L : Ω → EReal} (hEm : ∀ n, AEMeasurable (E n) Q)
    (h : ∀ᵐ ω ∂Q, limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ L ω)
    (hE : ∀ᵐ ω ∂Q, L ω ≠ ⊤ → ∀ n, E n ω ≠ ∞) :
    ∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q ≤
      liminf (fun α ↦ (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ∂Q) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) := by
  have hτ (α : ℝ≥0∞) :
      AEMeasurable (fun ω ↦ ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0)) Q :=
    Measurable.of_discrete.comp_aemeasurable
      ((measurable_hittingAfter_coord measurableSet_Ici 0).comp_aemeasurable (.of_eval hEm))
  -- Fatou's lemma, along the countably generated filter `𝓝[>] 0`
  calc ∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q
  _ ≤ ∫⁻ ω, liminf (fun α ↦ ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ∂Q := by
    refine lintegral_mono_ae ?_
    filter_upwards [h, hE] with ω hω hωE
    exact inv_toENNReal_le_liminf_toENNReal_hittingAfter_div_log hω hωE
  _ ≤ liminf (fun α ↦ ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) /
        (ENNReal.log α⁻¹).toENNReal ∂Q) (𝓝[>] 0) :=
    lintegral_liminf_le' fun α ↦ (hτ α).div_const _
  _ = _ := by simp_rw [div_eq_mul_inv, lintegral_mul_const'' _ (hτ _)]

/-- **Tests thresholding a growing process stop early, in expectation, for a random real rate.** Let
`c` be a random real rate such that the number of times `k` at which the logarithm of `E k` is
smaller than `c k` has a finite mean under a finite measure `Q`. Then the first time `τ α` at which
`E` reaches `α⁻¹` satisfies `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 𝔼_Q[1 / c]`, with `1 / c = ∞`
where `c ≤ 0`. For measurable `E k` the hypothesis is
`∑ k, Q {log (E k) < c k} < ∞` (Tau Ceti's `MeasureTheory.lintegral_encard_setOf_eq_tsum`). -/
theorem limsup_lintegral_hittingAfter_div_log_le_lintegral_inv_of_encard {Q : Measure Ω}
    [IsFiniteMeasure Q] {c : Ω → ℝ} (hcm : AEMeasurable c Q)
    (h : ∫⁻ ω, ENat.toENNReal {k : ℕ | ENNReal.log (E k ω) < ((c ω * k : ℝ) : EReal)}.encard ∂Q
      ≠ ∞) :
    limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ∂Q) /
      (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤ ∫⁻ ω, (ENNReal.ofReal (c ω))⁻¹ ∂Q := by
  by_cases hc : ∀ᵐ ω ∂Q, 0 < c ω
  swap
  · -- where `c ≤ 0`, the right side is infinite
    refine le_top.trans_eq (Eq.symm ?_)
    by_contra htop
    refine hc ((ae_lt_top' (by fun_prop) htop).mono fun ω hω ↦ ?_)
    simpa using hω
  refine ENNReal.limsup_div_toENNReal_log_inv_le (K := (∫⁻ ω, ENat.toENNReal
    {k : ℕ | ENNReal.log (E k ω) < ((c ω * k : ℝ) : EReal)}.encard ∂Q) + Q Set.univ)
    (ENNReal.add_ne_top.2 ⟨h, measure_ne_top _ _⟩) fun α hα _ ↦ ?_
  have hm : AEMeasurable (fun ω ↦ (ENNReal.log α⁻¹).toENNReal * (ENNReal.ofReal (c ω))⁻¹) Q := by
    fun_prop
  rw [← lintegral_const_mul'' _ (by fun_prop), ← lintegral_one,
    ← lintegral_add_right _ (by fun_prop), ← lintegral_add_right' _ hm]
  refine lintegral_mono_ae (hc.mono fun ω hω ↦ ?_)
  rw [← ENNReal.ofReal_inv_of_pos hω]
  exact toENNReal_hittingAfter_Ici_inv_le_encard_add_mul hω hα.ne'

/-- The upper bound in expectation for the truncated rate `c * min L K`, for a random rate `L > 0`
and reals `c > 0` and `K`. -/
private lemma limsup_lintegral_hittingAfter_div_log_le_of_min {Q : Measure Ω} [IsFiniteMeasure Q]
    {L : Ω → EReal} (hL : AEMeasurable L Q) (hpos : ∀ᵐ ω ∂Q, 0 < L ω) {c K : ℝ} (hc : 0 < c)
    (h : ∫⁻ ω, ENat.toENNReal
      {k : ℕ | ENNReal.log (E k ω) < (c * k : ℝ) * min (L ω) K}.encard ∂Q ≠ ∞) :
    limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ∂Q) /
      (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤
        (ENNReal.ofReal c)⁻¹ *
          (∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q + (ENNReal.ofReal K)⁻¹ * Q Set.univ) := by
  have hmin : ∀ᵐ ω ∂Q, ((min (L ω) K).toReal : EReal) = min (L ω) K :=
    hpos.mono fun ω hω ↦ EReal.coe_toReal_min_coe (EReal.bot_lt_zero.trans hω).ne' K
  refine (limsup_lintegral_hittingAfter_div_log_le_lintegral_inv_of_encard
    (c := fun ω ↦ c * (min (L ω) K).toReal) (by fun_prop) ?_).trans ?_
  · refine ne_top_of_le_ne_top h (lintegral_mono_ae (hmin.mono fun ω hω ↦ le_of_eq ?_))
    have hrate (k : ℕ) : ((c * (min (L ω) K).toReal * k : ℝ) : EReal) =
        (c * k : ℝ) * min (L ω) K := by
      rw [mul_right_comm, EReal.coe_mul, hω]
    simp only [hrate]
  · rw [← lintegral_const, ← lintegral_add_right _ measurable_const,
      ← lintegral_const_mul'' _ (by fun_prop)]
    refine lintegral_mono fun ω ↦ ?_
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    have htop : min (L ω) K ≠ ⊤ := ((min_le_right _ _).trans_lt (EReal.coe_lt_top K)).ne
    rw [ENNReal.ofReal_mul hc.le, ENNReal.mul_inv (.inl hc0) (.inl ENNReal.ofReal_ne_top),
      ← EReal.toENNReal_of_ne_top htop]
    gcongr
    rcases min_cases (L ω) K with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
    · exact le_self_add
    · rw [EReal.real_coe_toENNReal]
      exact le_add_self

/-- **Tests thresholding a growing process stop early, in expectation, for a random rate.** Let `L`
be a random rate, with values in `EReal`, such that for all reals `0 < c < 1` and `K > 0` the number
of times `k` at which the logarithm of `E k` is smaller than `c k min(L, K)` has a finite mean under
a finite measure `Q`. Then the first time `τ α` at which `E` reaches `α⁻¹` satisfies
`limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 𝔼_Q[1 / L]`. With
`lintegral_inv_toENNReal_le_liminf_lintegral_hittingAfter_div_log`, the quotient tends to
`𝔼_Q[1 / L]` when `E` grows at the rate `L`. -/
theorem limsup_lintegral_hittingAfter_div_log_le_lintegral_inv {Q : Measure Ω} [IsFiniteMeasure Q]
    {L : Ω → EReal} (hL : AEMeasurable L Q)
    (h : ∀ c : ℝ, 0 < c → c < 1 → ∀ K : ℝ, 0 < K → ∫⁻ ω, ENat.toENNReal
      {k : ℕ | ENNReal.log (E k ω) < (c * k : ℝ) * min (L ω) K}.encard ∂Q ≠ ∞) :
    limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ∂Q) /
      (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤ ∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q := by
  by_cases hI : ∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q = ∞
  · rw [hI]
    exact le_top
  have hpos : ∀ᵐ ω ∂Q, 0 < L ω := by
    refine (ae_lt_top' (by fun_prop) hI).mono fun ω hω ↦ ?_
    simpa using EReal.toENNReal_ne_zero_iff.1 (ENNReal.inv_ne_top.1 hω.ne)
  set X := limsup (fun α ↦
      (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ∂Q) /
    (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
  -- Step 1: `K → ∞` in the bound for the rate `c * min L K`
  have hXc : ∀ c : ℝ, 0 < c → c < 1 → X ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q := by
    intro c hc hc1
    refine ge_of_tendsto (f := fun K : ℝ ↦ (ENNReal.ofReal c)⁻¹ *
      (∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q + (ENNReal.ofReal K)⁻¹ * Q Set.univ)) (x := atTop) ?_
      ((eventually_gt_atTop 0).mono fun K hK ↦
        limsup_lintegral_hittingAfter_div_log_le_of_min hL hpos hc (h c hc hc1 K hK))
    have hK : Tendsto (fun K : ℝ ↦ (ENNReal.ofReal K)⁻¹ * Q Set.univ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        ((continuous_inv.tendsto _).comp ENNReal.tendsto_ofReal_atTop)
        (.inr (measure_ne_top Q Set.univ))
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hK)
      (.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
  -- Step 2: `c → 1`
  refine ge_of_tendsto (f := fun c : ℝ ↦ (ENNReal.ofReal c)⁻¹ * ∫⁻ ω, (L ω).toENNReal⁻¹ ∂Q)
    (x := 𝓝[<] 1) ?_ ?_
  · have h1 : Tendsto (fun c : ℝ ↦ (ENNReal.ofReal c)⁻¹) (𝓝[<] 1) (𝓝 1) := by
      simpa [Function.comp_def] using (continuous_inv.tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.mul_const h1 (.inr hI)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc using hXc c hc.1 hc.2

/-- **Tests thresholding a growing process stop early, in expectation** [ARR26, Theorem 4.1]. Let
`Q` be a probability measure and `L` a rate such that, for every real `0 < c < L`, there is an
index `N ω` of finite mean under `Q` after which `c n ≤ log (E n ω)` almost surely (the
integrable convergence of [ARR26]). Then the first time `τ α` at which `E` reaches `α⁻¹`
satisfies `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / L`. The rate may be `⊤`, where the bound
is `0`. For an e-process growing at the rate `KL_inf(Q, S)` of the smallest relative entropy from
`Q` to the null, this attains the lower bound on the expected number of observations of a
sequential test of level `α`. -/
theorem limsup_lintegral_hittingAfter_div_log_le {Q : Measure Ω} [IsProbabilityMeasure Q]
    {L : EReal} (h : ∀ c : ℝ, 0 < c → (c : EReal) < L → ∃ N : Ω → ℕ,
      ∫⁻ ω, (N ω : ℝ≥0∞) ∂Q ≠ ∞ ∧
        ∀ᵐ ω ∂Q, ∀ k ≥ N ω, ((c * k : ℝ) : EReal) ≤ ENNReal.log (E k ω)) :
    limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (E · ω) (Set.Ici α⁻¹) 0) ∂Q) /
      (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤ L.toENNReal⁻¹ := by
  rcases le_or_gt L 0 with hL | hL
  · simp [EReal.toENNReal_of_nonpos hL]
  refine (limsup_lintegral_hittingAfter_div_log_le_lintegral_inv (L := fun _ ↦ L)
    aemeasurable_const fun c hc hc1 K hK ↦ ?_).trans_eq (by simp)
  -- `c * min L K` is a real rate `c * m` with `0 < c * m < L`
  set m := (min L K).toReal
  have hm : (m : EReal) = min L K :=
    EReal.coe_toReal_min_coe (EReal.bot_lt_zero.trans hL).ne' K
  have hm0 : 0 < m := by
    rw [← EReal.coe_pos, hm]
    exact lt_min hL (EReal.coe_pos.2 hK)
  have hmL : (m : EReal) ≤ L := by
    rw [hm]
    exact min_le_left _ _
  obtain ⟨N, hN, hNE⟩ := h (c * m) (by positivity)
    ((EReal.coe_lt_coe_iff.2 (mul_lt_of_lt_one_left hm0 hc1)).trans_le hmL)
  refine ne_top_of_le_ne_top hN (lintegral_mono_ae (hNE.mono fun ω hω ↦ ?_))
  have := toENNReal_encard_setOf_log_lt_le hω
  simpa only [← hm, ← EReal.coe_mul, mul_right_comm c m] using this

/-! ### Products of independent factors -/

/-- **A product reaches a level no later than a sum below its logarithm.** Let `X k` be real numbers
with `X k ≤ log (F k)` at the point `ω`, for factors `F k` with values in `ℝ≥0∞`. For `c > 1`, the
first number `n ≥ 1` of factors whose product `∏ k < n, F k` is at least `c` is at most the first
`n ≥ 0` for which the sum `∑ k < n, X k` is at least `log c`. -/
theorem hittingAfter_prod_le_hittingAfter_sum {F : ℕ → Ω → ℝ≥0∞} {X : ℕ → Ω → ℝ} {ω : Ω}
    (h : ∀ k, (X k ω : EReal) ≤ ENNReal.log (F k ω)) {c : ℝ} (hc : 1 < c) :
    Function.hittingAfter (fun n ↦ ∏ k ∈ Finset.range n, F k ω) (Set.Ici (ENNReal.ofReal c)) 1 ≤
      Function.hittingAfter (fun n ↦ ∑ k ∈ Finset.range n, X k ω) (Set.Ici (Real.log c)) 0 := by
  rcases eq_or_ne (Function.hittingAfter (fun n ↦ ∑ k ∈ Finset.range n, X k ω)
      (Set.Ici (Real.log c)) 0) ⊤ with htop | htop
  · rw [htop]
    exact le_top
  have hsum := Set.mem_Ici.1 (Function.hittingAfter_mem_of_ne_top htop)
  rw [← WithTop.natCast_untopA htop]
  set n := (Function.hittingAfter (fun n ↦ ∑ k ∈ Finset.range n, X k ω)
    (Set.Ici (Real.log c)) 0).untopA
  -- the sum of no term is `0 < log c`
  have hn : n ≠ 0 := fun hn ↦ (Real.log_pos hc).not_ge (by simpa [hn] using hsum)
  refine Function.hittingAfter_le_of_mem (Nat.one_le_iff_ne_zero.2 hn)
    (Set.mem_Ici.2 (ENNReal.log_le_log_iff.1 ?_))
  calc ENNReal.log (ENNReal.ofReal c)
  _ = (Real.log c : EReal) := ENNReal.log_ofReal_of_pos (one_pos.trans hc)
  _ ≤ ((∑ k ∈ Finset.range n, X k ω : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hsum
  _ = ∑ k ∈ Finset.range n, (X k ω : EReal) := EReal.coe_finsetSum _ _
  _ ≤ ∑ k ∈ Finset.range n, ENNReal.log (F k ω) := Finset.sum_le_sum fun k _ ↦ h k
  _ = ENNReal.log (∏ k ∈ Finset.range n, F k ω) := (ENNReal.log_prod _ _).symm

/-- **Wald's bound for a product of independent factors.** Let `F k` be independent random variables
with values in `ℝ≥0∞`, whose logarithms truncated at a level `C`, `min (log (F k)) C`, have means at
least `a > 0`, as Statlib's extended integral. The first number `n ≥ 1` of factors whose product
`∏ k < n, F k` is at least `b`, for a level `b ≥ 1`, has expectation at most `(log b + C) / a`. For
factors at most `exp C`, the truncated logarithm is the logarithm. The factors need not be
identically distributed, and may be infinite. The hypothesis on the means forces them to be almost
surely nonzero. -/
theorem iIndepFun.lintegral_hittingAfter_prod_le_of_le_eintegral_min {μ : Measure Ω}
    {F : ℕ → Ω → ℝ≥0∞} (hF : iIndepFun F μ) (hFm : ∀ k, Measurable (F k)) {a C : ℝ} (ha : 0 < a)
    (haF : ∀ k, (a : EReal) ≤ ∫ᵉ ω, min (ENNReal.log (F k ω)) C ∂μ) {b : ℝ} (hb : 1 ≤ b) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (fun n ↦ ∏ k ∈ Finset.range n, F k ω)
      (Set.Ici (ENNReal.ofReal b)) 1) ∂μ ≤ ENNReal.ofReal ((Real.log b + C) / a) := by
  have := hF.isProbabilityMeasure
  -- the truncated logarithms `X k`, as real numbers
  set g : ℝ≥0∞ → EReal := fun x ↦ min (ENNReal.log x) C
  have hgm : Measurable g := ENNReal.measurable_log.min measurable_const
  have hgle (x : ℝ≥0∞) : g x ≤ C := min_le_right _ _
  have hgFm (k : ℕ) : AEMeasurable (fun ω ↦ g (F k ω)) μ := (hgm.comp (hFm k)).aemeasurable
  set X : ℕ → Ω → ℝ := fun k ω ↦ (g (F k ω)).toReal
  have hbot (k : ℕ) : ∫ᵉ ω, g (F k ω) ∂μ ≠ ⊥ := ((EReal.bot_lt_coe a).trans_le (haF k)).ne'
  have htop (k : ℕ) : ∫ᵉ ω, g (F k ω) ∂μ ≠ ⊤ :=
    (eintegral_lt_top_of_le (ae_of_all _ fun ω ↦ hgle _) (EReal.coe_ne_top C)).ne
  have haX (k : ℕ) : a ≤ ∫ ω, X k ω ∂μ := EReal.coe_le_coe_iff.1
    ((haF k).trans_eq (eintegral_eq_integral_toReal (hgFm k) (hbot k) (htop k)))
  have hXF : ∀ᵐ ω ∂μ, ∀ k, (X k ω : EReal) = g (F k ω) := ae_all_iff.2 fun k ↦ by
    filter_upwards [ae_ne_bot_of_eintegral_ne_bot (hgFm k) (hbot k)] with ω hω
    exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hgle _)) hω
  have hXC (k : ℕ) : ∀ᵐ ω ∂μ, X k ω ≤ C :=
    hXF.mono fun ω hω ↦ EReal.coe_le_coe_iff.1 ((hω k).trans_le (hgle _))
  -- for `c > b`, the product reaches `b` no later than the sum of the `X k` reaches `log c`
  have key (c : ℝ) (hbc : b < c) :
      ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (fun n ↦ ∏ k ∈ Finset.range n, F k ω)
        (Set.Ici (ENNReal.ofReal b)) 1) ∂μ ≤
        ENNReal.ofReal ((Real.log c + C) / a) := by
    refine (lintegral_mono_ae (hXF.mono fun ω hω ↦ ENat.toENNReal_le.2 ?_)).trans
      ((hF.comp (fun _ x ↦ (g x).toReal) fun _ ↦ hgm.ereal_toReal).lintegral_hittingAfter_sum_le
        (fun k ↦ (hgm.comp (hFm k)).ereal_toReal) ha haX hXC (Real.log c))
    exact (Function.hittingAfter_set_antitone _ _
      (Set.Ici_subset_Ici.2 (ENNReal.ofReal_le_ofReal hbc.le))).trans
        (hittingAfter_prod_le_hittingAfter_sum (fun k ↦ (hω k).trans_le (min_le_left _ _))
          (hb.trans_lt hbc))
  -- let `c` decrease to `b`
  have hlim : Tendsto (fun c ↦ ENNReal.ofReal ((Real.log c + C) / a)) (𝓝[>] b)
      (𝓝 (ENNReal.ofReal ((Real.log b + C) / a))) :=
    ENNReal.tendsto_ofReal ((((Real.continuousAt_log (by linarith)).tendsto.mono_left
      nhdsWithin_le_nhds).add_const C).div_const a)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-! ### Products of independent, identically distributed factors -/

section IID

variable {μ : Measure Ω} {X : ℕ → Ω → ℝ≥0∞}

/-- The product of i.i.d. factors that are almost surely positive and finite reaches `α⁻¹` after
`log (1/α) / D` steps in expectation to first order, with `D = 𝔼[(log X)⁺] - 𝔼[(log X)⁻]`: its
logarithm is a random walk, and this is the elementary renewal theorem for first passage
times. -/
private lemma iIndepFun.tendsto_lintegral_hittingAfter_prod_div_log_of_ae_ne_top
    (hX : iIndepFun X μ) (hXm : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hX0 : ∀ᵐ ω ∂μ, ∀ j, X j ω ≠ 0)
    (hXtop : ∀ᵐ ω ∂μ, ∀ j, X j ω ≠ ∞)
    (hqp : ∫⁻ ω, (-ENNReal.log (X 0 ω)).toENNReal ∂μ < ∫⁻ ω, (ENNReal.log (X 0 ω)).toENNReal ∂μ) :
    Tendsto (fun α ↦ (∫⁻ ω, ENat.toENNReal
      (Function.hittingAfter (fun n ↦ ∏ k ∈ Finset.range n, X k ω) (Set.Ici α⁻¹) 0) ∂μ) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, (ENNReal.log (X 0 ω)).toENNReal ∂μ -
        ∫⁻ ω, (-ENNReal.log (X 0 ω)).toENNReal ∂μ)⁻¹) := by
  -- the increments `log (X j)` of the random walk, in `ℝ`
  set g : ℝ≥0∞ → ℝ := fun x ↦ (ENNReal.log x).toReal
  have hgm : Measurable g := ENNReal.measurable_log.ereal_toReal
  have hY : iIndepFun (fun j ω ↦ g (X j ω)) μ := hX.comp (fun _ ↦ g) fun _ ↦ hgm
  have hp : ∫⁻ ω, ENNReal.ofReal (g (X 0 ω)) ∂μ = ∫⁻ ω, (ENNReal.log (X 0 ω)).toENNReal ∂μ :=
    lintegral_congr_ae (hXtop.mono fun ω hω ↦
      (EReal.toENNReal_of_ne_top (by simpa using hω 0)).symm)
  have hq : ∫⁻ ω, ENNReal.ofReal (-g (X 0 ω)) ∂μ =
      ∫⁻ ω, (-ENNReal.log (X 0 ω)).toENNReal ∂μ := by
    refine lintegral_congr_ae (hX0.mono fun ω hω ↦ ?_)
    have hω' : -ENNReal.log (X 0 ω) ≠ ⊤ := by simpa using hω 0
    simp only [g]
    rw [EReal.toENNReal_of_ne_top hω', EReal.toReal_neg_eq]
  have hlim := (hY.tendsto_lintegral_hittingAfter_sum_div (fun j ↦ hgm.comp (hXm j))
    (fun j ↦ (hident j).comp hgm) (hq.trans_lt (hqp.trans_eq hp.symm))).comp
    ENNReal.tendsto_toReal_log_inv_nhdsGT_zero
  rw [hp, hq] at hlim
  refine hlim.congr' ?_
  -- for `α ∈ (0, 1)`, the product reaches `α⁻¹` when the walk reaches `log (1/α)`
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩
  rw [Function.comp_apply, EReal.toENNReal_of_ne_top (by simpa using hα0.ne')]
  congr 1
  refine lintegral_congr_ae ((hX0.and hXtop).mono fun ω hω ↦ ?_)
  refine congrArg ENat.toENNReal (Function.hittingAfter_congr fun k _ ↦ ?_)
  rw [Set.mem_Ici, Set.mem_Ici, ENNReal.le_prod_iff_toReal_log_le_sum
    (fun j _ ↦ ⟨hω.1 j, hω.2 j⟩) (ENNReal.inv_ne_zero.2 hα1.ne_top) (ENNReal.inv_ne_top.2 hα0.ne')]

/-- The product of i.i.d. almost surely nonzero factors that are infinite with positive
probability reaches every level after a number of steps of finite mean, the first time a factor
is infinite, so that `𝔼[τ α] / log (1/α) → 0`. -/
private lemma iIndepFun.tendsto_lintegral_hittingAfter_prod_div_log_of_measure_ne_zero
    (hX : iIndepFun X μ) (hXm : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hX0 : ∀ᵐ ω ∂μ, ∀ j, X j ω ≠ 0)
    (htop : μ {ω | X 0 ω = ∞} ≠ 0) :
    Tendsto (fun α ↦ (∫⁻ ω, ENat.toENNReal
      (Function.hittingAfter (fun n ↦ ∏ k ∈ Finset.range n, X k ω) (Set.Ici α⁻¹) 0) ∂μ) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) (𝓝 0) := by
  have := hX.isProbabilityMeasure
  -- the walk `Z` of the indicators of the infinite factors, of positive drift
  set z : ℝ≥0∞ → ℝ := ({∞} : Set ℝ≥0∞).indicator 1
  have hzm : Measurable z := measurable_const.indicator (measurableSet_singleton ∞)
  have hz0 (x : ℝ≥0∞) : 0 ≤ z x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hZm (j : ℕ) : Measurable fun ω ↦ z (X j ω) := hzm.comp (hXm j)
  have hZpos : ∫⁻ ω, ENNReal.ofReal (-z (X 0 ω)) ∂μ < ∫⁻ ω, ENNReal.ofReal (z (X 0 ω)) ∂μ := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (-z (X 0 ω)) ∂μ = 0 :=
      (lintegral_congr fun ω ↦ ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hz0 _))).trans
        lintegral_zero
    have h2 : ∫⁻ ω, ENNReal.ofReal (z (X 0 ω)) ∂μ = μ {ω | X 0 ω = ∞} := by
      rw [← lintegral_indicator_one (measurableSet_eq_fun (hXm 0) measurable_const)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : X 0 ω = ∞ <;> simp [z, hω]
    rw [h1, h2]
    exact pos_iff_ne_zero.2 htop
  -- its first passage time `G` above `1` has a finite mean, so it is finite almost surely
  set G := fun ω ↦ Function.hittingAfter (fun k ↦ ∑ j ∈ Finset.range k, z (X j ω)) (Set.Ici (1 : ℝ))
      0
  have hGint : ∫⁻ ω, ENat.toENNReal (G ω) ∂μ ≠ ∞ :=
    ((hX.comp (fun _ ↦ z) fun _ ↦ hzm).lintegral_hittingAfter_sum_lt_top hZm
      (fun j ↦ (hident j).comp hzm) hZpos 1).ne
  have hGm : Measurable fun ω ↦ ENat.toENNReal (G ω) := Measurable.of_discrete.comp
    ((measurable_hittingAfter_coord measurableSet_Ici 0).comp
      (.of_eval fun k ↦ Finset.measurable_sum _ fun j _ ↦ hZm j))
  have hGfin : ∀ᵐ ω ∂μ, G ω ≠ ⊤ := by
    filter_upwards [ae_lt_top hGm hGint] with ω hω hG
    exact hω.ne (by rw [hG]; exact ENat.toENNReal_top)
  -- from the time `G` on, the product is infinite, at every rate
  have hlim := limsup_lintegral_hittingAfter_div_log_le
    (E := fun n ω ↦ ∏ k ∈ Finset.range n, X k ω) (Q := μ) (L := ⊤)
    fun c _ _ ↦ ⟨fun ω ↦ (G ω).untopA, ne_top_of_le_ne_top hGint (lintegral_mono fun ω ↦
      WithTop.natCast_untopA_le_toENNReal (G ω)), ?_⟩
  · rw [EReal.toENNReal_top, ENNReal.inv_top] at hlim
    exact tendsto_of_le_liminf_of_limsup_le bot_le hlim
  · filter_upwards [hGfin, hX0] with ω hG hω0 k hk
    -- some factor before `G ω` is infinite, and the others are nonzero
    have hmem : (1 : ℝ) ≤ ∑ j ∈ Finset.range (G ω).untopA, z (X j ω) :=
      Function.hittingAfter_mem_of_ne_top hG
    obtain ⟨j, hj, hzj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one_pos.trans_le hmem).ne'
    have hXj : X j ω = ∞ := Set.mem_singleton_iff.1 (Set.mem_of_indicator_ne_zero hzj)
    have hjk : j ∈ Finset.range k := Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hk)
    rw [← Finset.mul_prod_erase _ _ hjk, hXj,
      ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun i _ ↦ hω0 i), ENNReal.log_top]
    exact le_top

/-- **The expected time for a product of i.i.d. factors to reach a level** [ARR26, Theorem 4.1].
Let `X j` be independent, identically distributed random variables with values in `ℝ≥0∞`, whose
logarithm has a positive mean `D = 𝔼[log (X 0)]`, in `(0, ∞]`, as Statlib's extended integral.
The first time `τ α` at which the product `∏ k < n, X k` reaches `α⁻¹` satisfies
`𝔼[τ α] / log (1/α) → 1 / D` as `α → 0`, with `1 / ∞ = 0`. No moment is assumed beyond the
finiteness of the mean of the negative part of `log (X 0)`, which `D > 0` contains. When the
factors are the values `e (ω k)` of an e-variable `e` for a null at i.i.d. observations, the
products form an e-process for the i.i.d. null (`ProbabilityTheory.IsEVar.isEProcess_prod_piLT`)
and `τ α` is a sequential test of level `α`. -/
theorem iIndepFun.tendsto_lintegral_hittingAfter_prod_div_log (hX : iIndepFun X μ)
    (hXm : ∀ j, Measurable (X j)) (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hpos : 0 < ∫ᵉ ω, ENNReal.log (X 0 ω) ∂μ) :
    Tendsto (fun α ↦ (∫⁻ ω, ENat.toENNReal
      (Function.hittingAfter (fun n ↦ ∏ k ∈ Finset.range n, X k ω) (Set.Ici α⁻¹) 0) ∂μ) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
      (𝓝 (∫ᵉ ω, ENNReal.log (X 0 ω) ∂μ).toENNReal⁻¹) := by
  -- the mean of the logarithm is the difference of the means of its positive and negative parts
  set p := ∫⁻ ω, (ENNReal.log (X 0 ω)).toENNReal ∂μ
  set q := ∫⁻ ω, (-ENNReal.log (X 0 ω)).toENNReal ∂μ
  have hD : ∫ᵉ ω, ENNReal.log (X 0 ω) ∂μ = (p : EReal) - q := by rw [eintegral]
  have hqp : q < p := by
    by_contra h
    push Not at h
    exact hpos.not_ge (hD ▸ EReal.sub_nonpos.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h))
  rw [hD, EReal.coe_ennreal_sub_toENNReal]
  -- the factors are almost surely nonzero, since the negative part of `log (X 0)` has a finite mean
  have hlogm : Measurable fun ω ↦ (-ENNReal.log (X 0 ω)).toENNReal :=
    ((hXm 0).ennreal_log.neg).ereal_toENNReal
  have hX0 : ∀ᵐ ω ∂μ, ∀ j, X j ω ≠ 0 := by
    refine ae_all_iff.2 fun j ↦ ((hident j).ae_ne_iff 0).2 ?_
    filter_upwards [ae_lt_top hlogm (hqp.trans_le le_top).ne] with ω hω (h0 : X 0 ω = 0)
    simp [h0] at hω
  by_cases htop : μ {ω | X 0 ω = ∞} = 0
  · refine hX.tendsto_lintegral_hittingAfter_prod_div_log_of_ae_ne_top hXm hident hX0
      (ae_all_iff.2 fun j ↦ ((hident j).ae_ne_iff ∞).2 ?_) hqp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 htop] with ω hω
    simpa using hω
  · -- the logarithm has an infinite positive part, and the limit is `0`
    have hp : p = ⊤ := by
      refine eq_top_iff.2 ?_
      calc ⊤ = ∫⁻ ω, {ω | X 0 ω = ∞}.indicator (fun _ ↦ ⊤) ω ∂μ := by
            rw [lintegral_indicator_const (measurableSet_eq_fun (hXm 0) measurable_const),
              ENNReal.top_mul htop]
      _ ≤ p := lintegral_mono fun ω ↦ by
            by_cases hω : X 0 ω = ∞ <;> simp [hω]
    rw [hp, ENNReal.top_sub (hqp.trans_eq hp).ne, ENNReal.inv_top]
    exact hX.tendsto_lintegral_hittingAfter_prod_div_log_of_measure_ne_zero hXm hident hX0 htop

end IID

end ProbabilityTheory
