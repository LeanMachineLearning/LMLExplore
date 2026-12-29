/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ErrorExponent.Basic
public import Mathlib.Probability.HasLaw
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Probability.IdentDistrib
import LMLExplore.Probability.Independence.Integration
import LMLExplore.Probability.LargeDeviations.PartialSums

/-!
# The type II errors of a product of independent bets

An e-variable `E` for a null hypothesis is applied to independent observations of law `Q`, and the
test of level `α` rejects when the product `W t` of the first `t` values exceeds `1 / α`. Its type
II error is `P(W t ≤ 1 / α)` at the time `t`, and `P(∀ n ≤ t, W n ≤ 1 / α)` if the test may reject
at every time up to `t`. Forré [For26] bounds the exponential rate of the first error from below by
the Chernoff–Stein exponent `Λ(E) = ⨆ s ≥ 0, -log (∫⁻ E ^ (-s) ∂Q)`. This file proves that both
errors have the exponent `Λ(E)`, for every e-variable, with no condition on the moments of `log E`,
on the sign of its mean, or on `Q {E = 0}`.

The statements are about independent random variables `Y i` with the law of a function `E` under
`Q`. The exponents need `E < ∞` almost everywhere, which holds for an e-variable if `Q` is
absolutely continuous with respect to the null, that is, if the events that are null for every law
of the null are null for `Q`.

At a fixed time `t ≠ 0`, for `0 < α ≤ 1`, the errors satisfy [EVR26, Note 65, (4.1)]

  `P(W t ≤ 1) / t ≤ P(∀ n ≤ t, W n ≤ 1 / α) ≤ P(W t ≤ 1 / α)`
  `P(W t ≤ 1 / α) ≤ ⨅ s ≥ 0, α ^ (-s) * (∫⁻ E ^ (-s) ∂Q) ^ t`.

The inequality between the two errors is an inclusion of events. The first and the last bounds are
general facts about products of independent variables, applied at the threshold `1 / α`:
`ProbabilityTheory.iIndepFun.measure_prod_le_one_div_le_measure_forall`, from the cycle lemma, and
`ProbabilityTheory.iIndepFun.measure_prod_le_le_iInf`, from Markov's inequality.

## Main statements

* `ProbabilityTheory.iIndepFun.chernoffSteinExponent_prod`: the exponent of a product of `n`
  of the variables is `n * Λ(E)`.
* `ProbabilityTheory.iIndepFun.tendsto_neg_log_measure_prod_le_inv_div`,
  `ProbabilityTheory.iIndepFun.tendsto_neg_log_measure_forall_prod_le_inv_div`: the two type II
  errors have the exponent `Λ(E)`.
* `ProbabilityTheory.IsEVar.tendsto_neg_log_measure_prod_le_inv_div`,
  `ProbabilityTheory.IsEVar.tendsto_neg_log_measure_forall_prod_le_inv_div`: the same for an
  e-variable applied to independent observations.

## Implementation notes

The upper bound on the errors is Markov's inequality for a negative power of the product. The lower
bound is Chernoff's theorem for the event that all the partial products are at most `1`, which
follows from the cycle lemma
(`ProbabilityTheory.iIndepFun.tendsto_log_measure_forall_prod_le_one_div`). If `E` is `0` with
positive probability, the errors are bounded from below by this probability and all the exponents
are `0`.

The proofs are adapted from `EValuesResearch/Results/ErrorExponent.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [For26] P. Forré, *The type-II error of test supermartingales: e-power versus the Chernoff–Stein
  exponent*, arXiv:2609.27765.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65.
-/

public section

open MeasureTheory Filter Finset ExpGrowth
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {P : Measure Ω}
  {Q : Measure 𝓧} {Y : ℕ → Ω → ℝ≥0∞} {E : 𝓧 → ℝ≥0∞} {α : ℝ≥0∞}

/-- The **Chernoff–Stein exponent of a product of independent bets** with the law of `E` under `Q`
is the number of bets times the exponent of `E` [For26]. -/
theorem iIndepFun.chernoffSteinExponent_prod {ι : Type*} {Y : ι → Ω → ℝ≥0∞} (hY : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) E P Q) (s : Finset ι) :
    chernoffSteinExponent (fun ω ↦ ∏ i ∈ s, Y i ω) P = #s * chernoffSteinExponent E Q := by
  simp_rw [chernoffSteinExponent_def, hY.lintegral_prod_rpow hident, ENNReal.log_pow,
    ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  rw [← mul_neg, EReal.toENNReal_mul (by positivity), ← ENNReal.toEReal_natCast,
    EReal.toENNReal_coe]

/-! ### The exponents -/

/-- The upper exponential growth of the type II error at a fixed time is at most `-Λ(E)`. -/
private lemma expGrowthSup_measure_prod_le_inv_le (hY : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) E P Q) (hα0 : α ≠ 0) (hα : α ≠ ∞) :
    expGrowthSup (fun t ↦ P {ω | ∏ i ∈ range t, Y i ω ≤ α⁻¹}) ≤
      -(chernoffSteinExponent E Q : EReal) := by
  have hP := hY.isProbabilityMeasure
  rw [← (hident 0).chernoffSteinExponent_eq, neg_coe_chernoffSteinExponent,
    ← ENNReal.logOrderIso_apply, OrderIso.map_iInf]
  refine le_iInf fun s ↦ ?_
  have h0 : α⁻¹ ^ (s : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hα0, hα]
  have htop : α⁻¹ ^ (s : ℝ) ≠ ∞ := by simp [ENNReal.rpow_eq_top_iff, hα0, hα]
  refine (expGrowthSup_monotone fun t ↦ ((hY.measure_prod_le_le_iInf
    (fun i ↦ (hident i).trans (hident 0).symm) (ENNReal.inv_ne_zero.2 hα) (ENNReal.inv_ne_top.2 hα0)
    (range t)).trans (iInf_le _ s)).trans_eq (by rw [card_range])).trans ?_
  exact (tendsto_log_div_iff_expGrowth.1
    ((tendsto_log_const_mul_div_iff h0 htop).2 (tendsto_log_pow_div _))).2

/-- The lower exponential growth of the type II error of the test that may reject at every time is
at least `-Λ(E)`. -/
private lemma le_expGrowthInf_measure_forall_prod_le_inv (hY : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) E P Q) (hE : ∀ᵐ x ∂Q, E x ≠ ∞) (hα : α ≤ 1) :
    -(chernoffSteinExponent E Q : EReal) ≤
      expGrowthInf fun t ↦ P {ω | ∀ n ≤ t, ∏ i ∈ range n, Y i ω ≤ α⁻¹} := by
  have hP := hY.isProbabilityMeasure
  have hα' : 1 ≤ α⁻¹ := ENNReal.one_le_inv.2 hα
  by_cases h0 : ∀ᵐ x ∂Q, E x ≠ 0
  · -- Chernoff's theorem for all the partial products
    have hY0 : ∀ᵐ ω ∂P, Y 0 ω ≠ 0 := ((hident 0).ae_ne_iff 0).2 h0
    have hYtop : ∀ᵐ ω ∂P, Y 0 ω ≠ ∞ := ((hident 0).ae_ne_iff ∞).2 hE
    have h := (tendsto_log_div_iff_expGrowth.1 (hY.tendsto_log_measure_forall_prod_le_one_div
      (fun i ↦ (hident i).trans (hident 0).symm) hY0)).1
    rw [Measure.restrict_eq_self_of_ae_mem hYtop, ← neg_coe_chernoffSteinExponent,
      (hident 0).chernoffSteinExponent_eq] at h
    refine h.trans (expGrowthInf_monotone fun t ↦ measure_mono fun ω hω n hn ↦ ?_)
    exact (hω n hn).trans hα'
  · -- the first factor, and then every product, is `0` with positive probability
    have hc : P {ω | Y 0 ω = 0} ≠ 0 := fun h ↦
      h0 (((hident 0).ae_ne_iff 0).1 (measure_eq_zero_iff_ae_notMem.1 h))
    refine (show -(chernoffSteinExponent E Q : EReal) ≤ 0 by
      simpa using EReal.coe_ennreal_nonneg _).trans ?_
    rw [← expGrowthInf_const hc (measure_ne_top _ _)]
    refine expGrowthInf_monotone fun t ↦ measure_mono fun ω hω n _ ↦ ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hα'
    · rw [prod_eq_zero (mem_range.2 hn) hω]
      exact zero_le

/-- The type II error at the time `t` is at least the error of the test that may reject at every
time up to `t`. -/
private lemma measure_forall_prod_le_inv_le (P : Measure Ω) (Y : ℕ → Ω → ℝ≥0∞) (α : ℝ≥0∞) :
    (fun t ↦ P {ω | ∀ n ≤ t, ∏ i ∈ range n, Y i ω ≤ α⁻¹}) ≤
      fun t ↦ P {ω | ∏ i ∈ range t, Y i ω ≤ α⁻¹} :=
  fun t ↦ measure_mono fun _ hω ↦ hω t le_rfl

/-- **The exponent of the type II error at a fixed time.** Let `Y i` be independent with the law of
`E` under `Q`, with `E < ∞` almost everywhere. For every level `0 < α ≤ 1`,
`-(1 / t) log P(∏ i < t, Y i ≤ 1 / α)` tends to the Chernoff–Stein exponent `Λ(E)`, in `[0, ∞]`
[EVR26, Note 65, Theorem 4.1]. -/
theorem iIndepFun.tendsto_neg_log_measure_prod_le_inv_div (hY : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) E P Q) (hE : ∀ᵐ x ∂Q, E x ≠ ∞) (hα0 : α ≠ 0) (hα : α ≤ 1) :
    Tendsto (fun t : ℕ ↦ -(ENNReal.log (P {ω | ∏ i ∈ range t, Y i ω ≤ α⁻¹}) / t)) atTop
      (𝓝 (chernoffSteinExponent E Q)) := by
  have h := tendsto_log_div_iff_expGrowth.2
    ⟨(le_expGrowthInf_measure_forall_prod_le_inv hY hident hE hα).trans
        (expGrowthInf_monotone (measure_forall_prod_le_inv_le P Y α)),
      expGrowthSup_measure_prod_le_inv_le hY hident hα0 (hα.trans_lt ENNReal.one_lt_top).ne⟩
  simpa using h.neg

/-- **The exponent of the type II error of a test that may reject at every time.** Let `Y i` be
independent with the law of `E` under `Q`, with `E < ∞` almost everywhere. For every level
`0 < α ≤ 1`, `-(1 / t) log P(∀ n ≤ t, ∏ i < n, Y i ≤ 1 / α)` tends to the Chernoff–Stein exponent
`Λ(E)`, in `[0, ∞]` [EVR26, Note 65, Theorem 4.1]. -/
theorem iIndepFun.tendsto_neg_log_measure_forall_prod_le_inv_div (hY : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) E P Q) (hE : ∀ᵐ x ∂Q, E x ≠ ∞) (hα0 : α ≠ 0) (hα : α ≤ 1) :
    Tendsto (fun t : ℕ ↦ -(ENNReal.log (P {ω | ∀ n ≤ t, ∏ i ∈ range n, Y i ω ≤ α⁻¹}) / t)) atTop
      (𝓝 (chernoffSteinExponent E Q)) := by
  have h := tendsto_log_div_iff_expGrowth.2
    ⟨le_expGrowthInf_measure_forall_prod_le_inv hY hident hE hα,
      (expGrowthSup_monotone (measure_forall_prod_le_inv_le P Y α)).trans
        (expGrowthSup_measure_prod_le_inv_le hY hident hα0 (hα.trans_lt ENNReal.one_lt_top).ne)⟩
  simpa using h.neg

/-! ### E-variables along independent observations -/

section EVariable

variable {S : Set (Measure 𝓧)} {X : ℕ → Ω → 𝓧}

/-- **The type II error of an e-variable at a fixed time.** Let `E` be an e-variable for a set of
measures `S`, and let `Q` be absolutely continuous with respect to `S`: every measurable set that is
null for all the members of `S` is null for `Q`. For independent observations `X i` of law `Q` and
every level `0 < α ≤ 1`, `-(1 / t) log P(∏ i < t, E (X i) ≤ 1 / α)` tends to the Chernoff–Stein
exponent of `E` under `Q`, in `[0, ∞]` [EVR26, Note 65, Theorem 4.1]. -/
theorem IsEVar.tendsto_neg_log_measure_prod_le_inv_div (hE : IsEVar E S)
    (hQS : Q.AbsolutelyContinuousSet S) (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hα0 : α ≠ 0) (hα : α ≤ 1) :
    Tendsto (fun t : ℕ ↦ -(ENNReal.log (P {ω | ∏ i ∈ range t, E (X i ω) ≤ α⁻¹}) / t)) atTop
      (𝓝 (chernoffSteinExponent E Q)) :=
  (hX.comp (fun _ ↦ E) fun _ ↦ hE.measurable).tendsto_neg_log_measure_prod_le_inv_div
    (fun i ↦ ((hlaw i).identDistrib .id).comp hE.measurable)
    (hQS.ae_ne_top hE) hα0 hα

/-- **The type II error of an e-variable for a test that may reject at every time.** Let `E` be an
e-variable for a set of measures `S`, and let `Q` be absolutely continuous with respect to `S`:
every measurable set that is null for all the members of `S` is null for `Q`. For independent
observations `X i` of law `Q` and every level `0 < α ≤ 1`,
`-(1 / t) log P(∀ n ≤ t, ∏ i < n, E (X i) ≤ 1 / α)` tends to the Chernoff–Stein exponent of `E`
under `Q`, in `[0, ∞]` [EVR26, Note 65, Theorem 4.1]. -/
theorem IsEVar.tendsto_neg_log_measure_forall_prod_le_inv_div (hE : IsEVar E S)
    (hQS : Q.AbsolutelyContinuousSet S) (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hα0 : α ≠ 0) (hα : α ≤ 1) :
    Tendsto (fun t : ℕ ↦ -(ENNReal.log (P {ω | ∀ n ≤ t, ∏ i ∈ range n, E (X i ω) ≤ α⁻¹}) / t))
      atTop (𝓝 (chernoffSteinExponent E Q)) :=
  (hX.comp (fun _ ↦ E) fun _ ↦ hE.measurable).tendsto_neg_log_measure_forall_prod_le_inv_div
    (fun i ↦ ((hlaw i).identDistrib .id).comp hE.measurable)
    (hQS.ae_ne_top hE) hα0 hα

end EVariable

end ProbabilityTheory
