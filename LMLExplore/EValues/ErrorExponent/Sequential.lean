/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ErrorExponent.Basic
public import LMLExplore.Probability.Martingale.TestSupermartingale
import LMLExplore.EValues.TestSupermartingale.FinalWealth
import LMLExplore.MeasureTheory.Measure.Trim

/-!
# The largest exponent of the type II error of adaptive bets

Let `ℱ` be a filtration indexed by `ℕ`, `P` and `Q` two probability measures, the null and the
alternative, and `E 0, E 1, …` a betting sequence for `P`: each `E k` is known at time `k + 1`, and
is a conditional e-variable given `ℱ k` under `P`. The `t`-step exponent of the bets is
`Λ(W t) / t`, where `W t = ∏ k < t, E k` is the wealth at time `t` and
`Λ(W) = ⨆ s ≥ 0, -log (∫⁻ W ^ (-s) ∂Q)` is the Chernoff–Stein exponent
(`ProbabilityTheory.chernoffSteinExponent`): the probability under `Q` that the wealth is at most
`1 / α` at time `t` is at most `α ^ (-s) * ∫⁻ (W t) ^ (-s) ∂Q` for every `s ≥ 0` [For26].

This file proves that the largest `t`-step exponent is the relative entropy of the null with respect
to the alternative on `ℱ t`, divided by `t`, when the events of `ℱ 0` have probability `0` or `1`
under the null. The bets can depend on the past in every way that `ℱ` allows, and nothing is assumed
on the two laws: they need not be product measures, and the relative entropy can be infinite.

## Main statements

* `ProbabilityTheory.IsTestSupermartingale.chernoffSteinExponent_le_klDiv_trim`: for a test
  supermartingale `M` for a null that contains `P`, the exponent of `M t` under `Q` is at most the
  relative entropy `KL(P|ℱ t ‖ Q|ℱ t)`, for probability measures `P` and `Q`.
* `ProbabilityTheory.iSup_chernoffSteinExponent_prod_eq_klDiv_trim`: for `t ≥ 1` and probability
  measures `P` and `Q`, if the events of `ℱ 0` have probability `0` or `1` under `P`, the supremum
  of `Λ(W t)` over the betting sequences for `P` is `KL(P|ℱ t ‖ Q|ℱ t)`.
* `ProbabilityTheory.iSup_chernoffSteinExponent_prod_div_eq_klDiv_trim_div`: the same result for the
  `t`-step exponents `Λ(W t) / t`.

## Implementation notes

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

open MeasureTheory InformationTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {ℱ : Filtration ℕ mΩ}

/-- **The exponent of a test supermartingale at time `t`.** For a test supermartingale `M` for a set
`S` of measures and a probability measure `Q`, the Chernoff–Stein exponent of `M t` under `Q` is at
most the relative entropy with respect to `Q` of every probability measure `P ∈ S`, for the
restrictions of the two measures to `ℱ t`. -/
theorem IsTestSupermartingale.chernoffSteinExponent_le_klDiv_trim {S : Set (Measure Ω)}
    {M : ℕ → Ω → ℝ≥0∞} (hM : IsTestSupermartingale M ℱ S) (hP : P ∈ S) (t : ℕ) :
    chernoffSteinExponent (M t) Q ≤ klDiv (P.trim (ℱ.le t)) (Q.trim (ℱ.le t)) := by
  have hP' : IsProbabilityMeasure (P.trim (ℱ.le t)) :=
    (isProbabilityMeasure_trim_iff (ℱ.le t)).2 inferInstance
  have hQ' : IsProbabilityMeasure (Q.trim (ℱ.le t)) :=
    (isProbabilityMeasure_trim_iff (ℱ.le t)).2 inferInstance
  have hMt : @IsEVar Ω (ℱ t) (M t) {P.trim (ℱ.le t)} := by
    refine ⟨hM.adapted t, fun μ hμ ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hμ, lintegral_trim (ℱ.le t) (hM.adapted t)]
    exact hM.lintegral_le_one hP t
  rw [← chernoffSteinExponent_trim (ℱ.le t) (hM.adapted t)]
  exact hMt.chernoffSteinExponent_le_klDiv rfl

/-- **The largest exponent of adaptive bets.** Let `P` and `Q` be probability measures such that
every event of `ℱ 0` has probability `0` or `1` under `P`, and let `t ≥ 1`. The supremum, over the
betting sequences for `P`, of the Chernoff–Stein exponent under `Q` of the wealth `∏ k < t, E k` is
the relative entropy `KL(P ‖ Q)` of the restrictions of the two measures to `ℱ t`, infinite values
included. A betting sequence consists of `ℱ (k + 1)`-measurable conditional e-variables `E k` given
`ℱ k`. -/
theorem iSup_chernoffSteinExponent_prod_eq_klDiv_trim
    (hℱ : ∀ s, MeasurableSet[ℱ 0] s → P s = 0 ∨ P s = 1) {t : ℕ} (ht : t ≠ 0) :
    ⨆ (E : ℕ → Ω → ℝ≥0∞) (_ : ∀ k, Measurable[ℱ (k + 1)] (E k))
        (_ : ∀ k, IsCondEVar (E k) (ℱ k) {P}),
      chernoffSteinExponent (fun ω ↦ ∏ k ∈ range t, E k ω) Q =
        klDiv (P.trim (ℱ.le t)) (Q.trim (ℱ.le t)) := by
  refine le_antisymm (iSup₂_le fun E hE_meas ↦ iSup_le fun hE ↦
    (isTestSupermartingale_prod (by simp) hE_meas hE).chernoffSteinExponent_le_klDiv_trim rfl t) ?_
  have hP' : IsProbabilityMeasure (P.trim (ℱ.le t)) :=
    (isProbabilityMeasure_trim_iff (ℱ.le t)).2 inferInstance
  have hQ' : IsProbabilityMeasure (Q.trim (ℱ.le t)) :=
    (isProbabilityMeasure_trim_iff (ℱ.le t)).2 inferInstance
  refine klDiv_le_of_forall_chernoffSteinExponent_le fun V hV ⟨a, ha, haV⟩ ⟨b, hb, hVb⟩ ↦ ?_
  -- `V` is the final wealth of a betting sequence
  have hV' : IsEVar V {P} := by
    refine ⟨hV.measurable.mono (ℱ.le t) le_rfl, fun μ hμ ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hμ, ← lintegral_trim (ℱ.le t) hV.measurable]
    exact hV.lintegral_le_one rfl
  obtain ⟨E, hE_meas, hE, hEV⟩ :=
    (isCondEVar_of_forall_measure_eq_zero_or_one (by simpa using hℱ) hV').exists_prod_range_eq
      ht hV.measurable ha hb haV hVb
  rw [chernoffSteinExponent_trim (ℱ.le t) hV.measurable, ← funext hEV]
  exact le_iSup₂_of_le E hE_meas (le_iSup_of_le hE le_rfl)

/-- **The largest `t`-step exponent of adaptive bets** [EVR26, Note 65, Theorem 4.4]. Let `P` and
`Q` be probability measures such that every event of `ℱ 0` has probability `0` or `1` under `P`, and
let `t ≥ 1`. The supremum, over the betting sequences for `P`, of the `t`-step exponent under `Q`,
which is the Chernoff–Stein exponent of the wealth `∏ k < t, E k` divided by `t`, is
`KL(P ‖ Q) / t`, with the relative entropy of the restrictions of the two measures to `ℱ t`,
infinite values included. -/
theorem iSup_chernoffSteinExponent_prod_div_eq_klDiv_trim_div
    (hℱ : ∀ s, MeasurableSet[ℱ 0] s → P s = 0 ∨ P s = 1) {t : ℕ} (ht : t ≠ 0) :
    ⨆ (E : ℕ → Ω → ℝ≥0∞) (_ : ∀ k, Measurable[ℱ (k + 1)] (E k))
        (_ : ∀ k, IsCondEVar (E k) (ℱ k) {P}),
      chernoffSteinExponent (fun ω ↦ ∏ k ∈ range t, E k ω) Q / t =
        klDiv (P.trim (ℱ.le t)) (Q.trim (ℱ.le t)) / t := by
  simp_rw [← iSup_chernoffSteinExponent_prod_eq_klDiv_trim (Q := Q) hℱ ht, ENNReal.iSup_div]

end ProbabilityTheory
