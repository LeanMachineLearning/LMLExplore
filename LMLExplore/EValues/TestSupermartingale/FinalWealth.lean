/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Positive e-variables are final wealths of betting sequences

Let `ℱ` be a filtration indexed by `ℕ`. A gambler who bets in the rounds `k < t`, with bets `E k`
that are known at time `k + 1` and are conditional e-variables given `ℱ k`, has the wealth
`∏ k < t, E k` at time `t`, which is an e-variable (`ProbabilityTheory.isTestSupermartingale_prod`).
This file proves a converse at every outcome, and not only almost surely: a function `V` that is
known at time `t ≥ 1`, has values in `(0, ∞]`, and is a conditional e-variable given `ℱ 0`, is the
wealth at time `t` of such a gambler.

The equality everywhere matters when the wealth is studied under an alternative that is not
absolutely continuous with respect to the null, as for the exponents of the type II error
(`LMLExplore.EValues.ErrorExponent.Sequential`).

## Main statements

* `ProbabilityTheory.IsCondEVar.exists_prod_range_eq`: under a finite measure `P`, an
  `ℱ t`-measurable conditional e-variable given `ℱ 0`, with values in `(0, ∞]` and `t ≥ 1`, is a
  product of `t` bets, at every outcome.

## Implementation notes

The bets are the ratios of the successive conditional expectations of `V`, in versions with values
in `(0, ∞)` everywhere, starting from `1`. The proof is adapted from
`EValuesResearch/Results/ErrorExponent.lean` in `RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {V : Ω → ℝ≥0∞}

/-- **Positive e-variables are final wealths.** Let `P` be a finite measure and `t ≥ 1`. If `V` is
`ℱ t`-measurable with values in `(0, ∞]`, and `V` is a conditional e-variable given `ℱ 0`, then
`V = ∏ k < t, E k` at every outcome, for bets `E k` that are `ℱ (k + 1)`-measurable conditional
e-variables given `ℱ k`. -/
theorem IsCondEVar.exists_prod_range_eq [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {t : ℕ}
    (ht : t ≠ 0) (hV : Measurable[ℱ t] V) (hV0 : IsCondEVar V (ℱ 0) {P}) (hV_pos : ∀ ω, V ω ≠ 0) :
    ∃ E : ℕ → Ω → ℝ≥0∞, (∀ k, Measurable[ℱ (k + 1)] (E k)) ∧
      (∀ k, IsCondEVar (E k) (ℱ k) {P}) ∧ ∀ ω, ∏ k ∈ range t, E k ω = V ω := by
  -- the conditional expectations of `V`, in versions with values in `(0, ∞)`, starting from `1`
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    if n = 0 then 1 else if n < t then
      if P⁻[V|ℱ n] ω ∈ ({0, ∞} : Set ℝ≥0∞) then 1 else P⁻[V|ℱ n] ω
    else V ω
  have hM0 : M 0 = 1 := by ext; simp [M]
  have hMt : M t = V := by ext; simp [M, ht]
  have hM_meas (n : ℕ) : Measurable[ℱ n] (M n) := by
    simp only [M]
    split_ifs with h0 hn
    · exact measurable_const
    · exact .ite (measurable_condLExp _ _ _ (Set.toFinite _).measurableSet) measurable_const
        (measurable_condLExp _ _ _)
    · exact hV.mono (ℱ.mono (not_lt.1 hn)) le_rfl
  have hM_pos {n : ℕ} (hn : n < t) (ω : Ω) : M n ω ≠ 0 ∧ M n ω ≠ ∞ := by
    simp only [M, hn, ite_true]
    split_ifs with h0 h
    · simp
    · simp
    · simpa using h
  have hM_eq (n : ℕ) (hn0 : n ≠ 0) : M n =ᵐ[P] P⁻[V|ℱ n] := by
    rcases lt_or_ge n t with hn | hn
    · have hV_int : ∫⁻ ω, V ω ∂P ≠ ∞ := by
        simpa using ((hV0.setLIntegral_le P rfl _ .univ).trans_lt (measure_lt_top P _)).ne
      have h_ne_zero : ∀ᵐ ω ∂P, P⁻[V|ℱ n] ω ≠ 0 :=
        (withDensity_absolutelyContinuous' hV0.measurable.aemeasurable
          (.of_forall hV_pos)).ae_le (TauCeti.MeasureTheory.condLExp_ne_zero_withDensity (ℱ.le n))
      filter_upwards [h_ne_zero, condLExp_ne_top (mΩ := ℱ n) hV_int] with ω h1 h2
      simp [M, hn0, hn, h1, h2]
    · rw [condLExp_eq_self (ℱ.le n) P (hV.mono (ℱ.mono hn) le_rfl)]
      exact .of_forall fun ω ↦ by simp [M, hn0, not_lt.2 hn]
  have hM_int (n : ℕ) (hn0 : n ≠ 0) (s : Set Ω) (hs : MeasurableSet[ℱ n] s) :
      ∫⁻ ω in s, M n ω ∂P = ∫⁻ ω in s, V ω ∂P := by
    rw [lintegral_congr_ae (ae_restrict_of_ae (hM_eq n hn0)), setLIntegral_condLExp (ℱ.le n) _ _ hs]
  have hM : IsENNSupermartingale M ℱ {P} := by
    refine ⟨hM_meas, fun μ hμ n s hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hμ, hM_int (n + 1) n.succ_ne_zero s (ℱ.mono n.le_succ s hs)]
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa [hM0] using hV0.setLIntegral_le P rfl s hs
    · exact (hM_int n hn0 s hs).ge
  refine ⟨fun k ω ↦ M (k + 1) ω / M k ω,
    fun k ↦ (hM_meas (k + 1)).div ((hM_meas k).mono (ℱ.mono k.le_succ) le_rfl),
    fun k ↦ hM.isCondEVar_div k, fun ω ↦ ?_⟩
  have hprod (n : ℕ) (hn : n ≤ t) : ∏ k ∈ range n, M (k + 1) ω / M k ω = M n ω := by
    induction n with
    | zero => simp [hM0]
    | succ n ih =>
      rw [prod_range_succ, ih (by lia), ENNReal.mul_div_cancel (hM_pos hn ω).1 (hM_pos hn ω).2]
  rw [hprod t le_rfl, hMt]

end ProbabilityTheory
