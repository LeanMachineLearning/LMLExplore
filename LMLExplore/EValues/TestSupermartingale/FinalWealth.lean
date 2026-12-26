/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# Bounded e-variables are final wealths of betting sequences

Let `ℱ` be a filtration indexed by `ℕ`. A gambler who bets in the rounds `k < t`, with bets `E k`
that are known at time `k + 1` and are conditional e-variables given `ℱ k`, has the wealth
`∏ k < t, E k` at time `t`, which is an e-variable (`ProbabilityTheory.isTestSupermartingale_prod`).
This file proves a converse at every outcome, and not only almost surely: a function `V` that is
known at time `t ≥ 1`, has values in `[a, b]` with `0 < a` and `b < ∞`, and is a conditional
e-variable given `ℱ 0`, is the wealth at time `t` of such a gambler.

The equality everywhere matters when the wealth is studied under an alternative that is not
absolutely continuous with respect to the null, as for the exponents of the type II error
(`LMLExplore.EValues.ErrorExponent.Sequential`).

## Main statements

* `ProbabilityTheory.isCondEVar_of_forall_measure_eq_zero_or_one`: an e-variable for a set of
  measures is a conditional e-variable given a σ-algebra whose events have measure `0` or `1` under
  every measure of the set.
* `ProbabilityTheory.IsCondEVar.exists_prod_range_eq`: under a finite measure `P`, an
  `ℱ t`-measurable conditional e-variable given `ℱ 0`, with values in `[a, b]`, `0 < a`, `b < ∞` and
  `t ≥ 1`, is a product of `t` bets, at every outcome.

## Implementation notes

The bets are the ratios of the successive conditional expectations of `V`, in versions with values
in `[a, b]` everywhere, starting from `1`. The proofs are adapted from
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

/-- An e-variable for a set `S` of measures is a conditional e-variable given a σ-algebra whose
events all have measure `0` or `1` under every measure of `S`. -/
lemma isCondEVar_of_forall_measure_eq_zero_or_one {S : Set (Measure Ω)} {m : MeasurableSpace Ω}
    (hm : ∀ P ∈ S, ∀ s, MeasurableSet[m] s → P s = 0 ∨ P s = 1) (hV : IsEVar V S) :
    IsCondEVar V m S := by
  refine ⟨hV.measurable, fun P hP s hs ↦ ?_⟩
  rcases hm P hP s hs with h | h
  · simp [Measure.restrict_eq_zero.2 h]
  · exact (setLIntegral_le_lintegral s V).trans ((hV.lintegral_le_one hP).trans_eq h.symm)

/-- **Bounded e-variables are final wealths.** Let `P` be a finite measure and `t ≥ 1`. If `V` is
`ℱ t`-measurable with values in `[a, b]`, where `0 < a` and `b < ∞`, and `V` is a conditional
e-variable given `ℱ 0`, then `V = ∏ k < t, E k` at every outcome, for bets `E k` that are
`ℱ (k + 1)`-measurable conditional e-variables given `ℱ k`. -/
theorem IsCondEVar.exists_prod_range_eq [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {t : ℕ}
    (ht : t ≠ 0) (hV : Measurable[ℱ t] V) (hV0 : IsCondEVar V (ℱ 0) {P}) {a b : ℝ≥0∞} (ha : a ≠ 0)
    (hb : b ≠ ∞) (haV : ∀ ω, a ≤ V ω) (hVb : ∀ ω, V ω ≤ b) :
    ∃ E : ℕ → Ω → ℝ≥0∞, (∀ k, Measurable[ℱ (k + 1)] (E k)) ∧
      (∀ k, IsCondEVar (E k) (ℱ k) {P}) ∧ ∀ ω, ∏ k ∈ range t, E k ω = V ω := by
  -- the conditional expectations of `V`, in versions with values in `[a, b]`, starting from `1`
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    if n = 0 then 1 else if n < t then max a (min b (P⁻[V|ℱ n] ω)) else V ω
  have hM0 : M 0 = 1 := by ext; simp [M]
  have hMt : M t = V := by ext; simp [M, ht]
  have hM_meas (n : ℕ) : Measurable[ℱ n] (M n) := by
    simp only [M]
    split_ifs with h0 hn
    · exact measurable_const
    · exact measurable_const.max (measurable_const.min (measurable_condLExp _ _ _))
    · exact hV.mono (ℱ.mono (not_lt.1 hn)) le_rfl
  have hM_ne_zero (n : ℕ) (ω : Ω) : M n ω ≠ 0 := by
    simp only [M]
    split_ifs
    exacts [one_ne_zero, (ha.bot_lt.trans_le (le_max_left _ _)).ne',
      (ha.bot_lt.trans_le (haV ω)).ne']
  have hM_ne_top (n : ℕ) (ω : Ω) : M n ω ≠ ∞ := by
    simp only [M]
    split_ifs
    exacts [ENNReal.one_ne_top,
      ((max_le ((haV ω).trans (hVb ω)) (min_le_left _ _)).trans_lt hb.lt_top).ne,
      ((hVb ω).trans_lt hb.lt_top).ne]
  have hM_eq (n : ℕ) (hn0 : n ≠ 0) : M n =ᵐ[P] P⁻[V|ℱ n] := by
    rcases lt_or_ge n t with hn | hn
    · have h1 : P⁻[fun _ ↦ a|ℱ n] ≤ᵐ[P] P⁻[V|ℱ n] := condLExp_mono (.of_forall haV)
      have h2 : P⁻[V|ℱ n] ≤ᵐ[P] P⁻[fun _ ↦ b|ℱ n] := condLExp_mono (.of_forall hVb)
      rw [condLExp_const (ℱ.le n)] at h1 h2
      filter_upwards [h1, h2] with ω h1 h2
      simp [M, hn0, hn, min_eq_right h2, max_eq_right h1]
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
  have hprod (n : ℕ) : ∏ k ∈ range n, M (k + 1) ω / M k ω = M n ω := by
    induction n with
    | zero => simp [hM0]
    | succ n ih => rw [prod_range_succ, ih, ENNReal.mul_div_cancel (hM_ne_zero n ω) (hM_ne_top n ω)]
  rw [hprod, hMt]

end ProbabilityTheory
