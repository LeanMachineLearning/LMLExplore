/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.GuessingScheme.Basic
public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.BipolarRate.SequentialTest
import LMLExplore.EValues.GuessingScheme.SeveralGuesses
import LMLExplore.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.Probability.HasLaw
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Prod

/-!
# The best rate of a bet chosen after a guess, the bipolar rate and the smallest relative entropy

Let `Q` be a probability measure and `S₁` a set of probability measures. The best rate of a bet
chosen after a guess, `Δ = guessRate Q S₁`, is compared here with the bipolar rate
`d = bipolarRate Q S₁` and with the smallest relative entropy `KL_inf = klInf Q S₁`
[EVR26, Note 61, Proposition 3]:

* `d ≤ Δ ≤ KL_inf`;
* `Δ > 0` exactly when `d > 0`.

The two inequalities hold for sets of measures of mass at most `1`. The first one is a scheme that
does not look at any observation before it bets. For the second one, some bet of the scheme is valid
for a given `P ∈ S₁`, and a bet on `m` observations that is valid for `P` has expected logarithm at
most `m KL(Q, P)`.

If `Δ > 0`, some scheme of confidence `c > 0` has a rate `r > 0`. Make `n M + 1` guesses with it,
and bet on `M` blocks of `m` observations with the smallest of the products of the bets
(`ProbabilityTheory.IsGuessingScheme.guessesBet`). No guess is valid with probability at most
`(1 - c) ^ (n M + 1)`, and the bet is at most `B ^ M` if the bets of the scheme are at most `B`. So,
if `(1 - c) ^ n B ≤ 1`, the mean of the bet over the seeds, the guesses and the `M` blocks is at
most `2` under every law of the null: half of this bet is an e-variable, which uses
`(n M + 1) t + M m` observations. When `M` tends to infinity, this gives `m r ≤ (n t + m) d`, hence
`d > 0`.

## Main statements

* `ProbabilityTheory.bipolarRate_le_guessRate`: `bipolarRate Q S₁ ≤ guessRate Q S₁`, for a
  probability measure `Q` and a set `S₁` of measures of mass at most `1`.
* `ProbabilityTheory.guessRate_le_klInf`: `guessRate Q S₁ ≤ klInf Q S₁`, for a probability measure
  `Q` and a set `S₁` of measures of mass at most `1`.
* `ProbabilityTheory.IsGuessingScheme.le_klIntegral`: the rate of a scheme is at most the relative
  entropy from the probability measure `Q` to any member of `S₁` of mass at most `1`.
* `ProbabilityTheory.IsGuessingScheme.mul_le_log_add_mul_bipolarRate`: for a scheme with bets at
  most `B`, `m r ≤ log (1 + (1 - c) B) + (t + m) d`, if `Q` and the law of the seed are probability
  measures and the measures in `S₁` have mass at most `1`.
* `ProbabilityTheory.IsGuessingScheme.mul_le_mul_bipolarRate`: `m r ≤ (n t + m) d`, for a scheme
  with bets at most `B` and `n` with `(1 - c) ^ n * B ≤ 1`, if `Q`, the law of the seed and the
  measures in `S₁` are probability measures.
* `ProbabilityTheory.guessRate_pos_iff`: `guessRate Q S₁` is positive exactly when
  `bipolarRate Q S₁` is, for a probability measure `Q` and a set `S₁` of probability measures.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DetectionDelay/GuessRate.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the positivity of the bipolar rate comes
from a test on the bets of several guesses, with Hoeffding's inequality. Here it comes from the
expected logarithm of the bet of several guesses.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 61.
-/

public section

open Filter MeasureTheory Set unitInterval
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {π : Measure 𝓢}
  {Q : Measure 𝓧} {S₁ : Set (Measure 𝓧)} {t m : ℕ} {c : ℝ≥0∞} {r : ℝ}
  {E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞}

/-! ### Between the bipolar rate and the smallest relative entropy -/

/-- **The best rate of a bet chosen after a guess is at least the bipolar rate**
[EVR26, Note 61, Proposition 3], for a probability measure `Q` and a set `S₁` of measures of mass at
most `1`. -/
theorem bipolarRate_le_guessRate (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) : bipolarRate Q S₁ ≤ guessRate Q S₁ := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun L hL ↦ ?_
  have hS₁' (P) (hP : P ∈ S₁) : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨m, hm, v, hv, ⟨C, hC⟩, hvS, hvQ⟩ := exists_bounded_bet Q hL
  -- the bet `exp v` is chosen without looking at any observation
  have hE : IsGuessingScheme (volume : Measure I) Q S₁ 0 m 1 L
      fun _ x ↦ ENNReal.ofReal (Real.exp (v x)) :=
    isGuessingScheme_ofReal_exp (v := fun _ ↦ v) hm one_ne_zero (hv.comp measurable_snd)
      (fun _ x ↦ abs_le.1 (hC x)) (fun _ ↦ hvQ.le) fun P hP ↦ by
        have := hS₁' P hP
        have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ P) := ⟨by simp⟩
        simp [hvS P hP (hS₁ P hP)]
  exact hE.le_guessRate fun P hP ↦ have := hS₁' P hP; inferInstance

/-- The rate of a guessing scheme is at most the relative entropy from `Q`, a probability measure,
to any member of `S₁` of mass at most `1`. -/
theorem IsGuessingScheme.le_klIntegral [IsProbabilityMeasure Q]
    (hE : IsGuessingScheme π Q S₁ t m c r E) {P : Measure 𝓧} (hP : P ∈ S₁) (hP1 : P univ ≤ 1) :
    (r : EReal) ≤ klIntegral Q P := by
  -- some bet of the scheme is valid for `P`
  obtain ⟨h, hh⟩ := nonempty_of_measure_ne_zero
    ((pos_iff_ne_zero.2 hE.confidence_ne_zero).trans_le (hE.confidence_le P hP)).ne'
  have h1 : ((m * r : ℝ) : EReal) ≤ m * klIntegral Q P := by
    rw [← maxLogGrowth_singleton Q hP1, maxLogGrowth_def]
    exact (hE.rate_le h).trans
      (((hE.isEVar_sampleNull_singleton_iff P h).2 hh).eintegral_log_le_maxEPower _)
  refine ((EReal.coe_le_div_natCast_iff (Nat.pos_of_ne_zero hE.length_ne_zero)).2 h1).trans_eq ?_
  rw [← EReal.mul_div, EReal.mul_div_cancel (EReal.natCast_ne_bot m) (EReal.natCast_ne_top m)
    (by exact_mod_cast hE.length_ne_zero)]

/-- **The best rate of a bet chosen after a guess is at most the smallest relative entropy**
[EVR26, Note 61, Proposition 3], for a probability measure `Q` and a set `S₁` of measures of mass at
most `1`. -/
theorem guessRate_le_klInf (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) :
    guessRate Q S₁ ≤ klInf Q S₁ :=
  (guessRate_le_iff (klInf_nonneg fun P hP ↦ by simpa using hS₁ P hP)).2 fun _ _ _ _ _ hE ↦
    le_klInf_iff.2 fun P hP ↦ hE.le_klIntegral hP (hS₁ P hP)

/-! ### Lower bounds on the bipolar rate -/

namespace IsGuessingScheme

/-- **A guessing scheme bounds the bipolar rate from below.** If the bets of a guessing scheme are
at most `B`, then `m r ≤ log (1 + (1 - c) B) + (t + m) d`, where `d` is the bipolar rate. Here `Q`
and the law `π` of the seed are probability measures, and the measures in `S₁` have mass at most
`1`. -/
theorem mul_le_log_add_mul_bipolarRate [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hE : IsGuessingScheme π Q S₁ t m c r E) {B : ℝ≥0∞}
    (hB : ∀ h x, E h x ≤ B) :
    ((m * r : ℝ) : EReal) ≤
      ENNReal.log (1 + (1 - c) * B) + (t + m : ℕ) * bipolarRate Q S₁ := by
  rcases eq_or_ne (1 + (1 - c) * B) ∞ with hD | hD
  · rw [hD, ENNReal.log_top, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (EReal.mul_nonneg (by positivity) (bipolarRate_nonneg Q hS₁)))]
    exact le_top
  -- Step 1: the bet is a function `X` of the seed and of `t + m` observations
  set Ψ : (𝓢 × (Fin t → 𝓧)) × (Fin m → 𝓧) ≃ᵐ 𝓢 × (Fin (t + m) → 𝓧) :=
    MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piFinAppend 𝓧 t m))
  have hΨ (P : Measure 𝓧) [SigmaFinite P] : MeasurePreserving Ψ
      ((π.prod (Measure.pi fun _ ↦ P)).prod (Measure.pi fun _ ↦ P))
      (π.prod (Measure.pi fun _ ↦ P)) :=
    ((MeasurePreserving.id π).prod (measurePreserving_piFinAppend P t m)).comp
      (measurePreserving_prodAssoc π _ _)
  set X : 𝓢 × (Fin (t + m) → 𝓧) → ℝ≥0∞ := fun p ↦ Function.uncurry E (Ψ.symm p)
  -- Step 2: its mean under the null
  have hnull : ∀ μ ∈ image2 Measure.prod {π} (sampleNull S₁ (t + m)),
      ∫⁻ p, X p ∂μ ≤ 1 + (1 - c) * B := by
    rw [image2_singleton_left, forall_mem_image, forall_mem_sampleNull]
    intro P hP
    have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
    have hpi (n : ℕ) : (Measure.pi fun _ : Fin n ↦ P) univ ≤ 1 :=
      measure_univ_le_one_of_mem_sampleNull hS₁ n _ (pi_mem_sampleNull hP)
    rw [(hΨ P).symm.lintegral_comp hE.measurable, lintegral_prod _ hE.measurable.aemeasurable]
    refine lintegral_le_add_one_sub_mul ?_ (hE.measurableSet_valid P) (fun h hh ↦ hh) (fun h ↦ ?_)
      (hE.confidence_le P hP)
    · rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
      exact hpi t
    · refine (lintegral_mono (hB h)).trans ?_
      rw [lintegral_const]
      exact mul_le_of_le_one_right' (hpi m)
  -- Step 3: its expected logarithm under the alternative
  have hlog : ((m * r : ℝ) : EReal) ≤
      ∫ᵉ p, ENNReal.log (X p) ∂π.prod (Measure.pi fun _ : Fin (t + m) ↦ Q) := by
    obtain ⟨δ, B', hδ, -, hδE⟩ := hE.exists_bounds
    rw [(hΨ Q).symm.hasLaw.eintegral_comp hE.measurable.ennreal_log.aemeasurable,
      eintegral_prod _ hE.measurable.ennreal_log.aemeasurable (eintegrable_of_ge
        (b := ENNReal.log δ) (fun p ↦ ENNReal.log_monotone (hδE _ _).1) (by simpa) _)]
    simpa using eintegral_mono (μ := π.prod (Measure.pi fun _ : Fin t ↦ Q)) hE.rate_le
  -- Step 4: the seed does not change the largest e-power
  refine hlog.trans ((eintegral_log_le_log_add_maxEPower (hE.measurable.comp Ψ.symm.measurable)
    (by simp) hD hnull).trans ?_)
  rw [maxEPower_prod_left π _ (measure_univ_le_one_of_mem_sampleNull hS₁ _), ← maxLogGrowth_def]
  gcongr
  exact maxLogGrowth_le_mul_bipolarRate Q S₁ (by simp [hE.length_ne_zero])

/-- For a guessing scheme with bets at most `B` and in `[exp a, exp b]`, and for `n` with
`(1 - c) ^ n * B ≤ 1`, the bound of
`ProbabilityTheory.IsGuessingScheme.mul_le_log_add_mul_bipolarRate` for `n M + 1` guesses and `M`
blocks, divided by `M`, for a finite bipolar rate `d`. -/
private lemma mul_sub_le_add_mul [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hE : IsGuessingScheme π Q S₁ t m c r E) {B : ℝ≥0∞}
    (hB : ∀ h x, E h x ≤ B) {a b : ℝ}
    (hbd : ∀ h x, E h x ∈ Icc (ENNReal.ofReal (Real.exp a)) (ENNReal.ofReal (Real.exp b))) {n : ℕ}
    (hn : (1 - c) ^ n * B ≤ 1) {d : ℝ} (hd : (d : EReal) = bipolarRate Q S₁) {M : ℕ} (hM : M ≠ 0) :
    m * (r - (b - a) * √(Real.log (n * M + 1) / M / 2) / m) ≤
      (Real.log 2 + t * d) / M + (n * t + m) * d := by
  have h := (hE.guessesBet hS₁ hbd (n * M).succ_ne_zero hM).mul_le_log_add_mul_bipolarRate
    (fun P hP ↦ (hS₁ P hP).measure_univ.le) (B := B ^ M) fun h x ↦ by
      simpa using (guessesBet_mem_Icc (δ := 0) (E := fun k ↦ E (h.1 k,
        (MeasurableEquiv.piFinProdFin 𝓧 (n * M).succ t).symm h.2 k)) (fun k y ↦ ⟨zero_le, hB _ y⟩)
        ((MeasurableEquiv.piFinProdFin 𝓧 M m).symm x)).2
  -- the mean of the bet is at most `2` under the null
  have h2 : 1 + (1 - (1 - (1 - c) ^ (n * M).succ)) * B ^ M ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat, ← one_add_one_eq_two]
    gcongr
    calc (1 - (1 - (1 - c) ^ (n * M).succ)) * B ^ M
    _ ≤ (1 - c) ^ (n * M) * B ^ M := by
      gcongr
      exact tsub_tsub_le.trans (pow_le_pow_right_of_le_one' tsub_le_self (Nat.le_succ _))
    _ = ((1 - c) ^ n * B) ^ M := by rw [pow_mul, mul_pow]
    _ ≤ 1 := pow_le_one₀ zero_le hn
  have h3 := h.trans (add_le_add_left (ENNReal.log_monotone h2) _)
  rw [← hd, ENNReal.log_ofReal_of_pos two_pos] at h3
  have h4 : ((M * m : ℕ) : ℝ) * (r - (b - a) * √(Real.log (n * M).succ / (2 * M)) / m) ≤
      Real.log 2 + ((n * M).succ * t + M * m : ℕ) * d := by exact_mod_cast h3
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have h5 : Real.log (n * M + 1) / M / 2 = Real.log (n * M).succ / (2 * M) := by
    push_cast
    field_simp
  rw [h5]
  refine le_of_mul_le_mul_left ?_ hMpos
  calc M * (m * (r - (b - a) * √(Real.log (n * M).succ / (2 * M)) / m))
  _ = (M * m : ℕ) * (r - (b - a) * √(Real.log (n * M).succ / (2 * M)) / m) := by push_cast; ring
  _ ≤ Real.log 2 + ((n * M).succ * t + M * m : ℕ) * d := h4
  _ = M * ((Real.log 2 + t * d) / M + (n * t + m) * d) := by push_cast; field_simp; ring

/-- **A guessing scheme with a positive rate makes the bipolar rate positive.** If the bets of a
guessing scheme are at most `B` and if `(1 - c) ^ n * B ≤ 1`, then `m r ≤ (n t + m) d`, where `d` is
the bipolar rate. Here `Q`, the law `π` of the seed and the measures in `S₁` are probability
measures. -/
theorem mul_le_mul_bipolarRate [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hE : IsGuessingScheme π Q S₁ t m c r E) {B : ℝ≥0∞}
    (hB : ∀ h x, E h x ≤ B) {n : ℕ} (hn : (1 - c) ^ n * B ≤ 1) :
    ((m * r : ℝ) : EReal) ≤ (n * t + m : ℕ) * bipolarRate Q S₁ := by
  by_cases hd : bipolarRate Q S₁ = ⊤
  · have h := (Nat.pos_of_ne_zero hE.length_ne_zero).trans_le (Nat.le_add_left m (n * t))
    rw [hd, EReal.mul_top_of_pos (by exact_mod_cast h)]
    exact le_top
  have hd' := coe_toReal_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) hd
  set d := (bipolarRate Q S₁).toReal
  obtain ⟨a, b, -, hbd⟩ := hE.exists_exp_bounds
  -- the limit `M → ∞` of the bound for `n M + 1` guesses and `M` blocks
  have hlim : Tendsto (fun M : ℕ ↦ √(Real.log (n * M + 1) / M / 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun M : ℕ ↦ (n * M : ℝ) / M) atTop (𝓝 n) :=
      tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun M hM ↦ by field_simp)
    simpa using ((Real.tendsto_log_add_one_div_natCast (fun M ↦ by positivity) h).div_const 2).sqrt
  have h1 : m * r ≤ (n * t + m) * d := by
    refine le_of_tendsto_of_tendsto (b := atTop)
      (f := fun M : ℕ ↦ m * (r - (b - a) * √(Real.log (n * M + 1) / M / 2) / m))
      (g := fun M : ℕ ↦ (Real.log 2 + t * d) / M + (n * t + m) * d) ?_ ?_
      ((eventually_ne_atTop 0).mono fun M hM ↦ hE.mul_sub_le_add_mul hS₁ hB hbd hn hd' hM)
    · simpa using (((hlim.const_mul (b - a)).div_const (m : ℝ)).const_sub r).const_mul (m : ℝ)
    · simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 + t * d)).add_const
        ((n * t + m) * d)
  rw [← hd']
  exact_mod_cast h1

end IsGuessingScheme

/-- **The best rate of a bet chosen after a guess is positive exactly when the bipolar rate is**
[EVR26, Note 61, Proposition 3], for a probability measure `Q` and a set `S₁` of probability
measures. -/
theorem guessRate_pos_iff [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    0 < guessRate Q S₁ ↔ 0 < bipolarRate Q S₁ := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  refine ⟨fun h ↦ ?_, fun h ↦ h.trans_le (bipolarRate_le_guessRate Q hS₁')⟩
  obtain ⟨t, m, c, r, E, hE, hr⟩ := (lt_guessRate_iff le_rfl).1 h
  obtain ⟨δ, B, -, hB, hEB⟩ := hE.exists_bounds
  -- enough guesses for each block
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 - c) ^ n * B ≤ 1 := by
    have h1 : 1 - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hE.confidence_ne_zero
    have h2 := ENNReal.Tendsto.mul_const (b := B)
      (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 h1) (.inr hB)
    rw [zero_mul] at h2
    exact (h2.eventually_le_const zero_lt_one).exists
  refine lt_of_le_of_ne (bipolarRate_nonneg Q hS₁') fun h0 ↦ ?_
  have h1 := hE.mul_le_mul_bipolarRate hS₁ (fun h x ↦ (hEB h x).2) hn
  rw [← h0, mul_zero] at h1
  have hr' : 0 < r := by exact_mod_cast hr
  have hm := Nat.pos_of_ne_zero hE.length_ne_zero
  exact h1.not_gt (by exact_mod_cast (by positivity : 0 < m * r))

end ProbabilityTheory
