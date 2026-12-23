/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.Null.PrefixBet
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import LMLExplore.Probability.Process.Filtration
import LMLExplore.Probability.ProductMeasure

/-!
# Sequential tests and alarm times at the rate give block bets at the rate

Let `S₁` be a null of probability measures on a measurable space `𝓧`. The observations are the
coordinates of `ℕ → 𝓧`, with the i.i.d. laws `Measure.infinitePi fun _ ↦ Q` and the filtration
`Filtration.piLT`. No sequential test of level `α` makes fewer than `log (1/α) / bipolarRate Q S₁`
observations in expectation under the i.i.d. law of `Q`
(`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`), and on a class `𝒬` on which
one e-process attains the bipolar rate, the tests that threshold it attain this bound at every
`Q ∈ 𝒬` at once (`ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup`).
This file proves the converse [Ram26, Proposition 3.24]: if sequential tests `τ α` of every level
have `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / r(Q)` at every `Q ∈ 𝒬`, for a profile `r`, then
countably many bounded block bets have `r(Q) ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` on `𝒬`.
For `r` the bipolar rate, one e-process then attains the rate on `𝒬`.

The same holds for the alarm times `T γ` of change detection procedures, stopping times with the
false-alarm bounds `P^ℕ (T γ ≤ n) ≤ n / γ` for every `P ∈ S₁` and every `n`: if
`limsup_{γ → ∞} 𝔼_Q[T γ] / log γ ≤ 1 / r(Q)` on `𝒬`, countably many bounded block bets dominate `r`
on `𝒬`, one direction of [Ram26, Theorem 4.8 and Corollary 4.9]. This statement contains the one
on tests: a sequential test of level `1 / γ < 1` rejects by time `n` with probability at most
`n / γ` under the null.

The bets restart an alarm. An alarm time `T ≥ 1` at the scale `k`, capped at a time `M`, is a round
of random duration; restarted on the fresh observations each time it ends, it completes `N_n`
rounds within the first `n` observations. For `q ≥ 2` and `ρ = (q - 1) / q`, the bet
`(n + 1)⁻¹ (k / q) ^ N_n ρ ^ n` is an e-variable for the i.i.d. null as soon as `ρ ^ M ≤ 1 / k`,
since a round pays `(k / q) ρ ^ T` on the event `T ≤ M`, which contributes at most
`(k / q) ρ / ((1 - ρ) k) = (q - 1) / q` in expectation by the false-alarm bounds, and
`(k / q) ρ ^ M ≤ 1 / q` elsewhere.
Under the i.i.d. law of `Q`, the elementary renewal bound gives `𝔼 N_n ≥ (n + 1) / μ - 1`, where
`μ = 𝔼_Q[T]`, so that the expected logarithm of the bet, divided by `n`, tends to at least
`log (k / q) / μ + log ρ`. When `μ ≤ log k / b`, this is at least
`b - b log q / log k - 1 / (q - 1)`, close to `b` for `q` large and then `k` large.

## Main statements

* `ProbabilityTheory.isEVar_restartCount_toNat_min`: the bet `(n + 1)⁻¹ c ^ N_n ρ ^ n` on the
  completed rounds of a restarted stopping time.
* `ProbabilityTheory.exists_le_iSup_integral_div_of_measure_le_div`: stopping times `T k` with
  `P^ℕ (T k ≤ n) ≤ n / k` for every `P ∈ S₁` and every `n` give countably many bounded block bets
  with `b ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` whenever `𝔼_Q[T k] ≤ log k / b` for all large `k`.
* `ProbabilityTheory.exists_le_iSup_integral_div_of_measure_le_div_of_limsup_le`: stopping times
  with `P^ℕ (T γ ≤ n) ≤ n / γ` for every `P ∈ S₁` and every `n`, and
  `limsup_{γ → ∞} 𝔼_Q[T γ] / log γ ≤ 1 / r(Q)` on `𝒬`, for a profile `r`, give countably many
  bounded block bets with `r(Q) ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` on `𝒬`
  [Ram26, proofs of Theorem 4.8 and Corollary 4.9].
* `ProbabilityTheory.exists_le_iSup_integral_div_of_limsup_lintegral_div_log_le`: sequential tests
  with `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / r(Q)` on `𝒬`, for a profile `r`, give
  countably many bounded block bets with `r(Q) ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` on `𝒬`
  [Ram26, proofs of Proposition 3.24 and Corollary 3.28].
* `ProbabilityTheory.exists_attainsBipolarRate_iff_exists_limsup_lintegral_div_log_le`: one
  e-process attains the bipolar rate on a class `𝒬` exactly when sequential tests of every level
  have `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / bipolarRate Q S₁` at every `Q ∈ 𝒬`: the bound
  (3.18) of [Ram26, Proposition 3.24] and its converse there.

## Implementation notes

The construction is adapted from `Ramdas2026Complete/Ram2026/Proposition3_24.lean` and
`Ramdas2026Complete/Ram2026/Theorem4_8.lean` in `RemyDegenne/Ramdas2026Complete` at commit
`de071d9`, where the bet restarts the alarm times capped at `q k`, and `q` is chosen close to
`𝔼_Q[T] + 1`. Here the bound `𝔼_P[ρ ^ T 𝟙{T < ∞}] ≤ ρ / ((1 - ρ) k)`
(`MeasureTheory.setLIntegral_pow_toNat_le_div`) controls the payoff of a round, so the cap is free,
and `q` is fixed before the scale `k`. The statement for a rate profile and alarm times is adapted
from `Ramdas2026Complete/Ram2026/Theorem4_8.lean` in the same repository at commit
`8021b21f454e6fbeca5799b3fe91e6641be177b9`.
[Ram26] repeats the tests at the levels `e^{-l}` and applies the law of large numbers to their
durations; Wald's identity at the restart times
(`ProbabilityTheory.natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount`) replaces it.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### The bet on a restarted stopping time -/

/-- **The bet on the completed rounds of a restarted stopping time.** Let `T ≥ 1` be a stopping
time of `Filtration.piLT` with `𝔼_P[ρ ^ T 𝟙{T < ∞}] ≤ L` under the i.i.d. law of every member `P`
of the null `S₁`, and let `ρ ≤ 1`, `M ≥ 1` and `c (L + ρ ^ M) ≤ 1`. The time `T` capped at `M`,
restarted on the fresh observations each time it ends, completes `N_n` rounds within the first `n`
observations, and `(n + 1)⁻¹ c ^ N_n ρ ^ n` is an e-variable for the i.i.d. null. -/
theorem isEVar_restartCount_toNat_min {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime Filtration.piLT T) (hT1 : ∀ ω, 1 ≤ T ω) {c ρ L : ℝ≥0∞} (hρ : ρ ≤ 1)
    (hL : ∀ P ∈ S₁, ∫⁻ ω in {ω | T ω ≠ ⊤}, ρ ^ ENat.toNat (T ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ L) {M : ℕ} (hM : 1 ≤ M) (hc : c * (L + ρ ^ M) ≤ 1)
    (n : ℕ) :
    IsEVar (fun ω ↦ (n + 1 : ℝ≥0∞)⁻¹ *
      (c ^ restartCount (fun ω ↦ ENat.toNat (min (T ω) M : WithTop ℕ)) n ω * ρ ^ n))
      (iidNull S₁) := by
  obtain ⟨hσm, hσ⟩ := measurable_toNat_min_and_dependsOnBefore hT M
  have hσ1 (ω : ℕ → 𝓧) : 1 ≤ ENat.toNat (min (T ω) M : WithTop ℕ) :=
    ENat.one_le_toNat_min (hT1 ω) hM
  have hm : Measurable fun ω ↦ ρ ^ ENat.toNat (min (T ω) M : WithTop ℕ) :=
    (measurable_from_nat (f := fun t : ℕ ↦ ρ ^ t)).comp hσm
  have hs : MeasurableSet {ω | T ω ≠ ⊤} :=
    (measurableSet_eq_fun hT.measurable' measurable_const).compl
  refine isEVar_restartCount hσ hσm hσ1 hρ
    (isEVar_iidNull_iff.2 ⟨hm.const_mul c, fun P hP _ ↦ ?_⟩) n
  -- a round pays at most `c ρ ^ T` where `T` is finite and at most `M`, and `c ρ ^ M` elsewhere
  have hpt (ω : ℕ → 𝓧) : ρ ^ ENat.toNat (min (T ω) M : WithTop ℕ) ≤
      {ω | T ω ≠ ⊤}.indicator (fun ω ↦ ρ ^ ENat.toNat (T ω)) ω + ρ ^ M := by
    rcases le_total (T ω) M with h | h
    · rw [indicator_of_mem (h.trans_lt (WithTop.natCast_lt_top M)).ne, min_eq_left h]
      exact le_self_add
    · rw [min_eq_right h, ENat.toNat_withTop_natCast]
      exact le_add_self
  calc ∫⁻ ω, c * ρ ^ ENat.toNat (min (T ω) M : WithTop ℕ) ∂Measure.infinitePi (fun _ : ℕ ↦ P)
  _ = c * ∫⁻ ω, ρ ^ ENat.toNat (min (T ω) M : WithTop ℕ) ∂Measure.infinitePi (fun _ : ℕ ↦ P) :=
    lintegral_const_mul _ hm
  _ ≤ c * ∫⁻ ω, ({ω | T ω ≠ ⊤}.indicator (fun ω ↦ ρ ^ ENat.toNat (T ω)) ω + ρ ^ M)
      ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
    gcongr with ω
    exact hpt ω
  _ = c * (∫⁻ ω in {ω | T ω ≠ ⊤}, ρ ^ ENat.toNat (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) +
      ρ ^ M) := by
    rw [lintegral_add_right _ measurable_const, lintegral_indicator hs, lintegral_const,
      measure_univ, mul_one]
  _ ≤ c * (L + ρ ^ M) := by
    gcongr
    exact hL P hP
  _ ≤ 1 := hc

/-- The bet of `n` observations at the scale `k` with `2 ≤ q ≤ k`: the logarithm `g` of the bet of
`ProbabilityTheory.isEVar_restartCount_toNat_min` for an alarm time with the false-alarm bounds
`P^ℕ (T ≤ t) ≤ t / k`, with `c = k / q` and `ρ = (q - 1) / q`, read on `n` observations extended by
a point. It is bounded, and `𝔼_Q[g] ≥ ((n + 1) / μ - 1) log (k / q) + n log ρ - log (n + 1)` under
every `Q` with `μ = 𝔼_Q[T]` finite. -/
private lemma exists_bet_restartCount [Nonempty 𝓧] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : (ℕ → 𝓧) → WithTop ℕ} {k q : ℕ}
    (hT : IsStoppingTime Filtration.piLT T) (hT1 : ∀ ω, 1 ≤ T ω)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ, Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / (k : ℝ≥0∞))
    (hq : 2 ≤ q) (hqk : q ≤ k) (n : ℕ) :
    ∃ g : (Fin n → 𝓧) → ℝ, Measurable g ∧ (∃ C, ∀ x, |g x| ≤ C) ∧
      IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g x))) (sampleNull S₁ n) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤ →
        (((n : ℝ) + 1) / (∫⁻ ω, ENat.toENNReal (T ω)
            ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal - 1) * Real.log (k / q) +
          n * Real.log ((q - 1) / q) - Real.log (n + 1) ≤
        ∫ x, g x ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  obtain ⟨a⟩ := ‹Nonempty 𝓧›
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkq : 0 < (k : ℝ) / q := by positivity
  set ρ : ℝ := ((q : ℝ) - 1) / q
  have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hL : 0 ≤ Real.log ((k : ℝ) / q) :=
    Real.log_nonneg ((one_le_div (by linarith)).2 (by exact_mod_cast hqk))
  -- Step 1: a cap `M` with `ρ ^ M ≤ 1 / k`
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hk0) hρ1
  have hM : ρ ^ (M₀ + 1) ≤ (k : ℝ)⁻¹ :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ M₀)).trans hM₀.le
  set σ : (ℕ → 𝓧) → ℕ := fun ω ↦ ENat.toNat (min (T ω) (M₀ + 1 : ℕ) : WithTop ℕ)
  obtain ⟨hσm, hσ⟩ := measurable_toNat_min_and_dependsOnBefore hT (M₀ + 1)
  set N := restartCount σ n
  have hNm : Measurable fun ω ↦ (N ω : ℝ) :=
    measurable_from_nat.comp (measurable_restartCount hσm n)
  -- Step 2: the logarithm of the bet, on the sequences of observations
  set F : (ℕ → 𝓧) → ℝ := fun ω ↦ N ω * Real.log (k / q) + n * Real.log ρ - Real.log (n + 1)
  have hFm : Measurable F := ((hNm.mul_const _).add_const _).sub_const _
  have hpad (ω : ℕ → 𝓧) : F (padSeq a (initSeg n ω)) = F ω := by
    have hN : N (padSeq a (initSeg n ω)) = N ω := dependsOn_restartCount hσ n fun i hi ↦ by
      rw [padSeq_of_lt a _ (Set.mem_Iio.1 hi), initSeg_apply]
    simp only [F, hN]
  refine ⟨fun x ↦ F (padSeq a x), hFm.comp (measurable_padSeq a n),
    ⟨n * Real.log (k / q) + n * |Real.log ρ| + Real.log (n + 1), fun x ↦ ?_⟩, ?_,
    fun Q _ hμ ↦ ?_⟩
  · -- the number of completed rounds is at most `n`
    have hN : (N (padSeq a x) : ℝ) ≤ n := by exact_mod_cast restartCount_le n _
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
    have habs : |(n : ℝ) * Real.log ρ| = n * |Real.log ρ| := by
      rw [abs_mul, Nat.abs_cast]
    simp only [F]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ habs.le))
      (abs_of_nonneg hlog).le)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · -- Step 3: the bet is an e-variable, as a function of the first `n` observations
    rw [← mapNull_initSeg_iidNull hS₁ n, isEVar_mapNull_iff
      (X := fun x ↦ ENNReal.ofReal (Real.exp (F (padSeq a x)))) (measurable_initSeg n)
      (Real.measurable_exp.comp (hFm.comp (measurable_padSeq a n))).ennreal_ofReal]
    -- `(k / q) ((q - 1) / k + ρ ^ M) ≤ (k / q) ((q - 1) / k + 1 / k) = 1`, in `ℝ`
    have hc : (k : ℝ) / q * ((q - 1) / k + ρ ^ (M₀ + 1)) ≤ 1 :=
      calc (k : ℝ) / q * ((q - 1) / k + ρ ^ (M₀ + 1))
      _ ≤ k / q * ((q - 1) / k + (k : ℝ)⁻¹) := by gcongr
      _ = 1 := by field_simp; ring
    replace hc : ENNReal.ofReal ((k : ℝ) / q) * (ENNReal.ofReal ((q - 1) / k) +
        ENNReal.ofReal ρ ^ (M₀ + 1)) ≤ 1 := by
      rw [← ENNReal.ofReal_pow hρ0.le, ← ENNReal.ofReal_add (div_nonneg (by linarith) hk0.le)
        (by positivity), ← ENNReal.ofReal_mul hkq.le]
      exact ENNReal.ofReal_le_one.2 hc
    -- under the null, `𝔼[ρ ^ T 𝟙{T < ∞}] ≤ ρ / ((1 - ρ) k) = (q - 1) / k`
    have hL (P : Measure 𝓧) (hP : P ∈ S₁) :
        ∫⁻ ω in {ω | T ω ≠ ⊤}, ENNReal.ofReal ρ ^ ENat.toNat (T ω)
          ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ ENNReal.ofReal ((q - 1) / k) := by
      refine (setLIntegral_pow_toNat_le_div hT.measurable'.aemeasurable
        (ENNReal.ofReal_lt_one.2 hρ1) (hfix P hP)).trans_eq ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hρ0.le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_div_of_pos (by nlinarith)]
      congr 1
      simp only [ρ]
      field_simp
      ring
    convert isEVar_restartCount_toNat_min hT hT1 (ENNReal.ofReal_le_one.2 hρ1.le) hL
      (Nat.le_add_left 1 M₀) hc n using 1
    funext ω
    -- `exp F = (k / q) ^ N ρ ^ n / (n + 1)`
    simp only [Function.comp_apply, hpad, F]
    simp [Real.exp_sub, Real.exp_add, Real.exp_natCast_mul, Real.exp_log, hkq, hρ0,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_add, hkq.le,
      hρ0.le, ENNReal.div_eq_inv_mul, add_pos_of_nonneg_of_pos, N, σ]
  -- Step 4: the expected logarithm of the bet, by the renewal bound for the capped time
  have hNi : Integrable (fun ω ↦ (N ω : ℝ)) (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    LMLExplore.integrable_of_abs_le hNm (B := n) (fun ω ↦ by
      rw [Nat.abs_cast]
      exact_mod_cast restartCount_le n ω) _
  rw [← (measurePreserving_initSeg (fun _ ↦ Q) n).map_eq, integral_map (f := fun x ↦ F (padSeq a x))
    (measurable_initSeg n).aemeasurable (hFm.comp (measurable_padSeq a n)).aestronglyMeasurable]
  simp only [hpad, F]
  rw [integral_sub (f := fun ω ↦ (N ω : ℝ) * Real.log (k / q) + n * Real.log ρ)
    ((hNi.mul_const _).add (integrable_const _)) (integrable_const _),
    integral_add (f := fun ω ↦ (N ω : ℝ) * Real.log (k / q)) (hNi.mul_const _)
      (integrable_const _), integral_mul_const, integral_const, integral_const]
  simp only [probReal_univ, one_smul]
  gcongr
  exact add_one_div_sub_one_le_integral_restartCount_toNat_min hT hT1
    (Nat.le_add_left 1 M₀) Q hμ n

/-! ### Bets from alarm times at the rate -/

/-- The rate `log (K / q) / μ + log ((q - 1) / q)` of the restarted bets at the scale `K` exceeds
`b₁ < b` for a fixed `q ≥ 2`, every large `K` and every `μ ∈ (0, log K / b]`: it is at least
`b - b log q / log K - 1 / (q - 1)`. -/
private lemma exists_le_log_div_div_add_log {b₁ b : ℝ} (hb : 0 < b) (hb₁b : b₁ < b) :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ᶠ K : ℕ in atTop, q ≤ K ∧ ∀ μ : ℝ, 0 < μ → μ ≤ Real.log K / b →
      b₁ ≤ Real.log (K / q) / μ + Real.log ((q - 1) / q) := by
  set ε := (b - b₁) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  -- `q - 1 ≥ 1 / ε`, so that `log ((q - 1) / q) ≥ -1 / (q - 1) ≥ -ε`
  refine ⟨⌈ε⁻¹⌉₊ + 2, le_add_self, ?_⟩
  set q := ⌈ε⁻¹⌉₊ + 2
  have hq1 : ε⁻¹ + 1 ≤ (q : ℝ) := by
    simp only [q]
    push_cast
    linarith [Nat.le_ceil ε⁻¹]
  have hq0 : (0 : ℝ) < q - 1 := by linarith [inv_pos.2 hε]
  have hr : -ε ≤ Real.log (((q : ℝ) - 1) / q) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hq0 (by linarith : (0 : ℝ) < q))
    have hinv : 1 - (((q : ℝ) - 1) / q)⁻¹ = -(1 / ((q : ℝ) - 1)) := by
      field_simp
      ring
    have : 1 / ((q : ℝ) - 1) ≤ ε := by
      rw [div_le_iff₀ hq0]
      have := mul_le_mul_of_nonneg_left (by linarith : ε⁻¹ ≤ (q : ℝ) - 1) hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at this
    linarith
  -- a scale `K ≥ q` with `b log q ≤ ε log K`, so that `log (K / q) / μ ≥ b - ε`
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (b * Real.log q / ε), eventually_ge_atTop q] with K hK hKq
  refine ⟨hKq, fun μ hμ hμK ↦ ?_⟩
  simp only [Function.comp_apply] at hK
  have hqK : (q : ℝ) ≤ K := by exact_mod_cast hKq
  have hq0' : (0 : ℝ) < q := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith [inv_pos.2 hε])
  have hL0 : 0 ≤ Real.log (K / q) := Real.log_nonneg ((one_le_div hq0').2 hqK)
  have h1 : b - ε ≤ Real.log (K / q) / μ := by
    calc b - ε ≤ b * Real.log (K / q) / Real.log K := by
          rw [le_div_iff₀ hlogK, Real.log_div (by linarith) hq0'.ne']
          nlinarith [(div_le_iff₀ hε).1 hK]
    _ = Real.log (K / q) / (Real.log K / b) := by field_simp
    _ ≤ Real.log (K / q) / μ := div_le_div_of_nonneg_left hL0 hμ hμK
  simp only [ε] at h1 hr
  linarith

/-- **Bets from alarm times at the scales `k`.** Let `T k` be stopping times of `Filtration.piLT`
with the false-alarm bounds `P^ℕ (T k ≤ n) ≤ n / k` for every `P` in a null `S₁` of probability
measures and every `n`. There are bounded measurable functions `g i` of blocks of `len i ≥ 1`
observations, with `exp (g i)` an e-variable for the `len i`-sample null, such that
`b ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` for every probability measure `Q` and every real `b` with
`𝔼_Q[T k] ≤ log k / b` for all large `k`. -/
theorem exists_le_iSup_integral_div_of_measure_le_div
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {T : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ k, IsStoppingTime Filtration.piLT (T k))
    (hfix : ∀ k : ℕ, ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T k ω ≤ n} ≤ n / (k : ℝ≥0∞)) :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
      (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (b : ℝ),
        (∀ᶠ k : ℕ in atTop, ∫⁻ ω, ENat.toENNReal (T k ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ENNReal.ofReal (Real.log k / b)) →
        (b : EReal) ≤
          ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · -- against the empty null, the constant bets `i` have the rates `i`
    refine ⟨fun _ ↦ 1, fun i _ ↦ i, fun _ ↦ le_rfl, fun _ ↦ measurable_const,
      fun i ↦ ⟨i, by simp⟩, fun _ ↦ by rw [sampleNull_empty]; exact isEVar_empty measurable_const,
      fun Q _ _ _ ↦ le_top.trans (le_of_tendsto' (EReal.tendsto_coe_nhds_top_iff.2
        tendsto_natCast_atTop_atTop) fun i ↦ le_trans ?_ (le_iSup _ i))⟩
    simp
  have := hS₁ P₀ hP₀
  have : Nonempty 𝓧 := P₀.nonempty_of_neZero
  -- the bound at `n = 0` says that an alarm needs at least one observation
  have hT1 (k : ℕ) : ∀ ω, 1 ≤ T k ω := (hT k).one_le_of_measure_le_zero_lt Filtration.piLT_zero
    ((hfix k P₀ hP₀ 0).trans_lt (by simp))
  -- Step 1: the bets at the scales `k + q + 2`, with `q + 2` and `n + 1` observations
  choose g hgm hgb hge hgQ using fun p : ℕ × ℕ × ℕ ↦ exists_bet_restartCount hS₁
    (hT (p.1 + (p.2.1 + 2))) (hT1 _) (hfix _) (q := p.2.1 + 2) le_add_self le_add_self (p.2.2 + 1)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨fun i ↦ (e i).2.2 + 1, fun i ↦ g (e i), fun i ↦ Nat.le_add_left 1 _,
    fun i ↦ hgm _, fun i ↦ hgb _, fun i ↦ hge _, fun Q _ b hb ↦ ?_⟩
  set R : ℕ × ℕ × ℕ → EReal := fun p ↦
    (((∫ x, g p x ∂Measure.pi (fun _ : Fin (p.2.2 + 1) ↦ Q)) / (p.2.2 + 1 : ℕ) : ℝ) : EReal)
  refine le_trans ?_ (he.iSup_comp R).ge
  -- Step 2: `b > 0`, since the alarm times are at least `1`
  have hμ1 (k : ℕ) : 1 ≤ ∫⁻ ω, ENat.toENNReal (T k ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by simp
    _ ≤ _ := lintegral_mono fun ω ↦ by simpa using ENat.toENNReal_le.2 (hT1 k ω)
  have hb0 : 0 < b := by
    obtain ⟨k, hk, hk2⟩ := (hb.and (eventually_ge_atTop 2)).exists
    by_contra h
    have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk2)
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos hlog.le (not_lt.1 h))] at hk
    exact absurd ((hμ1 k).trans hk) (by simp)
  -- Step 3: for `b₁ < b`, the bets at a large scale `K`, with a fixed `q`, have a rate above `b₁`
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨b₁, hyb₁, hb₁b⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  refine hyb₁.le.trans ?_
  obtain ⟨q, hq, hev⟩ := exists_le_log_div_div_add_log hb0 (by exact_mod_cast hb₁b)
  obtain ⟨K, hKμ, hKq, hV⟩ := (hb.and hev).exists
  obtain ⟨k, rfl⟩ : ∃ k, K = k + q := ⟨K - q, by omega⟩
  obtain ⟨q₀, rfl⟩ : ∃ q₀, q = q₀ + 2 := ⟨q - 2, by omega⟩
  set μ := ∫⁻ ω, ENat.toENNReal (T (k + (q₀ + 2)) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hμtop : μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKμ
  have hμ0 : 0 < μ.toReal := by
    have := ENNReal.toReal_mono hμtop (hμ1 (k + (q₀ + 2)))
    rw [ENNReal.toReal_one] at this
    linarith
  have hlogK : 0 ≤ Real.log ((k + (q₀ + 2) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hμK : μ.toReal ≤ Real.log ((k + (q₀ + 2) : ℕ) : ℝ) / b := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKμ
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set L := Real.log (((k + (q₀ + 2) : ℕ) : ℝ) / (q₀ + 2 : ℕ))
  set r := Real.log ((((q₀ + 2 : ℕ) : ℝ) - 1) / (q₀ + 2 : ℕ))
  -- Step 4: the bets at the scale `K`, with `q`, reach this rate as `n → ∞`
  have hlim : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1) / μ.toReal - 1) * L + n * r -
      Real.log (n + 1)) / n) atTop (𝓝 (L / μ.toReal + r)) := by
    have h := ((tendsto_const_nhds (x := L / μ.toReal + r)).add
      (tendsto_const_div_atTop_nhds_zero_nat (L / μ.toReal - L))).sub
      Real.tendsto_log_natCast_add_one_div_natCast
    rw [add_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    field_simp
    ring
  refine (EReal.coe_le_coe_iff.2 (hV μ.toReal hμ0 hμK)).trans (le_of_tendsto
    (EReal.tendsto_coe.2 (hlim.comp (tendsto_add_atTop_nat 1)))
    (Eventually.of_forall fun n ↦ (le_iSup R (k, q₀, n)).trans' ?_))
  simp only [Function.comp_apply, R]
  refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right ?_ (by positivity))
  exact hgQ (k, q₀, n) Q hμtop

/-- **Bets from alarm times at a rate profile** [Ram26, proofs of Theorem 4.8 and Corollary 4.9,
with the expected alarm time under the i.i.d. law of `Q` in place of the robust Lorden delay]. Let
`T γ`, for every large enough scale `γ`, be a stopping time of `Filtration.piLT` with the
false-alarm bounds `P^ℕ (T γ ≤ n) ≤ n / γ` for every `P` in a null `S₁` of probability measures and
every `n`, and let `r` be a profile with `limsup_{γ → ∞} 𝔼_Q[T γ] / log γ ≤ 1 / r Q` at every
probability measure `Q ∈ 𝒬`, where `1 / r Q = ∞` if `r Q ≤ 0`. There are bounded measurable
functions `g i` of blocks of `len i ≥ 1` observations, with `exp (g i)` an e-variable for the
`len i`-sample null, such that `r Q ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` for every probability
measure `Q ∈ 𝒬`. -/
theorem exists_le_iSup_integral_div_of_measure_le_div_of_limsup_le
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {𝒬 : Set (Measure 𝓧)} {r : Measure 𝓧 → EReal}
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ᶠ γ in atTop, IsStoppingTime Filtration.piLT (T γ))
    (hfix : ∀ᶠ γ in atTop, ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T γ ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hlim : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      limsup (fun γ : ℝ ↦ (∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
        ENNReal.ofReal (Real.log γ)) atTop ≤ (r Q).toENNReal⁻¹) :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
      (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        r Q ≤ ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) := by
  -- Step 1: the alarm times at the scales `max k K`, for a large integer `K`
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (hT.and hfix))
  obtain ⟨len, g, hlen, hgm, hgb, hge, hle⟩ := exists_le_iSup_integral_div_of_measure_le_div hS₁
    (T := fun k ↦ T ((max k K : ℕ) : ℝ)) (fun k ↦ (hK _ (le_max_right k K)).1) fun k P hP n ↦ by
      refine ((hK _ (le_max_right k K)).2 P hP n).trans ?_
      rw [ENNReal.ofReal_natCast]
      gcongr
      exact le_max_left k K
  -- Step 2: the bets, preceded by the zero bet on one observation, of rate `0`
  have h0 : IsEVar (fun x : Fin 1 → 𝓧 ↦ ENNReal.ofReal (Real.exp 0)) (sampleNull S₁ 1) := by
    simpa using isEVar_fun_one fun μ hμ ↦
      (isProbabilityMeasure_of_mem_sampleNull hS₁ 1 μ hμ).measure_univ.le
  refine ⟨fun i ↦ Nat.casesOn i 1 len,
    fun i ↦ Nat.casesOn (motive := fun i ↦ (Fin (Nat.casesOn i 1 len) → 𝓧) → ℝ) i (fun _ ↦ 0) g,
    fun i ↦ Nat.casesOn i le_rfl hlen, fun i ↦ Nat.casesOn i measurable_const hgm,
    fun i ↦ Nat.casesOn i ⟨0, by simp⟩ hgb, fun i ↦ Nat.casesOn i h0 hge, fun Q _ hQ ↦ ?_⟩
  rcases le_or_gt (r Q) 0 with hQr | hQr
  · exact hQr.trans (le_iSup_of_le 0 (by simp))
  refine le_trans ?_ (iSup_le fun i ↦ le_iSup_of_le (i + 1) le_rfl)
  -- Step 3: every real `b ∈ (0, r Q)` has `𝔼_Q[T k] ≤ log k / b` for all large `k`
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨b, hyb, hbr⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hy hQr)
  have hb0 : 0 < b := by exact_mod_cast (le_max_right y 0).trans_lt hyb
  refine ((le_max_left y 0).trans hyb.le).trans (hle Q b ?_)
  have hinv : (r Q).toENNReal⁻¹ < ENNReal.ofReal b⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hb0]
    refine ENNReal.inv_lt_inv.2 ?_
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal hQr.le,
      EReal.coe_ennreal_ofReal, max_eq_left hb0.le]
    exact hbr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_lt_of_limsup_lt ((hlim Q hQ).trans_lt hinv)), eventually_ge_atTop K,
    eventually_ge_atTop 2] with k hk hkK hk2
  rw [max_eq_left hkK]
  have hlogk : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk2)
  rw [ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.2 hlogk).ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by positivity)] at hk
  exact hk.le.trans_eq (by rw [div_eq_inv_mul])

/-! ### Bets from sequential tests at the rate -/

/-- **Bets from sequential tests at a rate profile** [Ram26, proofs of Proposition 3.24 and
Corollary 3.28]. Let `τ α` be sequential tests of the levels `α ∈ (0, a)` for the i.i.d. null, in
the filtration `Filtration.piLT`, and let `r` be a profile with
`limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / r Q` at every probability measure `Q ∈ 𝒬`, where
`1 / r Q = ∞` if `r Q ≤ 0`. There are bounded measurable functions `g i` of blocks of `len i ≥ 1`
observations, with `exp (g i)` an e-variable for the `len i`-sample null, such that
`r Q ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` for every probability measure `Q ∈ 𝒬`. -/
theorem exists_le_iSup_integral_div_of_limsup_lintegral_div_log_le
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {𝒬 : Set (Measure 𝓧)} {r : Measure 𝓧 → EReal}
    {τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ} {a : ℝ≥0∞} (ha : 0 < a)
    (hτ : ∀ α ∈ Ioo 0 a, IsLevelStoppingTime (τ α) Filtration.piLT (iidNull S₁) α)
    (hlim : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤ (r Q).toENNReal⁻¹) :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
      (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        r Q ≤ ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) := by
  -- the test at the level `1 / γ` is an alarm time at the scale `γ`
  have hlev : Tendsto (fun γ : ℝ ↦ (ENNReal.ofReal γ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using
      ENNReal.tendsto_ofReal_atTop.inv, .of_forall fun γ ↦ ENNReal.inv_pos.2 ENNReal.ofReal_ne_top⟩
  refine exists_le_iSup_integral_div_of_measure_le_div_of_limsup_le hS₁
    (T := fun γ ↦ τ (ENNReal.ofReal γ)⁻¹)
    ((hlev.eventually (Ioo_mem_nhdsGT ha)).mono fun γ hγ ↦ (hτ _ hγ).isStoppingTime) ?_
    fun Q _ hQ ↦ ?_
  · filter_upwards [hlev.eventually (Ioo_mem_nhdsGT (lt_min ha one_pos))] with γ hγ P hP n
    have := hS₁ P hP
    rw [div_eq_mul_inv]
    exact (hτ _ ⟨hγ.1, hγ.2.trans_le (min_le_left _ _)⟩).measure_le_natCast_le_mul
      Filtration.piLT_zero (infinitePi_mem_iidNull hP)
      (by simpa using hγ.2.trans_le (min_le_right _ _)) n
  · refine le_trans (le_of_eq_of_le ?_ (limsup_le_limsup_of_le (f := map _ atTop) hlev))
      (hlim Q hQ)
    rw [← limsup_comp]
    refine limsup_congr ?_
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    rw [Function.comp_apply, inv_inv, ENNReal.log_ofReal_of_pos hγ, EReal.real_coe_toENNReal]

/-- **Sequential tests at the bipolar rate**, the bound (3.18) of [Ram26, Proposition 3.24] and its
converse there. For every class `𝒬`, one e-process for the i.i.d. null, in the filtration
`Filtration.piLT`, attains the bipolar rate on `𝒬` exactly when there are sequential tests `τ α`
of every level `α` with `limsup_{α → 0} 𝔼_Q[τ α] / log (1/α) ≤ 1 / bipolarRate Q S₁` at every
probability measure `Q ∈ 𝒬`. -/
theorem exists_attainsBipolarRate_iff_exists_limsup_lintegral_div_log_le
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {𝒬 : Set (Measure 𝓧)} :
    (∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
          AttainsBipolarRate E S₁ 𝒬) ↔
      ∃ τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ α, IsLevelStoppingTime (τ α) Filtration.piLT (iidNull S₁) α) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
            (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤ (bipolarRate Q S₁).toENNReal⁻¹ := by
  constructor
  · -- the tests that threshold an e-process built from bets at the rate
    intro h
    obtain ⟨len, g, -, hgm, hgb, hge, hsup⟩ := ((exists_attainsBipolarRate_tfae hS₁ 𝒬).out 1 3).1 h
    obtain ⟨E, hE, -, hτ⟩ := exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup hS₁ hge
      (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _)
      fun Q _ hQ ↦ (hsup Q hQ).ge
    exact ⟨fun α ↦ hittingAfter E (Ici α⁻¹) 0, hE.isLevelStoppingTime_hittingAfter,
      fun Q _ hQ ↦ (hτ Q hQ).2.limsup_eq.le⟩
  · -- the bets of the restarted tests
    rintro ⟨τ, hτ, hlim⟩
    obtain ⟨len, g, -, hgm, hgb, hge, hle⟩ :=
      exists_le_iSup_integral_div_of_limsup_lintegral_div_log_le hS₁ zero_lt_one
        (fun α _ ↦ hτ α) hlim
    obtain ⟨E, hE, -, -, hatt, -⟩ := exists_isEProcess_attainsBipolarRate_of_le_iSup (𝒬 := 𝒬) hS₁
      hge (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _) hle
    exact ⟨E, hE, hatt⟩

end ProbabilityTheory
