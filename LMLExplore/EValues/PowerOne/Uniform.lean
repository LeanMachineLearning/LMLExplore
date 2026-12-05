/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.ProductMeasure
import LMLExplore.EValues.BipolarRate.SequentialTest
import LMLExplore.EValues.PowerOne.FiniteBlock
import LMLExplore.Probability.Process.Filtration
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Probability.ProductMeasure

/-!
# Uniform sequential testability

Observations are i.i.d. on a measurable space `𝓧`, the coordinates of `ℕ → 𝓧` with the filtration
`Filtration.piLT`, under a null `S₁` of probability measures and the alternatives of a set `𝒬` of
probability measures. A test of `n` observations is a measurable function `φ` on `Fin n → 𝓧` with
values in `[0, 1]`. One sequential test is uniformly good against the whole of `𝒬` exactly when
one test of finitely many observations separates `𝒬` from the null uniformly
[Ram26, Proposition 3.10]: the following are equivalent.

1. For some `n ≠ 0`, a test `φ` of `n` observations, a level `q` and a margin `δ > 0` have
   `∫ φ ∂P ^ n ≤ q` for every `P ∈ S₁` and `q + δ ≤ ∫ φ ∂Q ^ n` for every `Q ∈ 𝒬`.
2. For some constant `K`, for every level `α ∈ (0, 1)`, a level-`α` sequential test `τ` has
   `𝔼 τ ≤ K (1 + log (1/α))` under the i.i.d. law of every `Q ∈ 𝒬`.
3. For some level `α < 1`, a level-`α` sequential test `τ` has `⨆ Q ∈ 𝒬, Q ^ ℕ (k < τ) → 0` as
   `k → ∞`.

For 1 ⇒ 2, the test bets `1 + λ (φ - min q 1)`, `λ = min δ 1 / 2`, on consecutive blocks of `n`
observations and stops when the product of the bets reaches `α⁻¹`; the logarithm of the bet is at
most `1` and has mean at least `λ ^ 2` under every alternative, and Wald's argument bounds the
expected number of observations
(`ProbabilityTheory.exists_isLevelStoppingTime_forall_lintegral_le`). 2 ⇒ 3 is Markov's
inequality, and 3 ⇒ 1 takes for `φ` the indicator of the rejection event `{τ ≤ k}`, an event of the
first `k` observations, at a large time `k`.

## Main statements

* `ProbabilityTheory.exists_isLevelStoppingTime_lintegral_le_of_add_le_integral`: a test `φ` of
  `n ≠ 0` observations with `∫ φ ∂P ^ n ≤ q` on the null gives sequential tests `τ α` of every
  level `α` with `𝔼 τ α ≤ 4 n / min δ 1 ^ 2 * (1 + log (1/α))`, for `α ∈ (0, 1)`, under the
  i.i.d. law of every probability measure `Q` with `q + δ ≤ ∫ φ ∂Q ^ n` [Ram26, proof of
  Proposition 3.10, (i) ⇒ (iii)].
* `ProbabilityTheory.exists_add_le_integral_of_tendsto_iSup_measure_lt`: a level-`α` sequential
  test, `α < 1`, with `⨆ Q ∈ 𝒬, Q ^ ℕ (k < τ) → 0` gives a test of finitely many observations
  separating `𝒬` from the null uniformly [Ram26, proof of Proposition 3.10, (iv) ⇒ (i)].
* `ProbabilityTheory.exists_add_le_integral_tfae`: the three equivalent conditions, conditions
  (i), (iii) and (iv) of [Ram26, Proposition 3.10].

## Implementation notes

[Ram26] states condition 1 as `⨆ P ∈ S₁, ∫ φ ∂P ^ n < ⨅ Q ∈ 𝒬, ∫ φ ∂Q ^ n`; the level `q` and the
margin `δ` say the same without asking the null and the alternatives to be nonempty. Condition (ii)
of [Ram26, Proposition 3.10], a positive total-variation distance between the closed convex hulls of
`{P ^ n | P ∈ S₁}` and `{Q ^ n | Q ∈ 𝒬}`, comes from the fixed-block minimax identity
[Ram26, Proposition 3.8], which is not formalized here; neither is the closing remark of
[Ram26, Proposition 3.10] on the exponential decay of the tails of the tests. The paper's tests
have `τ ≥ 1`, which every level-`α` test, `α < 1`, of a nonempty null has (see
`EValues/PowerOne/FiniteBlock.lean`). [Ram26] bounds the expected number of observations of the
block test with Hoeffding's inequality and a sum of tails; Wald's argument is used here instead.

The statements and proofs are adapted from `Ram2026/Proposition3_10.lean` and
`ForLMLExplore/EValues/BlockTest.lean` (commit `2f4e03d`) in the paper project
`RemyDegenne/Ramdas2026Complete`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒬 : Set (Measure 𝓧)}

/-- **Sequential tests from a uniformly separating test** [Ram26, proof of Proposition 3.10,
(i) ⇒ (iii)]. Let `φ` be a measurable test of `n ≠ 0` observations, with values in `[0, 1]` and
`∫ φ ∂P ^ n ≤ q` for every member `P` of a null of probability measures, and let `δ > 0`. There
are sequential tests `τ α` of every level `α` for the i.i.d. laws of the members of the null such
that, for `α ∈ (0, 1)`, `𝔼 τ α ≤ 4 n / min δ 1 ^ 2 * (1 + log (1/α))` under the i.i.d. law of
every probability measure `Q` with `q + δ ≤ ∫ φ ∂Q ^ n`. -/
theorem exists_isLevelStoppingTime_lintegral_le_of_add_le_integral
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ℕ} (hn : n ≠ 0) {φ : (Fin n → 𝓧) → ℝ}
    (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {q δ : ℝ} (hδ : 0 < δ)
    (hφP : ∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q) :
    ∃ τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ α, IsLevelStoppingTime (τ α) Filtration.piLT (iidNull S₁) α) ∧
      ∀ α, 0 < α → α < 1 → ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) →
        ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ENNReal.ofReal (4 * n / min δ 1 ^ 2) * (1 + (ENNReal.log α⁻¹).toENNReal) := by
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · -- against the empty null, stopping at once is a test of every level
    refine ⟨fun _ _ ↦ (0 : ℕ∞), fun α ↦ ⟨isStoppingTime_const _ 0,
      forall_mem_iidNull.2 fun P hP ↦ absurd hP (notMem_empty P)⟩, fun α _ _ Q _ _ ↦ ?_⟩
    exact le_of_eq_of_le (by simp) zero_le
  have := hS₁ P₀ hP₀
  have hint (R : Measure 𝓧) [IsProbabilityMeasure R] :
      Integrable φ (Measure.pi fun _ : Fin n ↦ R) :=
    Integrable.of_mem_Icc 0 1 hφm.aemeasurable (ae_of_all _ hφ)
  have hφ1 (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) ≤ 1 :=
    (integral_mono (hint R) (integrable_const 1) fun x ↦ (hφ x).2).trans (by simp)
  -- the score `h = φ - t`, with the level `t = min q 1 ∈ [0, 1]`, is bounded by `1` and has
  -- nonpositive means under the null
  set t := min q 1
  have ht0 : 0 ≤ t := le_min ((integral_nonneg fun x ↦ (hφ x).1).trans (hφP P₀ hP₀)) zero_le_one
  have ht1 : t ≤ 1 := min_le_right q 1
  have htq : t ≤ q := min_le_left q 1
  set h : (Fin n → 𝓧) → ℝ := fun x ↦ φ x - t with h_def
  have hh : Measurable h := hφm.sub measurable_const
  have hh1 (x : Fin n → 𝓧) : |h x| ≤ 1 := by
    rw [h_def, abs_le]
    exact ⟨by linarith [(hφ x).1], by linarith [(hφ x).2]⟩
  have hhint (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ R) = ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) - t := by
    rw [integral_sub (hint R) (integrable_const t)]
    simp
  have hnull : ∀ P ∈ S₁, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0 := fun P hP ↦ by
    have := hS₁ P hP
    rw [hhint P, sub_nonpos]
    exact le_min (hφP P hP) (hφ1 P)
  -- the bet `1 + h / c`, with `c = 2 / ε ≥ 2` and `ε = min δ 1`
  set ε := min δ 1
  have hε0 : 0 < ε := lt_min hδ one_pos
  have hεδ : ε ≤ δ := min_le_left δ 1
  have hε1 : ε ≤ 1 := min_le_right δ 1
  set c := 2 / ε
  have hc : 0 < c := by positivity
  have hCc : 2 * 1 ≤ c := by
    rw [mul_one, le_div_iff₀ hε0]
    linarith
  set v : (Fin n → 𝓧) → ℝ := fun x ↦ Real.log (1 + h x / c)
  have hv : Measurable v := Real.measurable_log.comp (measurable_const.add (hh.div_const c))
  have hv1 (x : Fin n → 𝓧) : v x ≤ 1 :=
    ((le_abs_self _).trans (abs_log_one_add_div_le hc hCc hh1 x)).trans
      ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_forall_lintegral_le hS₁ hn hv hv1
    fun P hP ↦ (isEVar_exp_log_one_add_div hS₁ hh hc hCc hh1 hnull).lintegral_le_one
      (pi_mem_sampleNull hP)
  refine ⟨τ, hτ, fun α hα0 hα1 Q _ hQ ↦ ?_⟩
  -- under `Q ^ n`, the logarithm of the bet has mean `a ≥ ε (∫ h) / 2 - ε ^ 2 / 4 ≥ ε ^ 2 / 4`
  set a := ∫ x, v x ∂Measure.pi (fun _ : Fin n ↦ Q)
  have ha : ε ^ 2 / 4 ≤ a := by
    refine le_trans ?_ (integral_div_sub_sq_le_integral_log_one_add_div Q hh hc hCc hh1)
    rw [hhint Q, div_div_eq_mul_div, one_div_div]
    have : ε ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) - t := by linarith
    nlinarith
  have ha0 : 0 < a := (by positivity : 0 < ε ^ 2 / 4).trans_le ha
  have hna : (n : ℝ) / a ≤ 4 * n / ε ^ 2 := by
    rw [div_le_div_iff₀ ha0 (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]
  refine (hτQ α hα0 hα1 Q ha0).trans ?_
  calc ENNReal.ofReal (n * 1 / a) + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal (n / a)
  _ ≤ ENNReal.ofReal (4 * n / ε ^ 2) +
      (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal (4 * n / ε ^ 2) :=
    add_le_add (ENNReal.ofReal_le_ofReal (by rwa [mul_one]))
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hna) _)
  _ = ENNReal.ofReal (4 * n / ε ^ 2) * (1 + (ENNReal.log α⁻¹).toENNReal) := by ring

/-- **A uniformly separating test from a uniformly fast sequential test** [Ram26, proof of
Proposition 3.10, (iv) ⇒ (i)]. Let `τ` be a level-`α` sequential test, `α < 1`, for the i.i.d.
laws of the members of a null of probability measures, with `⨆ Q ∈ 𝒬, Q ^ ℕ (k < τ) → 0` as
`k → ∞` over a set `𝒬` of probability measures. Then for some `n ≠ 0`, a measurable test `φ` of `n`
observations with values in `[0, 1]`, a level `q` and a margin `δ > 0` have `∫ φ ∂P ^ n ≤ q` for
every member `P` of the null and `q + δ ≤ ∫ φ ∂Q ^ n` for every `Q ∈ 𝒬`. -/
theorem exists_add_le_integral_of_tendsto_iSup_measure_lt
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {α : ℝ≥0∞} (hα : α < 1) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ Filtration.piLT (iidNull S₁) α)
    (hlim : Tendsto (fun k : ℕ ↦ ⨆ Q ∈ 𝒬,
      Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω}) atTop (𝓝 0)) :
    ∃ n ≠ 0, ∃ (φ : (Fin n → 𝓧) → ℝ) (q δ : ℝ), Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      0 < δ ∧ (∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q) ∧
      ∀ Q ∈ 𝒬, q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  -- a time `k ≠ 0` with `s = ⨆ Q ∈ 𝒬, Q ^ ℕ (k < τ) < 1 - α`
  obtain ⟨k, hk, hk0⟩ := ((hlim.eventually (gt_mem_nhds (tsub_pos_of_lt hα))).and
    (eventually_ne_atTop 0)).exists
  set s := ⨆ Q ∈ 𝒬, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω}
  have hs : s ≠ ⊤ := ne_top_of_lt hk
  -- the rejection event `{τ ≤ k}` is an event `B` of the first `k` observations
  have hτk := hτ.isStoppingTime.measurableSet_le_natCast k
  have hτk' : MeasurableSet {ω | τ ω ≤ k} := Filtration.le _ k _ hτk
  rw [Filtration.piLT_eq_comap_initSeg, MeasurableSpace.measurableSet_comap] at hτk
  obtain ⟨B, hB, hBτ⟩ := hτk
  have hRB (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ x, B.indicator 1 x ∂Measure.pi (fun _ : Fin k ↦ R) =
        (Measure.infinitePi (fun _ : ℕ ↦ R)).real {ω | τ ω ≤ k} := by
    rw [integral_indicator_one hB, ← hBτ,
      (measurePreserving_initSeg R k).measureReal_preimage hB.nullMeasurableSet]
  refine ⟨k, hk0, B.indicator 1, α.toReal, 1 - s.toReal - α.toReal,
    measurable_one.indicator hB, fun x ↦ ?_, ?_, fun P hP ↦ ?_, fun Q hQ ↦ ?_⟩
  · by_cases hx : x ∈ B <;> simp [hx]
  · -- `s + α < 1`
    have h1 := ENNReal.toReal_strict_mono (ENNReal.sub_ne_top ENNReal.one_ne_top) hk
    rw [ENNReal.toReal_sub_of_le hα.le ENNReal.one_ne_top, ENNReal.toReal_one] at h1
    linarith
  · -- the size of the event is at most `α`
    have := hS₁ P hP
    rw [hRB, measureReal_def]
    refine ENNReal.toReal_mono hα.ne_top ((measure_mono fun ω hω ↦ ?_).trans
      (hτ.measure_lt_top_le _ (infinitePi_mem_iidNull hP)))
    simp only [mem_ofPred_eq] at hω ⊢
    exact hω.trans_lt (WithTop.natCast_lt_top k)
  · -- its power is at least `1 - s`
    have := h𝒬 Q hQ
    have hQs : Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω} ≤ s :=
      le_iSup₂ (f := fun Q (_ : Q ∈ 𝒬) ↦
        Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω}) Q hQ
    have hcompl : {ω | τ ω ≤ k}ᶜ = {ω : ℕ → 𝓧 | (k : WithTop ℕ) < τ ω} := by
      ext ω
      simp
    have h1 := probReal_compl_eq_one_sub (μ := Measure.infinitePi (fun _ : ℕ ↦ Q)) hτk'
    rw [hcompl, measureReal_def] at h1
    rw [hRB]
    linarith [ENNReal.toReal_mono hs hQs]

/-- **Uniform sequential testability** [Ram26, Proposition 3.10, (i) ⇔ (iii) ⇔ (iv)]. For i.i.d.
observations, a null `S₁` and alternatives `𝒬` of probability measures, the following are
equivalent:
1. for some `n ≠ 0`, a measurable test `φ` of `n` observations with values in `[0, 1]`, a level `q`
   and a margin `δ > 0` have `∫ φ ∂P ^ n ≤ q` for every `P ∈ S₁` and `q + δ ≤ ∫ φ ∂Q ^ n` for every
   `Q ∈ 𝒬`;
2. for some constant `K`, for every level `α ∈ (0, 1)`, a level-`α` sequential test `τ` for the
   i.i.d. laws of the members of `S₁` has `𝔼 τ ≤ K (1 + log (1/α))` under the i.i.d. law of every
   `Q ∈ 𝒬`;
3. for some level `α < 1`, a level-`α` sequential test `τ` has `⨆ Q ∈ 𝒬, Q ^ ℕ (k < τ) → 0` as
   `k → ∞`. -/
theorem exists_add_le_integral_tfae (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) :
    List.TFAE [
      ∃ n ≠ 0, ∃ (φ : (Fin n → 𝓧) → ℝ) (q δ : ℝ), Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        0 < δ ∧ (∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q) ∧
        ∀ Q ∈ 𝒬, q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q),
      ∃ K : ℝ≥0, ∀ α : ℝ≥0∞, 0 < α → α < 1 →
        ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
          ∀ Q ∈ 𝒬, ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
            K * (1 + (ENNReal.log α⁻¹).toENNReal),
      ∃ α < 1, ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
        Tendsto (fun k : ℕ ↦ ⨆ Q ∈ 𝒬,
          Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω}) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := by
    rintro ⟨n, hn, φ, q, δ, hφm, hφ, hδ, hφP, hφQ⟩
    obtain ⟨τ, hτ, hτQ⟩ :=
      exists_isLevelStoppingTime_lintegral_le_of_add_le_integral hS₁ hn hφm hφ hδ hφP
    refine ⟨(4 * n / min δ 1 ^ 2).toNNReal, fun α hα0 hα1 ↦ ⟨τ α, hτ α, fun Q hQ ↦ ?_⟩⟩
    have := h𝒬 Q hQ
    refine (hτQ α hα0 hα1 Q (hφQ Q hQ)).trans_eq ?_
    rw [ENNReal.ofNNReal_toNNReal]
  tfae_have 2 → 3 := by
    rintro ⟨K, hK⟩
    have h2 : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
    obtain ⟨τ, hτ, hτQ⟩ := hK 2⁻¹ (by simp) h2
    refine ⟨2⁻¹, h2, τ, hτ, ?_⟩
    -- by Markov's inequality, `Q ^ ℕ (k < τ) ≤ L / (k + 1)`, with `L` the bound on `𝔼 τ`
    set L := (K : ℝ≥0∞) * (1 + (ENNReal.log 2⁻¹⁻¹).toENNReal)
    have hL : L ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, EReal.toENNReal_ne_top_iff.2 (by simp)⟩)
    have hbound (k : ℕ) : ⨆ Q ∈ 𝒬,
        Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω} ≤
          L * ((k : ℝ≥0∞) + 1)⁻¹ := by
      refine iSup₂_le fun Q hQ ↦ ?_
      have hm : MeasurableSet {ω : ℕ → 𝓧 | (k : WithTop ℕ) < τ ω} :=
        Filtration.le _ k _ (hτ.isStoppingTime.measurableSet_natCast_lt k)
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)),
        mul_comm, ← lintegral_indicator_const hm]
      refine (lintegral_mono fun ω ↦ ?_).trans (hτQ Q hQ)
      by_cases hω : (k : WithTop ℕ) < τ ω
      · rw [indicator_of_mem hω]
        -- `WithTop ℕ` is `ℕ∞`
        have hk : (k : ℕ∞) + 1 ≤ τ ω := Order.add_one_le_of_lt hω
        calc (k : ℝ≥0∞) + 1 = ENat.toENNReal ((k : ℕ∞) + 1) := by simp
        _ ≤ ENat.toENNReal (τ ω) := ENat.toENNReal_le.2 hk
      · rw [indicator_of_notMem hω]
        exact zero_le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      hbound
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr hL)
    simpa [Function.comp_def] using h
  tfae_have 3 → 1 := fun ⟨_, hα, _, hτ, hlim⟩ ↦
    exists_add_le_integral_of_tendsto_iSup_measure_lt hS₁ h𝒬 hα hτ hlim
  tfae_finish

end ProbabilityTheory
