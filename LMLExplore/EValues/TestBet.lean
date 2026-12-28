/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.PVariable
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Integral.Bochner.Set
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Statlib.ForMathlib.MeasureTheory.Measure.Trim

/-!
# The bet on a test, and the binary relative entropy as a lower bound on the e-power

Let `φ : Ω → [0, 1]` be a test, possibly randomized, of level `p` for a null `S`
(`ProbabilityTheory.IsTest φ S p`), whose power is at least `q ≥ p` under an alternative `Q`:
`∫⁻ φ ∂Q ≥ q`. The bet on `φ`, `testBet p q φ`, pays `q / p` times `φ` plus `(1 - q) / (1 - p)`
times `1 - φ`; for the indicator of an event `s`, it is the likelihood ratio of the Bernoulli law
of parameter `q` to that of parameter `p` at the indicator of `s`, which pays `q / p` on `s` and
`(1 - q) / (1 - p)` off `s`. It is an e-variable for `S`, and its expected logarithm under `Q` is
at least the binary relative entropy `kl(q, p)`. So the largest e-power of `S` under `Q` is at
least `kl(q, p)`: a version for e-variables of the data processing inequality
`kl(Q s, P s) ≤ KL(Q, P)` of `LMLExplore.klBer_measureReal_le_klDiv`, for a composite null.

This is how lower bounds on the sample complexity of identification follow from bounds on
the expected logarithm of e-variables at a stopping time [DS26, Corollary 6.8]. For a
`δ`-correct algorithm with `δ ≤ 1 / 2`, the probability that the algorithm stops and recommends
the answer of `μ`, given the history at the stopping time, is a test of level `δ` for the
alternatives of `μ`, of power at least `1 - δ` under `μ`. It is randomized when the algorithm
draws its answer at random. The bet on it, with `p = δ` and `q = 1 - δ`, has expected logarithm at
least `kl(1 - δ, δ) = kl(δ, 1 - δ)` under `μ`.

## Main definitions

* `ProbabilityTheory.testBet p q φ`: the bet on the test `φ`, equal to
  `q / p * φ + (1 - q) / (1 - p) * (1 - φ)`.

## Main statements

* `ProbabilityTheory.lintegral_testBet_le_one`: under a measure `P` of mass at most `1` with
  `∫⁻ φ ∂P ≤ p`, the bet on `φ ≤ 1` has expectation at most `1`, for `0 < p ≤ q ≤ 1` and `p < 1`.
* `ProbabilityTheory.IsTest.isEVar_testBet`: the bet on a test of level `p` for a null of
  measures of mass at most `1` is an e-variable for that null.
* `ProbabilityTheory.mul_log_add_mul_log_le_eintegral_log_testBet`,
  `ProbabilityTheory.klBer_le_eintegral_log_testBet`: under a probability measure `Q` with
  `r ≤ ∫⁻ φ ∂Q`, the expected logarithm of the bet on `φ ≤ 1` is at least
  `r log (q / p) + (1 - r) log ((1 - q) / (1 - p))`, which is `kl(q, p)` for `r = q`.
* `ProbabilityTheory.IsTest.klBer_le_maxEPower`: if `φ` is a test of level `p` for `S` and of power
  at least `q` under `Q`, then `kl(q, p)` is at most the largest e-power of `S` under `Q`.
* `ProbabilityTheory.exists_isEVar_klBer_max_le_iSup_integral`: a measurable event `A` of
  probability at most `p` under a null of measures of mass at most `1` gives countably many bets
  with bounded measurable logarithms whose expected logarithms have supremum at least the
  one-sided binary relative entropy `klBer (max (Q A) p) p` under every probability measure `Q`
  [Ram26, (3.9)].
* `ProbabilityTheory.klBer_max_le_of_forall_isEVar_eintegral_log_le`: under the same hypotheses,
  with `A` measurable for a sub-σ-algebra `m`, `klBer (max (Q A) p) p` is at most every bound on
  the expected logarithms under a probability measure `Q` of the `m`-measurable e-variables for
  the null.
* `ProbabilityTheory.klBer_max_le_maxEPower`: under the hypotheses of
  `ProbabilityTheory.exists_isEVar_klBer_max_le_iSup_integral`, `klBer (max (Q A) p) p` is at most
  the largest e-power of the null under every probability measure `Q`.

## Implementation notes

`ProbabilityTheory.testBet_mem_Icc` is adapted from `testBet_mem` in
`EValuesResearch/Results/DesignExpertsIff.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of this file.

The one-sided binary relative entropy `klBer (max q p) p` is `kl(q, p)` when `p ≤ q` and `0`
otherwise; it is the `kl₊(q, p)` of [Ram26, (3.7)]. The bets of an event, one family for all the
alternatives, are those of [Ram26, (3.9)]: the bets on the indicator of the event at the rational
powers in `(p, 1)` when `0 < p < 1`, and the bets `1 + L 𝟙_A`, `L ∈ ℕ`, when `p ≤ 0`. They are
adapted from `Ramdas2026Complete/Ram2026/BoundedBet.lean` (commit `14042ee`) in the paper project
`RemyDegenne/Ramdas2026Complete`, rewritten with the bets `testBet`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Set LMLExplore Filter InformationTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p q : ℝ} {φ : Ω → ℝ≥0∞} {S : Set (Measure Ω)}

/-- The bet on the test `φ`: `q / p * φ + (1 - q) / (1 - p) * (1 - φ)`. For the indicator of an
event `s`, it is the likelihood ratio of the Bernoulli law of parameter `q` to the Bernoulli law of
parameter `p` at the indicator of `s`, equal to `q / p` on `s` and to `(1 - q) / (1 - p)` off `s`.
For `0 < p ≤ q ≤ 1` and `p < 1`, the bet on a test of level `p` for a null of measures of mass at
most `1` is an e-variable for that null (`ProbabilityTheory.IsTest.isEVar_testBet`). -/
noncomputable def testBet (p q : ℝ) (φ : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ :=
  fun ω ↦ ENNReal.ofReal (q / p) * φ ω + ENNReal.ofReal ((1 - q) / (1 - p)) * (1 - φ ω)

lemma testBet_apply (p q : ℝ) (φ : Ω → ℝ≥0∞) (ω : Ω) :
    testBet p q φ ω =
      ENNReal.ofReal (q / p) * φ ω + ENNReal.ofReal ((1 - q) / (1 - p)) * (1 - φ ω) :=
  (rfl)

/-- On the event `s`, the bet on the indicator of `s` pays `q / p`. -/
@[simp]
lemma testBet_indicator_of_mem {s : Set Ω} {ω : Ω} (hω : ω ∈ s) :
    testBet p q (s.indicator 1) ω = ENNReal.ofReal (q / p) := by
  simp [testBet_apply, indicator_of_mem hω]

/-- Off the event `s`, the bet on the indicator of `s` pays `(1 - q) / (1 - p)`. -/
@[simp]
lemma testBet_indicator_of_notMem {s : Set Ω} {ω : Ω} (hω : ω ∉ s) :
    testBet p q (s.indicator 1) ω = ENNReal.ofReal ((1 - q) / (1 - p)) := by
  simp [testBet_apply, indicator_of_notMem hω]

@[fun_prop]
lemma Measurable.testBet (hφ : Measurable φ) : Measurable (testBet p q φ) := by
  simp_rw [funext (testBet_apply p q φ)]
  fun_prop

/-- The expectation of the bet on `φ` under a measure `P`:
`q / p * ∫⁻ φ ∂P + (1 - q) / (1 - p) * ∫⁻ (1 - φ) ∂P`. -/
lemma lintegral_testBet (hφ : Measurable φ) (P : Measure Ω) :
    ∫⁻ ω, testBet p q φ ω ∂P = ENNReal.ofReal (q / p) * ∫⁻ ω, φ ω ∂P +
      ENNReal.ofReal ((1 - q) / (1 - p)) * ∫⁻ ω, 1 - φ ω ∂P := by
  simp_rw [testBet_apply]
  rw [lintegral_add_left (hφ.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The payoffs of the bet on `φ` satisfy `(1 - q) / (1 - p) ≤ 1 ≤ q / p` for `0 < p ≤ q ≤ 1`
and `p < 1`, and they are fair at the parameter `p`:
`p * (q / p) + (1 - p) * ((1 - q) / (1 - p)) = 1`. -/
private lemma testBet_payoffs (hp : p ∈ Ioo 0 1) (hpq : p ≤ q) (hq : q ≤ 1) :
    0 ≤ (1 - q) / (1 - p) ∧ (1 - q) / (1 - p) ≤ 1 ∧ 1 ≤ q / p ∧
      p * (q / p) + (1 - p) * ((1 - q) / (1 - p)) = 1 := by
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  refine ⟨div_nonneg (sub_nonneg.2 hq) h1p.le, (div_le_one h1p).2 (by linarith),
    (one_le_div hp.1).2 hpq, ?_⟩
  rw [mul_div_cancel₀ _ hp.1.ne', mul_div_cancel₀ _ h1p.ne']
  ring

/-- **The bet on a test is fair at the level `p`.** Under a measure `P` of mass at most `1` with
`∫⁻ φ ∂P ≤ p`, the bet on `φ ≤ 1` has expectation at most `1`, for `0 < p ≤ q ≤ 1` and `p < 1`. -/
theorem lintegral_testBet_le_one (hφ : Measurable φ) (hφ1 : ∀ ω, φ ω ≤ 1) (hp : p ∈ Ioo 0 1)
    (hpq : p ≤ q) (hq : q ≤ 1) {P : Measure Ω} (hP : P univ ≤ 1)
    (hPφ : ∫⁻ ω, φ ω ∂P ≤ ENNReal.ofReal p) :
    ∫⁻ ω, testBet p q φ ω ∂P ≤ 1 := by
  obtain ⟨hb0, hb1, ha1, hab⟩ := testBet_payoffs hp hpq hq
  have hfin : ∫⁻ ω, φ ω ∂P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPφ
  set x := (∫⁻ ω, φ ω ∂P).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hxp : x ≤ p := ENNReal.toReal_le_of_le_ofReal hp.1.le hPφ
  -- `∫⁻ (1 - φ) ∂P = P univ - ∫⁻ φ ∂P ≤ 1 - x`
  have h1 : ∫⁻ ω, 1 - φ ω ∂P ≤ ENNReal.ofReal (1 - x) := by
    rw [lintegral_sub hφ hfin (ae_of_all _ hφ1), lintegral_one, ENNReal.ofReal_sub _ hx0,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hfin]
    exact tsub_le_tsub_right hP _
  rw [lintegral_testBet hφ, ← ENNReal.ofReal_toReal hfin]
  calc ENNReal.ofReal (q / p) * ENNReal.ofReal x +
      ENNReal.ofReal ((1 - q) / (1 - p)) * ∫⁻ ω, 1 - φ ω ∂P
  _ ≤ ENNReal.ofReal (q / p) * ENNReal.ofReal x +
      ENNReal.ofReal ((1 - q) / (1 - p)) * ENNReal.ofReal (1 - x) := by gcongr
  _ = ENNReal.ofReal (q / p * x + (1 - q) / (1 - p) * (1 - x)) := by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hb0,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) hx0) (mul_nonneg hb0 (by linarith))]
  _ ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    -- `1 - (a x + b (1 - x)) = (p - x) (a - b)` for `a = q / p` and `b = (1-q) / (1-p)`
    nlinarith [mul_nonneg (sub_nonneg.2 hxp) (sub_nonneg.2 (hb1.trans ha1))]

/-- **The bet on a test is an e-variable.** For a null `S` of measures of mass at most `1`, the
bet on a test of level `p` for `S` is an e-variable for `S`, for `0 < p ≤ q ≤ 1` and `p < 1`. -/
theorem IsTest.isEVar_testBet (hφ : IsTest φ S (ENNReal.ofReal p)) (hp : p ∈ Ioo 0 1)
    (hpq : p ≤ q) (hq : q ≤ 1) (hS : ∀ P ∈ S, P univ ≤ 1) :
    IsEVar (testBet p q φ) S where
  measurable := Measurable.testBet hφ.measurable
  lintegral_le_one P hP :=
    lintegral_testBet_le_one hφ.measurable hφ.le_one hp hpq hq (hS P hP) (hφ.lintegral_le P hP)

/-- Where `φ ≤ 1`, the bet on `φ` is the real number `q / p * f + (1 - q) / (1 - p) * (1 - f)` for
the real test `f = (φ ω).toReal`, provided both payoffs are nonnegative. -/
private lemma testBet_eq_ofReal {ω : Ω} (hφ1 : φ ω ≤ 1) (ha : 0 ≤ q / p)
    (hb : 0 ≤ (1 - q) / (1 - p)) :
    testBet p q φ ω = ENNReal.ofReal
      (q / p * (φ ω).toReal + (1 - q) / (1 - p) * (1 - (φ ω).toReal)) := by
  have hf1 : (φ ω).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hφ1)
  rw [testBet_apply, ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
    (mul_nonneg hb (sub_nonneg.2 hf1)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal ((hφ1.trans_lt ENNReal.one_lt_top).ne)]

/-- For `0 < p ≤ q < 1` and `f ∈ [0, 1]`, the mixture `g = a f + b (1 - f)` of the payoffs
`a = q / p` and `b = (1 - q) / (1 - p)` lies in `[b, a]`, and, by the concavity of the logarithm,
`f log a + (1 - f) log b ≤ log g`. -/
private lemma testBet_payoffs_mix (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) {f : ℝ} (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) :
    (1 - q) / (1 - p) ≤ q / p * f + (1 - q) / (1 - p) * (1 - f) ∧
      q / p * f + (1 - q) / (1 - p) * (1 - f) ≤ q / p ∧
      f * Real.log (q / p) + (1 - f) * Real.log ((1 - q) / (1 - p)) ≤
        Real.log (q / p * f + (1 - q) / (1 - p) * (1 - f)) := by
  obtain ⟨-, hb1, ha1, -⟩ := testBet_payoffs ⟨hp, hpq.trans_lt hq⟩ hpq hq.le
  have hb : 0 < (1 - q) / (1 - p) := div_pos (sub_pos.2 hq) (sub_pos.2 (hpq.trans_lt hq))
  have ha : 0 < q / p := hb.trans_le (hb1.trans ha1)
  refine ⟨by nlinarith [hb1.trans ha1], by nlinarith [hb1.trans ha1], ?_⟩
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 ha) (mem_Ioi.2 hb) hf0
    (sub_nonneg.2 hf1) (by ring)
  simpa only [smul_eq_mul, mul_comm f, mul_comm (1 - f)] using h

/-- Where `φ ≤ 1`, the bet on `φ` lies between its two payoffs `(1 - q) / (1 - p)` and `q / p`,
for `0 < p ≤ q ≤ 1` and `p < 1`. -/
lemma testBet_mem_Icc (hp : p ∈ Ioo 0 1) (hpq : p ≤ q) (hq : q ≤ 1) {ω : Ω} (hφ1 : φ ω ≤ 1) :
    testBet p q φ ω ∈ Icc (ENNReal.ofReal ((1 - q) / (1 - p))) (ENNReal.ofReal (q / p)) := by
  obtain ⟨hb0, hb1, ha1, -⟩ := testBet_payoffs hp hpq hq
  have hf0 : 0 ≤ (φ ω).toReal := ENNReal.toReal_nonneg
  have hf1 : (φ ω).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hφ1)
  rw [testBet_eq_ofReal hφ1 (hb0.trans (hb1.trans ha1)) hb0]
  exact ⟨ENNReal.ofReal_le_ofReal (by nlinarith [hb1.trans ha1]),
    ENNReal.ofReal_le_ofReal (by nlinarith [hb1.trans ha1])⟩

/-- **The expected logarithm of the bet on a test of given power.** Under a probability measure
`Q` with `r ≤ ∫⁻ φ ∂Q`, the expected logarithm of the bet on `φ ≤ 1` is at least
`r log (q / p) + (1 - r) log ((1 - q) / (1 - p))`, for `0 < p ≤ q < 1`. For `r = q` this is the
binary relative entropy `kl(q, p)` (`ProbabilityTheory.klBer_le_eintegral_log_testBet`). -/
theorem mul_log_add_mul_log_le_eintegral_log_testBet {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hφ : Measurable φ) (hφ1 : ∀ ω, φ ω ≤ 1) (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) {r : ℝ}
    (hQφ : ENNReal.ofReal r ≤ ∫⁻ ω, φ ω ∂Q) :
    ((r * Real.log (q / p) + (1 - r) * Real.log ((1 - q) / (1 - p)) : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (testBet p q φ ω) ∂Q := by
  have hp' : p ∈ Ioo 0 1 := ⟨hp, hpq.trans_lt hq⟩
  obtain ⟨hb0, hb1, ha1, -⟩ := testBet_payoffs hp' hpq hq.le
  set a := q / p
  set b := (1 - q) / (1 - p)
  have hb : 0 < b := div_pos (sub_pos.2 hq) (sub_pos.2 hp'.2)
  -- the bet is `g = a f + b (1 - f)`, for the real test `f = φ.toReal` with values in `[0, 1]`
  set f : Ω → ℝ := fun ω ↦ (φ ω).toReal
  have hf0 (ω : Ω) : 0 ≤ f ω := ENNReal.toReal_nonneg
  have hf1 (ω : Ω) : f ω ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hφ1 ω)
  set g : Ω → ℝ := fun ω ↦ a * f ω + b * (1 - f ω)
  have hg (ω : Ω) := testBet_payoffs_mix hp hpq hq (hf0 ω) (hf1 ω)
  have hg0 (ω : Ω) : 0 < g ω := hb.trans_le (hg ω).1
  have hbet (ω : Ω) : testBet p q φ ω = ENNReal.ofReal (g ω) :=
    testBet_eq_ofReal (hφ1 ω) (hb0.trans (hb1.trans ha1)) hb0
  have hfm : Measurable f := hφ.ennreal_toReal
  have hgm : Measurable g := by fun_prop
  have hlog_int : Integrable (fun ω ↦ Real.log (g ω)) Q :=
    Integrable.of_mem_Icc (Real.log b) (Real.log a) (hgm.log.aemeasurable)
      (ae_of_all _ fun ω ↦ ⟨Real.log_le_log hb (hg ω).1, Real.log_le_log (hg0 ω) (hg ω).2.1⟩)
  have hf_int : Integrable f Q :=
    Integrable.of_mem_Icc 0 1 hfm.aemeasurable (ae_of_all _ fun ω ↦ ⟨hf0 ω, hf1 ω⟩)
  -- the power `F = ∫ f ∂Q` of the test is at least `r`
  set F := ∫ ω, f ω ∂Q
  have hFeq : F = (∫⁻ ω, φ ω ∂Q).toReal :=
    integral_toReal hφ.aemeasurable (ae_of_all _ fun ω ↦ (hφ1 ω).trans_lt ENNReal.one_lt_top)
  have hF : r ≤ F := by
    rw [hFeq]
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hφ1).trans_eq (by simp)))).1 hQφ
  set L₁ := Real.log a
  set L₀ := Real.log b
  have hL : L₀ ≤ L₁ := Real.log_le_log hb (hb1.trans ha1)
  have hmean : ∫ ω, (f ω * L₁ + (1 - f ω) * L₀) ∂Q = F * L₁ + (1 - F) * L₀ := by
    have : (fun ω ↦ f ω * L₁ + (1 - f ω) * L₀) = fun ω ↦ L₀ + f ω * (L₁ - L₀) := by
      ext ω; ring
    rw [this, integral_add (integrable_const _) (hf_int.mul_const _), integral_const,
      integral_mul_const, probReal_univ, one_smul]
    ring
  simp_rw [hbet, ENNReal.log_ofReal_of_pos (hg0 _)]
  rw [eintegral_eq_integral hlog_int, EReal.coe_le_coe_iff]
  -- `r L₁ + (1 - r) L₀ ≤ F L₁ + (1 - F) L₀ ≤ ∫ log g ∂Q`, since `F ≥ r` and `L₀ ≤ L₁`
  refine le_trans ?_ (hmean.symm.trans_le (integral_mono ((hf_int.mul_const L₁).add
    (((integrable_const 1).sub hf_int).mul_const L₀)) hlog_int fun ω ↦ (hg ω).2.2))
  nlinarith [mul_nonneg (sub_nonneg.2 hF) (sub_nonneg.2 hL)]

/-- **The expected logarithm of the bet on a test.** Under a probability measure `Q` with
`q ≤ ∫⁻ φ ∂Q`, the expected logarithm of the bet on `φ ≤ 1` is at least the binary relative entropy
`kl(q, p)`, for `0 < p ≤ q < 1`. -/
theorem klBer_le_eintegral_log_testBet {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hφ : Measurable φ) (hφ1 : ∀ ω, φ ω ≤ 1) (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (hQφ : ENNReal.ofReal q ≤ ∫⁻ ω, φ ω ∂Q) :
    (klBer q p : EReal) ≤ ∫ᵉ ω, ENNReal.log (testBet p q φ ω) ∂Q := by
  have hp' : p ∈ Ioo 0 1 := ⟨hp, hpq.trans_lt hq⟩
  have hpq' : p ∈ Icc 0 1 := ⟨hp.le, hp'.2.le⟩
  have hq' : q ∈ Icc 0 1 := ⟨hp.le.trans hpq, hq.le⟩
  rw [coe_klBer_eq_klBerReal hq' hpq' (klBer_ne_top hp'), InformationTheory.klBerReal_apply]
  exact mul_log_add_mul_log_le_eintegral_log_testBet hφ hφ1 hp hpq hq hQφ

/-- **The binary relative entropy is a lower bound on the largest e-power.** If `φ` is a test of
level `p` for a null `S` of measures of mass at most `1`, of power at least `q` under a
probability measure `Q`, then `kl(q, p)` is at most the largest e-power of `S` under `Q`, for
`0 < p ≤ q < 1`. -/
theorem IsTest.klBer_le_maxEPower {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hφ : IsTest φ S (ENNReal.ofReal p)) (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (hS : ∀ P ∈ S, P univ ≤ 1) (hQφ : ENNReal.ofReal q ≤ ∫⁻ ω, φ ω ∂Q) :
    (klBer q p : EReal) ≤ maxEPower Q S :=
  (klBer_le_eintegral_log_testBet hφ.measurable hφ.le_one hp hpq hq hQφ).trans
    ((hφ.isEVar_testBet ⟨hp, hpq.trans_lt hq⟩ hpq hq.le hS).eintegral_log_le_maxEPower Q)

/-! ### The binary bets of an event

An event `A` of probability at most `p` under every member of the null gives countably many bets
with bounded logarithms, whose expected logarithms approach, under every probability measure `Q`,
the one-sided binary relative entropy `klBer (max (Q A) p) p`. For `0 < p < 1` they are the bets
on the indicator of `A` at the rational powers `b ∈ (p, 1)`, which pay `b / p` on `A` and
`(1 - b) / (1 - p)` off `A`; for `p ≤ 0` the event is null, and they are the bets `1 + L 𝟙_A`,
`L ∈ ℕ`. -/

section EventBets

variable {A : Set Ω}

/-- For `0 < p < q ≤ 1`, the expected logarithm `q log (b / p) + (1 - q) log ((1 - b) / (1 - p))`
of the bet at the power `b` exceeds every `y < kl(q, p)` for some rational `b ∈ (p, q)`: it tends
to `kl(q, p)` as `b` increases to `q`. -/
private lemma exists_rat_lt_mul_log_add_mul_log {y : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1)
    (hy : y < klBerReal q p) :
    ∃ b : ℚ, p < b ∧ (b : ℝ) < q ∧
      y < q * Real.log (b / p) + (1 - q) * Real.log ((1 - b) / (1 - p)) := by
  set F : ℝ → ℝ := fun b ↦ q * Real.log (b / p) + (1 - q) * Real.log ((1 - b) / (1 - p))
  have hF : Tendsto F (𝓝[<] q) (𝓝 (klBerReal q p)) := by
    have h₁ : ContinuousAt (fun b ↦ q * Real.log (b / p)) q :=
      continuousAt_const.mul ((continuousAt_id.div_const p).log (div_pos (hp.trans hpq) hp).ne')
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rcases hq.lt_or_eq with hq1 | rfl
    · -- for `q < 1`, both logarithms are continuous at `q`
      exact (h₁.add (continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).div_const
        _).log (div_pos (sub_pos.2 hq1) (sub_pos.2 (hpq.trans hq1))).ne'))).tendsto
    · -- for `q = 1`, the second term vanishes
      simpa [F, klBerReal_apply] using h₁.tendsto
  obtain ⟨l, hlq, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hF.eventually (lt_mem_nhds hy)).and (Ioo_mem_nhdsLT hpq))
  obtain ⟨b, hlb, hbq⟩ := exists_rat_btwn hlq
  obtain ⟨hyb, hpb, -⟩ := hl ⟨hlb, hbq⟩
  exact ⟨b, hpb, hbq, hyb⟩

/-- The binary bets of an event `A` of level `p ≤ 0`, which is null: the bets `1 + L 𝟙_A`,
`L ∈ ℕ`, through their logarithms. -/
private lemma exists_isEVar_klBer_max_le_iSup_integral_of_nonpos (hS : ∀ P ∈ S, P univ ≤ 1)
    (hA : MeasurableSet A) (hp : p ≤ 0) (hSA : ∀ P ∈ S, P A ≤ ENNReal.ofReal p) :
    ∃ g : ℕ → Ω → ℝ, (∀ k, Measurable (g k)) ∧ (∀ k, ∃ C, ∀ ω, |g k ω| ≤ C) ∧
      (∀ k, IsEVar (fun ω ↦ ENNReal.ofReal (Real.exp (g k ω))) S) ∧
      ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
        (klBer (max (Q.real A) p) p : EReal) ≤ ⨆ k, ((∫ ω, g k ω ∂Q : ℝ) : EReal) := by
  classical
  set g : ℕ → Ω → ℝ := fun L ↦ A.piecewise (fun _ ↦ Real.log (1 + L)) fun _ ↦ 0
  have hlog (L : ℕ) : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by simp)
  have hm (L : ℕ) : Measurable (g L) := Measurable.piecewise hA measurable_const measurable_const
  refine ⟨g, hm, fun L ↦ ⟨Real.log (1 + L), fun ω ↦ ?_⟩, fun L ↦ ⟨by fun_prop, fun P hP ↦ ?_⟩,
    fun Q _ ↦ ?_⟩
  · by_cases hω : ω ∈ A <;> simp [g, hω, abs_of_nonneg (hlog L), hlog L]
  · -- `A` is `P`-null, so the bet is `1` almost everywhere
    have hPA : P A = 0 := nonpos_iff_eq_zero.1 ((hSA P hP).trans_eq (ENNReal.ofReal_of_nonpos hp))
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (g L ω)) ∂P
    _ = ∫⁻ _, 1 ∂P := lintegral_congr_ae
          ((measure_eq_zero_iff_ae_notMem.1 hPA).mono fun ω hω ↦ by simp [g, hω])
    _ ≤ 1 := by simpa using hS P hP
  -- the mean of the bet `L` is `Q(A) log (1 + L)`
  have hint (L : ℕ) : ∫ ω, g L ω ∂Q = Q.real A * Real.log (1 + L) := by
    simp [g, integral_piecewise_const _ _ hA]
  rw [max_eq_left (hp.trans measureReal_nonneg)]
  rcases measureReal_nonneg.eq_or_lt with hq | hq
  · -- for `Q(A) = 0`, `kl(0, p) = 0`, the mean of the bet `1`
    rw [← hq, klBer_zero_left (hp.trans_lt one_pos),
      ENNReal.ofReal_of_nonpos (neg_nonpos.2 (Real.log_nonneg (by linarith)))]
    exact le_iSup_of_le 0 (by simp [hint, ← hq])
  · -- for `Q(A) > 0`, the means `Q(A) log (1 + L)` are unbounded
    refine le_top.trans (top_le_iff.2 ((EReal.eq_top_iff_forall_lt _).2 fun y ↦ ?_))
    obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp (y / Q.real A))
    refine lt_of_lt_of_le ?_ (le_iSup_of_le L le_rfl)
    rw [EReal.coe_lt_coe_iff, hint, ← div_lt_iff₀' hq, Real.lt_log_iff_exp_lt (by positivity)]
    linarith

/-- The binary bets of an event `A` of level `p > 0`, indexed by the rational powers `b`: the bet
on the indicator of `A` at the power `b` when `p < b < 1`, through its logarithm, and the bet `1`
otherwise. -/
private lemma exists_isEVar_klBer_max_le_iSup_integral_of_pos (hS : ∀ P ∈ S, P univ ≤ 1)
    (hA : MeasurableSet A) (hp : 0 < p) (hSA : ∀ P ∈ S, P A ≤ ENNReal.ofReal p) :
    ∃ g : ℚ → Ω → ℝ, (∀ b, Measurable (g b)) ∧ (∀ b, ∃ C, ∀ ω, |g b ω| ≤ C) ∧
      (∀ b, IsEVar (fun ω ↦ ENNReal.ofReal (Real.exp (g b ω))) S) ∧
      ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
        (klBer (max (Q.real A) p) p : EReal) ≤ ⨆ b, ((∫ ω, g b ω ∂Q : ℝ) : EReal) := by
  classical
  set g : ℚ → Ω → ℝ := fun b ↦ if p < b ∧ (b : ℝ) < 1 then
    A.piecewise (fun _ ↦ Real.log (b / p)) (fun _ ↦ Real.log ((1 - b) / (1 - p))) else 0
  have hg0 : g 0 = 0 := by simp [g, hp.not_gt]
  refine ⟨g, fun b ↦ ?_, fun b ↦ ⟨|Real.log (b / p)| + |Real.log ((1 - b) / (1 - p))|,
    fun ω ↦ ?_⟩, fun b ↦ ?_, fun Q _ ↦ ?_⟩
  · simp only [g]
    split_ifs
    exacts [Measurable.piecewise hA measurable_const measurable_const, measurable_const]
  · simp only [g]
    split_ifs
    · by_cases hω : ω ∈ A <;> simp [hω]
    · simp only [Pi.zero_apply, abs_zero]
      positivity
  · by_cases hb : p < b ∧ (b : ℝ) < 1
    · -- the bet on the indicator of `A` at the power `b`
      have hp1 : p ∈ Ioo 0 1 := ⟨hp, hb.1.trans hb.2⟩
      have heq : (fun ω ↦ ENNReal.ofReal (Real.exp (g b ω))) = testBet p b (A.indicator 1) := by
        funext ω
        by_cases hω : ω ∈ A
        · simp [g, hb, hω, Real.exp_log (div_pos (hp.trans hb.1) hp)]
        · simp [g, hb, hω, Real.exp_log (div_pos (sub_pos.2 hb.2) (sub_pos.2 hp1.2))]
      rw [heq]
      exact (isTest_indicator_iff.2 ⟨hA, hSA⟩).isEVar_testBet hp1 hb.1.le hb.2.le hS
    · convert isEVar_one_iff.2 hS using 1
      funext ω
      simp [g, hb]
  have hq1 : Q.real A ≤ 1 := measureReal_le_one
  rcases le_or_gt (Q.real A) p with hqp | hpq
  · -- for `Q(A) ≤ p`, `kl(p, p) = 0`, the mean of the bet `1`
    rw [max_eq_right hqp, klBer_self]
    exact le_iSup_of_le 0 (by simp [hg0])
  -- for `p < Q(A)`, `kl(Q(A), p)` is finite, and approached by the bets at powers `b → Q(A)⁻`
  have hp1 : p < 1 := hpq.trans_le hq1
  have hqI : Q.real A ∈ Icc 0 1 := ⟨measureReal_nonneg, hq1⟩
  have hpI : p ∈ Icc 0 1 := ⟨hp.le, hp1.le⟩
  have hfin := klBer_ne_top (p := Q.real A) ⟨hp, hp1⟩
  rw [max_eq_left hpq.le, coe_klBer_eq_klBerReal hqI hpI hfin]
  refine le_iSup_iff.2 fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot => exact absurd (hc 0) (by simp [hg0])
  | top => exact le_top
  | coe c =>
    refine EReal.coe_le_coe_iff.2 (le_of_forall_lt fun y hy ↦ ?_)
    obtain ⟨b, hpb, hbq, hyb⟩ := exists_rat_lt_mul_log_add_mul_log hp hpq hq1 hy
    have hb : p < b ∧ (b : ℝ) < 1 := ⟨hpb, hbq.trans_le hq1⟩
    have hgb := EReal.coe_le_coe_iff.1 (hc b)
    simp only [g, hb, and_self, ite_true, integral_piecewise_const _ _ hA, smul_eq_mul] at hgb
    linarith

/-- **The binary bets of an event** [Ram26, (3.9)]. Let `A` be a measurable event of probability
at most `p` under every member of a null `S` of measures of mass at most one. There are countably
many bounded measurable functions `g k`, with `exp (g k)` an e-variable for `S`, such that, under
every probability measure `Q`, the supremum of the means `∫ g k ∂Q` is at least the one-sided
binary relative entropy `klBer (max (Q A) p) p`: it is `kl(Q(A), p)` when `p ≤ Q(A)`, and `0`
otherwise. -/
theorem exists_isEVar_klBer_max_le_iSup_integral (hS : ∀ P ∈ S, P univ ≤ 1)
    (hA : MeasurableSet A) (hSA : ∀ P ∈ S, P A ≤ ENNReal.ofReal p) :
    ∃ g : ℕ → Ω → ℝ, (∀ k, Measurable (g k)) ∧ (∀ k, ∃ C, ∀ ω, |g k ω| ≤ C) ∧
      (∀ k, IsEVar (fun ω ↦ ENNReal.ofReal (Real.exp (g k ω))) S) ∧
      ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
        (klBer (max (Q.real A) p) p : EReal) ≤ ⨆ k, ((∫ ω, g k ω ∂Q : ℝ) : EReal) := by
  rcases le_or_gt p 0 with hp | hp
  · exact exists_isEVar_klBer_max_le_iSup_integral_of_nonpos hS hA hp hSA
  obtain ⟨g, hgm, hgb, hge, hsup⟩ := exists_isEVar_klBer_max_le_iSup_integral_of_pos hS hA hp hSA
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  refine ⟨fun k ↦ g (e k), fun k ↦ hgm _, fun k ↦ hgb _, fun k ↦ hge _, fun Q _ ↦ ?_⟩
  rw [he.iSup_comp fun b ↦ ((∫ ω, g b ω ∂Q : ℝ) : EReal)]
  exact hsup Q

/-- **The one-sided binary relative entropy of an event on a sub-σ-algebra.** Let `m ≤ mΩ` be a
sub-σ-algebra and `A` an `m`-measurable event of probability at most `p` under every member of a
null `S` of measures of mass at most one. If the expected logarithm under a probability measure `Q`
of every `m`-measurable e-variable for `S` is at most `K`, then `klBer (max (Q A) p) p ≤ K`. -/
theorem klBer_max_le_of_forall_isEVar_eintegral_log_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hS : ∀ P ∈ S, P univ ≤ 1) (hA : MeasurableSet[m] A) (hSA : ∀ P ∈ S, P A ≤ ENNReal.ofReal p)
    (Q : Measure[mΩ] Ω) [IsProbabilityMeasure Q] {K : EReal}
    (hK : ∀ Y, IsEVar Y S → Measurable[m] Y → ∫ᵉ ω, ENNReal.log (Y ω) ∂Q ≤ K) :
    (klBer (max (Q.real A) p) p : EReal) ≤ K := by
  -- the binary bets of `A` on `(Ω, m)`, for the null of the restrictions to `m` of the members
  -- of `S`, under the restriction of `Q` to `m`
  have hid : Measurable[mΩ, m] id := measurable_id'' hm
  obtain ⟨g, hgm, hgb, hge, hsup⟩ := exists_isEVar_klBer_max_le_iSup_integral (mΩ := m)
    (measure_univ_le_one_of_mem_mapNull (φ := id) hS) hA
    fun _ hν ↦ by
      obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hν
      rw [Measure.map_apply hid hA, preimage_id]
      exact hSA P hP
  have h := hsup (Q.trim hm)
  rw [measureReal_def, trim_measurableSet_eq hm hA, ← measureReal_def] at h
  refine h.trans (iSup_le fun k ↦ ?_)
  obtain ⟨C, hC⟩ := hgb k
  obtain ⟨hgS, hgm'⟩ := (isEVar_mapNull_id_iff hm).1 (hge k)
  rw [← integral_trim hm (hgm k).stronglyMeasurable,
    ← eintegral_eq_integral (integrable_of_integrable_trim hm
      (integrable_of_abs_le (hgm k) hC (Q.trim hm)))]
  simpa only [ENNReal.log_ofReal_exp] using hK _ hgS hgm'

/-- **The one-sided binary relative entropy of an event is a lower bound on the largest e-power.**
If a measurable event `A` has probability at most `p` under every member of a null `S` of measures
of mass at most one, then `klBer (max (Q A) p) p` is at most the largest e-power of `S` under every
probability measure `Q`. -/
theorem klBer_max_le_maxEPower (hS : ∀ P ∈ S, P univ ≤ 1) (hA : MeasurableSet A)
    (hSA : ∀ P ∈ S, P A ≤ ENNReal.ofReal p) (Q : Measure Ω) [IsProbabilityMeasure Q] :
    (klBer (max (Q.real A) p) p : EReal) ≤ maxEPower Q S :=
  klBer_max_le_of_forall_isEVar_eintegral_log_le le_rfl hS hA hSA Q
    fun _ hY _ ↦ hY.eintegral_log_le_maxEPower Q

end EventBets

end ProbabilityTheory
