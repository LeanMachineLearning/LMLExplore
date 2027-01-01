/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.SequenceNull.TestSize
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.EValues.BipolarRate.AlmostSure
import LMLExplore.EValues.BipolarRate.Numeraire.Basic

/-!
# A Stein lemma for composite nulls, with the bipolar rate as exponent

The smallest size of a non-randomized test of a null `S` with power at least `β` against a law `Q`
is `minTestSize Q S β` (`LMLExplore.EValues.SequenceNull.TestSize`).

Let `S₁` be a set of probability measures on `𝓧` (the null) and `Q₁` a probability measure on `𝓧`
(the alternative). With `n` observations, the null is the set of the `n`-fold products `P ^ n` of
the members of `S₁` and the alternative is `Q₁ ^ n`, so that the smallest size of a test of power
at least `β` is
$\alpha^*_n(\beta)=\inf\{\sup_{P\in S_1}P^{\otimes n}(C):\ Q_1^{\otimes n}(C)\ge\beta\}$.
For every `β ∈ (0, 1)`, `-(1/n) log α*_n(β)` tends to the bipolar rate `d = bipolarRate Q₁ S₁`,
the optimal growth rate of the evidence against the i.i.d. null [RR26], also when it is infinite
[EVR26, Note 01]: the exponent does not depend on `β`, a strong converse. Nothing is assumed on
`S₁` besides that its members are probability measures: no domination, convexity or compactness.
For a simple null `{P₁}`, the bipolar rate is `klDiv Q₁ P₁`
(`ProbabilityTheory.bipolarRate_singleton_eq_klDiv`), and this is the Chernoff–Stein lemma
with its strong converse.

The two bounds are obtained from `ProbabilityTheory.le_liminf_neg_log_minTestSize_map_initSeg_div`
and `ProbabilityTheory.limsup_neg_log_minTestSize_map_initSeg_div_le`, which hold for any null of
laws of sequences and a rate of the evidence that can be random. Here the rate is not random.

* **Achievability**, for `β < 1`. The numeraires of the `n`-sample nulls almost surely grow at the
  rate `d` (`ProbabilityTheory.ae_tendsto_log_numeraire_div_bipolarRate`), so that the exponent is
  at least `d`.
* **Strong converse**, for `0 < β`. No sequence of e-variables grows faster than `d`
  (`ProbabilityTheory.ae_limsup_log_div_le_bipolarRate_of_adapted`), so that the exponent is at most
  `d`.

The alternative must be a probability measure: for `Q₁ = 0`, `β > 0` and `n ≥ 1`, no test has power
`β`, so that `α*_n(β) = ∞` and the quotient is `⊥`.

## Main statements

* `ProbabilityTheory.bipolarRate_le_liminf_neg_log_minTestSize_div`: achievability,
  `d ≤ liminf -(1/n) log α*_n(β)` for `β < 1`.
* `ProbabilityTheory.limsup_neg_log_minTestSize_div_le_bipolarRate`: the strong converse,
  `limsup -(1/n) log α*_n(β) ≤ d` for `0 < β`.
* `ProbabilityTheory.tendsto_neg_log_minTestSize_div_bipolarRate`: **the Stein lemma for
  composite nulls**, `-(1/n) log α*_n(β) → d` for `β ∈ (0, 1)` [DS26, Theorem 3.8].
* `ProbabilityTheory.tendsto_neg_log_minTestSize_div_klDiv`: the Chernoff–Stein lemma, with its
  strong converse, for a simple null `{P₁}`: the limit is `klDiv Q₁ P₁`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/Numeraire.lean`
(commit `dd4072f`) in the paper project `RemyDegenne/evalues_research`, which formalizes
[EVR26, Note 01], rewritten on the API of LMLExplore.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open ExpGrowth Filter InformationTheory MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {β : ℝ≥0∞}

/-- The smallest size of a test of `n` i.i.d. observations is the smallest size of a test of the
first `n` terms of an i.i.d. sequence. -/
private lemma minTestSize_pi_sampleNull_eq (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (n : ℕ) (β : ℝ≥0∞) :
    minTestSize (Measure.pi fun _ : Fin n ↦ Q₁) (sampleNull S₁ n) β =
      minTestSize ((Measure.infinitePi fun _ : ℕ ↦ Q₁).map (initSeg n))
        (mapNull (initSeg n) (iidNull S₁)) β := by
  rw [(measurePreserving_initSeg (fun _ ↦ Q₁) n).map_eq, mapNull_initSeg_iidNull hS₁]

/-- **Achievability in the Stein lemma for composite nulls.** For `β < 1`, the smallest size
`α*_n(β)` of a test of `n` observations of the i.i.d. null `S₁` with power at least `β` against
`Q₁ ^ n` has `liminf -(1/n) log α*_n(β)` at least the bipolar rate [EVR26, Note 01]. -/
theorem bipolarRate_le_liminf_neg_log_minTestSize_div (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hβ : β < 1) :
    bipolarRate Q₁ S₁ ≤ liminf (fun n : ℕ ↦ -ENNReal.log (minTestSize
      (Measure.pi fun _ : Fin n ↦ Q₁) (sampleNull S₁ n) β) /
        (n : EReal)) atTop := by
  simp_rw [minTestSize_pi_sampleNull_eq Q₁ hS₁]
  refine le_liminf_neg_log_minTestSize_map_initSeg_div
    (fun n ↦ (measurable_numeraire _ _).comp (Filtration.measurable_piLT_initSeg le_rfl))
    (fun n ↦ (isEVar_numeraire_sampleNull Q₁ (fun P hP ↦ (hS₁ P hP).measure_univ.le)
      n).comp_initSeg) ?_
  -- almost surely, the numeraires grow at the bipolar rate
  rw [measure_congr (eventuallyEqSet_univ.2 ?_), measure_univ]
  · exact hβ
  · filter_upwards [ae_tendsto_log_numeraire_div_bipolarRate Q₁ hS₁] with ω hω
    exact (tendsto_log_div_iff_expGrowth.1 hω).1

/-- **The strong converse of the Stein lemma for composite nulls.** For `0 < β`, the smallest
size `α*_n(β)` of a test of `n` observations of the i.i.d. null `S₁` with power at least `β`
against `Q₁ ^ n` has `limsup -(1/n) log α*_n(β)` at most the bipolar rate [EVR26, Note 01]: no
power `β > 0`, however small, gives a better exponent. -/
theorem limsup_neg_log_minTestSize_div_le_bipolarRate (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hβ : 0 < β) :
    limsup (fun n : ℕ ↦ -ENNReal.log (minTestSize (Measure.pi fun _ : Fin n ↦ Q₁)
      (sampleNull S₁ n) β) / (n : EReal)) atTop ≤
        bipolarRate Q₁ S₁ := by
  simp_rw [minTestSize_pi_sampleNull_eq Q₁ hS₁]
  exact limsup_neg_log_minTestSize_map_initSeg_div_le (L := fun _ ↦ bipolarRate Q₁ S₁)
    (fun _ hM hMN ↦ ae_limsup_log_div_le_bipolarRate_of_adapted Q₁ hS₁ hM hMN)
    fun c hc ↦ by simpa [hc.not_ge] using hβ

/-- **A Stein lemma for composite nulls, with strong converse.** For `β ∈ (0, 1)`, the smallest
size `α*_n(β)` of a test of `n` observations of the i.i.d. null `S₁` with power at least `β`
against `Q₁ ^ n` has `-(1/n) log α*_n(β)` tending to the bipolar rate, also when it is infinite
[DS26, Theorem 3.8]. The exponent does not depend on `β`. -/
theorem tendsto_neg_log_minTestSize_div_bipolarRate (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n : ℕ ↦ -ENNReal.log (minTestSize (Measure.pi fun _ : Fin n ↦ Q₁)
      (sampleNull S₁ n) β) / (n : EReal)) atTop
        (𝓝 (bipolarRate Q₁ S₁)) :=
  tendsto_of_le_liminf_of_limsup_le (bipolarRate_le_liminf_neg_log_minTestSize_div Q₁ hS₁ hβ1)
    (limsup_neg_log_minTestSize_div_le_bipolarRate Q₁ hS₁ hβ0)

/-- **The Chernoff–Stein lemma, with strong converse.** For a simple null `{P₁}` and
`β ∈ (0, 1)`, the smallest probability under `P₁ ^ n` of a measurable set of `n` observations with
probability at least `β` under `Q₁ ^ n`, `α*_n(β)`, has `-(1/n) log α*_n(β)` tending to
`klDiv Q₁ P₁`, the bipolar rate of a simple null. -/
theorem tendsto_neg_log_minTestSize_div_klDiv (Q₁ P₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₁] (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n : ℕ ↦ -ENNReal.log (minTestSize (Measure.pi fun _ : Fin n ↦ Q₁)
      {Measure.pi fun _ : Fin n ↦ P₁} β) / (n : EReal)) atTop (𝓝 (klDiv Q₁ P₁ : EReal)) := by
  have h := tendsto_neg_log_minTestSize_div_bipolarRate Q₁ (S₁ := {P₁})
    (fun P hP ↦ by rw [Set.mem_singleton_iff.1 hP]; infer_instance) hβ0 hβ1
  simpa only [sampleNull_singleton, bipolarRate_singleton_eq_klDiv] using h

end ProbabilityTheory
