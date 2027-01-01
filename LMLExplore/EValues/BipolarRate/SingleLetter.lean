/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic

/-!
# When one observation attains the smallest relative entropy

For a probability measure `Q₁` and a null `S₁` of measures of mass at most one on a measurable
space, the maximal expected logarithm `maxLogGrowth Q₁ S₁ n` of an `n`-sample e-variable is at least
`n` times that of one observation, by superadditivity, and at most `n` times the smallest relative
entropy from `Q₁` to the null. If one observation already attains the smallest relative entropy,
that is, if `klInf Q₁ S₁ ≤ maxLogGrowth Q₁ S₁ 1`, the three quantities agree: for every `n ≠ 0`, `n`
observations are worth exactly `n` times one, and the bipolar rate is the smallest relative entropy
[EVR26, Note 11, Theorem 9]. No semicontinuity, convexity or compactness of the null is assumed, and
for the value of the rate finite measures suffice. The weaker hypothesis
`bipolarRate Q₁ S₁ ≤ maxLogGrowth Q₁ S₁ 1` already gives `bipolarRate Q₁ S₁ = maxLogGrowth Q₁ S₁ 1`
for any null and, for a null of measures of mass at most `1`,
`maxLogGrowth Q₁ S₁ n = n * maxLogGrowth Q₁ S₁ 1` for `n ≠ 0`.

For a weakly compact convex null the hypothesis holds [RR26, Proposition 4.5].

## Main statements

* `ProbabilityTheory.bipolarRate_eq_maxLogGrowth_one_of_le`: if the bipolar rate is at most the
  growth of one observation, the two are equal.
* `ProbabilityTheory.maxLogGrowth_eq_mul_of_bipolarRate_le`: if the bipolar rate is at most the
  growth of one observation, then `maxLogGrowth Q₁ S₁ n = n * maxLogGrowth Q₁ S₁ 1` for `n ≠ 0`.
* `ProbabilityTheory.bipolarRate_eq_klInf_of_klInf_le_maxLogGrowth_one`: if one
  observation attains the smallest relative entropy, the bipolar rate is the smallest relative
  entropy [DS26, Corollary 4.11].
* `ProbabilityTheory.maxLogGrowth_eq_mul_of_klInf_le_maxLogGrowth_one`: and then
  `maxLogGrowth Q₁ S₁ n = n * maxLogGrowth Q₁ S₁ 1` for `n ≠ 0` [DS26, Corollary 4.11].

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 11, and its
  Lean library `EValuesResearch`, github.com/RemyDegenne/evalues_research, 2026.
* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q₁ : Measure 𝓧} {S₁ : Set (Measure 𝓧)} {n : ℕ}

/-- If the bipolar rate is at most the maximal expected logarithm of a one-observation
e-variable, the two are equal. -/
theorem bipolarRate_eq_maxLogGrowth_one_of_le (h : bipolarRate Q₁ S₁ ≤ maxLogGrowth Q₁ S₁ 1) :
    bipolarRate Q₁ S₁ = maxLogGrowth Q₁ S₁ 1 :=
  le_antisymm h (maxLogGrowth_one_le_bipolarRate Q₁ S₁)

/-- If the bipolar rate is at most the maximal expected logarithm of a one-observation
e-variable, then for `n ≠ 0`, `n` observations are worth `n` times one. -/
theorem maxLogGrowth_eq_mul_of_bipolarRate_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (h : bipolarRate Q₁ S₁ ≤ maxLogGrowth Q₁ S₁ 1)
    (hn : n ≠ 0) : maxLogGrowth Q₁ S₁ n = n * maxLogGrowth Q₁ S₁ 1 :=
  le_antisymm ((maxLogGrowth_le_mul_bipolarRate Q₁ S₁ hn).trans (by gcongr))
    (mul_maxLogGrowth_one_le Q₁ hS₁ n)

/-- If one observation attains the smallest relative entropy from `Q₁` to a null of finite measures,
the bipolar rate is the maximal expected logarithm of a one-observation e-variable [EVR26, Note 11,
Theorem 9]. -/
theorem bipolarRate_eq_maxLogGrowth_one_of_klInf_le (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P)
    (h : klInf Q₁ S₁ ≤ maxLogGrowth Q₁ S₁ 1) :
    bipolarRate Q₁ S₁ = maxLogGrowth Q₁ S₁ 1 :=
  bipolarRate_eq_maxLogGrowth_one_of_le ((bipolarRate_le_klInf Q₁ hS₁).trans h)

/-- If one observation attains the smallest relative entropy from `Q₁` to a null of finite measures,
the bipolar rate is the smallest relative entropy [DS26, Corollary 4.11]. -/
theorem bipolarRate_eq_klInf_of_klInf_le_maxLogGrowth_one (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P)
    (h : klInf Q₁ S₁ ≤ maxLogGrowth Q₁ S₁ 1) :
    bipolarRate Q₁ S₁ = klInf Q₁ S₁ :=
  le_antisymm (bipolarRate_le_klInf Q₁ hS₁) (h.trans (maxLogGrowth_one_le_bipolarRate Q₁ S₁))

/-- If one observation attains the smallest relative entropy from `Q₁` to a null of measures of mass
at most one, then for `n ≠ 0`, `n` observations are worth `n` times one: the maximal expected
logarithm of an `n`-sample e-variable is `n` times that of a one-observation e-variable. The common
value may be infinite [DS26, Corollary 4.11]. -/
theorem maxLogGrowth_eq_mul_of_klInf_le_maxLogGrowth_one (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1)
    (h : klInf Q₁ S₁ ≤ maxLogGrowth Q₁ S₁ 1) (hn : n ≠ 0) :
    maxLogGrowth Q₁ S₁ n = n * maxLogGrowth Q₁ S₁ 1 :=
  maxLogGrowth_eq_mul_of_bipolarRate_le Q₁ hS₁ ((bipolarRate_le_klInf Q₁
    fun P hP ↦ ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩).trans h) hn

end ProbabilityTheory
