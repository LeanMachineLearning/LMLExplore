/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.BipolarRate.CountableCover
public import LMLExplore.EValues.Null.PointwiseClosure
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.EValues.BipolarRate.Countable
import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Measure.Singletons

/-!
# The pointwise closure and the bipolar rate of the weakly closed null on `ℕ`

Let `Q` be a probability measure on `ℕ` and, for `j : ℕ`, let
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`. When `Q` charges every point, the smallest relative
entropy from `Q` to the i.i.d. null of the laws `P_j` is infinite, and the null is weakly closed
(`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic`).

As `j → ∞`, the masses of the points under `P_j` tend to those under `Q / 2`: half of the mass
escapes to infinity with `δ_{j + 1}`. So the pointwise closure of the null is the null with `Q / 2`
added. On a countable space, the bipolar rate is the smallest divergence from the alternative to
the pointwise closure of the null (`ProbabilityTheory.bipolarRate_eq_klInf_pointwiseClosure`), and
here it is the divergence `klIntegral Q (Q / 2) = log 2` to this limit, smaller than the smallest
relative entropy to the null [DS26, Counterexample 4.17]. The probability measures of the pointwise
closure are the members of the null, at infinite divergence from `Q`: on a countable space, the
bipolar rate is not the smallest divergence to the probability measures of the pointwise closure of
the null [EVR26, Note 43, Example 3]. The rate along countable covers of the null, which is the
smallest relative entropy for a countable null, is infinite: in
`bipolarRate ≤ sigmaBipolarRate ≤ klInf`, the first inequality is strict and the second is an
equality [EVR26, Note 44].

## Main statements

* `ProbabilityTheory.tendsto_cond_dirac_mixtures_singleton`: as `j → ∞`, the masses of the points
  under `P_j` tend to those under `Q / 2`.
* `ProbabilityTheory.pointwiseClosure_cond_dirac_mixtures`: the pointwise closure of the null is
  the null with `Q / 2` added.
* `ProbabilityTheory.bipolarRate_cond_dirac_mixtures_eq_klIntegral`: the bipolar rate is
  `klIntegral Q (Q / 2)`.
* `ProbabilityTheory.bipolarRate_cond_dirac_mixtures`: the bipolar rate is `log 2`.
* `ProbabilityTheory.klInf_setOf_isProbabilityMeasure_pointwiseClosure_cond_dirac_mixtures`: the
  smallest divergence from `Q` to the probability measures of the pointwise closure is infinite.
* `ProbabilityTheory.bipolarRate_cond_dirac_mixtures_lt_klInf`: it is larger than the bipolar rate.
* `ProbabilityTheory.sigmaBipolarRate_cond_dirac_mixtures`: the rate along countable covers of the
  null is infinite.

## Implementation notes

The statement of `ProbabilityTheory.bipolarRate_cond_dirac_mixtures` is adapted from
`EValuesResearch/Results/FiniteAlphabetRate.lean` (commit `9eee1f2`), and the other statements
and their proofs from `EValuesResearch/Results/CountableAlphabetRate.lean` (commit `83205cb`), in
the paper project `RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The sources
state them for the law `Q {x} = 2 ^ (-(x + 1))` only, with the laws `P_j` for `j ≥ 1`; they are
stated here for every `Q`, for the null of
`LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic`. The source proves the bipolar rate
`log 2` directly, from an upper bound on the expectation of the e-variables and the
Donsker–Varadhan inequality; here it is a consequence of the bipolar rate on a countable alphabet
[DS26, Theorem 4.14].

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*,
  Example 3, and Note 44, `results/44-regret-pointwise-and-uniform-consistency.md`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Q : Measure ℕ}

/-- As `j → ∞`, the mass of `x` under `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` tends to its mass
under `Q / 2`. -/
theorem tendsto_cond_dirac_mixtures_singleton [IsProbabilityMeasure Q] (x : ℕ) :
    Tendsto (fun j : ℕ ↦ ((2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) {x})
      atTop (𝓝 (((2⁻¹ : ℝ≥0∞) • Q) {x})) := by
  -- the mass of the complement of `j` tends to one
  have h0 : Tendsto (fun j : ℕ ↦ Q {j}) atTop (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
    have h := Measure.tsum_indicator_apply_singleton Q univ MeasurableSet.univ
    rw [indicator_univ] at h
    rw [h]
    exact measure_ne_top Q univ
  have h1 : Tendsto (fun j : ℕ ↦ (Q {j}ᶜ)⁻¹) atTop (𝓝 1) := by
    simp_rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
    simpa using tendsto_inv_iff.2
      (ENNReal.Tendsto.sub tendsto_const_nhds h0 (.inl ENNReal.one_ne_top))
  have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const (b := Q {x}) h1
    (.inl one_ne_zero)) (a := (2 : ℝ≥0∞)⁻¹) (.inr (by simp))
  rw [one_mul] at h2
  refine (tendsto_congr' ?_).1 (by simpa [smul_apply] using h2)
  -- for `j > x`, the mass of `x` under `P_j` is `Q {x} / (2 Q {j}ᶜ)`
  filter_upwards [eventually_gt_atTop x] with j hj
  have hxj : x ≠ j := hj.ne
  have hxj1 : x ≠ j + 1 := by omega
  simp [cond_apply (measurableSet_singleton j).compl,
    inter_eq_right.2 (singleton_subset_iff.2 (mem_compl_singleton_iff.2 hxj)),
    Measure.dirac_apply' _ (measurableSet_singleton x),
    indicator_of_notMem (mem_singleton_iff.not.2 hxj1.symm)]

/-- **The pointwise closure of the weakly closed null on `ℕ`** [EVR26, Note 43, Example 3]. For a
probability measure `Q` on `ℕ`, the pointwise closure of the laws
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` is the set of these laws with `Q / 2` added: as `j → ∞`,
the masses of the points under `P_j` tend to those under `Q / 2`. -/
theorem pointwiseClosure_cond_dirac_mixtures (Q : Measure ℕ) [IsProbabilityMeasure Q] :
    pointwiseClosure (Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) =
      insert ((2⁻¹ : ℝ≥0∞) • Q) (Set.range fun j : ℕ ↦
        (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) :=
  pointwiseClosure_range_of_tendsto tendsto_cond_dirac_mixtures_singleton

/-- **The bipolar rate is the divergence to the limit that lost half of its mass**
[DS26, Example 6.16]. If `Q` is a probability measure on `ℕ` that charges every point, the
bipolar rate of `Q` against the null of the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` is the
divergence `klIntegral Q (Q / 2)` from `Q` to the member `Q / 2` of the pointwise closure of the
null. -/
theorem bipolarRate_cond_dirac_mixtures_eq_klIntegral [IsProbabilityMeasure Q]
    (hQ : ∀ x, Q {x} ≠ 0) :
    bipolarRate Q (Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) =
      klIntegral Q ((2⁻¹ : ℝ≥0∞) • Q) := by
  -- the smallest divergence to the pointwise closure, whose members other than `Q / 2` are at
  -- infinite divergence
  rw [bipolarRate_eq_klInf_pointwiseClosure Q (forall_mem_range.2 fun j ↦
      isProbabilityMeasure_cond_dirac_mixture (measure_compl_singleton_ne_zero hQ j)),
    pointwiseClosure_cond_dirac_mixtures, insert_eq, klInf_union]
  simp [klInf_cond_dirac_mixtures hQ]

/-- **The bipolar rate of the weakly closed null on `ℕ`** [DS26, Counterexample 4.17]. If `Q` is a
probability measure on `ℕ` that charges every point, the bipolar rate of `Q` against the null of
the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` is `log 2`, while the smallest relative entropy
from `Q` to the null is infinite (`klInf_cond_dirac_mixtures`). -/
theorem bipolarRate_cond_dirac_mixtures [IsProbabilityMeasure Q] (hQ : ∀ x, Q {x} ≠ 0) :
    bipolarRate Q (Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) = (Real.log 2 : ℝ) := by
  rw [bipolarRate_cond_dirac_mixtures_eq_klIntegral hQ,
    klIntegral_smul_right_self (by simp) (by simp)]
  simp [Real.log_inv]

/-- **The probability measures of the pointwise closure are at infinite divergence**
[EVR26, Note 43, Example 3]. If `Q` is a probability measure on `ℕ` that charges every point, the
probability measures of the pointwise closure of the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`
are these laws, since the other member `Q / 2` has mass `1 / 2`, and the smallest relative entropy
from `Q` to them is infinite (`klInf_cond_dirac_mixtures`). -/
theorem klInf_setOf_isProbabilityMeasure_pointwiseClosure_cond_dirac_mixtures
    [IsProbabilityMeasure Q] (hQ : ∀ x, Q {x} ≠ 0) :
    klInf Q {R | R ∈ pointwiseClosure (Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) ∧
        IsProbabilityMeasure R} = ⊤ := by
  refine eq_top_iff.2 ((klInf_cond_dirac_mixtures hQ).symm.le.trans (klInf_anti ?_))
  rintro R ⟨hR, hRprob⟩
  rw [pointwiseClosure_cond_dirac_mixtures] at hR
  refine hR.resolve_left fun h ↦ ?_
  have h1 := hRprob.measure_univ
  simp [h] at h1

/-- **With the probability measures only, the formula for the bipolar rate fails**
[EVR26, Note 43, Example 3]. If `Q` is a probability measure on `ℕ` that charges every point, the
bipolar rate of `Q` against the null of the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` is smaller
than the smallest divergence from `Q` to the probability measures of the pointwise closure of the
null, while it is the smallest divergence to the whole pointwise closure
(`bipolarRate_eq_klInf_pointwiseClosure`). -/
theorem bipolarRate_cond_dirac_mixtures_lt_klInf [IsProbabilityMeasure Q] (hQ : ∀ x, Q {x} ≠ 0) :
    bipolarRate Q (Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) <
      klInf Q {R | R ∈ pointwiseClosure (Set.range fun j : ℕ ↦
        (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) ∧
          IsProbabilityMeasure R} := by
  rw [bipolarRate_cond_dirac_mixtures hQ,
    klInf_setOf_isProbabilityMeasure_pointwiseClosure_cond_dirac_mixtures hQ]
  exact EReal.coe_lt_top _

/-- **The rate along countable covers of the weakly closed null on `ℕ` is infinite**
[EVR26, Note 44]. If `Q` is a probability measure on `ℕ` that charges every point, the rate along
countable covers of `Q` against the null of the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` is
infinite, as is the smallest relative entropy from `Q` to the null (`klInf_cond_dirac_mixtures`),
while the bipolar rate is `log 2` (`bipolarRate_cond_dirac_mixtures`). -/
theorem sigmaBipolarRate_cond_dirac_mixtures [IsProbabilityMeasure Q] (hQ : ∀ x, Q {x} ≠ 0) :
    sigmaBipolarRate Q (Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Q[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1)) = ⊤ := by
  rw [sigmaBipolarRate_eq_klInf_of_countable Q (forall_mem_range.2 fun j ↦
      isProbabilityMeasure_cond_dirac_mixture (measure_compl_singleton_ne_zero hQ j))
    (countable_range _), klInf_cond_dirac_mixtures hQ]

end ProbabilityTheory
