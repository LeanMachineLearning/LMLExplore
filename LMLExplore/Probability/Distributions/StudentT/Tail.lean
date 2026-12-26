/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import LMLExplore.Analysis.Asymptotics.RegularVariation.Karamata

/-!
# The tail of Student's laws

The density of Student's law with `ν > 0` degrees of freedom is nonincreasing on `[0, ∞)` and
regularly varying of index `-(ν + 1)` at `∞`. By Karamata's theorem, the probability of `(x, ∞)` is
equivalent to `C * ν ^ ((ν - 1) / 2) * x ^ (-ν)` as `x → ∞`, with
`C = Γ((ν + 1) / 2) / (√(ν π) Γ(ν / 2))` the density at `0`.

## Main statements

* `ProbabilityTheory.antitoneOn_studentTPDFReal`: the density is nonincreasing on `[0, ∞)`.
* `ProbabilityTheory.isEquivalent_studentTPDFReal`: the density is equivalent to a constant times
  `x ^ (-(ν + 1))` at `∞`. It is regularly varying of index `-(ν + 1)`
  (`ProbabilityTheory.isRegularlyVarying_studentTPDFReal`).
* `ProbabilityTheory.isEquivalent_studentTMeasure_real_Ioi`: the tail of Student's law.

## Implementation notes

`ProbabilityTheory.antitoneOn_studentTPDFReal` and
`ProbabilityTheory.isRegularlyVarying_studentTPDFReal` are adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/StudentT/Tail.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Filter Set Asymptotics TauCeti.Probability
open scoped Real Topology

namespace ProbabilityTheory

variable {ν : ℝ}

/-- The Student density is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_studentTPDFReal (hν : 0 < ν) : AntitoneOn (studentTPDFReal ν) (Ici 0) := by
  intro x hx y _ hxy
  rw [mem_Ici] at hx
  rw [studentTPDFReal_of_pos hν, studentTPDFReal_of_pos hν]
  refine mul_le_mul_of_nonneg_left ?_ (studentT_const_pos hν).le
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  gcongr

/-- The Student density with `ν` degrees of freedom is equivalent to `c * x ^ (-(ν + 1))` at `∞`,
with `c = Γ((ν + 1) / 2) / (√(ν π) Γ(ν / 2)) * ν ^ ((ν + 1) / 2)`. -/
theorem isEquivalent_studentTPDFReal (hν : 0 < ν) :
    studentTPDFReal ν ~[atTop] fun x ↦ Real.Gamma ((ν + 1) / 2) / (√(ν * π) *
      Real.Gamma (ν / 2)) * ν ^ ((ν + 1) / 2) * x ^ (-(ν + 1)) := by
  have hc := studentT_const_pos hν
  have h0 : Tendsto (fun x : ℝ ↦ ν / x ^ 2 + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop two_ne_zero).const_div_atTop ν).add_const (1 : ℝ)
  have h1 := h0.rpow_const (p := -((ν + 1) / 2)) (.inl one_ne_zero)
  rw [Real.one_rpow] at h1
  refine (isEquivalent_iff_tendsto_one ?_).2 (h1.congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h2 : 1 + x ^ 2 / ν = (ν / x ^ 2 + 1) * (x ^ 2 / ν) := by field_simp
    have h3 : (x ^ 2 / ν) ^ (-((ν + 1) / 2)) = ν ^ ((ν + 1) / 2) * x ^ (-(ν + 1)) := by
      rw [Real.div_rpow (by positivity) hν.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
        Real.rpow_neg hν.le, div_inv_eq_mul, mul_comm]
      congr 2
      push_cast
      ring
    rw [Pi.div_apply, studentTPDFReal_of_pos hν, h2, Real.mul_rpow (by positivity) (by positivity),
      h3]
    field_simp

/-- The Student density with `ν` degrees of freedom is regularly varying of index `-(ν + 1)` at
`∞`. -/
theorem isRegularlyVarying_studentTPDFReal (hν : 0 < ν) :
    IsRegularlyVarying (studentTPDFReal ν) (-(ν + 1)) atTop := by
  have hc := studentT_const_pos hν
  exact ((isRegularlyVarying_rpow _ (eventually_gt_atTop 0)).const_mul (by positivity)
    ).of_isEquivalent (measurable_studentTPDFReal ν) (isEquivalent_studentTPDFReal hν)
      fun t ht ↦ tendsto_id.const_mul_atTop ht

/-- **The tail of Student's laws.** For the Student law with `ν > 0` degrees of freedom, the
probability of `(x, ∞)` is equivalent to `C * ν ^ ((ν - 1) / 2) * x ^ (-ν)` as `x → ∞`, where
`C = Γ((ν + 1) / 2) / (√(ν π) Γ(ν / 2))` is the density at `0`. -/
theorem isEquivalent_studentTMeasure_real_Ioi (hν : 0 < ν) :
    (fun x ↦ (studentTMeasure ν).real (Ioi x)) ~[atTop]
      fun x ↦ Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) *
        ν ^ ((ν - 1) / 2) * x ^ (-ν) := by
  have h := (isRegularlyVarying_studentTPDFReal hν).isEquivalent_measureReal_Ioi (by linarith)
  simp_rw [← studentTPDF_eq_ofReal, ← studentTMeasure_def] at h
  refine (h.trans ((IsEquivalent.refl.mul (isEquivalent_studentTPDFReal hν)).neg.div
    IsEquivalent.refl)).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 : x ^ (-ν) = x * x ^ (-(ν + 1)) := by
    rw [← Real.rpow_one_add' hx.le (by linarith)]
    congr 1
    ring
  have h2 : ν ^ ((ν + 1) / 2) = ν * ν ^ ((ν - 1) / 2) := by
    rw [← Real.rpow_one_add' hν.le (by linarith)]
    congr 1
    ring
  have h3 : -(ν + 1) + 1 = -ν := by ring
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [h1, h2, h3]
  field_simp

end ProbabilityTheory
