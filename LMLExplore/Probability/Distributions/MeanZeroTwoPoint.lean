/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Basic
import Statlib.ForMathlib.Probability.Distributions.Bernoulli

/-!
# Mean-zero laws on two points of the line

For `p ∈ [0, 1)` and a real `t`, the law with mass `p` at `t` and mass `1 - p` at `-p t / (1 - p)`
has mean `0`. It is the Bernoulli law `Ber(t, -(p * t / (1 - p)), p)`, whose parameter lives in the
unit interval; here the mass is a real number, clamped to `[0, 1]`, so that the laws at `t` form
one family indexed by `ℝ`. Integrals against it are computed with Mathlib's
`ProbabilityTheory.integral_bernoulliMeasure`, after rewriting with
`ProbabilityTheory.meanZeroTwoPoint_eq_bernoulliMeasure`.

## Main definitions

* `ProbabilityTheory.meanZeroTwoPoint t p`: the law `p δ_t + (1 - p) δ_{-p t / (1 - p)}`.

## Main statements

* `ProbabilityTheory.meanZeroTwoPoint_eq_bernoulliMeasure`: for `p ∈ [0, 1]`, it is the Bernoulli
  law with parameter `p` on the points `t` and `-p t / (1 - p)`.
* `ProbabilityTheory.integral_id_meanZeroTwoPoint`,
  `ProbabilityTheory.integral_sq_meanZeroTwoPoint`: for `p ∈ [0, 1)`, its mean is `0` and its
  second moment is `p t ^ 2 / (1 - p)`.
* `ProbabilityTheory.mgf_id_meanZeroTwoPoint`: its moment generating function, for `p ∈ [0, 1]`.
* `ProbabilityTheory.meanZeroTwoPoint_Ici`: for `t > 0` and `p ≤ 1`, the mass of `[t, ∞)` is `p`
  (`0` for `p ≤ 0`).
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace ProbabilityTheory

variable {t p : ℝ}

/-- The **mean-zero two-point law with mass `p` at `t`**: `p δ_t + (1 - p) δ_{-p t / (1 - p)}`,
a Bernoulli law on these two points, with the mass `p` clamped to `[0, 1]`. For `0 ≤ p < 1` it has
mean `0`. -/
noncomputable def meanZeroTwoPoint (t p : ℝ) : Measure ℝ :=
  Ber(t, -(p * t / (1 - p)), projIcc 0 1 zero_le_one p)

theorem meanZeroTwoPoint_def (t p : ℝ) :
    meanZeroTwoPoint t p = Ber(t, -(p * t / (1 - p)), projIcc 0 1 zero_le_one p) :=
  (rfl)

/-- For `p ∈ [0, 1]`, the mean-zero two-point law is the Bernoulli law with parameter `p`. -/
theorem meanZeroTwoPoint_eq_bernoulliMeasure (t : ℝ) (hp : p ∈ Icc 0 1) :
    meanZeroTwoPoint t p = Ber(t, -(p * t / (1 - p)), ⟨p, hp⟩) := by
  rw [meanZeroTwoPoint_def, projIcc_of_mem _ hp]

instance (t p : ℝ) : IsProbabilityMeasure (meanZeroTwoPoint t p) := by
  rw [meanZeroTwoPoint_def]
  infer_instance

/-- The mean-zero two-point law with mass `p ∈ [0, 1)` has mean `0`. -/
@[simp]
theorem integral_id_meanZeroTwoPoint (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ x, x ∂(meanZeroTwoPoint t p) = 0 := by
  rw [meanZeroTwoPoint_eq_bernoulliMeasure t ⟨hp0, hp1.le⟩, integral_bernoulliMeasure]
  have : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The mean-zero two-point law with mass `p ∈ [0, 1)` at `t` has second moment
`p t ^ 2 / (1 - p)`. -/
@[simp]
theorem integral_sq_meanZeroTwoPoint (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ x, x ^ 2 ∂(meanZeroTwoPoint t p) = p * t ^ 2 / (1 - p) := by
  rw [meanZeroTwoPoint_eq_bernoulliMeasure t ⟨hp0, hp1.le⟩, integral_bernoulliMeasure]
  have : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The moment generating function of the mean-zero two-point law with mass `p ∈ [0, 1]` at
`t`. -/
theorem mgf_id_meanZeroTwoPoint (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    mgf id (meanZeroTwoPoint t p) l =
      p * Real.exp (l * t) + (1 - p) * Real.exp (l * -(p * t / (1 - p))) := by
  simp [mgf, meanZeroTwoPoint_eq_bernoulliMeasure t ⟨hp0, hp1⟩, integral_bernoulliMeasure]

/-- For `t > 0` and `p ≤ 1`, the mean-zero two-point law with mass `p` at `t` gives the mass `p`
to `[t, ∞)` (`0` for `p ≤ 0`). -/
theorem meanZeroTwoPoint_Ici (ht : 0 < t) (hp : p ≤ 1) :
    meanZeroTwoPoint t p (Ici t) = ENNReal.ofReal p := by
  -- the second atom lies below `t`
  have hs : -(p * t / (1 - p)) ∉ Ici t := by
    rw [mem_Ici, not_le, neg_lt]
    rcases hp.lt_or_eq with hp | rfl
    · rw [lt_div_iff₀ (sub_pos.2 hp)]
      nlinarith
    · simpa using ht
  rw [meanZeroTwoPoint_def, bernoulliMeasure_apply_of_mem_of_notMem _ measurableSet_Ici
    self_mem_Ici hs, unitInterval.coe_toNNReal_eq_ofReal, coe_projIcc, min_eq_right hp]
  simp

end ProbabilityTheory
