/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Basic
import LMLExplore.Analysis.SpecialFunctions.Exp
import Statlib.ForMathlib.Probability.Distributions.Bernoulli

/-!
# Mean-zero laws on two points of the line

For `p ∈ [0, 1)` and a real `t`, the law with mass `p` at `t` and mass `1 - p` at `-p t / (1 - p)`
has mean `0`. It is the Bernoulli law `Ber(t, -(p * t / (1 - p)), p)`, whose parameter lives in the
unit interval; here the mass is a real number, clamped to `[0, 1]`, so that the laws at `t` form
one family indexed by `ℝ`.

## Main definitions

* `ProbabilityTheory.meanZeroTwoPoint t p`: the law `p δ_t + (1 - p) δ_{-p t / (1 - p)}`.

## Main statements

* `ProbabilityTheory.meanZeroTwoPoint_eq_bernoulliMeasure`: for `p ∈ [0, 1]`, it is the Bernoulli
  law with parameter `p` on the points `t` and `-p t / (1 - p)`.
* `ProbabilityTheory.integrable_meanZeroTwoPoint`, `ProbabilityTheory.integral_meanZeroTwoPoint`:
  every function is integrable with respect to it, with integral
  `p f(t) + (1 - p) f(-p t / (1 - p))` for `p ∈ [0, 1]`.
* `ProbabilityTheory.integral_id_meanZeroTwoPoint`,
  `ProbabilityTheory.integral_sq_meanZeroTwoPoint`: for `p ∈ [0, 1)`, its mean is `0` and its
  second moment is `p t ^ 2 / (1 - p)`.
* `ProbabilityTheory.mgf_id_meanZeroTwoPoint`: its moment generating function, for `p ∈ [0, 1]`.
* `ProbabilityTheory.continuousAt_mgf_id_meanZeroTwoPoint`: for `p ≠ 1`, that function is jointly
  continuous in the mass and its argument.
* `ProbabilityTheory.mgf_id_meanZeroTwoPoint_le_one_add`: for `p ∈ [0, 1)` and `t ≥ 0`, its
  second-order upper bound near `0`.
* `ProbabilityTheory.meanZeroTwoPoint_apply_of_mem_of_notMem`: for `p ≤ 1`, the mass of a measurable
  set that contains `t` and not the other atom is `p` (`0` for `p ≤ 0`), as for `{t}` when `t ≠ 0`
  (`ProbabilityTheory.meanZeroTwoPoint_singleton`) and for `[t, ∞)` when `t > 0`
  (`ProbabilityTheory.meanZeroTwoPoint_Ici`).
-/

public section

open MeasureTheory Real Set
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

section Integral

variable {E : Type*} [NormedAddCommGroup E]

/-- Every function is integrable with respect to the mean-zero two-point law. -/
theorem integrable_meanZeroTwoPoint (t p : ℝ) (f : ℝ → E) :
    Integrable f (meanZeroTwoPoint t p) := by
  rw [meanZeroTwoPoint_def]
  exact integrable_bernoulliMeasure _ _ _ _

/-- The integral of a function against the mean-zero two-point law with mass `p ∈ [0, 1]` at
`t`. -/
theorem integral_meanZeroTwoPoint [NormedSpace ℝ E] [CompleteSpace E] (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → E) :
    ∫ x, f x ∂(meanZeroTwoPoint t p) = p • f t + (1 - p) • f (-(p * t / (1 - p))) := by
  rw [meanZeroTwoPoint_eq_bernoulliMeasure t ⟨hp0, hp1⟩, integral_bernoulliMeasure]

end Integral

/-- The mean-zero two-point law with mass `p ∈ [0, 1)` has mean `0`. -/
@[simp]
theorem integral_id_meanZeroTwoPoint (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ x, x ∂(meanZeroTwoPoint t p) = 0 := by
  rw [integral_meanZeroTwoPoint hp0 hp1.le]
  have : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The mean-zero two-point law with mass `p ∈ [0, 1)` at `t` has second moment
`p t ^ 2 / (1 - p)`. -/
@[simp]
theorem integral_sq_meanZeroTwoPoint (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ x, x ^ 2 ∂(meanZeroTwoPoint t p) = p * t ^ 2 / (1 - p) := by
  rw [integral_meanZeroTwoPoint hp0 hp1.le]
  have : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The moment generating function of the mean-zero two-point law with mass `p ∈ [0, 1]` at
`t`. -/
theorem mgf_id_meanZeroTwoPoint (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    mgf id (meanZeroTwoPoint t p) l =
      p * exp (l * t) + (1 - p) * exp (l * -(p * t / (1 - p))) := by
  simp [mgf, integral_meanZeroTwoPoint hp0 hp1]

/-- The moment generating function of the mean-zero two-point law with mass `p` at `t` is jointly
continuous in `p` and its argument at every `(p, l)` with `p ≠ 1`. -/
theorem continuousAt_mgf_id_meanZeroTwoPoint (hp : p ≠ 1) (l : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ mgf id (meanZeroTwoPoint t q.1) q.2) (p, l) := by
  simp only [mgf, meanZeroTwoPoint_def, integral_bernoulliMeasure, coe_projIcc, id, smul_eq_mul]
  have : 1 - (p, l).1 ≠ 0 := sub_ne_zero.2 hp.symm
  fun_prop (disch := assumption)

/-- Near `l = 0`, the moment generating function of the mean-zero two-point law with mass
`p ∈ [0, 1)` at `t ≥ 0` exceeds `1` by at most `l ^ 2 (m₂ / 2 + (t ^ 3 + S ^ 3) |l|)`, where
`m₂ = p t ^ 2 / (1 - p)` is its second moment and `S` is any bound on `p t / (1 - p)`: this holds
when `|l| t ≤ 1` and `|l| S ≤ 1`. -/
theorem mgf_id_meanZeroTwoPoint_le_one_add (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p < 1) {S l : ℝ}
    (hS : p * t / (1 - p) ≤ S) (hlt : |l| * t ≤ 1) (hlS : |l| * S ≤ 1) :
    mgf id (meanZeroTwoPoint t p) l ≤
      1 + l ^ 2 * (p * t ^ 2 / (1 - p) / 2 + (t ^ 3 + S ^ 3) * |l|) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  set s := p * t / (1 - p) with hs
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hp0 ht) h1p.le
  have hx1 : |l * t| ≤ 1 := by rwa [abs_mul, abs_of_nonneg ht]
  have hx2 : |l * -s| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hs0]
    nlinarith [abs_nonneg l]
  have e1 := (abs_le.1 (abs_exp_sub_one_sub_id_sub_sq_div_two_le hx1)).2
  have e2 := (abs_le.1 (abs_exp_sub_one_sub_id_sub_sq_div_two_le hx2)).2
  rw [abs_mul, abs_of_nonneg ht] at e1
  rw [abs_mul, abs_neg, abs_of_nonneg hs0] at e2
  -- the mean is `0`: `p t = (1 - p) s`
  have hmean : (1 - p) * s = p * t := by rw [hs, mul_div_cancel₀ _ h1p.ne']
  have hm2 : p * t ^ 2 / (1 - p) = p * t ^ 2 + (1 - p) * s ^ 2 := by
    rw [hs]
    field_simp
    ring
  have hcube : p * (|l| * t) ^ 3 + (1 - p) * (|l| * s) ^ 3 ≤ (t ^ 3 + S ^ 3) * |l| * l ^ 2 := by
    have hsS3 : s ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hs0 hS 3
    have hl3 : |l| ^ 3 = |l| * l ^ 2 := by
      rw [pow_succ, sq_abs]
      ring
    have : p * (|l| * t) ^ 3 + (1 - p) * (|l| * s) ^ 3 =
        |l| ^ 3 * (p * t ^ 3 + (1 - p) * s ^ 3) := by ring
    rw [this, hl3]
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have hs3 : 0 ≤ s ^ 3 := by positivity
    have : p * t ^ 3 + (1 - p) * s ^ 3 ≤ t ^ 3 + S ^ 3 := by nlinarith
    have : 0 ≤ |l| * l ^ 2 := by positivity
    nlinarith
  rw [mgf_id_meanZeroTwoPoint hp0 hp1.le, hm2, ← hs]
  have e1' := mul_le_mul_of_nonneg_left e1 hp0
  have e2' := mul_le_mul_of_nonneg_left e2 h1p.le
  have hl : l * ((1 - p) * s) = l * (p * t) := by rw [hmean]
  nlinarith

/-- For `p ≤ 1`, the mean-zero two-point law with mass `p` at `t` gives the mass `p` to a measurable
set that contains `t` and not the other atom `-p t / (1 - p)` (`0` for `p ≤ 0`). -/
theorem meanZeroTwoPoint_apply_of_mem_of_notMem {s : Set ℝ} (hp : p ≤ 1) (hs : MeasurableSet s)
    (ht : t ∈ s) (hts : -(p * t / (1 - p)) ∉ s) : meanZeroTwoPoint t p s = ENNReal.ofReal p := by
  rw [meanZeroTwoPoint_def, bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hts,
    unitInterval.coe_toNNReal_eq_ofReal, coe_projIcc, min_eq_right hp]
  simp

/-- For `t ≠ 0` and `p ≤ 1`, the mean-zero two-point law with mass `p` at `t` gives the mass `p`
to `{t}` (`0` for `p ≤ 0`). -/
theorem meanZeroTwoPoint_singleton (ht : t ≠ 0) (hp : p ≤ 1) :
    meanZeroTwoPoint t p {t} = ENNReal.ofReal p := by
  refine meanZeroTwoPoint_apply_of_mem_of_notMem hp (measurableSet_singleton t) rfl fun h ↦ ht ?_
  rw [mem_singleton_iff] at h
  rcases hp.lt_or_eq with hp | rfl
  · have : 1 - p ≠ 0 := (sub_pos.2 hp).ne'
    field_simp at h
    linarith
  · simpa using h.symm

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
  exact meanZeroTwoPoint_apply_of_mem_of_notMem hp measurableSet_Ici self_mem_Ici hs

end ProbabilityTheory
