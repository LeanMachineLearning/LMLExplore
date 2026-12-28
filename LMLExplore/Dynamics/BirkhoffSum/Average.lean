/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Dynamics.BirkhoffSum.Average
import LMLExplore.Dynamics.BirkhoffSum.Basic
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Birkhoff averages on invariant sets, of finite-valued maps, and with values in `[0, ∞]`

Complements to Mathlib's `Mathlib.Dynamics.BirkhoffSum.Average`. The Birkhoff averages of a
function `f` with values in `ℝ≥0∞` are `birkhoffAverage ℝ≥0 T f n x`, the division by `n` being the
multiplication by a scalar of `ℝ≥0`.

## Main statements

* `LMLExplore.birkhoffAverage_indicator`: the Birkhoff averages of the restriction of `f` to
  an invariant set are the restrictions of the Birkhoff averages of `f`.
* `LMLExplore.birkhoffAverage_comp_eq_sum`: for a map `g` with values in a finite type, the Birkhoff
  averages of `c ∘ g` are the sums of the values of `c` weighted by the frequencies of the values
  of `g` along the orbit.
* `LMLExplore.birkhoffAverage_nnreal_eq_div`: a Birkhoff average of a function with values in
  `ℝ≥0∞` is the Birkhoff sum divided by `n` in `ℝ≥0∞`.
* `LMLExplore.birkhoffAverage_nnreal_eq_ofReal_toReal`: a Birkhoff average of a function
  with values in `ℝ≥0∞`, finite at the points of the orbit that the average uses, is that of its
  real values.

## Implementation notes

`birkhoffAverage_comp_eq_sum` is adapted from `sum_range_eq_sum_stepCount_mul` in
`EValuesResearch/ForLMLExplore/InformationTheory/StepCount.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`.
-/

public section

open Set
open scoped ENNReal NNReal

namespace LMLExplore

variable {α M : Type*} {T : α → α}

/-- If the set `s` is invariant under `T`, the Birkhoff averages of the restriction of `f` to `s`
are the restrictions to `s` of the Birkhoff averages of `f`. -/
theorem birkhoffAverage_indicator (R : Type*) [DivisionSemiring R] [AddCommMonoid M] [Module R M]
    {s : Set α} (hs : T ⁻¹' s = s) (f : α → M) (n : ℕ) :
    birkhoffAverage R T (s.indicator f) n = s.indicator (birkhoffAverage R T f n) := by
  ext x
  simp [birkhoffAverage, birkhoffSum_indicator hs, indicator]

/-- **The Birkhoff averages of a function of a finite-valued map.** For a map `g` with values in a
finite type `E` and a function `c` on `E` with values in a semiring, the Birkhoff average of `c ∘ g`
is the sum over `e` of `c e` times the frequency of `e` among the values of `g` along the orbit. The
frequency is written as the Birkhoff average of the indicator of `{e}` at `g`. -/
theorem birkhoffAverage_comp_eq_sum (R : Type*) [DivisionSemiring R] [NonAssocSemiring M]
    [Module R M] [SMulCommClass R M M] {E : Type*} [Fintype E] (g : α → E) (c : E → M) (n : ℕ)
    (x : α) : birkhoffAverage R T (fun y ↦ c (g y)) n x =
      ∑ e, c e * birkhoffAverage R T (fun y ↦ ({e} : Set E).indicator 1 (g y)) n x := by
  classical
  have h (y : α) : c (g y) = ∑ e, c e * ({e} : Set E).indicator 1 (g y) := by
    simp [indicator_apply]
  simp only [birkhoffAverage, birkhoffSum, mul_smul_comm, Finset.mul_sum, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← h]

/-- The Birkhoff average of a function with values in `ℝ≥0∞`, defined with scalars in `ℝ≥0`, is the
Birkhoff sum divided by `n` in `ℝ≥0∞`. For `n = 0`, both sides are `0`. -/
theorem birkhoffAverage_nnreal_eq_div (f : α → ℝ≥0∞) (n : ℕ) (x : α) :
    birkhoffAverage ℝ≥0 T f n x = birkhoffSum T f n x / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [birkhoffAverage, ENNReal.smul_def, ENNReal.coe_inv (Nat.cast_ne_zero.2 hn),
      ENNReal.coe_natCast, smul_eq_mul, ENNReal.div_eq_inv_mul]

/-- If `f`, with values in `ℝ≥0∞`, is finite at the first `n` points of the orbit of `x`, its
Birkhoff average over these points is the Birkhoff average of the real function `(f ·).toReal`. -/
theorem birkhoffAverage_nnreal_eq_ofReal_toReal {f : α → ℝ≥0∞} {n : ℕ} {x : α}
    (hf : ∀ k < n, f (T^[k] x) ≠ ∞) :
    birkhoffAverage ℝ≥0 T f n x =
      ENNReal.ofReal (birkhoffAverage ℝ T (fun y ↦ (f y).toReal) n x) := by
  have hsum : ENNReal.ofReal (∑ k ∈ Finset.range n, (f (T^[k] x)).toReal) =
      ∑ k ∈ Finset.range n, f (T^[k] x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun k hk ↦ ENNReal.ofReal_toReal (hf k (Finset.mem_range.1 hk))
  rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  simp only [birkhoffSum, hsum, ENNReal.smul_def, smul_eq_mul]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, NNReal.coe_natCast]

end LMLExplore
