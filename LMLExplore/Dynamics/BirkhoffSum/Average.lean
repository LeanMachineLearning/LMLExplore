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
# Birkhoff averages on invariant sets, and with values in `[0, ∞]`

Two complements to Mathlib's `Mathlib.Dynamics.BirkhoffSum.Average`. The Birkhoff averages of a
function `f` with values in `ℝ≥0∞` are `birkhoffAverage ℝ≥0 T f n x`, the division by `n` being the
multiplication by a scalar of `ℝ≥0`.

## Main statements

* `LMLExplore.birkhoffAverage_indicator`: the Birkhoff averages of the restriction of `f` to
  an invariant set are the restrictions of the Birkhoff averages of `f`.
* `LMLExplore.birkhoffAverage_nnreal_eq_ofReal_toReal`: a Birkhoff average of a function
  with values in `ℝ≥0∞`, finite at the points of the orbit that the average uses, is that of its
  real values.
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
