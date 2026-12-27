/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of the powers of a function in `L^k`

Under a finite measure, the powers `f ^ j` with `j ≤ k` of a function `f` in `L^k` are integrable.
Mathlib has this for the powers of the norm (`MeasureTheory.MemLp.integrable_norm_pow'`). For a real
random variable, these are the functions whose integrals are the moments of order at most `k`.

## Main statements

* `MeasureTheory.MemLp.integrable_pow_of_le`: `f ^ j` is integrable for `j ≤ k` and `f` in `L^k`.
-/

public section

namespace MeasureTheory

/-- Under a finite measure, the power `f ^ j` of a function `f` in `L^k` is integrable for
`j ≤ k`. -/
theorem MemLp.integrable_pow_of_le {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] [NormedDivisionRing 𝕜] {f : α → 𝕜} {j k : ℕ} (hf : MemLp f k μ)
    (hjk : j ≤ k) : Integrable (fun x ↦ f x ^ j) μ := by
  refine (integrable_norm_iff (hf.aestronglyMeasurable.pow j)).1 ?_
  simpa only [Pi.pow_apply, norm_pow] using
    (hf.mono_exponent (Nat.cast_le.2 hjk)).integrable_norm_pow'

end MeasureTheory
