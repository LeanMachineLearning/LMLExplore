/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Integrals against the finite-dimensional laws of a process

The integral of a nonnegative function against the law of finitely many coordinates of a process
`X` (Tau Ceti's `TauCeti.Probability.blockLaw` and `TauCeti.Probability.prefixLaw`) is the integral
of the function of these coordinates against the underlying measure.

## Main statements

* `TauCeti.Probability.lintegral_blockLaw`: the integral against the law of the coordinates
  `X (k 0), …, X (k (m - 1))`.
* `TauCeti.Probability.lintegral_prefixLaw`: the integral against the law of the first `n`
  coordinates.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω α ι : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}

/-- The integral of `f` against the law of the coordinates `X (k i)` of a process is the integral
of `f` of these coordinates. -/
theorem lintegral_blockLaw {X : ι → Ω → α} {m : ℕ} {k : Fin m → ι}
    (hX : ∀ i, AEMeasurable (X (k i)) μ) {f : (Fin m → α) → ℝ≥0∞}
    (hf : AEMeasurable f (blockLaw μ X k)) :
    ∫⁻ x, f x ∂blockLaw μ X k = ∫⁻ ω, f (fun i ↦ X (k i) ω) ∂μ := by
  rw [blockLaw_def] at hf ⊢
  exact lintegral_map' hf (AEMeasurable.of_eval hX)

/-- The integral of `f` against the law of the first `n` coordinates of a process is the integral
of `f` of these coordinates. -/
theorem lintegral_prefixLaw {X : ℕ → Ω → α} {n : ℕ} (hX : ∀ i : Fin n, AEMeasurable (X i) μ)
    {f : (Fin n → α) → ℝ≥0∞} (hf : AEMeasurable f (prefixLaw μ X n)) :
    ∫⁻ x, f x ∂prefixLaw μ X n = ∫⁻ ω, f (fun i ↦ X i ω) ∂μ := by
  rw [prefixLaw_def] at hf ⊢
  exact lintegral_blockLaw hX hf

end TauCeti.Probability
