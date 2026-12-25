/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Constant bounds and `Lᵖ` norms of conditional expectations

If an integrable real function `f` is at least `a` almost everywhere under a nonzero finite
measure `μ`, then its conditional expectation given a sub-σ-algebra `m` is at least `a` almost
everywhere, so an almost sure constant upper bound `μ[f | m] ≤ c` forces `a ≤ c`. Symmetrically,
if `f ≤ b` almost everywhere, an almost sure constant lower bound `c ≤ μ[f | m]` forces `c ≤ b`.
For instance, the conditional mean of a variable with values in `[0, 1]` cannot be bounded above
by a negative constant, nor below by a constant larger than `1`.

For `f` with values in a Banach space and `1 ≤ p`, the `Lᵖ` norm of the centred conditional
expectation `μ[f | m] - μ[f]` is subadditive on integrable functions `f`. Under a probability
measure, it is at most twice the `Lᵖ` norm of `f`, for every `f`.

## Main statements

* `LMLExplore.le_of_ae_le_of_condExp_le`: if `a ≤ f` and `μ[f | m] ≤ c` almost everywhere, then
  `a ≤ c`.
* `LMLExplore.le_of_le_condExp_of_ae_le`: if `c ≤ μ[f | m]` and `f ≤ b` almost everywhere, then
  `c ≤ b`.
* `LMLExplore.eLpNorm_condExp_sub_integral_le`: `‖μ[f | m] - μ[f]‖ₚ ≤ 2 * ‖f‖ₚ` for `1 ≤ p`, under
  a probability measure.
* `LMLExplore.eLpNorm_condExp_add_sub_integral_le`: for integrable `f` and `g` and `1 ≤ p`,
  `‖μ[f + g | m] - μ[f + g]‖ₚ ≤ ‖μ[f | m] - μ[f]‖ₚ + ‖μ[g | m] - μ[g]‖ₚ`.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace LMLExplore

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section ConstantBounds

variable [IsFiniteMeasure μ] [NeZero μ] {f : Ω → ℝ} {a b c : ℝ}

/-- If `a ≤ f` almost everywhere and the conditional expectation of `f` given a sub-σ-algebra `m`
is at most `c` almost everywhere, under a nonzero finite measure, then `a ≤ c`. -/
lemma le_of_ae_le_of_condExp_le (hm : m ≤ mΩ) (hf : Integrable f μ) (ha : ∀ᵐ ω ∂μ, a ≤ f ω)
    (hc : μ[f | m] ≤ᵐ[μ] fun _ ↦ c) : a ≤ c := by
  have h := condExp_mono (m := m) (integrable_const a) hf ha
  rw [condExp_const hm] at h
  obtain ⟨_, h1, h2⟩ := (h.and hc).exists
  exact h1.trans h2

/-- If the conditional expectation of `f` given a sub-σ-algebra `m` is at least `c` almost
everywhere and `f ≤ b` almost everywhere, under a nonzero finite measure, then `c ≤ b`. -/
lemma le_of_le_condExp_of_ae_le (hm : m ≤ mΩ) (hf : Integrable f μ)
    (hc : (fun _ ↦ c) ≤ᵐ[μ] μ[f | m]) (hb : ∀ᵐ ω ∂μ, f ω ≤ b) : c ≤ b := by
  have h := condExp_mono (m := m) hf (integrable_const b) hb
  rw [condExp_const hm] at h
  obtain ⟨_, h1, h2⟩ := (hc.and h).exists
  exact h1.trans h2

end ConstantBounds

section LpNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞}

/-- Under a probability measure `μ`, the norm in `Lᵖ(μ)`, `1 ≤ p`, of the centred conditional
expectation `μ[f | m] - μ[f]` is at most twice that of `f`. -/
lemma eLpNorm_condExp_sub_integral_le [IsProbabilityMeasure μ] (f : Ω → E) (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ (μ[f | m]) ω - μ[f]) p μ ≤ 2 * eLpNorm f p μ := by
  have h : ‖μ[f]‖ₑ ≤ eLpNorm f p μ :=
    (eNorm_integral_le_lintegral_eNorm f).trans (lintegral_eNorm_le_eLpNorm_one.trans
      (eLpNorm_le_eLpNorm_of_exponent_le hp))
  calc eLpNorm (fun ω ↦ (μ[f | m]) ω - μ[f]) p μ
  _ ≤ eLpNorm (μ[f | m]) p μ + eLpNorm (fun _ ↦ μ[f]) p μ := eLpNorm_sub_le hp
  _ ≤ eLpNorm f p μ + eLpNorm f p μ := by
    gcongr
    · exact eLpNorm_condExp_le_eLpNorm f hp
    · simpa [eLpNorm_const _ (one_pos.trans_le hp).ne' (IsProbabilityMeasure.ne_zero μ)] using h
  _ = 2 * eLpNorm f p μ := (two_mul _).symm

/-- For integrable `f` and `g`, the norm in `Lᵖ(μ)`, `1 ≤ p`, of the centred conditional expectation
`μ[f + g | m] - μ[f + g]` is at most the sum of those of `μ[f | m] - μ[f]` and
`μ[g | m] - μ[g]`. -/
lemma eLpNorm_condExp_add_sub_integral_le {f g : Ω → E} (hf : Integrable f μ)
    (hg : Integrable g μ) (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ (μ[f + g | m]) ω - μ[f + g]) p μ ≤
      eLpNorm (fun ω ↦ (μ[f | m]) ω - μ[f]) p μ + eLpNorm (fun ω ↦ (μ[g | m]) ω - μ[g]) p μ := by
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le hp)
  filter_upwards [condExp_add hf hg m] with ω hω
  rw [integral_add' hf hg]
  simp only [hω, Pi.add_apply, add_sub_add_comm]

end LpNorm

end LMLExplore
