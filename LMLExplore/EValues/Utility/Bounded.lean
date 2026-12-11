/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Statlib.EValues.EVariable
import Statlib.EValues.NumeraireExistence

/-!
# Maximizers of capped e-variables

Under a finite alternative measure, an e-variable can maximize the expectation of its pointwise
minimum with a finite cap. It can be chosen already below the cap.

## Main statements

* `ProbabilityTheory.exists_isMaxOn_lintegral_min`: existence of an e-variable
  bounded by a finite cap which maximizes the expectation of capped stakes.

## Implementation notes

The argument specializes Statlib's maximizer theorem to `z ↦ min z c`. It is adapted from
`Koning2024How/Koning2024/Applications.lean` in the
`nickwkoning/lean_utility_optimal` paper project.

## References

* [Kon26] N. W. Koning, *How e-values generalize hypothesis testing: a Neyman–Pearson lemma
  for the e-value*, arXiv:2409.05654v10, Corollary 6.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Under a finite alternative measure `Q`, and for null measures of mass at most one,
some e-variable bounded by a finite cap `c` maximizes the expected capped stake
`∫⁻ x, min (Y x) c ∂Q` over all e-variables. This is the existence part of
[Kon26, Corollary 6], allowing any finite cap. -/
theorem exists_isMaxOn_lintegral_min (S : Set (Measure Ω))
    (hS : ∀ P ∈ S, P Set.univ ≤ 1) (Q : Measure Ω) [IsFiniteMeasure Q]
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∃ X : Ω → ℝ≥0∞, IsEVar X S ∧ (∀ x, X x ≤ c) ∧
      IsMaxOn (fun Y ↦ ∫⁻ x, min (Y x) c ∂Q) {Y | IsEVar Y S} X := by
  let U (z : ℝ≥0∞) : EReal := (min z c : ℝ≥0∞)
  have hConcave : ConcaveOn ℝ≥0 Set.univ U := by
    have hMin : ConcaveOn ℝ≥0 Set.univ (fun z : ℝ≥0∞ ↦ min z c) :=
      (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)
    refine ⟨hMin.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [U, EReal.smul_nnreal_eq_mul, ← EReal.coe_nnreal_eq_coe_real,
      ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff,
      ENNReal.smul_def, smul_eq_mul] using hMin.2 hx hy ha hb hab
  have hCont : Continuous U :=
    continuous_coe_ennreal_ereal.comp (continuous_id.min continuous_const)
  have hUle (z : ℝ≥0∞) : U z ≤ (c.toReal : EReal) := by
    rw [EReal.coe_ennreal_toReal hc]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (min_le_right _ _)
  obtain ⟨X, hX, hOpt⟩ := (isEVarClass_isEVar S hS).exists_max_eintegral_utility
    hConcave hCont.upperSemicontinuous hUle Q
  refine ⟨fun x ↦ min (X x) c,
    hX.mono (hX.measurable.min measurable_const) (fun _ ↦ min_le_left _ _),
    fun _ ↦ min_le_right _ _, isMaxOn_iff.2 fun Y hY ↦ ?_⟩
  have hY' : IsEVar Y S := Set.mem_ofPred_eq.mp hY
  simpa only [U, eintegral_coe_ennreal, EReal.coe_ennreal_le_coe_ennreal_iff, min_assoc, min_self]
    using hOpt Y hY'

end ProbabilityTheory
