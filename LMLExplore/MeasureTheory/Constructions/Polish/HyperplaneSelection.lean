/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.MeasureTheory.Constructions.Polish.Selection
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Borel selection of dominating hyperplanes

Let `f : X × Y → [-∞, ∞]` be upper semi-analytic, that is, its strict superlevel sets are analytic,
and let `φ : Y → V` be a Borel map into a finite-dimensional real inner product space. If each
section `f (x, ·)` lies below some affine function `y ↦ ⟪b, φ y⟫ + c` of the features `φ y`, then
the coefficients `b` and `c` can be chosen as Borel functions of `x`. The same holds for linear
functions `y ↦ ⟪b, φ y⟫`.

For `φ` the inclusion of a subset `Y ⊆ ℝⁿ`, these are the selection theorems of [Cle26c] for
dominating hyperplanes. The features give the selection of bets: when `f (x, y)` is the value, after
the past `x` and the next observation `y`, of an envelope that lies below an affine function of a
statistic `φ y`, the bet on `φ y` can be chosen as a Borel function of the past.

## Main statements

For `X` a Hausdorff space whose open sets are measurable, and `Y` a topological space with its Borel
σ-algebra:

* `MeasureTheory.exists_measurable_le_inner_add_of_analyticSet`: the Borel selection of a dominating
  affine function, which contains [Cle26c, Theorem 1, Corollary 1].
* `MeasureTheory.exists_measurable_le_inner_of_analyticSet`: the Borel selection of a dominating
  linear function, which contains [Cle26c, Corollaries 2, 3].

## Implementation notes

[Cle26c] proves the affine case by induction on the dimension, separating one coefficient at a time,
and derives the linear case from it. Here both are cases of
`MeasureTheory.exists_measurable_forall_le_of_analyticSet`, which needs neither convexity nor
linearity: the coefficients range over a σ-compact space, and the bound is continuous in them.
[Cle26c] takes `X` and `Y` standard Borel; these results apply with compatible Polish topologies on
`X` and `Y`.

The statements are adapted from
`ForLMLExplore/MeasureTheory/Constructions/Polish/HyperplaneSelection.lean` in the formalization of
E. Clerico, *On the optimality of coin-betting for mean estimation*, in the paper project
`RemyDegenne/Clerico2025Optimality`, at commit `9ae4f7b91d8833ef189febd6e08030546a0e236e`
(Apache 2.0).

## References

* [Cle26c] E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory

variable {X Y V : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f : X × Y → EReal} {φ : Y → V}

/-- **Borel selection of dominating affine functions**: let `X` be a Hausdorff space whose open sets
are measurable, `Y` a topological space with its Borel σ-algebra, let `f : X × Y → [-∞, ∞]` have
analytic strict superlevel sets, and let `φ` be a Borel map from `Y` to a finite-dimensional real
inner product space. If, for every `x`, some `b` and `c` satisfy `f (x, y) ≤ ⟪b, φ y⟫ + c` for all
`y`, then such `b` and `c` can be chosen measurably in `x`. For `φ` the inclusion of a subset of
`ℝⁿ`, this contains [Cle26c, Theorem 1, Corollary 1]. -/
theorem exists_measurable_le_inner_add_of_analyticSet (hf : ∀ c, AnalyticSet {p | c < f p})
    (hφ : Measurable φ)
    (hfb : ∀ x, ∃ (b : V) (c : ℝ), ∀ y, f (x, y) ≤ ((⟪b, φ y⟫ + c : ℝ) : EReal)) :
    ∃ (b : X → V) (c : X → ℝ), Measurable b ∧ Measurable c ∧
      ∀ x y, f (x, y) ≤ ((⟪b x, φ y⟫ + c x : ℝ) : EReal) := by
  have hg : Continuous fun q : V × V × ℝ ↦ ((⟪q.2.1, q.1⟫ + q.2.2 : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (by fun_prop)
  obtain ⟨w, hw, hfw⟩ := exists_measurable_forall_le_of_analyticSet hf hφ hg.upperSemicontinuous
    fun x ↦ Prod.exists.2 (hfb x)
  exact ⟨fun x ↦ (w x).1, fun x ↦ (w x).2, hw.fst, hw.snd, hfw⟩

/-- **Borel selection of dominating linear functions**: let `X` be a Hausdorff space whose open sets
are measurable, `Y` a topological space with its Borel σ-algebra, let `f : X × Y → [-∞, ∞]` have
analytic strict superlevel sets, and let `φ` be a Borel map from `Y` to a finite-dimensional real
inner product space. If, for every `x`, some `b` satisfies `f (x, y) ≤ ⟪b, φ y⟫` for all `y`, then
such a `b` can be chosen measurably in `x`. This contains [Cle26c, Corollary 3], and
[Cle26c, Corollary 2] for `φ` the inclusion of a subset of `ℝⁿ`. -/
theorem exists_measurable_le_inner_of_analyticSet (hf : ∀ c, AnalyticSet {p | c < f p})
    (hφ : Measurable φ) (hfb : ∀ x, ∃ b : V, ∀ y, f (x, y) ≤ (⟪b, φ y⟫ : ℝ)) :
    ∃ b : X → V, Measurable b ∧ ∀ x y, f (x, y) ≤ (⟪b x, φ y⟫ : ℝ) :=
  have hg : Continuous fun q : V × V ↦ ((⟪q.2, q.1⟫ : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (by fun_prop)
  exists_measurable_forall_le_of_analyticSet hf hφ hg.upperSemicontinuous hfb

end MeasureTheory
