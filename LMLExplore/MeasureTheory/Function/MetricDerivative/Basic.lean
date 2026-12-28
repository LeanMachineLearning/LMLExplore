/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.Analysis.Convex.Measure

/-!
# Lipschitz bounds from an almost everywhere bound on the speed of a curve

Let `f` be a locally Lipschitz function on an interval `s` of `ℝ`, with values in a normed space of
finite dimension. If the norm of its derivative is at most `L` at almost every point of `s`, then
`f` is `L`-Lipschitz on `s`. For a function that is differentiable at every point of `s`, this is
Mathlib's `Convex.lipschitzOnWith_of_nnNorm_deriv_le`.

It is enough that `f` is absolutely continuous on the segments of `s`. In this form the statement
holds for a curve in any pseudometric space, with Tau Ceti's metric derivative
`TauCeti.metricDerivative` in place of the norm of the derivative.

## Main statements

* `Set.OrdConnected.lipschitzOnWith_of_ae_metricDerivative_le`: a curve in a pseudometric space
  that is absolutely continuous on the segments of an interval `s`, with a metric derivative at most
  `L` at almost every point of `s`, is `L`-Lipschitz on `s`.
* `Set.OrdConnected.lipschitzOnWith_of_ae_nnNorm_deriv_le`: the same for a function with values in
  a normed space of finite dimension and the norm of its derivative.
* `LocallyLipschitzOn.lipschitzOnWith_of_ae_nnNorm_deriv_le`: the case of a locally Lipschitz
  function on `s`.

## Implementation notes

Mathlib's `deriv` is `0` where the function is not differentiable. In a space of infinite dimension,
a Lipschitz function can have no derivative at any point, as `t ↦ 𝟙_[0, t]` with values in `L¹`, so
the statements with `deriv` are for spaces of finite dimension. For a function with values in any
normed space that is differentiable at almost every point, the statement with the metric derivative
applies, through `HasDerivAt.metricDerivative_eq`.

The statement for real functions on `ℝ` is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Calculus/LocallyLipschitz.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Set TauCeti

open scoped NNReal Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : ℝ → F}
  {s : Set ℝ} {L : ℝ≥0}

namespace Set.OrdConnected

/-- Let `γ` be a curve in a pseudometric space that is absolutely continuous on `[a, b]` for all
points `a`, `b` of an interval `s`. If its metric derivative is at most `L` at almost every point of
`s`, then `γ` is `L`-Lipschitz on `s`. -/
theorem lipschitzOnWith_of_ae_metricDerivative_le {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hs : s.OrdConnected) (hγ : ∀ a ∈ s, ∀ b ∈ s, AbsolutelyContinuousOnInterval γ a b)
    (hL : ∀ᵐ t, t ∈ s → metricDerivative γ t ≤ L) : LipschitzOnWith L γ s := by
  intro a ha b hb
  calc edist (γ a) (γ b)
  _ ≤ ∫⁻ t in Ι a b, metricDerivative γ t :=
    (hγ a ha b hb).edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
  _ ≤ ∫⁻ _ in Ι a b, L := by
    refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
    filter_upwards [hL] with t ht htab
    exact ht (hs.uIoc_subset ha hb htab)
  _ = L * edist a b := by
    rw [setLIntegral_const, Real.volume_uIoc, edist_comm, edist_dist, Real.dist_eq]

/-- Let `f` be a function with values in a normed space of finite dimension that is absolutely
continuous on `[a, b]` for all points `a`, `b` of an interval `s`. If the norm of its derivative is
at most `L` at almost every point of `s`, then `f` is `L`-Lipschitz on `s`. -/
theorem lipschitzOnWith_of_ae_nnNorm_deriv_le (hs : s.OrdConnected)
    (hf : ∀ a ∈ s, ∀ b ∈ s, AbsolutelyContinuousOnInterval f a b)
    (hL : ∀ᵐ x, x ∈ s → ‖deriv f x‖₊ ≤ L) : LipschitzOnWith L f s := by
  have hbv : LocallyBoundedVariationOn f s := fun a b ha hb ↦
    (hf a ha b hb).boundedVariationOn.mono (inter_subset_right.trans Icc_subset_uIcc)
  refine hs.lipschitzOnWith_of_ae_metricDerivative_le hf ?_
  -- at almost every point, `f` is differentiable and its metric derivative is `‖deriv f x‖`
  filter_upwards [hbv.ae_differentiableWithinAt_of_mem, hs.convex.ae_mem_interior, hL]
    with x hfx hxs hLx hx
  have hd := (hfx hx).differentiableAt (mem_interior_iff_mem_nhds.1 (hxs hx))
  rw [hd.hasDerivAt.metricDerivative_eq]
  exact_mod_cast hLx hx

end Set.OrdConnected

/-- **A locally Lipschitz function with a derivative bounded almost everywhere is Lipschitz.** Let
`f` be locally Lipschitz on an interval `s`, with values in a normed space of finite dimension. If
the norm of its derivative is at most `L` at almost every point of `s`, then `f` is `L`-Lipschitz on
`s`. -/
theorem LocallyLipschitzOn.lipschitzOnWith_of_ae_nnNorm_deriv_le (hf : LocallyLipschitzOn s f)
    (hs : s.OrdConnected) (hL : ∀ᵐ x, x ∈ s → ‖deriv f x‖₊ ≤ L) : LipschitzOnWith L f s := by
  refine hs.lipschitzOnWith_of_ae_nnNorm_deriv_le (fun a ha b hb ↦ ?_) hL
  obtain ⟨C, hC⟩ := (hf.mono (hs.uIcc_subset ha hb)).exists_lipschitzOnWith_of_compact
    isCompact_uIcc
  exact hC.absolutelyContinuousOnInterval
