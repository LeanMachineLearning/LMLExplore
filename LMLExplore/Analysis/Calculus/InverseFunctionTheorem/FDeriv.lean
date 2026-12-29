/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import LMLExplore.Topology.MetricSpace.Lebesgue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lipschitz left inverses of a map with an injective derivative

Let `f : E → F` be a map between real normed spaces, with `E` of finite dimension. If the strict
derivative of `f` at `x` is injective, then `f` has a left inverse near `x` which is defined on all
of `F` and Lipschitz. Unlike in the inverse function theorem, the derivative is not assumed to be
invertible.

If `f` has an injective strict derivative at every point of a set `s`, then one sequence of
Lipschitz functions gives such left inverses near all the points of `s`: on every compact subset of
`s`, finitely many functions of the sequence and one radius are enough.

## Main statements

* `HasStrictFDerivAt.exists_lipschitzWith_eventually_leftInverse`: the left inverse near a point.
* `LMLExplore.exists_seq_lipschitzWith_leftInverse`: the sequence of left inverses.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/AltChart.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where `f` is one map from `α → ℝ` to itself.
-/

public section

open Filter Function Set Metric Topology

open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- **A Lipschitz left inverse near a point.** Let `f : E → F` be a map between real normed spaces,
with `E` of finite dimension. If `f` has an injective strict derivative at `x`, then there is a
Lipschitz function `g : F → E` with `g (f y) = y` for all `y` near `x`. -/
theorem HasStrictFDerivAt.exists_lipschitzWith_eventually_leftInverse {f' : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hf' : Injective f') :
    ∃ (L : ℝ≥0) (g : F → E), LipschitzWith L g ∧ ∀ᶠ y in 𝓝 x, g (f y) = y := by
  obtain ⟨K, hK, hKf'⟩ := f'.toLinearMap.injective_iff_antilipschitz.1 hf'
  -- near `x`, the map `f` is close to `f'`, hence antilipschitz
  obtain ⟨s, hs, hfs⟩ := hf.approximates_deriv_on_nhds (c := K⁻¹ / 2) (.inr (by positivity))
  have h_anti : AntilipschitzWith (K⁻¹ - K⁻¹ / 2)⁻¹ (s.domRestrict f) := by
    simpa using! (hKf'.domRestrict s).add_sub_lipschitzWith hfs.lipschitzWith_sub
      (NNReal.half_lt_self (inv_ne_zero hK.ne'))
  -- the inverse of `f` on `f '' s` is Lipschitz, and it extends to a Lipschitz function on `F`
  obtain ⟨g, hg, hgs⟩ := (lipschitzOnWith_iff_restrict.2 (h_anti.to_rightInvOn'
    (surjOn_image f s).mapsTo_invFunOn
    (surjOn_image f s).rightInvOn_invFunOn)).extend_finite_dimension
  refine ⟨_, g, hg, mem_of_superset hs fun y hy ↦ ?_⟩
  exact (hgs (mem_image_of_mem f hy)).symm.trans
    ((injOn_iff_injective.2 h_anti.injective).leftInvOn_invFunOn hy)

namespace LMLExplore

/-- **A sequence of Lipschitz local left inverses.** Let `f : E → F` be a map between real normed
spaces, with `E` of finite dimension, which has an injective strict derivative at every point of a
set `s`. There is a sequence of Lipschitz functions `g n : F → E` such that, for every compact set
`K ⊆ s`, there are `N` and `ε > 0` for which every `x ∈ K` has an `n ≤ N` with `g n (f y) = y` for
all `y` in the closed ball of radius `ε` around `x`. -/
theorem exists_seq_lipschitzWith_leftInverse {f' : E → E →L[ℝ] F} {s : Set E}
    (hf : ∀ x ∈ s, HasStrictFDerivAt f (f' x) x) (hf' : ∀ x ∈ s, Injective (f' x)) :
    ∃ (g : ℕ → F → E) (L : ℕ → ℝ≥0), (∀ n, LipschitzWith (L n) (g n)) ∧
      ∀ K ⊆ s, IsCompact K → ∃ N, ∃ ε > 0, ∀ x ∈ K, ∃ n ≤ N, ∀ y ∈ closedBall x ε,
        g n (f y) = y := by
  have : Nonempty {p : ℝ≥0 × (F → E) // LipschitzWith p.1 p.2} := ⟨⟨(0, 0), .const 0⟩⟩
  obtain ⟨u, hu⟩ := exists_seq_forall_isCompact_closedBall_subset (s := s)
    (c := fun p : {p : ℝ≥0 × (F → E) // LipschitzWith p.1 p.2} ↦ {y | p.val.2 (f y) = y})
    fun x hx ↦ by
      obtain ⟨L, g, hg, hgf⟩ :=
        (hf x hx).exists_lipschitzWith_eventually_leftInverse (hf' x hx)
      exact ⟨⟨(L, g), hg⟩, hgf⟩
  exact ⟨fun n ↦ (u n).val.2, fun n ↦ (u n).val.1, fun n ↦ (u n).property, hu⟩

end LMLExplore
