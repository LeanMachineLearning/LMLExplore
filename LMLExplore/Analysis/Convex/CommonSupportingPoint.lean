/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Sion
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Common supporting points for convex families of halfspaces

Sion's minimax theorem gives a point lying in all the halfspaces when each halfspace
individually meets the compact convex constraint set. Weak compactness gives the analogous
claim for closed bounded convex sets in a real Hilbert space.

## Main statements

* `WeakDual.exists_mem_apply_nonpos`: for a nonempty compact convex set `C` in the weak dual of
  a real topological vector space and a convex set `D` in that space, if every `d ∈ D` has some
  `φ ∈ C` with `φ d ≤ 0`, then one `φ ∈ C` has `φ d ≤ 0` for all `d ∈ D`.
* `InnerProductSpace.exists_mem_inner_nonpos`: the same for a nonempty closed bounded convex set
  `C` of a real Hilbert space and the pairing `⟪c, d⟫`.

## Implementation notes

The Hilbert space statement transfers the weak compactness of closed bounded convex sets
(`TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded`, with the Milman–Pettis
theorem `TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace`) to the weak dual along
the Riesz map.

The proofs are adapted from the paper project `nickwkoning/lean_utility_optimal`.
-/

public section

open Set
open scoped Topology

/-- Let `E` be a real topological vector space, `C` a nonempty compact convex set in its weak dual
and `D` a convex subset of `E`. If every `d ∈ D` has some `φ ∈ C` with `φ d ≤ 0`, then a single
`φ ∈ C` has `φ d ≤ 0` for all `d ∈ D`. -/
theorem WeakDual.exists_mem_apply_nonpos {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {C : Set (WeakDual ℝ E)} {D : Set E}
    (hCne : C.Nonempty) (hCcmp : IsCompact C) (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    (hInd : ∀ d ∈ D, ∃ d' ∈ C, d' d ≤ 0) :
    ∃ d' ∈ C, ∀ d ∈ D, d' d ≤ 0 := by
  let F (d' : WeakDual ℝ E) (d : E) : EReal := (d' d : ℝ)
  -- Evaluation at `d`, as a linear functional on the weak dual.
  let eval (d : E) : WeakDual ℝ E →ₗ[ℝ] ℝ :=
    (topDualPairing ℝ E).flip d ∘ₗ WeakDual.toStrongDual.toLinearMap
  have heval (d : E) : ⇑(eval d) = fun d' ↦ d' d := by
    ext d'
    simp [eval]
  have hMon : Monotone ((↑) : ℝ → EReal) := EReal.orderEmbedding.monotone
  have hLsc (d : E) (_ : d ∈ D) : LowerSemicontinuousOn (fun d' => F d' d) C :=
    (continuous_coe_real_ereal.comp (WeakDual.eval_continuous d)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  have hQconv (d : E) (_ : d ∈ D) : QuasiconvexOn ℝ C (fun d' => F d' d) := by
    simpa only [heval, Function.comp_def, F] using
      QuasiconvexOn.monotone_comp (g := ((↑) : ℝ → EReal)) hMon
        ((eval d).convexOn hCconv).quasiconvexOn
  have hUsc (d' : WeakDual ℝ E) (_ : d' ∈ C) : UpperSemicontinuousOn (F d') D :=
    (continuous_coe_real_ereal.comp (map_continuous d')).upperSemicontinuous
      |>.upperSemicontinuousOn _
  have hQconc (d' : WeakDual ℝ E) (_ : d' ∈ C) : QuasiconcaveOn ℝ D (F d') := by
    simpa only [F, Function.comp_def, ContinuousLinearMap.coe_coe, WeakDual.coe_toStrongDual] using
      QuasiconcaveOn.monotone_comp (g := ((↑) : ℝ → EReal)) hMon
        (d'.toStrongDual.toLinearMap.concaveOn hDconv).quasiconcaveOn
  have hNonpos : (⨅ d' ∈ C, ⨆ d ∈ D, F d' d) ≤ 0 := by
    rw [Sion.minimax' hCne hCconv hCcmp hLsc hQconv hDconv hUsc hQconc]
    refine iSup₂_le fun d hd => ?_
    obtain ⟨d', hd', hle⟩ := hInd d hd
    exact (iInf₂_le d' hd').trans (EReal.coe_nonpos.mpr hle)
  have hObj : LowerSemicontinuousOn (fun d' => ⨆ d ∈ D, F d' d) C :=
    lowerSemicontinuousOn_biSup hLsc
  obtain ⟨d', hd', hmin⟩ := hObj.exists_isMinOn hCne hCcmp
  have hBound : (⨆ d ∈ D, F d' d) ≤ 0 :=
    (le_iInf₂ fun g hg => hmin hg).trans hNonpos
  exact ⟨d', hd', fun d hd => EReal.coe_nonpos.mp ((le_iSup₂ d hd).trans hBound)⟩

/-- Let `C` be a nonempty closed bounded convex set and `D` a convex set in a real Hilbert space.
If every `d ∈ D` has some `c ∈ C` with `⟪c, d⟫ ≤ 0`, then a single `c ∈ C` has `⟪c, d⟫ ≤ 0` for
all `d ∈ D`. -/
theorem InnerProductSpace.exists_mem_inner_nonpos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C D : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCbd : Bornology.IsBounded C)
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    (hInd : ∀ d ∈ D, ∃ d' ∈ C, inner ℝ d' d ≤ 0) :
    ∃ d' ∈ C, ∀ d ∈ D, inner ℝ d' d ≤ 0 := by
  -- The Riesz map, from `E` with its weak topology to the weak dual of `E`.
  let riesz : WeakSpace ℝ E →ₗ[ℝ] WeakDual ℝ E :=
    StrongDual.toWeakDual.toLinearMap ∘ₗ (toDual ℝ E).toLinearEquiv.toLinearMap ∘ₗ
      (toWeakSpace ℝ E).symm.toLinearMap
  have hriesz (y x : E) : riesz (toWeakSpace ℝ E y) x = inner ℝ y x := by
    simp only [riesz, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_apply, StrongDual.toWeakDual_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, toDual_apply_apply]
  -- Each coordinate `w ↦ riesz w x` is the functional `toDual ℝ E x` read through
  -- `toWeakSpace`, which is the identity of `E`, and is continuous for the weak topology by
  -- `WeakBilin.eval_continuous`.
  have hcont : Continuous riesz := WeakDual.continuous_of_continuous_eval fun x ↦ by
    have hx (w : WeakSpace ℝ E) : riesz w x = toDual ℝ E x ((toWeakSpace ℝ E).symm w) := by
      rw [← (toWeakSpace ℝ E).apply_symm_apply w, hriesz, LinearEquiv.symm_apply_apply,
        real_inner_comm, toDual_apply_apply]
    simp_rw [hx]
    exact WeakBilin.eval_continuous (topDualPairing ℝ E).flip (toDual ℝ E x)
  -- A Hilbert space is reflexive (Milman–Pettis), so `C` is weakly compact.
  have hCcmp : IsCompact (riesz '' (toWeakSpace ℝ E '' C)) :=
    (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hCcl hCconv hCbd).image hcont
  obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hAll⟩ := WeakDual.exists_mem_apply_nonpos
    ((hCne.image _).image _) hCcmp ((hCconv.linear_image _).linear_image _) hDconv
    fun d hd ↦ by
      obtain ⟨y, hy, hyd⟩ := hInd d hd
      exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, (hriesz y d).trans_le hyd⟩
  exact ⟨y, hy, fun d hd ↦ (hriesz y d).symm.trans_le (hAll d hd)⟩
