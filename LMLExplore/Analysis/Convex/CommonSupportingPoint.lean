/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Sion

/-!
# Common supporting points for convex families of halfspaces

Sion's minimax theorem gives a point lying in all the halfspaces when each halfspace
individually meets the compact convex constraint set. Weak compactness gives the analogous
claim for closed bounded convex sets in a real Hilbert space.
-/

public section

open Set
open scoped Topology

/-- The nonpositive halfspaces have a common point in the compact convex set of duals. -/
theorem WeakDual.exists_mem_apply_nonpos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set (WeakDual ℝ E)} {D : Set E}
    (hCne : C.Nonempty) (hCcmp : IsCompact C) (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    (hInd : ∀ d ∈ D, ∃ d' ∈ C, d' d ≤ 0) :
    ∃ d' ∈ C, ∀ d ∈ D, d' d ≤ 0 := by
  let F (d' : WeakDual ℝ E) (d : E) : EReal := (d' d : ℝ)
  let eval (d : E) : WeakDual ℝ E →ₗ[ℝ] ℝ :=
    { toFun := fun d' => d' d
      map_add' x y := by
        change (WeakDual.toStrongDual (x+y)) d = x d + y d
        rw [map_add]
        rfl
      map_smul' a x := by
        change (WeakDual.toStrongDual (a • x)) d = a * x d
        rw [map_smul]
        rfl }
  have hMon : Monotone ((↑) : ℝ → EReal) := EReal.orderEmbedding.monotone
  have hLsc (d : E) (_ : d ∈ D) : LowerSemicontinuousOn (fun d' => F d' d) C :=
    (continuous_coe_real_ereal.comp (WeakDual.eval_continuous d)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  have hQconv (d : E) (_ : d ∈ D) : QuasiconvexOn ℝ C (fun d' => F d' d) := by
    exact QuasiconvexOn.monotone_comp (g := ((↑) : ℝ → EReal)) hMon
      ((eval d).convexOn hCconv).quasiconvexOn
  have hUsc (d' : WeakDual ℝ E) (_ : d' ∈ C) : UpperSemicontinuousOn (F d') D :=
    (continuous_coe_real_ereal.comp d'.toStrongDual.continuous).upperSemicontinuous
      |>.upperSemicontinuousOn _
  have hQconc (d' : WeakDual ℝ E) (_ : d' ∈ C) : QuasiconcaveOn ℝ D (F d') := by
    exact QuasiconcaveOn.monotone_comp (g := ((↑) : ℝ → EReal)) hMon
      (d'.toStrongDual.toLinearMap.concaveOn hDconv).quasiconcaveOn
  have hNonpos : (⨅ d' ∈ C, ⨆ d ∈ D, F d' d) ≤ 0 := by
    rw [Sion.minimax' hCne hCconv hCcmp hLsc hQconv hDconv hUsc hQconc]
    refine iSup₂_le fun d hd => ?_
    obtain ⟨d', hd', hle⟩ := hInd d hd
    exact (iInf₂_le d' hd').trans (EReal.coe_le_coe_iff.mpr hle)
  have hObj : LowerSemicontinuousOn (fun d' => ⨆ d ∈ D, F d' d) C :=
    lowerSemicontinuousOn_biSup hLsc
  obtain ⟨d', hd', hmin⟩ := hObj.exists_isMinOn hCne hCcmp
  have hBound : (⨆ d ∈ D, F d' d) ≤ 0 :=
    (le_iInf₂ fun g hg => hmin hg).trans hNonpos
  exact ⟨d', hd', fun d hd => EReal.coe_le_coe_iff.mp ((le_iSup₂ d hd).trans hBound)⟩

/-- A closed bounded convex set in a real Hilbert space admits common supporting directions. -/
theorem InnerProductSpace.exists_mem_inner_nonpos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C D : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCbd : Bornology.IsBounded C)
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    (hInd : ∀ d ∈ D, ∃ d' ∈ C, inner ℝ d' d ≤ 0) :
    ∃ d' ∈ C, ∀ d ∈ D, inner ℝ d' d ≤ 0 := by
  let r : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
  let unpack : WeakDual ℝ E ≃ₗ[ℝ] E := WeakDual.toStrongDual.trans r.symm.toLinearEquiv
  have hEval (φ : WeakDual ℝ E) (x : E) : inner ℝ (unpack φ) x = φ x :=
    InnerProductSpace.toDual_symm_apply
  let C' := unpack ⁻¹' C
  have hC'ne : C'.Nonempty := hCne.preimage unpack.surjective
  have hC'conv : Convex ℝ C' := hCconv.linear_preimage unpack.toLinearMap
  have hC'cl : IsClosed C' := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro φ hφ
    obtain ⟨f, a, hfa, hfx⟩ := geometric_hahn_banach_closed_point hCconv hCcl
      (show unpack φ ∉ C from hφ)
    obtain ⟨y, rfl⟩ := r.surjective f
    have he (ψ : WeakDual ℝ E) : r y (unpack ψ) = ψ y := by
      change InnerProductSpace.toDual ℝ E y (unpack ψ) = ψ y
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, hEval]
    refine Filter.mem_of_superset
      ((isOpen_lt continuous_const (WeakDual.eval_continuous y)).mem_nhds
        (by change a < φ y; rwa [← he])) ?_
    intro ψ hψ hmem
    exact (hfa (unpack ψ) hmem).not_gt (by change a < ψ y at hψ; rwa [he])
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hCbd
  have hC'cmp : IsCompact C' := by
    refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) R).of_isClosed_subset hC'cl ?_
    intro φ hφ
    have h := hR (a := unpack φ) hφ
    change φ.toStrongDual ∈ Metric.closedBall 0 R
    simp only [Metric.mem_closedBall, dist_zero_right] at h ⊢
    simpa [unpack] using h
  obtain ⟨φ, hφ, hAll⟩ := WeakDual.exists_mem_apply_nonpos hC'ne hC'cmp hC'conv hDconv
    (fun d hd => by
      obtain ⟨y, hy, hdy⟩ := hInd d hd
      refine ⟨unpack.symm y, ?_, ?_⟩
      · simpa [C'] using hy
      · rw [← hEval, LinearEquiv.apply_symm_apply]
        exact hdy)
  exact ⟨unpack φ, hφ, fun d hd => (hEval φ d).trans_le (hAll d hd)⟩
