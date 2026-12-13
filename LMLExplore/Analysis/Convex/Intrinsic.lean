/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import LMLExplore.Analysis.Convex.Face
import LMLExplore.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Intrinsic interiors and proper separation in finite dimension

Let `s` be a convex set in a finite-dimensional real normed space, with no assumption that it is
closed or has interior points. A point `x` of `s` is an intrinsic interior point exactly when every
segment from a point of `s` to `x` can be prolonged beyond `x` inside `s`. A point which is not in
the intrinsic interior of a nonempty `s`, such as a point outside `s`, is *properly* separated from
`s`: some linear functional is at most its value at `x` on all of `s`, and is strictly smaller at
some point of `s`. The intrinsic interior of a set, convex or not, whose affine span is
finite-dimensional is a Borel set.

Proper separation gives the affine domination behind the complete class of e-variables for the mean
of a vector statistic [Cle26b, proof of Lemma 4]. Let `G` be a convex set of pairs `(v, r)` whose
height `r` is at most `c` above a convex set `s`. If `s` meets the intrinsic interior of the
projection of `G`, then an affine function dominates the heights of `G` and is at most `c` on the
part of `s` lying in the affine span of the projection.

## Main statements

* `MeasureTheory.measurableSet_intrinsicInterior`: the intrinsic interior of a set whose affine
  span is finite-dimensional is measurable.
* `Convex.mem_intrinsicInterior_iff`: a point `x` of a convex set `s` is in its intrinsic interior
  exactly when `x` lies in an open segment from any point of `s` to some point of `s`
  [Roc70, Theorem 6.4].
* `Convex.notMem_intrinsicInterior_iff`: for `s` convex and nonempty, the points outside the
  intrinsic interior of `s` are those properly separated from `s` by a continuous linear functional,
  the case of a point in [Roc70, Theorem 11.3].
* `LMLExplore.eq_of_forall_le_of_mem_intrinsicInterior`: an affine function with a maximum on `s` at
  an intrinsic interior point of `s` is constant on the affine span of `s`.
* `Convex.exists_forall_snd_le_add_map_sub`: the affine domination.

## Implementation notes

The separation step is adapted from
`Clerico2025Optimality/ForLMLExplore/Analysis/Convex/MeanHull.lean` in
`RemyDegenne/Clerico2025Optimality` at commit `f7d0286826ba7fa71e003c4fc23028230e5e2140`. Adding to
`s` a complement of its direction gives a convex set with nonempty interior, to which Mathlib's
geometric Hahn–Banach theorems apply.

## References

* [Roc70] R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970.
* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open Set
open scoped Pointwise

/-- The intrinsic interior of a set whose affine span is finite-dimensional, over a complete
field, is measurable. -/
@[measurability]
theorem MeasureTheory.measurableSet_intrinsicInterior {𝕜 V P : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [MetricSpace P]
    [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P] (s : Set P)
    [FiniteDimensional 𝕜 (affineSpan 𝕜 s).direction] : MeasurableSet (intrinsicInterior 𝕜 s) :=
  (MeasurableEmbedding.subtypeVal (AffineSubspace.isClosed_of_finiteDimensional
    (affineSpan 𝕜 s)).measurableSet).measurableSet_image.2 isOpen_interior.measurableSet

/-- An affine function `g` whose maximum on a set `s` is attained at an intrinsic interior point `x`
of `s` is constant on the affine span of `s`. -/
lemma LMLExplore.eq_of_forall_le_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {g : E →ᵃ[ℝ] ℝ} {x y : E} (hg : ∀ z ∈ s, g z ≤ g x)
    (hx : x ∈ intrinsicInterior ℝ s) (hy : y ∈ affineSpan ℝ s) : g y = g x := by
  have h : EqOn g (AffineMap.const ℝ E (g x)) s := fun z hz ↦ by
    have := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := AffineMap.const ℝ E (g x) - g)
      (fun w hw ↦ by simpa using hg w hw) hx (by simp) hz
    exact (sub_eq_zero.1 (by simpa using this)).symm
  exact AffineMap.eqOn_affineSpan h hy

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E}
  {x : E}

/-- A point `x` is in the intrinsic interior of a convex set `s` exactly when it lies in `s` and,
for every `y ∈ s`, in an open segment from `y` to a point of `s` [Roc70, Theorem 6.4]. -/
theorem mem_intrinsicInterior_iff (hs : Convex ℝ s) :
    x ∈ intrinsicInterior ℝ s ↔ x ∈ s ∧ ∀ y ∈ s, ∃ z ∈ s, x ∈ openSegment ℝ y z := by
  refine ⟨fun hx ↦ ⟨intrinsicInterior_subset hx, fun y hy ↦ ?_⟩, fun ⟨hxs, h⟩ ↦ ?_⟩
  · have hv : y - x ∈ (affineSpan ℝ s).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ hy (intrinsicInterior_subset hx)
    obtain ⟨ε, ⟨hε₁, hε₂⟩, hε⟩ :=
      ((((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hv).and
        (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx (neg_mem hv))).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    refine (hs.sub_mem_faceDirection_iff (intrinsicInterior_subset hx) hy).1
      ((hs.mem_faceDirection _).2 ⟨ε, hε, hε₁, ?_⟩)
    rwa [sub_eq_add_neg, ← smul_neg]
  · obtain ⟨y, hy⟩ := (_root_.intrinsicInterior_nonempty hs).2 ⟨x, hxs⟩
    obtain ⟨z, hz, hxyz⟩ := h y (intrinsicInterior_subset hy)
    exact hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
      (subset_intrinsicClosure hz) hxyz

/-- **Proper separation of a point from a convex set**, the case of a point in
[Roc70, Theorem 11.3]: a point `x` is outside the intrinsic interior of a nonempty convex set `s`
exactly when some continuous linear functional is at most its value at `x` on all of `s`, and is
strictly smaller at some point of `s`. -/
theorem notMem_intrinsicInterior_iff (hs : Convex ℝ s) (hne : s.Nonempty) :
    x ∉ intrinsicInterior ℝ s ↔
      ∃ f : StrongDual ℝ E, (∀ y ∈ s, f y ≤ f x) ∧ ∃ y ∈ s, f y < f x := by
  refine ⟨fun hx ↦ ?_, fun ⟨f, hf, y, hy, hlt⟩ hx ↦ hlt.ne ?_⟩
  swap
  · exact LMLExplore.eq_of_forall_le_of_mem_intrinsicInterior
      (g := (f : E →ₗ[ℝ] ℝ).toAffineMap) hf hx (subset_affineSpan ℝ s hy)
  by_cases hxs : x ∈ affineSpan ℝ s
  swap
  · obtain ⟨f, u, hfs, hfx⟩ := geometric_hahn_banach_closed_point (affineSpan ℝ s).convex
      (AffineSubspace.isClosed_of_finiteDimensional _) hxs
    have hlt : ∀ y ∈ s, f y < f x := fun y hy ↦ (hfs y (subset_affineSpan ℝ s hy)).trans hfx
    exact ⟨f, fun y hy ↦ (hlt y hy).le, hne.imp fun y hy ↦ ⟨hy, hlt y hy⟩⟩
  -- Step 1: thicken `s` by a complement `W` of its direction, which gives it a nonempty interior.
  obtain ⟨W, hW⟩ := (affineSpan ℝ s).direction.exists_isCompl
  have hconv : Convex ℝ (s + (W : Set E)) := hs.add W.convex
  have hsub : s ⊆ s + (W : Set E) := fun y hy ↦ ⟨y, hy, 0, W.zero_mem, add_zero y⟩
  have hint : (interior (s + (W : Set E))).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    rw [hconv.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨y, hsub hy⟩,
      eq_top_iff, ← hW.sup_eq_top, sup_le_iff, direction_affineSpan]
    refine ⟨vectorSpan_mono ℝ hsub, fun w hw ↦ ?_⟩
    simpa using vsub_mem_vectorSpan ℝ (add_mem_add hy hw) (hsub hy)
  -- Step 2: `x` is not interior to the thickened set, since it would be intrinsic interior to `s`.
  have hxW : x ∉ interior (s + (W : Set E)) := by
    refine fun h ↦ hx (TauCeti.mem_intrinsicInterior_iff_eventually.2 ⟨hxs, ?_⟩)
    filter_upwards [mem_interior_iff_mem_nhds.1 h] with y ⟨c, hc, w, hw, hcw⟩ hy
    have hw' : w ∈ (affineSpan ℝ s).direction := by
      simpa [← hcw] using AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ s hc)
    rw [← hcw, Submodule.disjoint_def.1 hW.disjoint w hw' hw]
    simpa using hc
  -- Step 3: a functional separating `x` from the interior vanishes on `W`.
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hxW
  have hle : ∀ y ∈ s + (W : Set E), f y ≤ f x := fun y hy ↦
    closure_minimal (fun z hz ↦ (hf z hz).le) (isClosed_le f.continuous continuous_const)
      (hconv.closure_interior_eq_closure_of_nonempty_interior hint ▸ subset_closure hy)
  have hfW : ∀ w ∈ W, f w = 0 := by
    intro w hw
    obtain ⟨y, hy⟩ := hne
    by_contra h0
    have := hle _ (add_mem_add hy (W.smul_mem ((f x - f y + 1) / f w) hw))
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0] at this
    linarith
  obtain ⟨z, hz⟩ := hint
  obtain ⟨y, hy, w, hw, rfl⟩ := interior_subset hz
  exact ⟨f, fun y hy ↦ hle y (hsub hy), y, hy, by simpa [hfW w hw] using hf _ hz⟩

/-- **Affine domination above a convex set**, the separation step of [Cle26b, proof of Lemma 4]. Let
`G` be a convex set of pairs `(v, r)` with `r ≤ c` whenever `v` lies in a convex set `s`. If `s`
meets the intrinsic interior of the projection of `G`, there is a continuous linear functional `φ`
with `r ≤ c + φ (v - y)` for every `(v, r) ∈ G` and every `y ∈ s` in the affine span of the
projection of `G`. -/
theorem exists_forall_snd_le_add_map_sub {G : Set (E × ℝ)} (hG : Convex ℝ G) (hs : Convex ℝ s)
    (hne : (s ∩ intrinsicInterior ℝ (Prod.fst '' G)).Nonempty) {c : ℝ}
    (hc : ∀ p ∈ G, p.1 ∈ s → p.2 ≤ c) :
    ∃ φ : StrongDual ℝ E, ∀ p ∈ G, ∀ y ∈ s ∩ affineSpan ℝ (Prod.fst '' G),
      p.2 ≤ c + φ (p.1 - y) := by
  obtain ⟨y₀, hy₀s, hy₀⟩ := hne
  obtain ⟨q, hqG, hq⟩ := intrinsicInterior_subset hy₀
  set Y := s ∩ (affineSpan ℝ (Prod.fst '' G) : Set E)
  have hy₀Y : y₀ ∈ Y := ⟨hy₀s, subset_affineSpan ℝ _ (intrinsicInterior_subset hy₀)⟩
  -- Step 1: a functional `(v, r) ↦ ψ v + r * b` properly separates `G - Y × (c, ∞)` from `0`.
  have hA : Convex ℝ (G - Y ×ˢ Ioi c) :=
    hG.sub ((hs.inter (affineSpan ℝ _).convex).prod (convex_Ioi c))
  have h0 : (0 : E × ℝ) ∉ intrinsicInterior ℝ (G - Y ×ˢ Ioi c) := by
    refine fun h ↦ ?_
    obtain ⟨p, hp, ⟨y, r⟩, ⟨hy, hr⟩, h0⟩ := intrinsicInterior_subset h
    obtain rfl : p = (y, r) := sub_eq_zero.1 h0
    exact (hc _ hp hy.1).not_gt (mem_Ioi.1 hr)
  obtain ⟨f, hf, a, ha, hlt⟩ :=
    (hA.notMem_intrinsicInterior_iff
      ⟨_, sub_mem_sub hqG (mk_mem_prod hy₀Y (mem_Ioi.2 (lt_add_one c)))⟩).1 h0
  obtain ⟨⟨v₁, t₁⟩, hp₁, ⟨y₁, r₁⟩, ⟨hy₁, -⟩, rfl⟩ := Set.mem_sub.1 ha
  set ψ : StrongDual ℝ E := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set b := f (0, 1)
  have hfψ : ∀ v r, f (v, r) = ψ v + r * b := fun v r ↦ by
    rw [← f.comp_inl_add_smul_apply_zero_one, smul_eq_mul]
  have hle : ∀ p ∈ G, ∀ y ∈ Y, ∀ r, c < r → ψ (p.1 - y) + (p.2 - r) * b ≤ 0 :=
    fun p hp y hy r hr ↦ by simpa [hfψ] using hf _ (sub_mem_sub hp (mk_mem_prod hy (mem_Ioi.2 hr)))
  -- Step 2: `b > 0`, since for `b = 0` the functional would vanish on `G - Y × (c, ∞)`.
  have hb : 0 < b := by
    have hb0 : 0 ≤ b := by
      have := hle q hqG y₀ hy₀Y (max c q.2 + 1) (by linarith [le_max_left c q.2])
      rw [hq, sub_self, map_zero, zero_add] at this
      by_contra! hb
      nlinarith [le_max_right c q.2]
    refine hb0.lt_of_ne' fun hb0 ↦ ?_
    have hψ : ∀ v ∈ affineSpan ℝ (Prod.fst '' G), ψ v = ψ y₀ := fun v hv ↦
      LMLExplore.eq_of_forall_le_of_mem_intrinsicInterior (g := (ψ : E →ₗ[ℝ] ℝ).toAffineMap)
        (by rintro _ ⟨p, hp, rfl⟩
            simpa [hb0] using hle p hp y₀ hy₀Y (c + 1) (lt_add_one c)) hy₀ hv
    refine hlt.ne ?_
    rw [map_zero, Prod.mk_sub_mk, hfψ, hb0, mul_zero, add_zero, map_sub,
      hψ _ (subset_affineSpan ℝ _ (mem_image_of_mem _ hp₁)), hψ _ hy₁.2, sub_self]
  -- Step 3: `-ψ / b` is the functional sought.
  refine ⟨-(b⁻¹ • ψ), fun p hp y hy ↦ ?_⟩
  rw [← sub_le_iff_le_add]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have h : b⁻¹ * ψ (p.1 - y) ≤ r - p.2 := by
    rw [inv_mul_le_iff₀ hb]
    linarith [hle p hp y hy r hr]
  simp only [neg_apply, smul_apply, smul_eq_mul]
  linarith

end Convex
