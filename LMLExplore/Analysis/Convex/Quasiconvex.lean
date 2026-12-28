/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Convex.Basic

/-!
# Quasiconvex and quasiconcave functions on the line

A quasiconcave function on a convex set of a linearly ordered field, such as a concave function on
an interval of the real line, is *unimodal*: it is monotone on the whole set, or antitone on the
part of the set after one of its points. In particular it is monotone or antitone near the right
end of the set.

If quasiconvex functions on a set `s` of the line, such as convex functions on an interval, converge
pointwise on `s` to a function with a unique minimizer `x₀` on `s`, then their minimizers on `s`
converge to `x₀`. No uniform convergence is needed. The convergence is along any filter.

## Main statements

* `QuasiconcaveOn.monotoneOn_or_exists_antitoneOn`: a quasiconcave function on a convex set `s` is
  monotone on `s`, or antitone on `s ∩ Ici b` for some `b ∈ s`.
* `LMLExplore.tendsto_nhds_of_quasiconvexOn_of_apply_le`: let `F i` be quasiconvex functions on `s`
  that converge pointwise on `s` to `f`, with `f x₀ < f x` for all `x ≠ x₀` in `s`. If the points
  `t i ∈ s` satisfy `F i (t i) ≤ u i`, where `u i` tends to `f x₀`, then `t i` tends to `x₀`.
* `LMLExplore.tendsto_nhds_of_convexOn_of_isMinOn`: minimizers on `s` of convex functions that
  converge pointwise on `s` to a function with a unique minimizer on `s` converge to it.

## Implementation notes

The convergence of the minimizers is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Convex/IsMinOn.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, which locates the minimizers of one convex function by its values at two points.
-/

public section

open Set Filter

open scoped Topology

variable {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [LinearOrder β]
  {s : Set 𝕜} {f : 𝕜 → β}

/-- A quasiconcave function on a convex set `s` of a linearly ordered field is monotone on `s`, or
antitone on the part `s ∩ Ici b` of `s` after some `b ∈ s`. -/
theorem QuasiconcaveOn.monotoneOn_or_exists_antitoneOn (hf : QuasiconcaveOn 𝕜 s f) :
    MonotoneOn f s ∨ ∃ b ∈ s, AntitoneOn f (s ∩ Ici b) := by
  by_cases hm : MonotoneOn f s
  · exact Or.inl hm
  right
  simp only [MonotoneOn, not_forall, not_le] at hm
  obtain ⟨a, ha, b, hb, hab, hba⟩ := hm
  refine ⟨b, hb, fun c ⟨hc, hbc⟩ d ⟨hd, hbd⟩ hcd ↦ ?_⟩
  by_contra! hcd'
  -- the superlevel set at `min (f a) (f d)` is an interval containing `a` and `d`
  have hconv := (hf (min (f a) (f d))).ordConnected
  have hb' := hconv.out ⟨ha, min_le_left _ _⟩ ⟨hd, min_le_right _ _⟩ ⟨hab, hbc.trans hcd⟩
  have hc' := hconv.out ⟨ha, min_le_left _ _⟩ ⟨hd, min_le_right _ _⟩ ⟨hab.trans hbc, hcd⟩
  rcases le_total (f a) (f d) with h | h
  · rw [min_eq_left h] at hb'
    exact absurd hb'.2 (not_le.2 hba)
  · rw [min_eq_right h] at hc'
    exact absurd hc'.2 (not_le.2 hcd')

/-! ### Convergence of the minimizers -/

namespace LMLExplore

variable [TopologicalSpace 𝕜] [OrderTopology 𝕜] [TopologicalSpace β] [OrderClosedTopology β]
  {ι : Type*} {l : Filter ι} {F : ι → 𝕜 → β} {x₀ : 𝕜} {t : ι → 𝕜}

/-- **Convergence of near minimizers of quasiconvex functions.** Let the functions `F i` be
eventually quasiconvex on a set `s` of a linearly ordered field and converge pointwise on `s` to `f`
along a filter `l`, and let `x₀ ∈ s` be the only minimizer of `f` on `s`: `f x₀ < f x` for all
`x ≠ x₀` in `s`. If the points `t i` are eventually in `s` with `F i (t i) ≤ u i`, where `u` tends
to `f x₀`, then `t` tends to `x₀`. -/
theorem tendsto_nhds_of_quasiconvexOn_of_apply_le {u : ι → β}
    (hF : ∀ᶠ i in l, QuasiconvexOn 𝕜 s (F i)) (hlim : ∀ x ∈ s, Tendsto (F · x) l (𝓝 (f x)))
    (hx₀ : x₀ ∈ s) (hf : ∀ x ∈ s, x ≠ x₀ → f x₀ < f x) (ht : ∀ᶠ i in l, t i ∈ s)
    (htu : ∀ᶠ i in l, F i (t i) ≤ u i) (hu : Tendsto u l (𝓝 (f x₀))) : Tendsto t l (𝓝 x₀) := by
  -- a point `c ≠ x₀` is eventually not between `x₀` and `t i`
  have key (c : 𝕜) (hc : c ≠ x₀) : ∀ᶠ i in l, c ∉ uIcc x₀ (t i) := by
    by_cases hcs : c ∈ s
    · -- otherwise `F i c ≤ max (F i x₀) (u i)`, where both terms tend to `f x₀ < f c`
      have hlt := hf c hcs hc
      filter_upwards [hF, ht, htu, (hlim x₀ hx₀).eventually_lt (hlim c hcs) hlt,
        hu.eventually_lt (hlim c hcs) hlt] with i hi hti htui h₀ h₁ hci
      have hconv := (hi (max (F i x₀) (u i))).ordConnected
      exact (hconv.uIcc_subset ⟨hx₀, le_max_left _ _⟩ ⟨hti, htui.trans (le_max_right _ _)⟩
        hci).2.not_gt (max_lt h₀ h₁)
    · filter_upwards [hF, ht] with i hi hti hci
      exact hcs (hi.convex.ordConnected.uIcc_subset hx₀ hti hci)
  refine tendsto_order.2 ⟨fun a ha ↦ (key a ha.ne).mono fun i hi ↦ ?_,
    fun b hb ↦ (key b hb.ne').mono fun i hi ↦ ?_⟩
  · exact not_le.1 fun h ↦ hi (mem_uIcc_of_ge h ha.le)
  · exact not_le.1 fun h ↦ hi (mem_uIcc_of_le hb.le h)

/-- **Convergence of the minimizers of convex functions of one variable.** Let the functions `F i`
be eventually convex on a set `s` of a linearly ordered field and converge pointwise on `s` to `f`
along a filter `l`, and let `x₀` be the only minimizer of `f` on `s`. If `t i` is eventually a
minimizer of `F i` on `s`, then `t` tends to `x₀`. -/
theorem tendsto_nhds_of_convexOn_of_isMinOn [AddCommMonoid β] [IsOrderedAddMonoid β] [Module 𝕜 β]
    [PosSMulMono 𝕜 β] (hF : ∀ᶠ i in l, ConvexOn 𝕜 s (F i))
    (hlim : ∀ x ∈ s, Tendsto (F · x) l (𝓝 (f x))) (hx₀ : x₀ ∈ s) (hf : IsMinOn f s x₀)
    (hunique : ∀ x ∈ s, IsMinOn f s x → x = x₀) (ht : ∀ᶠ i in l, t i ∈ s)
    (hmin : ∀ᶠ i in l, IsMinOn (F i) s (t i)) : Tendsto t l (𝓝 x₀) := by
  refine tendsto_nhds_of_quasiconvexOn_of_apply_le (hF.mono fun i hi ↦ hi.quasiconvexOn) hlim hx₀
    (fun x hx hne ↦ ?_) ht (hmin.mono fun i hi ↦ hi hx₀) (hlim x₀ hx₀)
  exact not_le.1 fun h ↦ hne (hunique x hx fun y hy ↦ h.trans (hf hy))

end LMLExplore
