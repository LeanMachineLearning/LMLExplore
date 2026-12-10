/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Basic

/-!
# Unimodality of quasiconcave functions on the line

A quasiconcave function on a convex set of a linearly ordered field, such as a concave function on
an interval of the real line, is *unimodal*: it is monotone on the whole set, or antitone on the
part of the set after one of its points. In particular it is monotone near each end of the set, so
that it has one-sided limits there in a complete linear order.

## Main statements

* `QuasiconcaveOn.monotoneOn_or_exists_antitoneOn`: a quasiconcave function on a convex set `s` is
  monotone on `s`, or antitone on `s ∩ Ici b` for some `b ∈ s`.
-/

public section

open Set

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
