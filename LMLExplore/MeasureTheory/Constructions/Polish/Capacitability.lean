/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.EReal.Operations
public import TauCeti.MeasureTheory.Constructions.Polish.Capacitability
import LMLExplore.Topology.Instances.EReal.Lemmas

/-!
# Choquet capacities from antitone set functions

Tau Ceti's Choquet capacities `TauCeti.IsChoquetCapacity` are monotone and have values in `ℝ≥0∞`.
Let `v` be a set function on a compact space, with values in `EReal`, that decreases when the set
grows. If `v` is continuous along increasing sequences of sets and along decreasing sequences of
compact sets, it gives such a capacity `K ↦ (L - v K)⁺` for every real `L`. If the space is also
Hausdorff, then by Choquet's capacitability theorem the value of `v` at an analytic set is the
infimum of its values at the compact subsets.

## Main statements

* `TauCeti.isChoquetCapacity_toENNReal_sub`: the capacity `K ↦ (L - v K)⁺`.
* `TauCeti.exists_isCompact_subset_lt_of_antitone`: the approximation of an analytic set by a
  compact subset, for `v`.

## Implementation notes

Generalised from the capacity argument of
`EValuesResearch/ForLMLExplore/EValues/EffectiveSet/SmoothedNull.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, written there for the largest e-power of a
smoothed null.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*, proof of
  Theorem 3, Step 3.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {v : Set X → EReal}

/-- An antitone set function `v` on a compact space, with values in `EReal`, that is continuous
along increasing sequences of sets and along decreasing sequences of compact sets, defines a Choquet
capacity `K ↦ (L - v K)⁺` for every real `L`. -/
theorem isChoquetCapacity_toENNReal_sub (hv : Antitone v)
    (hU : ∀ A : ℕ → Set X, Monotone A → v (⋃ n, A n) = ⨅ n, v (A n))
    (hI : ∀ K : ℕ → Set X, (∀ n, IsCompact (K n)) → Antitone K → v (⋂ n, K n) = ⨆ n, v (K n))
    (L : ℝ) : IsChoquetCapacity fun K ↦ ((L : EReal) - v K).toENNReal := by
  set φ : EReal → ℝ≥0∞ := fun x ↦ ((L : EReal) - x).toENNReal with hφ
  have hanti : Antitone φ := fun x y hxy ↦
    EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hxy)
  have hcont : Continuous φ := by
    refine EReal.continuous_toENNReal.comp (continuous_iff_continuousAt.2 fun x ↦ ?_)
    exact EReal.Tendsto.add tendsto_const_nhds (continuous_neg.tendsto x)
      (.inl (EReal.coe_ne_top L)) (.inl (EReal.coe_ne_bot L))
  refine .of_compactSpace (hanti.comp hv) (fun A hA ↦ ?_) (fun K hK hKanti ↦ ?_)
  · calc φ (v (⋃ n, A n)) = φ (⨅ n, v (A n)) := by rw [hU A hA]
      _ = ⨆ n, φ (v (A n)) := hanti.map_iInf_of_continuousAt hcont.continuousAt (by simp [hφ])
  · calc φ (v (⋂ n, K n)) = φ (⨆ n, v (K n)) := by rw [hI K hK hKanti]
      _ = ⨅ n, φ (v (K n)) := hanti.map_iSup_of_continuousAt hcont.continuousAt (by simp [hφ])

/-- **Choquet's capacitability theorem for an antitone set function.** Let `v` be an antitone set
function on a compact Hausdorff space, with values in `EReal`, that is continuous along increasing
sequences of sets and along decreasing sequences of compact sets. If `v S < c` for an analytic set
`S`, some compact subset `K` of `S` satisfies `v K < c`. -/
theorem exists_isCompact_subset_lt_of_antitone [T2Space X] (hv : Antitone v)
    (hU : ∀ A : ℕ → Set X, Monotone A → v (⋃ n, A n) = ⨅ n, v (A n))
    (hI : ∀ K : ℕ → Set X, (∀ n, IsCompact (K n)) → Antitone K → v (⋂ n, K n) = ⨆ n, v (K n))
    {S : Set X} (hS : AnalyticSet S) {c : EReal} (hc : v S < c) :
    ∃ K ⊆ S, IsCompact K ∧ v K < c := by
  obtain ⟨L, hL, hLc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨K, hK, hKS, h⟩ := (isChoquetCapacity_toENNReal_sub hv hU hI L).exists_isCompact_subset_lt
    hS (EReal.toENNReal_pos_iff.2 (EReal.sub_pos.2 hL))
  exact ⟨K, hKS, hK, (EReal.sub_pos.1 (EReal.toENNReal_pos_iff.1 h)).trans hLc⟩

end TauCeti
