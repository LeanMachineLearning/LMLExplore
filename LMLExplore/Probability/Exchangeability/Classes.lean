/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Map
import TauCeti.GroupTheory.Perm.Basic

/-!
# Laws that are exchangeable within classes

Let `c : ι → α` divide the coordinates of a table `ι → 𝓧` into classes. A law `V` on the tables is
exchangeable within the classes if it is invariant under the permutations `σ` of the coordinates
that preserve the classes, `c ∘ σ = c`. For a constant `c` this is the exchangeability of all the
coordinates. In a table of independent observations from several sources, with class of a coordinate
its source, the observations of each source can be exchanged. Under such a law, the joint law of
several coordinates depends only on their classes.

The index type and the measurable space `𝓧` are arbitrary, and `V` is any measure.

## Main statements

* `ProbabilityTheory.map_domRestrict_prodMk_comp_eq_of_injective`: two injective finite families of
  coordinates with the same classes have the same joint law with the coordinates of any set that
  contains none of them. Two special cases are
  `ProbabilityTheory.map_comp_eq_map_comp_of_injective`, for the empty set, and
  `ProbabilityTheory.map_domRestrict_prodMk_eval_eq`, for two coordinates of the same class.

## Implementation notes

The statements are adapted from the lemmas `map_comp_sigma_eq` and `map_restrict_prodMk_eq` of
`EValuesResearch/Results/SingleLetterRate/MainStep/Blocks.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`, where the coordinates are the pairs of a source and of the number of an
observation of this source.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {ι α 𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {c : ι → α} {V : Measure (ι → 𝓧)}

/-- **The law of finitely many coordinates given others depends only on their classes.** Let `V` be
a measure on `ι → 𝓧` that is invariant under the permutations of the coordinates that preserve the
classes given by `c`. If `f` and `g` are injective finite families of coordinates that are not in
`s`, with the same classes, then the coordinates `f k` and the coordinates `g k` have the same joint
law with the coordinates in `s` under `V`. -/
theorem map_domRestrict_prodMk_comp_eq_of_injective (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c →
    V.map (fun y ↦ y ∘ σ) = V) {s : Set ι} {κ : Type*} [Finite κ] {f g : κ → ι}
    (hf : f.Injective) (hg : g.Injective) (hfs : ∀ k, f k ∉ s) (hgs : ∀ k, g k ∉ s)
    (h : c ∘ f = c ∘ g) :
    V.map (fun y ↦ (s.domRestrict y, y ∘ f)) = V.map fun y ↦ (s.domRestrict y, y ∘ g) := by
  classical
  -- a permutation that preserves the classes and sends `f` to `g`, with each element of `s` as a
  -- class of its own
  let c' (i : ι) : ι ⊕ α := if i ∈ s then .inl i else .inr (c i)
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : Equiv.Perm ι, c' ∘ σ = c' ∧ σ ∘ f = g := by
    simpa only [funext_iff, Function.comp_apply] using TauCeti.exists_perm_apply_eq_of_eq_iff c'
      (fun i j ↦ hf.eq_iff.trans hg.eq_iff.symm)
      (fun k ↦ by simpa [c', hfs, hgs] using congrFun h k)
  have hσs (i : ι) (hi : i ∈ s) : σ i = i := by
    have := congrFun hσ i
    by_cases hi' : σ i ∈ s <;> simp_all [c']
  have hσc : c ∘ σ = c := funext fun i ↦ by
    have := congrFun hσ i
    by_cases hi : i ∈ s <;> by_cases hi' : σ i ∈ s <;> simp_all [c']
  calc V.map (fun y ↦ (s.domRestrict y, y ∘ f))
      = (V.map fun y ↦ y ∘ σ).map fun y ↦ (s.domRestrict y, y ∘ f) := by rw [hV σ hσc]
  _ = V.map fun y ↦ (s.domRestrict y, y ∘ σ ∘ f) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (V.map ·) (funext fun y ↦ Prod.ext (funext fun k ↦ ?_) rfl)
    simp [hσs k k.property]

/-- **The law of finitely many coordinates depends only on their classes.** Let `V` be a measure on
`ι → 𝓧` that is invariant under the permutations of the coordinates that preserve the classes given
by `c`. If `f` and `g` are injective finite families of coordinates with the same classes, then the
coordinates `f k` and the coordinates `g k` have the same joint law under `V`. -/
theorem map_comp_eq_map_comp_of_injective (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c →
    V.map (fun y ↦ y ∘ σ) = V) {κ : Type*} [Finite κ] {f g : κ → ι} (hf : f.Injective)
    (hg : g.Injective) (h : c ∘ f = c ∘ g) :
    V.map (fun y ↦ y ∘ f) = V.map fun y ↦ y ∘ g := by
  have h' := congrArg (Measure.map Prod.snd) (map_domRestrict_prodMk_comp_eq_of_injective hV
    (s := ∅) hf hg (fun _ ↦ notMem_empty _) (fun _ ↦ notMem_empty _) h)
  rwa [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h'

/-- Let `V` be a measure on `ι → 𝓧` that is invariant under the permutations of the coordinates that
preserve the classes given by `c`. If `i` and `j` are two coordinates of the same class, neither of
which is in `s`, then they have the same joint law with the coordinates in `s` under `V`. -/
theorem map_domRestrict_prodMk_eval_eq (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c →
    V.map (fun y ↦ y ∘ σ) = V) {s : Set ι} {i j : ι} (hi : i ∉ s) (hj : j ∉ s) (h : c i = c j) :
    V.map (fun y ↦ (s.domRestrict y, y i)) = V.map fun y ↦ (s.domRestrict y, y j) := by
  have h' := congrArg (Measure.map (Prod.map id fun z : Unit → 𝓧 ↦ z ()))
    (map_domRestrict_prodMk_comp_eq_of_injective hV (f := fun _ ↦ i) (g := fun _ ↦ j)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
      (fun _ ↦ hi) (fun _ ↦ hj) (funext fun _ ↦ h))
  rwa [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h'

end ProbabilityTheory
