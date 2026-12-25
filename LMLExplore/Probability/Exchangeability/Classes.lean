/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import LMLExplore.Logic.Equiv.Fintype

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

* `ProbabilityTheory.map_comp_eq_map_comp_of_injective`: two injective finite families of
  coordinates with the same classes have the same joint law.
* `ProbabilityTheory.map_domRestrict_prodMk_eval_eq`: two coordinates of the same class have the
  same joint law with the coordinates of any set that contains neither.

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

/-- **The law of finitely many coordinates depends only on their classes.** Let `V` be a measure on
`ι → 𝓧` that is invariant under the permutations of the coordinates that preserve the classes given
by `c`. If `f` and `g` are injective finite families of coordinates with the same classes, then the
coordinates `f k` and the coordinates `g k` have the same joint law under `V`. -/
theorem map_comp_eq_map_comp_of_injective (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c →
    V.map (fun y ↦ y ∘ σ) = V) {κ : Type*} [Finite κ] {f g : κ → ι} (hf : f.Injective)
    (hg : g.Injective) (h : c ∘ f = c ∘ g) :
    V.map (fun y ↦ y ∘ f) = V.map fun y ↦ y ∘ g := by
  obtain ⟨σ, hσ, rfl⟩ := Equiv.Perm.exists_extending_pair_of_comp_eq hf hg h
  calc V.map (fun y ↦ y ∘ f) = (V.map fun y ↦ y ∘ σ).map fun y ↦ y ∘ f := by rw [hV σ hσ]
  _ = V.map fun y ↦ y ∘ σ ∘ f := Measure.map_map (by fun_prop) (by fun_prop)

/-- Let `V` be a measure on `ι → 𝓧` that is invariant under the permutations of the coordinates that
preserve the classes given by `c`. If `i` and `j` are two coordinates of the same class, neither of
which is in `s`, then they have the same joint law with the coordinates in `s` under `V`. -/
theorem map_domRestrict_prodMk_eval_eq (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c →
    V.map (fun y ↦ y ∘ σ) = V) {s : Set ι} {i j : ι} (hi : i ∉ s) (hj : j ∉ s) (h : c i = c j) :
    V.map (fun y ↦ (s.domRestrict y, y i)) = V.map fun y ↦ (s.domRestrict y, y j) := by
  classical
  have hc : c ∘ Equiv.swap i j = c := funext fun k ↦ by
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  calc V.map (fun y ↦ (s.domRestrict y, y i))
      = (V.map fun y ↦ y ∘ Equiv.swap i j).map fun y ↦ (s.domRestrict y, y i) := by rw [hV _ hc]
  _ = V.map fun y ↦ (s.domRestrict y, y j) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    -- the transposition of `i` and `j` does not move the elements of `s`
    refine congrArg (V.map ·) (funext fun y ↦ ?_)
    rw [Function.comp_apply, Prod.mk.injEq]
    refine ⟨funext fun k ↦ ?_, ?_⟩
    · simp [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem k.property hi)
        (ne_of_mem_of_not_mem k.property hj)]
    · simp

end ProbabilityTheory
