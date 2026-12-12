/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Order.Filter.CountableInter
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The quasi-sure filter and the effective domain of a set of measures

A property holds `S`-quasi-surely when it holds `P`-almost surely for every member `P` of the null
`S : Set (Measure Ω)`. This file defines the filter `ProbabilityTheory.quasiSure S`, the supremum
of the filters `ae P` over `P ∈ S`, so that "almost surely under every member" is written
`∀ᶠ ω in quasiSure S, p ω`, `f =ᶠ[quasiSure S] g` and `f ≤ᶠ[quasiSure S] g`. The null is any set
of measures, with no domination: the quasi-sure filter of a dominated null is the almost
everywhere filter of a dominating mixture, but no such measure exists in general.

The congruence and monotonicity lemmas of e-variables, p-variables, conditional e-variables,
nonnegative supermartingales and e-processes are stated with this filter, in the files of those
notions.

The *effective domain* `ProbabilityTheory.effectiveDomain S` is the set of the points charged by
some member of `S` [Cle26b, §3]. A quasi-sure property holds at each of its points, and it is the
largest set with this property. When it carries every member of `S`, a property holds quasi-surely
exactly when it holds on the effective domain.

## Main definitions

* `ProbabilityTheory.quasiSure S`: the quasi-sure filter of a null.
* `ProbabilityTheory.effectiveDomain S`: the points charged by some member of a null.

## Main statements

* `ProbabilityTheory.eventually_quasiSure_iff`: a property holds quasi-surely exactly when it holds
  almost surely under every member of the null; `eventuallyEq_quasiSure_iff` and
  `eventuallyLE_quasiSure_iff` are the forms for `=ᶠ` and `≤ᶠ`.
* `ProbabilityTheory.quasiSure_mono`, `quasiSure_union`, `quasiSure_singleton`,
  `quasiSure_empty`: the quasi-sure filter is monotone in the null, takes unions to suprema, and
  is the almost everywhere filter for a simple null.
* `ProbabilityTheory.countableInterFilter_quasiSure`: the quasi-sure filter is closed under
  countable intersections.
* `ProbabilityTheory.mem_effectiveDomain_of_sum_smul_dirac_mem`: the points charged by a finitely
  supported member of the null lie in its effective domain.
* `ProbabilityTheory.principal_le_quasiSure_iff`: every quasi-sure property holds on a set `Y`
  exactly when `Y` is contained in the effective domain.
* `ProbabilityTheory.quasiSure_eq_principal_effectiveDomain_iff`: the quasi-sure filter is the
  principal filter of the effective domain exactly when the effective domain carries every member.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, Definitions 1.2 and 7.3.

The definition and `eventually_quasiSure_iff` follow the prototypes of `notes/book/Suggested.lean`
(commit `88fb487`) in the paper project `RemyDegenne/evalues_research` (Apache 2.0). The effective
domain is adapted from `chargedSet` in
`Clerico2025Optimality/ForLMLExplore/EValues/MeanNull/Basic.lean` of the paper project
`RemyDegenne/Clerico2025Optimality` (commit `e6b127a68c86`, Apache 2.0).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : Set (Measure Ω)} {P : Measure Ω}

/-- The quasi-sure filter of a null `S`: the sets that have a null complement under every member
of `S`. A property holds eventually for it exactly when it holds almost surely under every member
of `S` (`eventually_quasiSure_iff`). -/
def quasiSure (S : Set (Measure Ω)) : Filter Ω :=
  ⨆ P ∈ S, ae P

@[simp]
theorem eventually_quasiSure_iff {p : Ω → Prop} :
    (∀ᶠ ω in quasiSure S, p ω) ↔ ∀ P ∈ S, ∀ᵐ ω ∂P, p ω := by
  simp only [quasiSure, eventually_iSup]

@[simp]
theorem mem_quasiSure_iff {s : Set Ω} : s ∈ quasiSure S ↔ ∀ P ∈ S, s ∈ ae P :=
  eventually_quasiSure_iff

theorem eventuallyEq_quasiSure_iff {β : Type*} {f g : Ω → β} :
    f =ᶠ[quasiSure S] g ↔ ∀ P ∈ S, f =ᵐ[P] g :=
  eventually_quasiSure_iff

theorem eventuallyLE_quasiSure_iff {β : Type*} [LE β] {f g : Ω → β} :
    f ≤ᶠ[quasiSure S] g ↔ ∀ P ∈ S, f ≤ᵐ[P] g :=
  eventually_quasiSure_iff

/-- The almost everywhere filter of a member is finer than the quasi-sure filter: a quasi-sure
property holds almost surely under each member. -/
theorem ae_le_quasiSure (hP : P ∈ S) : ae P ≤ quasiSure S :=
  le_biSup ae hP

/-- The universal property of the quasi-sure filter as a supremum: it is finer than a filter `f`
exactly when the almost everywhere filter of every member is. -/
theorem quasiSure_le_iff {f : Filter Ω} : quasiSure S ≤ f ↔ ∀ P ∈ S, ae P ≤ f :=
  iSup₂_le_iff

/-- A property that holds quasi-surely holds almost surely under every member. -/
theorem ae_of_eventually_quasiSure {p : Ω → Prop} (h : ∀ᶠ ω in quasiSure S, p ω) (hP : P ∈ S) :
    ∀ᵐ ω ∂P, p ω :=
  eventually_quasiSure_iff.1 h P hP

/-- A larger null has a coarser (larger) quasi-sure filter: fewer properties hold quasi-surely. -/
@[gcongr]
theorem quasiSure_mono (hST : S ⊆ T) : quasiSure S ≤ quasiSure T :=
  biSup_mono fun _ hP ↦ hST hP

@[simp]
theorem quasiSure_empty : quasiSure (∅ : Set (Measure Ω)) = ⊥ := by
  simp [quasiSure]

@[simp]
theorem quasiSure_singleton : quasiSure {P} = ae P := by
  simp [quasiSure]

theorem quasiSure_union : quasiSure (S ∪ T) = quasiSure S ⊔ quasiSure T :=
  iSup_union

/-- A countable intersection of quasi-sure sets is quasi-sure: a countable family of properties
holds quasi-surely together as soon as each does (`Filter.eventually_countable_forall`). -/
instance countableInterFilter_quasiSure : CountableInterFilter (quasiSure S) :=
  ⟨fun _ hs hmem ↦ mem_quasiSure_iff.2 fun P hP ↦
    (countable_sInter_mem hs).2 fun t ht ↦ mem_quasiSure_iff.1 (hmem t ht) P hP⟩

/-! ### The effective domain -/

/-- The effective domain of a null `S`: the points charged by some member of `S`. For the null of a
mean in a convex set, this is the effective domain of [Cle26b, §3]. -/
def effectiveDomain (S : Set (Measure Ω)) : Set Ω :=
  {ω | ∃ P ∈ S, P {ω} ≠ 0}

@[simp]
theorem mem_effectiveDomain_iff {ω : Ω} : ω ∈ effectiveDomain S ↔ ∃ P ∈ S, P {ω} ≠ 0 :=
  Iff.rfl

/-- If a finite combination `∑ k, c k • δ (x k)` of Dirac measures is a member of the null `S`,
each point `x k` with a nonzero weight `c k` lies in the effective domain of `S`. -/
theorem mem_effectiveDomain_of_sum_smul_dirac_mem {α : Type*} [Fintype α] {c : α → ℝ≥0∞}
    {x : α → Ω} (h : ∑ k, c k • Measure.dirac (x k) ∈ S) {k : α} (hk : c k ≠ 0) :
    x k ∈ effectiveDomain S := by
  refine mem_effectiveDomain_iff.2 ⟨_, h, fun h0 ↦ hk ?_⟩
  simp only [sum_apply, Finset.sum_eq_zero_iff] at h0
  simpa using h0 k (Finset.mem_univ k)

/-- A larger null has a larger effective domain. -/
@[gcongr]
theorem effectiveDomain_mono (hST : S ⊆ T) : effectiveDomain S ⊆ effectiveDomain T :=
  fun _ ⟨P, hP, h⟩ ↦ ⟨P, hST hP, h⟩

@[simp]
theorem effectiveDomain_empty : effectiveDomain (∅ : Set (Measure Ω)) = ∅ := by
  ext
  simp

theorem effectiveDomain_union :
    effectiveDomain (S ∪ T) = effectiveDomain S ∪ effectiveDomain T := by
  ext
  simp only [mem_effectiveDomain_iff, mem_union]
  grind

/-- Every quasi-sure property holds on a set `Y` exactly when `Y` is contained in the effective
domain: the effective domain is the largest set on which quasi-sure properties hold everywhere. -/
theorem principal_le_quasiSure_iff {Y : Set Ω} : 𝓟 Y ≤ quasiSure S ↔ Y ⊆ effectiveDomain S := by
  refine ⟨fun h ω hω ↦ ?_, fun h s hs ω hω ↦ ?_⟩
  · by_contra hωS
    simp only [mem_effectiveDomain_iff, not_exists, not_and, not_not] at hωS
    have : {ω}ᶜ ∈ quasiSure S := mem_quasiSure_iff.2 fun P hP ↦ by
      simpa [mem_ae_iff] using hωS P hP
    exact mem_principal.1 (h this) hω (mem_singleton ω)
  · obtain ⟨P, hP, hPω⟩ := h hω
    by_contra hωs
    exact hPω (measure_mono_null (singleton_subset_iff.2 hωs)
      (mem_ae_iff.1 (mem_quasiSure_iff.1 hs P hP)))

/-- If a property holds quasi-surely exactly when it holds on `Y`, then `Y` is the effective
domain. -/
theorem effectiveDomain_eq_of_quasiSure_eq_principal {Y : Set Ω} (h : quasiSure S = 𝓟 Y) :
    effectiveDomain S = Y :=
  subset_antisymm (principal_mono.1 (h ▸ principal_le_quasiSure_iff.2 subset_rfl))
    (principal_le_quasiSure_iff.1 h.ge)

/-- A property holds quasi-surely exactly when it holds on the effective domain, if and only if
the effective domain carries every member of the null. -/
theorem quasiSure_eq_principal_effectiveDomain_iff :
    quasiSure S = 𝓟 (effectiveDomain S) ↔ ∀ P ∈ S, ∀ᵐ ω ∂P, ω ∈ effectiveDomain S := by
  rw [← eventually_quasiSure_iff (p := fun ω ↦ ω ∈ effectiveDomain S)]
  exact ⟨fun h ↦ h ▸ mem_principal_self _, fun h ↦
    le_antisymm (le_principal_iff.2 h) (principal_le_quasiSure_iff.2 subset_rfl)⟩

end ProbabilityTheory
