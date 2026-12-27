/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Table.Basic
public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
public import Statlib.EValues.RIPr
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.EffectiveSet.GeometricMixture
import LMLExplore.EValues.EffectiveSet.Map
import LMLExplore.MeasureTheory.Integral.MeanInequalities

/-!
# The design saturation of a set of instances

Finitely many sources `a : α` produce observations in a measurable space `𝓧`, an instance is a
family `ν : α → Measure 𝓧`, and `Λ` is a set of instances. The table of a design `n : α → ℕ`, with
`n a` independent observations of the source `a`, has the law `designLaw ν n` under `ν`. The
**design saturation** `designSaturation Λ` is the set of the families `S` of finite measures such
that, for every design `n ≠ 0`, `designLaw S n` is in the effective null of the laws
`designLaw ν n`, `ν ∈ Λ`: every e-variable of the table of `n` for `Λ` has expectation at most one
under `designLaw S n` [EVR26, Note 58, Section 1]. For one source it is the i.i.d. saturation of
[DS26, Definition 4.13] (`ProbabilityTheory.mem_designSaturation_iff_of_unique`, in
`LMLExplore.EValues.BipolarRate.Saturation`).

The design saturation contains `Λ` if the instances are families of finite measures. It is solid,
and the component `S a` of a member is in the effective null of the laws `ν a`, `ν ∈ Λ`, of its
source, since the design of one observation of `a` is among the designs. So the components have mass
at most one if the measures of the instances have, and the divergences `klIntegral Q (S a)` from
probability measures are then nonnegative.

The design saturation is closed under geometric mixtures: if the families
`a ↦ (ρ a).withDensity (s i a)` are members, for finitely many `i`, with `ρ a` σ-finite and `s i a`
almost everywhere measurable for `ρ a`, so is the family of the measures of densities
`∏ i, s i a ^ w i` with respect to `ρ a`, for weights `w i ≥ 0` that sum to one and do not depend on
the source.

A design that does not observe some sources gives no information on them. For an injective map
`f : β → α`, the design saturation of the set of the restrictions `b ↦ ν (f b)`, `ν ∈ Λ`, is the set
of the restrictions of the members of the design saturation of `Λ`: a member for the sources `b : β`
is extended by the measure `0` at the other sources.

## Main definitions

* `ProbabilityTheory.designSaturation Λ`: the design saturation of a set of instances.

## Main statements

* `ProbabilityTheory.subset_designSaturation`: a set of instances of finite measures is contained in
  its design saturation.
* `ProbabilityTheory.mem_designSaturation_iff_forall_lintegral_le_one`: the members are the families
  of finite measures under which the bounded e-variables of the tables have expectation at most one.
* `ProbabilityTheory.mem_designSaturation_iff_of_measure_univ_le_one`: for instances of measures of
  mass at most one, the finiteness of the measures follows from the condition on the tables.
* `ProbabilityTheory.designSaturation_empty`: the design saturation of `∅` is `{0}`.
* `ProbabilityTheory.isLowerSet_designSaturation`: the design saturation is solid.
* `ProbabilityTheory.apply_mem_effectiveSet_of_mem_designSaturation`: the components of a member are
  in the effective nulls of the laws of their sources.
* `ProbabilityTheory.measure_univ_le_one_of_mem_designSaturation`,
  `ProbabilityTheory.klIntegral_nonneg_of_mem_designSaturation`: the components have mass at most
  one, and the divergences from probability measures to them are nonnegative.
* `ProbabilityTheory.withDensity_prod_rpow_mem_designSaturation`: the design saturation is closed
  under geometric mixtures.
* `ProbabilityTheory.designSaturation_image_comp`: the design saturation for some of the sources.

## Implementation notes

As for the i.i.d. saturation, the members are families of finite measures, not of probability
measures, and the design `0` is excluded from the definition: its table has no entry, and the law
of this table is a point mass for every family. For a nonempty `Λ` the condition holds for the
design `0` too (`ProbabilityTheory.designLaw_mem_effectiveSet_of_mem_designSaturation`). For `Λ = ∅`
it does not: with the design `0` in the definition, the design saturation of `∅` would be empty
instead of `{0}`.

Every source is observed by some design, so the definition constrains every component `S a`. The
type of the sources may be empty: its only family is then in the design saturation.

The statements and proofs are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/Saturation.lean`,
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/Subtype.lean` and
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/GeometricMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the instances are families of σ-finite
measures and the observed sources are given by a predicate.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Sections 1, 2 and 8.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [Fintype α] {m𝓧 : MeasurableSpace 𝓧} {Λ Λ' : Set (α → Measure 𝓧)}
  {S : α → Measure 𝓧}

/-! ### The saturation -/

/-- The **design saturation** of a set `Λ` of instances: the families `S` of finite measures such
that, for every design `n ≠ 0`, the law `designLaw S n` of the table of `n` under `S` is in the
effective null of the laws `designLaw ν n`, `ν ∈ Λ` [EVR26, Note 58, Section 1]: every e-variable
for the laws `designLaw ν n`, `ν ∈ Λ`, has expectation at most one under `designLaw S n`. -/
noncomputable def designSaturation (Λ : Set (α → Measure 𝓧)) : Set (α → Measure 𝓧) :=
  {S | (∀ a, IsFiniteMeasure (S a)) ∧
    ∀ n : α → ℕ, n ≠ 0 → designLaw S n ∈ effectiveSet ((fun ν ↦ designLaw ν n) '' Λ)}

/-- A family `S` is in the design saturation of `Λ` exactly when its measures are finite and, for
every design `n ≠ 0`, the law of the table of `n` under `S` is in the effective null of the laws of
this table under the instances of `Λ`. -/
theorem mem_designSaturation_iff : S ∈ designSaturation Λ ↔ (∀ a, IsFiniteMeasure (S a)) ∧
    ∀ n : α → ℕ, n ≠ 0 → designLaw S n ∈ effectiveSet ((fun ν ↦ designLaw ν n) '' Λ) :=
  Iff.rfl

/-- **The design saturation through bounded e-variables.** A family of finite measures is in the
design saturation of `Λ` exactly when, for every design `n ≠ 0`, every measurable function of the
table of `n` that is bounded by an integer and has expectation at most one under the instances of
`Λ` has expectation at most one under the family. -/
theorem mem_designSaturation_iff_forall_lintegral_le_one :
    S ∈ designSaturation Λ ↔ (∀ a, IsFiniteMeasure (S a)) ∧
      ∀ n : α → ℕ, n ≠ 0 → ∀ (X : ((Σ a, Fin (n a)) → 𝓧) → ℝ≥0∞) (N : ℕ), Measurable X →
        (∀ y, X y ≤ N) → (∀ ν ∈ Λ, ∫⁻ y, X y ∂designLaw ν n ≤ 1) →
          ∫⁻ y, X y ∂designLaw S n ≤ 1 := by
  simp only [mem_designSaturation_iff, mem_effectiveSet_iff_forall_le_natCast,
    isEVar_iff_lintegral_le_one, forall_mem_image]
  exact and_congr_right fun _ ↦ forall₂_congr fun n _ ↦ forall₂_congr fun X N ↦
    ⟨fun h hX hN hΛ ↦ h ⟨hX, hΛ⟩ hN, fun h hX hN ↦ h hX.1 hN hX.2⟩

/-- A set of instances of finite measures is contained in its design saturation. -/
theorem subset_designSaturation (hΛ : ∀ ν ∈ Λ, ∀ a, IsFiniteMeasure (ν a)) :
    Λ ⊆ designSaturation Λ :=
  fun ν hν ↦ ⟨hΛ ν hν, fun _ _ ↦ subset_effectiveSet (mem_image_of_mem _ hν)⟩

/-- The design saturation is monotone in the set of instances. -/
@[gcongr]
theorem designSaturation_mono (h : Λ ⊆ Λ') : designSaturation Λ ⊆ designSaturation Λ' :=
  fun _ hS ↦ ⟨hS.1, fun n hn ↦ effectiveSet_mono (image_mono h) (hS.2 n hn)⟩

/-- **The design saturation is solid**: a family of measures below a member is a member. -/
theorem isLowerSet_designSaturation : IsLowerSet (designSaturation Λ) := by
  intro S S' hS'S hS
  have := hS.1
  exact ⟨fun a ↦ isFiniteMeasure_of_le (S a) (hS'S a), fun n hn ↦
    mem_effectiveSet_of_le (hS.2 n hn) (designLaw_mono hS'S)⟩

/-- For a nonempty set of instances and a member `S` of its design saturation, the law of the table
under `S` is in the effective null of its laws under the instances for every design, `0`
included. -/
theorem designLaw_mem_effectiveSet_of_mem_designSaturation (hΛ : Λ.Nonempty)
    (hS : S ∈ designSaturation Λ) (n : α → ℕ) :
    designLaw S n ∈ effectiveSet ((fun ν ↦ designLaw ν n) '' Λ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- the tables of the design `0` all have the same law
    obtain ⟨ν, hν⟩ := hΛ
    refine subset_effectiveSet ⟨ν, hν, ?_⟩
    simp only [designLaw_zero]
  · exact hS.2 n hn

/-! ### The components of the members -/

/-- If the law under a family `S` of the table of one observation of the source `a` is in the
effective null of its laws under the instances of `Λ`, then `S a` is in the effective null of the
laws of the source `a` in `Λ`. -/
private lemma apply_mem_effectiveSet_of_designLaw_single [DecidableEq α] {a : α}
    (h : designLaw S (Pi.single a 1) ∈
      effectiveSet ((fun ν ↦ designLaw ν (Pi.single a 1)) '' Λ)) :
    S a ∈ effectiveSet ((fun ν ↦ ν a) '' Λ) := by
  have h_map (ν : α → Measure 𝓧) := (measurePreserving_designLaw_single ν (a := a)
    ⟨a, ⟨0, by simp⟩⟩).map_eq
  rw [← h_map S, ← mapNull_image fun ν _ ↦ h_map ν]
  exact map_mem_effectiveSet_mapNull (measurable_pi_apply _) h

/-- **The components of the members of the design saturation.** The component `S a` of a member of
the design saturation of `Λ` is in the effective null of the laws `ν a`, `ν ∈ Λ`, of the source
`a`. -/
theorem apply_mem_effectiveSet_of_mem_designSaturation (hS : S ∈ designSaturation Λ) (a : α) :
    S a ∈ effectiveSet ((fun ν ↦ ν a) '' Λ) := by
  classical
  exact apply_mem_effectiveSet_of_designLaw_single (hS.2 (Pi.single a 1) (by simp))

/-- For a set `Λ` of instances of measures of mass at most one, a family `S` is in the design
saturation exactly when, for every design `n ≠ 0`, the law of the table of `n` under `S` is in the
effective null of its laws under the instances: the measures `S a` are then finite. -/
theorem mem_designSaturation_iff_of_measure_univ_le_one (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1) :
    S ∈ designSaturation Λ ↔
      ∀ n : α → ℕ, n ≠ 0 → designLaw S n ∈ effectiveSet ((fun ν ↦ designLaw ν n) '' Λ) := by
  classical
  exact ⟨And.right, fun h ↦ ⟨fun a ↦ isFiniteMeasure_of_mem_effectiveSet
    (forall_mem_image.2 fun ν hν ↦ hΛ ν hν a)
      (apply_mem_effectiveSet_of_designLaw_single (h (Pi.single a 1) (by simp))), h⟩⟩

/-- If the measures of a source `a` in the instances of `Λ` have mass at most one, so does the
component `S a` of every member `S` of the design saturation. -/
theorem measure_univ_le_one_of_mem_designSaturation {a : α} (hΛ : ∀ ν ∈ Λ, ν a univ ≤ 1)
    (hS : S ∈ designSaturation Λ) : S a univ ≤ 1 :=
  measure_univ_le_one_of_mem_effectiveSet (forall_mem_image.2 hΛ)
    (apply_mem_effectiveSet_of_mem_designSaturation hS a)

/-- If the measures of a source `a` in the instances of `Λ` have mass at most one, the divergence
`klIntegral Q (S a)` from a probability measure to the component `S a` of a member of the design
saturation is nonnegative. -/
theorem klIntegral_nonneg_of_mem_designSaturation {a : α} (hΛ : ∀ ν ∈ Λ, ν a univ ≤ 1)
    (hS : S ∈ designSaturation Λ) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    0 ≤ klIntegral Q (S a) := by
  have := hS.1 a
  exact klIntegral_nonneg
    ((measure_univ_le_one_of_mem_designSaturation hΛ hS).trans_eq measure_univ.symm)

/-! ### The zero family and the empty set of instances -/

/-- The family of zero measures is in the design saturation of every set of instances. -/
@[simp]
theorem zero_mem_designSaturation (Λ : Set (α → Measure 𝓧)) :
    (0 : α → Measure 𝓧) ∈ designSaturation Λ := by
  refine ⟨fun a ↦ by rw [Pi.zero_apply]; infer_instance, fun n hn ↦ ?_⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
  rw [designLaw_eq_zero ha (Pi.zero_apply a)]
  exact zero_mem_effectiveSet _

/-- The design saturation of the empty set of instances contains only the family of zero
measures. -/
@[simp]
theorem designSaturation_empty : designSaturation (∅ : Set (α → Measure 𝓧)) = {0} :=
  Subset.antisymm (fun S hS ↦ funext fun a ↦ by
      simpa using apply_mem_effectiveSet_of_mem_designSaturation hS a)
    (singleton_subset_iff.2 (zero_mem_designSaturation ∅))

/-- A set of instances is nonempty if its design saturation has a member other than the family of
zero measures. -/
theorem nonempty_of_mem_designSaturation_of_ne_zero (hS : S ∈ designSaturation Λ) (h0 : S ≠ 0) :
    Λ.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact h0 (by simpa using hS)

/-! ### Geometric mixtures -/

/-- **The design saturation is closed under geometric mixtures** [EVR26, Note 58, Section 8]. Let
`ρ a` be σ-finite measures and let `s i a`, `i ∈ t`, be densities that are almost everywhere
measurable for `ρ a`. If the families `a ↦ (ρ a).withDensity (s i a)` are in the design saturation
of `Λ`, and if the weights `w i ≥ 0` sum to one, then the family
`a ↦ (ρ a).withDensity (∏ i ∈ t, s i a ^ w i)` is in the design saturation of `Λ`. -/
theorem withDensity_prod_rpow_mem_designSaturation {ι : Type*} {ρ : α → Measure 𝓧}
    [∀ a, SigmaFinite (ρ a)] {s : ι → α → 𝓧 → ℝ≥0∞} {t : Finset ι} {w : ι → ℝ}
    (hs : ∀ i ∈ t, ∀ a, AEMeasurable (s i a) (ρ a))
    (hsS : ∀ i ∈ t, (fun a ↦ (ρ a).withDensity (s i a)) ∈ designSaturation Λ)
    (hw : ∑ i ∈ t, w i = 1) (hw0 : ∀ i ∈ t, 0 ≤ w i) :
    (fun a ↦ (ρ a).withDensity fun x ↦ ∏ i ∈ t, s i a x ^ w i) ∈ designSaturation Λ := by
  refine ⟨fun a ↦ isFiniteMeasure_withDensity_prod_rpow t (fun i hi ↦ hs i hi a) hw hw0
    fun i hi ↦ (hsS i hi).1 a, fun n hn ↦ ?_⟩
  simp only [designLaw_def]
  refine pi_withDensity_prod_rpow_mem_effectiveSet (s := fun i (p : Σ a, Fin (n a)) ↦ s i p.1)
    (fun i hi p ↦ hs i hi p.1) (fun i hi p ↦ (hsS i hi).1 p.1) (fun i hi ↦ ?_) hw hw0
  simpa only [designLaw_def] using (hsS i hi).2 n hn

/-! ### Some of the sources -/

section Comp

variable {β : Type*} [Fintype β] {f : β → α}

/-- For an injective map `f : β → α` and a design `n` that observes only sources in the range of
`f`, the law of the table of `n` under a family `S` is in the effective null of its laws under the
instances of `Λ` exactly when the same holds for the table of the design `b ↦ n (f b)` of the
sources `b : β`, with the restrictions of `S` and of the instances. -/
theorem designLaw_comp_mem_effectiveSet_iff (hf : Function.Injective f) {n : α → ℕ}
    (hn : ∀ a ∉ range f, n a = 0) :
    designLaw (fun b ↦ S (f b)) (fun b ↦ n (f b)) ∈
        effectiveSet ((fun ν ↦ designLaw ν fun b ↦ n (f b)) '' ((fun ν b ↦ ν (f b)) '' Λ)) ↔
      designLaw S n ∈ effectiveSet ((fun ν ↦ designLaw ν n) '' Λ) := by
  rw [← mapNull_designCompEquiv Λ hf hn, ← (measurePreserving_designCompEquiv S hf hn).map_eq,
    MeasurableEquiv.map_mem_effectiveSet_mapNull_iff]

/-- For an injective map `f : β → α`, the restriction `b ↦ S (f b)` of a member of the design
saturation of `Λ` is in the design saturation of the restrictions of the instances of `Λ`. -/
theorem comp_mem_designSaturation (hf : Function.Injective f) (hS : S ∈ designSaturation Λ) :
    (fun b ↦ S (f b)) ∈ designSaturation ((fun ν b ↦ ν (f b)) '' Λ) := by
  refine ⟨fun b ↦ hS.1 (f b), fun n' hn' ↦ ?_⟩
  -- a design for the sources `b : β` is the restriction of a design that observes only them
  obtain ⟨n, hn, rfl⟩ : ∃ n : α → ℕ, (∀ a ∉ range f, n a = 0) ∧ (fun b ↦ n (f b)) = n' :=
    ⟨Function.extend f n' 0, fun a ha ↦ Function.extend_apply' _ _ _ ha,
      funext (hf.extend_apply n' 0)⟩
  refine (designLaw_comp_mem_effectiveSet_iff hf hn).2 (hS.2 n ?_)
  rintro rfl
  exact hn' (funext fun _ ↦ Pi.zero_apply _)

/-- For an injective map `f : β → α`, a member `S'` of the design saturation of the restrictions
`b ↦ ν (f b)` of the instances of `Λ`, extended by the measure `0` at the sources that are not in
the range of `f`, is in the design saturation of `Λ`. -/
theorem extend_mem_designSaturation (hf : Function.Injective f) {S' : β → Measure 𝓧}
    (hS' : S' ∈ designSaturation ((fun ν b ↦ ν (f b)) '' Λ)) :
    Function.extend f S' 0 ∈ designSaturation Λ := by
  have h0 (a : α) (ha : a ∉ range f) : Function.extend f S' 0 a = 0 :=
    Function.extend_apply' _ _ _ ha
  refine ⟨fun a ↦ ?_, fun n hn0 ↦ ?_⟩
  · by_cases ha : a ∈ range f
    · obtain ⟨b, rfl⟩ := ha
      rw [hf.extend_apply]
      exact hS'.1 b
    · rw [h0 a ha]
      infer_instance
  by_cases hn : ∀ a ∉ range f, n a = 0
  · rw [← designLaw_comp_mem_effectiveSet_iff hf hn]
    simp only [hf.extend_apply]
    refine hS'.2 _ fun h ↦ hn0 (funext fun a ↦ ?_)
    by_cases ha : a ∈ range f
    · obtain ⟨b, rfl⟩ := ha
      exact congrFun h b
    · exact hn a ha
  · -- a source that is not in the range is observed: the table has the law `0`
    push Not at hn
    obtain ⟨a, ha, hna⟩ := hn
    rw [designLaw_eq_zero hna (h0 a ha)]
    exact zero_mem_effectiveSet _

/-- **The design saturation for some of the sources.** For an injective map `f : β → α`, the design
saturation of the restrictions `b ↦ ν (f b)` of the instances of `Λ` is the set of the restrictions
of the members of the design saturation of `Λ`. -/
theorem designSaturation_image_comp (hf : Function.Injective f) (Λ : Set (α → Measure 𝓧)) :
    designSaturation ((fun ν b ↦ ν (f b)) '' Λ) = (fun S b ↦ S (f b)) '' designSaturation Λ :=
  Subset.antisymm (fun S' hS' ↦ ⟨_, extend_mem_designSaturation hf hS',
      funext (hf.extend_apply S' 0)⟩)
    (image_subset_iff.2 fun _ hS ↦ comp_mem_designSaturation hf hS)

end Comp

end ProbabilityTheory
