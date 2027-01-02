/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import LMLExplore.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Uniform absolute continuity

A set `S` of measures is uniformly absolutely continuous with respect to a set `R` of measures,
`UniformlyAC S R`, when the measurable sets that have a small measure under every member of `R` have
a small measure under every member of `S`, uniformly: for every `ε > 0` there is `δ > 0` such that
`Q s ≤ δ` for every `Q ∈ R` implies `P s ≤ ε` for every `P ∈ S`. It is the uniform version of
`MeasureTheory.Measure.AbsolutelyContinuousSet`.

For one measure `m` in place of `R`, and for σ-finite measures with a Lebesgue decomposition with
respect to `m`, uniform absolute continuity is absolute continuity with respect to `m` together with
the uniform integrability of the densities.

A family `P` of measures is asymptotically uniformly absolutely continuous with respect to `R`
along a filter `l`, `AsymptoticallyUniformlyAC P l R`, when for every `ε > 0` there is `δ > 0` such
that, for `i` eventually along `l`, `Q s ≤ δ` for every `Q ∈ R` implies `P i s ≤ ε`, for every
measurable set `s`. The indices `i` can depend on `ε`, but not on `s`. Along the filter `⊤`, this is
the uniform absolute continuity of the set of the measures `P i`.

Uniform absolute continuity passes to finite products: if each `S i` is a set of measures of bounded
mass that is uniformly absolutely continuous with respect to a set `R i` of σ-finite measures, then
the products of the members of the `S i` are uniformly absolutely continuous with respect to the
products of the members of the `R i`. The members of the `R i` are chosen independently of each
other. The powers of the members of one set `R` would not be enough: if the probability measures
`Q₁` and `Q₂` are carried by disjoint sets `B₁` and `B₂`, then `B₁ ×ˢ B₂` is null for `Q₁.prod Q₁`
and for `Q₂.prod Q₂`, but not for the product of two copies of `(Q₁ + Q₂) / 2`.

The local form of this result, for one measure and one scale per factor and on a box, does not use
the definition: it is `MeasureTheory.Measure.pi_le_sum_add_prod_inv_mul_pi`, in
`LMLExplore/MeasureTheory/Constructions/Pi.lean`.

## Main definitions

* `MeasureTheory.UniformlyAC S R`: the set `S` of measures is uniformly absolutely continuous with
  respect to the set `R`.
* `MeasureTheory.AsymptoticallyUniformlyAC P l R`: the family `P` of measures is asymptotically
  uniformly absolutely continuous along the filter `l` with respect to the set `R`.

## Main statements

* `MeasureTheory.uniformlyAC_sum`, `MeasureTheory.uniformlyAC_count`: every set of measures is
  uniformly absolutely continuous with respect to the sum of its members, and with respect to the
  counting measure.
* `MeasureTheory.asymptoticallyUniformlyAC_top_iff`: along the filter `⊤`, the family `P` is
  asymptotically uniformly absolutely continuous if and only if the set `range P` is uniformly
  absolutely continuous.
* `MeasureTheory.asymptoticallyUniformlyAC_restrict_iff`: for the restrictions to a measurable set
  `A`, the property bears on the measurable subsets of `A`.
* `MeasureTheory.AsymptoticallyUniformlyAC.restrict_biUnion`: if the restrictions to each of
  finitely many sets are asymptotically uniformly absolutely continuous, then so are the
  restrictions to their union.
* `MeasureTheory.uniformlyAC_range_withDensity_eNorm_iff_unifIntegrable`: the measures with
  densities `‖f i ·‖ₑ` with respect to `m` are uniformly absolutely continuous with respect to `m`
  if and only if the functions `f i`, almost everywhere strongly measurable, are uniformly
  integrable.
* `MeasureTheory.uniformlyAC_range_singleton_iff_absolutelyContinuous_and_unifIntegrable`: σ-finite
  measures with a Lebesgue decomposition with respect to `m` are uniformly absolutely continuous
  with respect to `m` if and only if they are absolutely continuous with respect to `m` with
  uniformly integrable densities.
* `MeasureTheory.UniformlyAC.prod`, `MeasureTheory.UniformlyAC.pi`: products of two and of finitely
  many uniformly absolutely continuous sets of measures of bounded mass, with respect to s-finite
  and σ-finite measures respectively.

## Implementation notes

The definition, the products and the uniformly integrable densities are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/UniformAbsolutelyContinuous.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The definition there compares two families
`μ i`, `ν i` with the same index, which is a stronger property. Here the members of `R` are not
paired with those of `S`, so the proof for products goes through the products `P₁.prod Q₂` of a
member of `S₁` and a member of `R₂`.

The asymptotic form is adapted from the definition `IsLocallyUAC` of
`EValuesResearch/Results/ExplicitEProcesses/LocallyUAC.lean` in the same project at commit
`5f516c4`, where it is a part of a property of a set of measures and of a sequence of partitions.
-/

public section

open Set Filter
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {S S' R R' T : Set (Measure α)} {m : Measure α}

/-- A set `S` of measures is **uniformly absolutely continuous** with respect to a set `R` of
measures when for every `ε > 0` there is `δ > 0` such that a measurable set `s` with `Q s ≤ δ` for
every `Q ∈ R` has `P s ≤ ε` for every `P ∈ S`. A family of measures `μ : ι → Measure α` is seen as
the set `range μ`, and one measure `m` as the set `{m}`. -/
def UniformlyAC (S R : Set (Measure α)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ s, MeasurableSet s → (∀ Q ∈ R, Q s ≤ δ) → ∀ P ∈ S, P s ≤ ε

/-- The defining property of `MeasureTheory.UniformlyAC`. -/
theorem uniformlyAC_iff :
    UniformlyAC S R ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s, MeasurableSet s → (∀ Q ∈ R, Q s ≤ δ) → ∀ P ∈ S, P s ≤ ε :=
  Iff.rfl

namespace UniformlyAC

/-- Uniform absolute continuity is antitone in the first set and monotone in the second one. -/
theorem mono (h : UniformlyAC S R) (hS : S' ⊆ S) (hR : R ⊆ R') : UniformlyAC S' R' := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  exact ⟨δ, hδ, fun s hs hQ P hP ↦ h s hs (fun Q hQR ↦ hQ Q (hR hQR)) P (hS hP)⟩

/-- Measures that are each at most `C • Q` for some `Q ∈ R`, with one finite constant `C`, are
uniformly absolutely continuous with respect to `R`. -/
theorem of_forall_exists_le_smul {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ P ∈ S, ∃ Q ∈ R, P ≤ C • Q) :
    UniformlyAC S R := by
  refine fun ε hε ↦ ⟨ε / C, ENNReal.div_pos hε.ne' hC, fun s _ hs P hP ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := h P hP
  calc P s
  _ ≤ C * Q s := hPQ s
  _ ≤ C * (ε / C) := by gcongr; exact hs Q hQ
  _ ≤ ε := ENNReal.mul_div_le

/-- A subset of `R` is uniformly absolutely continuous with respect to `R`. -/
theorem of_subset (h : S ⊆ R) : UniformlyAC S R :=
  of_forall_exists_le_smul ENNReal.one_ne_top fun P hP ↦ ⟨P, h hP, (one_smul _ P).ge⟩

/-- Uniform absolute continuity is transitive. -/
theorem trans (h : UniformlyAC S R) (h' : UniformlyAC R T) : UniformlyAC S T := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  obtain ⟨δ', hδ', h'⟩ := h' δ hδ
  exact ⟨δ', hδ', fun s hs hT ↦ h s hs (h' s hs hT)⟩

/-- Uniform absolute continuity passes to the images of the measures under a measurable map. -/
theorem map (h : UniformlyAC S R) {f : α → β} (hf : Measurable f) :
    UniformlyAC (Measure.map f '' S) (Measure.map f '' R) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  refine ⟨δ, hδ, fun s hs hR ↦ ?_⟩
  simp_rw [forall_mem_image, Measure.map_apply hf hs] at hR ⊢
  exact h _ (hf hs) hR

/-- Each member of a set of measures that is uniformly absolutely continuous with respect to `R` is
absolutely continuous with respect to `R`: a measurable set that is null for every member of `R` is
null for it. -/
theorem absolutelyContinuousSet (h : UniformlyAC S R) {P : Measure α} (hP : P ∈ S) :
    P.AbsolutelyContinuousSet R := by
  refine Measure.absolutelyContinuousSet_iff.2 fun s hs hR ↦ ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  obtain ⟨δ, -, h⟩ := h ε (by exact_mod_cast hε)
  simpa using h s hs (fun Q hQ ↦ by simp [hR Q hQ]) P hP

end UniformlyAC

/-- Every set of measures is uniformly absolutely continuous with respect to the sum of its members,
which is a finite measure for a finite set of finite measures. -/
theorem uniformlyAC_sum (S : Set (Measure α)) :
    UniformlyAC S {Measure.sum fun P : S ↦ (P : Measure α)} :=
  .of_forall_exists_le_smul ENNReal.one_ne_top fun P hP ↦ ⟨_, rfl, by
    rw [one_smul]
    exact Measure.le_sum (fun P : S ↦ (P : Measure α)) ⟨P, hP⟩⟩

/-- Every set of measures is uniformly absolutely continuous with respect to the counting
measure. -/
theorem uniformlyAC_count (S : Set (Measure α)) : UniformlyAC S {Measure.count} := by
  -- the only set of counting measure at most `2⁻¹` is the empty set
  refine fun ε _ ↦ ⟨2⁻¹, by simp, fun s hsm hs P _ ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h1 : 1 ≤ Measure.count s := by
      rw [Measure.count_apply hsm]
      exact_mod_cast one_le_encard_iff_nonempty.2 hne
    exact absurd (h1.trans (hs _ rfl)) (by simp)

/-! ### Asymptotic uniform absolute continuity -/

section Asymptotic

variable {l l' : Filter ι} {P P' : ι → Measure α}

/-- A family `P` of measures is **asymptotically uniformly absolutely continuous** along a filter
`l` with respect to a set `R` of measures when for every `ε > 0` there is `δ > 0` such that, for
`i` eventually along `l`, every measurable set `s` with `Q s ≤ δ` for every `Q ∈ R` has
`P i s ≤ ε`. -/
def AsymptoticallyUniformlyAC (P : ι → Measure α) (l : Filter ι) (R : Set (Measure α)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ᶠ i in l, ∀ s, MeasurableSet s → (∀ Q ∈ R, Q s ≤ δ) → P i s ≤ ε

/-- The defining property of `MeasureTheory.AsymptoticallyUniformlyAC`. -/
theorem asymptoticallyUniformlyAC_iff : AsymptoticallyUniformlyAC P l R ↔
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ᶠ i in l, ∀ s, MeasurableSet s → (∀ Q ∈ R, Q s ≤ δ) → P i s ≤ ε :=
  Iff.rfl

/-- Along the filter `⊤`, asymptotic uniform absolute continuity of a family is the uniform absolute
continuity of the set of its members. -/
@[simp]
theorem asymptoticallyUniformlyAC_top_iff :
    AsymptoticallyUniformlyAC P ⊤ R ↔ UniformlyAC (range P) R := by
  simp only [asymptoticallyUniformlyAC_iff, uniformlyAC_iff, eventually_top, forall_mem_range]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h s hs hR i ↦ h i s hs hR, fun h i s hs hR ↦ h s hs hR i⟩

/-- A family of measures that are eventually in a uniformly absolutely continuous set is
asymptotically uniformly absolutely continuous. -/
theorem UniformlyAC.asymptoticallyUniformlyAC (h : UniformlyAC S R) (hP : ∀ᶠ i in l, P i ∈ S) :
    AsymptoticallyUniformlyAC P l R := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  exact ⟨δ, hδ, hP.mono fun i hi s hs hR ↦ h s hs hR _ hi⟩

/-- The restrictions of the measures `P i` to a measurable set `A` are asymptotically uniformly
absolutely continuous if and only if for every `ε > 0` there is `δ > 0` such that, eventually, every
measurable subset `s` of `A` with `Q s ≤ δ` for every `Q ∈ R` has `P i s ≤ ε`. -/
theorem asymptoticallyUniformlyAC_restrict_iff {A : Set α} (hA : MeasurableSet A) :
    AsymptoticallyUniformlyAC (fun i ↦ (P i).restrict A) l R ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ᶠ i in l, ∀ s ⊆ A, MeasurableSet s → (∀ Q ∈ R, Q s ≤ δ) → P i s ≤ ε := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    eventually_congr (.of_forall fun i ↦ ⟨fun h s hsA hs hR ↦ ?_, fun h s hs hR ↦ ?_⟩)
  · simpa only [Measure.restrict_eq_self _ hsA] using h s hs hR
  · rw [Measure.restrict_apply hs]
    exact h _ inter_subset_right (hs.inter hA) fun Q hQ ↦
      (measure_mono inter_subset_left).trans (hR Q hQ)

namespace AsymptoticallyUniformlyAC

/-- Asymptotic uniform absolute continuity passes to smaller measures, to finer filters and to
larger sets of reference measures. -/
theorem mono (h : AsymptoticallyUniformlyAC P l R) (hP : ∀ᶠ i in l', P' i ≤ P i) (hl : l' ≤ l)
    (hR : R ⊆ R') : AsymptoticallyUniformlyAC P' l' R' := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hP, h.filter_mono hl] with i hPi hi s hs hR'
  exact (hPi s).trans (hi s hs fun Q hQ ↦ hR' Q (hR hQ))

/-- The sums of the members of two asymptotically uniformly absolutely continuous families are
asymptotically uniformly absolutely continuous. -/
theorem add (h : AsymptoticallyUniformlyAC P l R) (h' : AsymptoticallyUniformlyAC P' l R) :
    AsymptoticallyUniformlyAC (fun i ↦ P i + P' i) l R := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h _ (ENNReal.half_pos hε.ne')
  obtain ⟨δ', hδ', h'⟩ := h' _ (ENNReal.half_pos hε.ne')
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  filter_upwards [h, h'] with i hi hi' s hs hR
  rw [add_apply, ← ENNReal.add_halves ε]
  exact add_le_add (hi s hs fun Q hQ ↦ (hR Q hQ).trans (min_le_left _ _))
    (hi' s hs fun Q hQ ↦ (hR Q hQ).trans (min_le_right _ _))

/-- If the restrictions of the measures `P i` to each of finitely many sets are asymptotically
uniformly absolutely continuous, then so are their restrictions to the union of these sets. -/
theorem restrict_biUnion {κ : Type*} {A : κ → Set α} (t : Finset κ)
    (h : ∀ n ∈ t, AsymptoticallyUniformlyAC (fun i ↦ (P i).restrict (A n)) l R) :
    AsymptoticallyUniformlyAC (fun i ↦ (P i).restrict (⋃ n ∈ t, A n)) l R := by
  induction t using Finset.cons_induction with
  | empty => exact fun ε hε ↦ ⟨1, one_pos, by simp⟩
  | cons n t hn ih =>
    simp only [Finset.forall_mem_cons] at h
    refine (h.1.add (ih h.2)).mono (.of_forall fun i ↦ ?_) le_rfl subset_rfl
    simpa only [Finset.mem_cons, iUnion_iUnion_eq_or_left] using Measure.restrict_union_le _ _

end AsymptoticallyUniformlyAC

end Asymptotic

/-! ### Uniformly integrable densities -/

/-- **Uniform absolute continuity and uniform integrability, for functions.** For functions `f i`
that are almost everywhere strongly measurable, the measures with densities `‖f i ·‖ₑ` with respect
to `m` are uniformly absolutely continuous with respect to `m` if and only if the functions `f i`
are uniformly integrable, in the sense of `MeasureTheory.UnifIntegrable`. -/
theorem uniformlyAC_range_withDensity_eNorm_iff_unifIntegrable {E : Type*}
    [NormedAddCommGroup E] {f : ι → α → E} (hf : ∀ i, AEStronglyMeasurable (f i) m) :
    UniformlyAC (range fun i ↦ m.withDensity fun x ↦ ‖f i x‖ₑ) {m} ↔ UnifIntegrable f 1 m := by
  rw [uniformlyAC_iff, unifIntegrable_iff']
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  have h (i : ι) {s : Set α} (hs : MeasurableSet s) :
      m.withDensity (fun x ↦ ‖f i x‖ₑ) s = eLpNorm (f i) 1 (m.restrict s) := by
    rw [withDensity_apply _ hs, eLpNorm_one_eq_lintegral_eNorm (hf i).restrict]
  simp only [forall_mem_range, mem_singleton_iff, forall_eq]
  exact ⟨fun H i s hs hms ↦ (h i hs).ge.trans (H s hs hms i),
    fun H s hs hms i ↦ (h i hs).le.trans (H i s hs hms)⟩

/-- **Uniform absolute continuity and uniform integrability, for measures.** σ-finite measures
`μ i` that have a Lebesgue decomposition with respect to `m`, which is automatic for a σ-finite `m`,
are uniformly absolutely continuous with respect to `m` if and only if they are absolutely
continuous with respect to `m` and their densities are uniformly integrable, in the sense of
`MeasureTheory.UnifIntegrable`. No bound on the masses of the `μ i` is assumed. -/
theorem uniformlyAC_range_singleton_iff_absolutelyContinuous_and_unifIntegrable
    {μ : ι → Measure α} [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).HaveLebesgueDecomposition m] :
    UniformlyAC (range μ) {m} ↔
      (∀ i, μ i ≪ m) ∧ UnifIntegrable (fun i x ↦ ((μ i).rnDeriv m x).toReal) 1 m := by
  have hac (h : UniformlyAC (range μ) {m}) (i : ι) : μ i ≪ m :=
    Measure.absolutelyContinuousSet_singleton_iff.1 (h.absolutelyContinuousSet ⟨i, rfl⟩)
  rw [← and_iff_right_of_imp hac]
  refine and_congr_right fun h ↦ ?_
  have hμ (i : ι) : m.withDensity (fun x ↦ ‖((μ i).rnDeriv m x).toReal‖ₑ) = μ i := by
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ (h i))
    filter_upwards [Measure.rnDeriv_ne_top (μ i) m] with x hx
    exact Real.eNorm_toReal hx
  rw [← uniformlyAC_range_withDensity_eNorm_iff_unifIntegrable fun i ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable]
  simp_rw [hμ]

/-! ### Finite products -/

section Products

variable {S₁ R₁ : Set (Measure α)} {S₂ R₂ : Set (Measure β)}

/-- **Products of two uniformly absolutely continuous sets of measures.** Let `S₁` and `S₂` be sets
of measures of bounded mass (for example of probability measures) and let the members of `R₂` be
s-finite. If `S₁` and `S₂` are uniformly absolutely continuous with respect to `R₁` and `R₂`, then
the products of a member of `S₁` and a member of `S₂` are uniformly absolutely continuous with
respect to the products of a member of `R₁` and a member of `R₂`. -/
theorem UniformlyAC.prod (h₁ : UniformlyAC S₁ R₁) (h₂ : UniformlyAC S₂ R₂)
    (hS₁ : ∃ C : ℝ≥0, ∀ P ∈ S₁, P univ ≤ C) (hS₂ : ∃ C : ℝ≥0, ∀ P ∈ S₂, P univ ≤ C)
    (hR₂ : ∀ Q ∈ R₂, SFinite Q) :
    UniformlyAC (image2 Measure.prod S₁ S₂) (image2 Measure.prod R₁ R₂) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := hS₁
  obtain ⟨C₂, hC₂⟩ := hS₂
  have hC : (C₁ + C₂ : ℝ≥0∞) ≠ ∞ := by simp
  -- Step 1: a level `a` for the measures under `P₁` and a level `t` for the measures under `Q₂`.
  obtain ⟨a, ha, haε⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε.ne'
  have ha₂ : (a / 2 : ℝ≥0∞) ≠ 0 := by simpa using ha.ne'
  have ha₂' : (a / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂ a (by simpa using ha)
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ (a / 2) (pos_iff_ne_zero.2 ha₂)
  obtain ⟨t, ht, htδ⟩ := ENNReal.exists_nnreal_pos_mul_lt hC (mul_ne_zero ha₂ hδ₂.ne')
  have ht₀ : (t : ℝ≥0∞) ≠ 0 := by simpa using ht.ne'
  refine ⟨t * δ₁, ENNReal.mul_pos ht₀ hδ₁.ne', ?_⟩
  rintro s hs hR _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩
  have : IsFiniteMeasure P₁ := ⟨(hC₁ P₁ hP₁).trans_lt ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure P₂ := ⟨(hC₂ P₂ hP₂).trans_lt ENNReal.coe_lt_top⟩
  -- Step 2: the sections of `s` have a small measure under `P₁`, except on a set `B` with a small
  -- measure under every `Q₂ ∈ R₂`, hence under `P₂`.
  set B : Set β := {y | a ≤ P₁ ((fun x ↦ (x, y)) ⁻¹' s)}
  have hP₂B : P₂ B ≤ a := by
    refine h₂ B (measurableSet_le measurable_const (measurable_measure_prodMk_right hs))
      (fun Q₂ hQ₂ ↦ (ENNReal.mul_le_mul_iff_right ha₂ ha₂').1 ?_) P₂ hP₂
    have := hR₂ Q₂ hQ₂
    have hm : Measurable fun x ↦ Q₂ (Prod.mk x ⁻¹' s) := measurable_measure_prodMk_left hs
    have hP₁A : P₁ {x | t ≤ Q₂ (Prod.mk x ⁻¹' s)} ≤ a / 2 := by
      refine h₁ _ (measurableSet_le measurable_const hm) (fun Q₁ hQ₁ ↦ ?_) P₁ hP₁
      refine (ENNReal.mul_le_mul_iff_right ht₀ ENNReal.coe_ne_top).1
        ((mul_meas_ge_le_lintegral hm t).trans ?_)
      rw [← Measure.prod_apply hs]
      exact hR _ (mem_image2_of_mem hQ₁ hQ₂)
    calc a / 2 * Q₂ B
    _ ≤ (a - P₁ {x | t ≤ Q₂ (Prod.mk x ⁻¹' s)}) * Q₂ B := by
      gcongr
      exact (ENNReal.sub_half ENNReal.coe_ne_top).ge.trans (tsub_le_tsub_left hP₁A _)
    _ ≤ t * P₁ univ := Measure.tsub_mul_measure_le_mul_measure_univ hs a t
    _ ≤ t * (C₁ + C₂) := by gcongr; exact (hC₁ P₁ hP₁).trans le_self_add
    _ ≤ a / 2 * δ₂ := htδ.le
  -- Step 3: the measure of `s` under `P₁.prod P₂`.
  calc P₁.prod P₂ s
  _ ≤ P₁ univ * P₂ B + a * P₂ univ := Measure.prod_apply_le_mul_measure_add_symm hs a
  _ ≤ C₁ * a + a * C₂ := by gcongr; exacts [hC₁ P₁ hP₁, hC₂ P₂ hP₂]
  _ = a * (C₁ + C₂) := by ring
  _ ≤ ε := haε.le

/-- The case of `MeasureTheory.UniformlyAC.pi` of products indexed by `Fin n`. -/
private lemma UniformlyAC.pi_fin (n : ℕ) :
    ∀ {γ : Fin n → Type*} [∀ j, MeasurableSpace (γ j)] {S R : ∀ j, Set (Measure (γ j))},
      (∀ j, UniformlyAC (S j) (R j)) → (∀ j, ∃ C : ℝ≥0, ∀ P ∈ S j, P univ ≤ C) →
      (∀ j, ∀ P ∈ S j, SigmaFinite P) → (∀ j, ∀ Q ∈ R j, SigmaFinite Q) →
      UniformlyAC (Measure.pi '' univ.pi S) (Measure.pi '' univ.pi R) := by
  induction n with
  | zero =>
    intro γ _ S R _ _ _ _
    exact .of_subset (image_mono fun _ _ j ↦ j.elim0)
  | succ n ih =>
    intro γ _ S R h hS hSσ hRσ
    -- The product over `Fin (n + 1)` is the image of the product of one factor and of `n` factors.
    set e := (MeasurableEquiv.piFinSuccAbove γ 0).symm
    have he (P : ∀ j, Measure (γ j)) (hP : ∀ j, SigmaFinite (P j)) :
        ((P 0).prod (Measure.pi fun j ↦ P (Fin.succAbove 0 j))).map e = Measure.pi P :=
      (measurePreserving_piFinSuccAbove P 0).symm.map_eq
    have hprod := ((h 0).prod (ih (fun j ↦ h (Fin.succAbove 0 j)) (fun j ↦ hS _)
      (fun j ↦ hSσ _) fun j ↦ hRσ _) (hS 0) ?_ ?_).map e.measurable
    · refine hprod.mono ?_ ?_
      · rintro _ ⟨P, hP, rfl⟩
        rw [← he P fun j ↦ hSσ j _ (hP j (mem_univ j))]
        exact mem_image_of_mem _ (mem_image2_of_mem (hP 0 (mem_univ 0))
          (mem_image_of_mem _ fun j _ ↦ hP _ (mem_univ _)))
      · rintro _ ⟨_, ⟨Q₀, hQ₀, _, ⟨Q, hQ, rfl⟩, rfl⟩, rfl⟩
        have hQ' : Fin.insertNth 0 Q₀ Q ∈ univ.pi R := by
          simpa [mem_univ_pi, Fin.forall_fin_succ] using ⟨hQ₀, fun j ↦ hQ j (mem_univ j)⟩
        refine ⟨_, hQ', ?_⟩
        rw [← he _ fun j ↦ hRσ j _ (hQ' j (mem_univ j))]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    · choose C hC using hS
      refine ⟨∏ j, C (Fin.succAbove 0 j), ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      have (j : Fin n) : SigmaFinite (P j) := hSσ _ _ (hP j (mem_univ j))
      rw [Measure.pi_univ, ENNReal.ofNNReal_finsetProd]
      gcongr with j
      exact hC _ _ (hP j (mem_univ j))
    · rintro _ ⟨Q, hQ, rfl⟩
      have (j : Fin n) : SigmaFinite (Q j) := hRσ _ _ (hQ j (mem_univ j))
      infer_instance

/-- **Finite products of uniformly absolutely continuous sets of measures.** For `i` in a finite
type, let `S i` be a set of measures of bounded mass (for example of probability measures) that is
uniformly absolutely continuous with respect to a set `R i` of σ-finite measures. Then the products
of members of the `S i` are uniformly absolutely continuous with respect to the products of members
of the `R i`. -/
theorem UniformlyAC.pi [Fintype ι] {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {S R : ∀ i, Set (Measure (γ i))} (h : ∀ i, UniformlyAC (S i) (R i))
    (hS : ∀ i, ∃ C : ℝ≥0, ∀ P ∈ S i, P univ ≤ C) (hR : ∀ i, ∀ Q ∈ R i, SigmaFinite Q) :
    UniformlyAC (Measure.pi '' univ.pi S) (Measure.pi '' univ.pi R) := by
  have hSσ (i : ι) (P : Measure (γ i)) (hP : P ∈ S i) : SigmaFinite P := by
    obtain ⟨C, hC⟩ := hS i
    have : IsFiniteMeasure P := ⟨(hC P hP).trans_lt ENNReal.coe_lt_top⟩
    infer_instance
  set e := (Fintype.equivFin ι).symm
  have he (P : ∀ i, Measure (γ i)) (hP : ∀ i, SigmaFinite (P i)) :
      (Measure.pi fun j ↦ P (e j)).map (MeasurableEquiv.piCongrLeft γ e) = Measure.pi P :=
    (measurePreserving_piCongrLeft P e).map_eq
  refine ((UniformlyAC.pi_fin _ (fun j ↦ h (e j)) (fun j ↦ hS _) (fun j ↦ hSσ _) fun j ↦ hR _).map
    (MeasurableEquiv.piCongrLeft γ e).measurable).mono ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩
    rw [← he P fun i ↦ hSσ i _ (hP i (mem_univ i))]
    exact mem_image_of_mem _ (mem_image_of_mem _ fun j _ ↦ hP _ (mem_univ _))
  · rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    obtain ⟨Q', hQ'⟩ : ∃ Q' : ∀ i, Measure (γ i), ∀ j, Q' (e j) = Q j :=
      ⟨Equiv.piCongrLeft _ e Q, Equiv.piCongrLeft_apply_apply (fun i ↦ Measure (γ i)) e Q⟩
    obtain rfl : (fun j ↦ Q' (e j)) = Q := funext hQ'
    have hQ'R : Q' ∈ univ.pi R := fun i _ ↦ by
      obtain ⟨j, rfl⟩ := e.surjective i
      exact hQ j (mem_univ j)
    exact ⟨Q', hQ'R, (he Q' fun i ↦ hR i _ (hQ'R i (mem_univ i))).symm⟩

end Products

end MeasureTheory
