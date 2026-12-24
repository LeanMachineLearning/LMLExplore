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
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Uniform absolute continuity

A set `S` of measures is uniformly absolutely continuous with respect to a set `R` of measures,
`UniformlyAC S R`, when the measurable sets that have a small measure under every member of `R` have
a small measure under every member of `S`, uniformly: for every `ε > 0` there is `δ > 0` such that
`Q s ≤ δ` for every `Q ∈ R` implies `P s ≤ ε` for every `P ∈ S`. It is the uniform version of
`MeasureTheory.Measure.AbsolutelyContinuousSet`.

For one measure `m` in place of `R`, uniform absolute continuity is the uniform integrability of the
densities with respect to `m`.

For sets of measures of bounded mass, uniform absolute continuity passes to finite products: the
products of the members of the `S i` are uniformly absolutely continuous with respect to the
products of the members of the `R i`. The members of the `R i` are chosen independently of each
other. The powers of the members of one set `R` would not be enough: if the probability measures
`Q₁` and `Q₂` are carried by disjoint sets `B₁` and `B₂`, then `B₁ ×ˢ B₂` is null for `Q₁.prod Q₁`
and for `Q₂.prod Q₂`, but not for the product of two copies of `(Q₁ + Q₂) / 2`.

The local form of this result uses no family. It takes one scale `θ i`, `η i` for each factor and
the subsets of one set `A i`: if a measurable subset of `A i` of `ρ i`-measure at most `θ i` has
`P i`-measure at most `η i`, then on the box of the `A i` the product of the `P i` is at most
`∑ i, η i` plus `∏ i, (θ i)⁻¹` times the product of the `ρ i`.

## Main definitions

* `MeasureTheory.UniformlyAC S R`: the set `S` of measures is uniformly absolutely continuous with
  respect to the set `R`.

## Main statements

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
* `MeasureTheory.exists_measure_sdiff_le_restrict_eq_withDensity`: if the measurable subsets of `A`
  of `ρ`-measure at most `θ` have `P`-measure at most `η`, then `P` has a density with respect to
  `ρ` that is at most `θ⁻¹` on a measurable subset `D` of `A` with `P (A \ D) ≤ η`, for `P A ≤ 1`.
* `MeasureTheory.Measure.pi_le_sum_add_prod_inv_mul_pi`: the local form on boxes, for σ-finite
  measures with `P i (A i) ≤ 1`.

## Implementation notes

The definition, the products and the uniformly integrable densities are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/UniformAbsolutelyContinuous.lean`, and the
local form from `EValuesResearch/ForLMLExplore/MeasureTheory/Constructions/PiSmallSets.lean`, both
in `RemyDegenne/evalues_research` at commit `6db2ef6`. The definition there compares two families
`μ i`, `ν i` with the same index, which is a stronger property. Here the members of `R` are not
paired with those of `S`, so the proof for products goes through the products `P₁.prod Q₂` of a
member of `S₁` and a member of `R₂`. The local form is there for probability measures `P i`, finite
`ρ i (A i)`, finite and nonzero `θ i` and one `η`.
-/

public section

open Set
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

/-- If the points `x` with `t ≤ ν {y | (x, y) ∈ s}` have `μ`-measure at most `a / 2`, then `a / 2`
times the `ν`-measure of the points `y` with `a ≤ μ {x | (x, y) ∈ s}` is at most `t * μ univ`. -/
private lemma half_mul_measure_le_mul_measure_univ {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {s : Set (α × β)} (hs : MeasurableSet s) {a t : ℝ≥0∞} (ha : a ≠ ∞)
    (h : μ {x | t ≤ ν (Prod.mk x ⁻¹' s)} ≤ a / 2) :
    a / 2 * ν {y | a ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)} ≤ t * μ univ := by
  set A : Set α := {x | t ≤ ν (Prod.mk x ⁻¹' s)}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left hs)
  -- Remove from `s` the points whose first coordinate is in `A`.
  have hs' : MeasurableSet (s \ Prod.fst ⁻¹' A) := hs.diff (measurable_fst hA)
  calc a / 2 * ν {y | a ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)}
  _ ≤ a / 2 * ν {y | a / 2 ≤ μ ((fun x ↦ (x, y)) ⁻¹' (s \ Prod.fst ⁻¹' A))} := by
    gcongr a / 2 * ν ?_
    intro y hy
    rw [mem_ofPred_eq] at hy ⊢
    calc a / 2
    _ = a - a / 2 := (ENNReal.sub_half ha).symm
    _ ≤ μ ((fun x ↦ (x, y)) ⁻¹' s) - μ A := tsub_le_tsub hy h
    _ ≤ μ ((fun x ↦ (x, y)) ⁻¹' s \ A) := le_measure_sdiff
  _ ≤ ∫⁻ y, μ ((fun x ↦ (x, y)) ⁻¹' (s \ Prod.fst ⁻¹' A)) ∂ν :=
    mul_meas_ge_le_lintegral (measurable_measure_prodMk_right hs') _
  _ = ∫⁻ x, ν (Prod.mk x ⁻¹' (s \ Prod.fst ⁻¹' A)) ∂μ := by
    rw [← Measure.prod_apply_symm hs', Measure.prod_apply hs']
  _ ≤ ∫⁻ _, t ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp [preimage_sdiff, preimage_preimage, hx]
    · exact (measure_mono (preimage_mono sdiff_subset)).trans (not_le.1 (notMem_ofPred_iff.1 hx)).le
  _ = t * μ univ := lintegral_const t

/-- The product measure of a measurable set `s` is at most `μ univ` times the `ν`-measure of the
points `y` with `a ≤ μ {x | (x, y) ∈ s}`, plus `a * ν univ`. -/
private lemma prod_le_measure_univ_mul_add_mul_measure_univ {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {s : Set (α × β)} (hs : MeasurableSet s) (a : ℝ≥0∞) :
    μ.prod ν s ≤ μ univ * ν {y | a ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)} + a * ν univ := by
  have hm : Measurable fun y ↦ μ ((fun x ↦ (x, y)) ⁻¹' s) := measurable_measure_prodMk_right hs
  set B : Set β := {y | a ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)}
  have hB : MeasurableSet B := measurableSet_le measurable_const hm
  calc μ.prod ν s
  _ = ∫⁻ y, μ ((fun x ↦ (x, y)) ⁻¹' s) ∂ν := Measure.prod_apply_symm hs
  _ ≤ ∫⁻ y, B.indicator (fun _ ↦ μ univ) y + a ∂ν := by
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ B
    · simpa [hy] using le_add_right (measure_mono (subset_univ _))
    · simpa [hy] using (not_le.1 (notMem_ofPred_iff.1 hy)).le
  _ = μ univ * ν B + a * ν univ := by simp [lintegral_add_right, lintegral_indicator_const hB]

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
    _ ≤ t * P₁ univ := half_mul_measure_le_mul_measure_univ hs ENNReal.coe_ne_top hP₁A
    _ ≤ t * (C₁ + C₂) := by gcongr; exact (hC₁ P₁ hP₁).trans le_self_add
    _ ≤ a / 2 * δ₂ := htδ.le
  -- Step 3: the measure of `s` under `P₁.prod P₂`.
  calc P₁.prod P₂ s
  _ ≤ P₁ univ * P₂ B + a * P₂ univ := prod_le_measure_univ_mul_add_mul_measure_univ hs a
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

/-! ### The local form on boxes -/

/-- **Small sets and bounded densities.** Let `P` be a measure with a Lebesgue decomposition with
respect to `ρ` and let `A` be a measurable set with `P A ≤ 1`. If every measurable subset of `A` of
`ρ`-measure at most `θ` has `P`-measure at most `η`, then `A` has a measurable subset `D` with
`P (A \ D) ≤ η` such that `P` has on `D` a density with respect to `ρ` that is at most `θ⁻¹`. -/
theorem exists_measure_sdiff_le_restrict_eq_withDensity {P ρ : Measure α}
    [P.HaveLebesgueDecomposition ρ] {A : Set α} (hA : MeasurableSet A) (hPA : P A ≤ 1)
    {θ η : ℝ≥0∞} (h : ∀ B ⊆ A, MeasurableSet B → ρ B ≤ θ → P B ≤ η) :
    ∃ D ⊆ A, MeasurableSet D ∧ P (A \ D) ≤ η ∧
      ∃ g : α → ℝ≥0∞, Measurable g ∧ (∀ x, g x ≤ θ⁻¹) ∧ P.restrict D = ρ.withDensity g := by
  have hf : Measurable (P.rnDeriv ρ) := P.measurable_rnDeriv ρ
  -- `N` is null for the singular part of `P`, and its complement is null for `ρ`.
  obtain ⟨N, hN, hPN, hρN⟩ := P.mutuallySingular_singularPart ρ
  have hD : MeasurableSet (A ∩ N ∩ {x | P.rnDeriv ρ x ≤ θ⁻¹}) :=
    (hA.inter hN).inter (measurableSet_le hf measurable_const)
  refine ⟨_, inter_subset_left.trans inter_subset_left, hD, ?_, _, hf.indicator hD, fun x ↦ ?_, ?_⟩
  · refine h _ sdiff_subset (hA.diff hD) ?_
    have hsub : A \ (A ∩ N ∩ {x | P.rnDeriv ρ x ≤ θ⁻¹}) ⊆
        Nᶜ ∪ {x | θ⁻¹ ≤ P.rnDeriv ρ x} ∩ A := by grind
    have hmarkov : θ⁻¹ * ρ ({x | θ⁻¹ ≤ P.rnDeriv ρ x} ∩ A) ≤ 1 := by
      rw [← Measure.restrict_apply' hA]
      exact (mul_meas_ge_le_lintegral hf _).trans ((P.setLIntegral_rnDeriv_le A).trans hPA)
    calc ρ (A \ (A ∩ N ∩ {x | P.rnDeriv ρ x ≤ θ⁻¹}))
    _ ≤ ρ Nᶜ + ρ ({x | θ⁻¹ ≤ P.rnDeriv ρ x} ∩ A) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = ρ ({x | θ⁻¹ ≤ P.rnDeriv ρ x} ∩ A) := by rw [hρN, zero_add]
    _ ≤ θ := by simpa using ENNReal.le_inv_iff_mul_le.2 ((mul_comm _ _).trans_le hmarkov)
  · exact indicator_apply_le' (fun hx ↦ by simpa using hx.2) fun _ ↦ zero_le
  · have hsing : (P.singularPart ρ).restrict (A ∩ N ∩ {x | P.rnDeriv ρ x ≤ θ⁻¹}) = 0 :=
      Measure.restrict_eq_zero.2 (measure_mono_null (fun x hx ↦ hx.1.2) hPN)
    calc P.restrict (A ∩ N ∩ {x | P.rnDeriv ρ x ≤ θ⁻¹})
    _ = (P.singularPart ρ + ρ.withDensity (P.rnDeriv ρ)).restrict
        (A ∩ N ∩ {x | P.rnDeriv ρ x ≤ θ⁻¹}) := by rw [← P.haveLebesgueDecomposition_add ρ]
    _ = ρ.withDensity ((A ∩ N ∩ {x | P.rnDeriv ρ x ≤ θ⁻¹}).indicator (P.rnDeriv ρ)) := by
      rw [Measure.restrict_add, hsing, zero_add, restrict_withDensity hD, withDensity_indicator hD]

/-- **Uniform absolute continuity of a product on a box, at one scale.** For `i` in a finite type,
let `P i` and `ρ i` be σ-finite measures and let `A i` be measurable sets with `P i (A i) ≤ 1`,
which is automatic for probability measures `P i`. If every measurable subset of `A i` of
`ρ i`-measure at most `θ i` has `P i`-measure at most `η i`, then a subset `B` of the box of the
`A i`, measurable or not, has measure at most `∑ i, η i + (∏ i, (θ i)⁻¹) * Measure.pi ρ B` under the
product of the `P i`. For one `η` in place of the `η i`, the sum is `η` times the number of
factors. -/
theorem Measure.pi_le_sum_add_prod_inv_mul_pi [Fintype ι] {γ : ι → Type*}
    [∀ i, MeasurableSpace (γ i)] {P ρ : ∀ i, Measure (γ i)} [∀ i, SigmaFinite (P i)]
    [∀ i, SigmaFinite (ρ i)] {A : ∀ i, Set (γ i)} (hA : ∀ i, MeasurableSet (A i))
    (hPA : ∀ i, P i (A i) ≤ 1) {θ η : ι → ℝ≥0∞}
    (h : ∀ i, ∀ B ⊆ A i, MeasurableSet B → ρ i B ≤ θ i → P i B ≤ η i) {B : Set (∀ i, γ i)}
    (hBA : B ⊆ univ.pi A) :
    Measure.pi P B ≤ ∑ i, η i + (∏ i, (θ i)⁻¹) * Measure.pi ρ B := by
  classical
  choose D hDA hD hDη g hg hgθ hPD using fun i ↦
    exists_measure_sdiff_le_restrict_eq_withDensity (hA i) (hPA i) (h i)
  have hsub : B ⊆ (⋃ i, univ.pi (Function.update A i (A i \ D i))) ∪ (B ∩ univ.pi D) := by
    intro x hx
    by_cases hxD : x ∈ univ.pi D
    · exact .inr ⟨hx, hxD⟩
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ D i := by simpa [mem_univ_pi] using hxD
      refine .inl (mem_iUnion.2 ⟨i, fun j _ ↦ ?_⟩)
      obtain rfl | hj := eq_or_ne j i
      · simpa using ⟨hBA hx j (mem_univ j), hi⟩
      · simpa [hj] using hBA hx j (mem_univ j)
  -- Outside of the box of the `D i`, one coordinate is in `A i \ D i`.
  have h_out (i : ι) : Measure.pi P (univ.pi (Function.update A i (A i \ D i))) ≤ η i := by
    calc Measure.pi P (univ.pi (Function.update A i (A i \ D i)))
    _ = ∏ j, P j (Function.update A i (A i \ D i) j) := Measure.pi_pi _ _
    _ ≤ ∏ j, if j = i then η j else 1 := by
      gcongr with j
      obtain rfl | hj := eq_or_ne j i
      · simpa using hDη j
      · simpa [hj] using hPA j
    _ = η i := by simp
  -- On the box of the `D i`, the density of each `P i` is at most `(θ i)⁻¹`.
  have h_in : Measure.pi P (B ∩ univ.pi D) ≤ (∏ i, (θ i)⁻¹) * Measure.pi ρ B := by
    have (i : ι) : SigmaFinite ((ρ i).withDensity (g i)) := by rw [← hPD i]; infer_instance
    rw [← Measure.restrict_apply' (.univ_pi hD), Measure.restrict_pi_pi, funext hPD,
      TauCeti.pi_withDensity ρ hg, ← smul_eq_mul, ← smul_apply, ← withDensity_const]
    exact withDensity_mono (.of_forall fun x ↦ Finset.prod_le_prod fun i _ ↦ hgθ i (x i)) B
  calc Measure.pi P B
  _ ≤ Measure.pi P (⋃ i, univ.pi (Function.update A i (A i \ D i)))
      + Measure.pi P (B ∩ univ.pi D) := (measure_mono hsub).trans (measure_union_le _ _)
  _ ≤ ∑ i, η i + (∏ i, (θ i)⁻¹) * Measure.pi ρ B := by
    gcongr
    exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h_out i)

end MeasureTheory
