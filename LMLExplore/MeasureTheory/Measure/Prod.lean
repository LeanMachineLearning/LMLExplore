/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import LMLExplore.MeasureTheory.Measure.Singletons
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Product measures, bounds by sections, marginals, pairings with a constant and random maps

## Main statements

* `MeasureTheory.measurable_setLIntegral_setOfPred`: for s-finite `ν`, if `f y x` and the relation
  `x ∈ A y` are jointly measurable, then `∫⁻ y in {y | x ∈ A y}, f y x ∂ν` is measurable in `x`.
* `MeasureTheory.ae_map_apply_eq_zero`: a null set has mass `0` for almost every image of an
  s-finite measure by a jointly measurable random map with absolutely continuous laws.
* `MeasureTheory.MeasurePreserving.id_prod_comp_prodAssoc`: if `f` maps `μ.prod ν` to `ρ`, then
  `((z, x), y) ↦ (z, f (x, y))` maps `(π.prod μ).prod ν` to `π.prod ρ`, for s-finite `π`, `μ`, `ν`.
* `MeasureTheory.Measure.ae_map_prodMk_right_snd_eq`: under the image of `μ` by `a ↦ (a, b)`,
  the second coordinate is almost surely `b`.
* `MeasureTheory.Measure.apply_prod_le_card_mul`: on `α × β` with `β` countable, a measure that
  gives mass `0` to `C ×ˢ {y}` for `y` outside a finite set `F`, and mass at most `b` for
  `y ∈ F ∩ D`, gives mass at most `#F * b` to `C ×ˢ D`.
* `MeasureTheory.Measure.le_prod_apply_of_ae_le`,
  `MeasureTheory.Measure.le_prod_apply_of_ae_le_symm`: if almost every section of a measurable
  set has measure at least `c`, then the set has product measure at least `c` times the mass of
  the other factor. For probability measures, a high-probability event given each value of one
  coordinate is a high-probability event of the pair.
* `MeasureTheory.Measure.prod_apply_le_mul_measure_add`,
  `MeasureTheory.Measure.prod_apply_le_mul_measure_add_symm`: for s-finite measures, a measurable
  set has product measure at most the mass of one factor times the measure of the points whose
  section has measure at least `a`, plus `a` times the mass of the other factor.
* `MeasureTheory.Measure.tsub_mul_measure_le_mul_measure_univ`: for s-finite `μ` and `ν`, if the
  points `x` whose section of a measurable set has `ν`-measure at least `t` have `μ`-measure `m`,
  then `a - m` times the `ν`-measure of the points `y` whose section has `μ`-measure at least `a` is
  at most `t * μ univ`.
* `MeasureTheory.Measure.prod_apply_ne_zero_iff_symm`: for s-finite measures, the product
  `μ.prod ν` charges a measurable set exactly when `ν` charges the set of the points `y` whose slice
  `(·, y) ⁻¹' s` is charged by `μ`.
* `MeasureTheory.Measure.map_prod_eq_of_ae_map_eq_symm`: for s-finite measures, the law of a
  function of a pair is determined by its laws when the second coordinate is fixed.
* `MeasureTheory.Measure.prod_compl_diagonal_eq_lintegral`: on a space with measurable diagonal,
  `μ.prod ν (diagonal α)ᶜ = ∫⁻ x, ν {x}ᶜ ∂μ`, the probability that two independent draws differ.
* `MeasureTheory.Measure.prod_self_compl_diagonal_ne_zero_iff`: two independent draws from a
  probability measure differ with positive probability exactly when it is not a point mass.
* `MeasureTheory.Measure.fst_real_singleton`, `MeasureTheory.Measure.snd_real_singleton`: the mass
  of a point under a marginal of a measure on `α × β` is the sum of the masses of the points above
  it, when the other factor is finite and these masses are finite.
* `MeasureTheory.Measure.absolutelyContinuous_fst_prod_snd`: on countable types with measurable
  singletons, an s-finite measure on `α × β` is absolutely continuous with respect to the product
  of its marginals.

## Implementation notes

The bounds by the sections of large measure are adapted from the proof for products in
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/UniformAbsolutelyContinuous.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The two lemmas on the diagonal are adapted from
`pi_ne_eq_lintegral` and `lintegral_compl_singleton_pos` in
`Ramdas2026Complete/Ram2026/Example3_11.lean` (commit `e49f1dd`) of the paper project
`RemyDegenne/Ramdas2026Complete`. `MeasureTheory.ae_map_apply_eq_zero` is adapted from the proof of
`ae_pi_map_randomDyadicMap_eq_zero` in
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/RandomDyadicMap.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which is for one random map of `ℝ`.
-/

public section

open Set
open scoped ENNReal MeasureTheory

/-- The integral `x ↦ ∫⁻ y in {y | x ∈ A y}, f y x ∂ν` is measurable, for an s-finite measure `ν`, a
jointly measurable function `f` and a jointly measurable relation `x ∈ A y`. -/
lemma MeasureTheory.measurable_setLIntegral_setOfPred {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {ν : Measure β} [SFinite ν] {A : β → Set α}
    (hA : MeasurableSet {p : β × α | p.2 ∈ A p.1}) {f : β → α → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun x ↦ ∫⁻ y in {y | x ∈ A y}, f y x ∂ν := by
  classical
  have hAx (x : α) : MeasurableSet {y | x ∈ A y} := measurable_prodMk_right hA
  have h (x : α) : ∫⁻ y in {y | x ∈ A y}, f y x ∂ν =
      ∫⁻ y, {p : α × β | p.1 ∈ A p.2}.indicator (fun p ↦ f p.2 p.1) (x, y) ∂ν := by
    rw [← lintegral_indicator (hAx x)]
    simp [indicator_apply]
  simp_rw [h]
  exact ((hf.comp measurable_swap).indicator (measurable_swap hA)).lintegral_prod_right'

/-- Let `F` be a jointly measurable random map, whose value at `ρ`-almost every point has a law
absolutely continuous with respect to `μ`. Then a `μ`-null set `B`, measurable or not, has mass `0`
for the image of `ρ` by almost every realization of `F`. -/
theorem MeasureTheory.ae_map_apply_eq_zero {Ω Z X : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace X] {P : Measure Ω} [SFinite P] {ρ : Measure Z} [SFinite ρ] {F : Ω → Z → X}
    (hF : Measurable (Function.uncurry F)) {μ : Measure X}
    (hac : ∀ᵐ z ∂ρ, P.map (fun ω ↦ F ω z) ≪ μ) {B : Set X} (hB : μ B = 0) :
    ∀ᵐ ω ∂P, ρ.map (F ω) B = 0 := by
  have hT := measurableSet_toMeasurable μ B
  have h : ∀ᵐ ω ∂P, ∀ᵐ z ∂ρ, F ω z ∈ (toMeasurable μ B)ᶜ := by
    rw [Measure.ae_ae_comm (hF hT.compl)]
    filter_upwards [hac] with z hz
    exact ae_of_ae_map hF.of_uncurry_right.aemeasurable
      (hz.ae_le (measure_eq_zero_iff_ae_notMem.1 ((measure_toMeasurable B).trans hB)))
  filter_upwards [h] with ω hω
  refine measure_mono_null (subset_toMeasurable μ B) ?_
  rw [Measure.map_apply hF.of_uncurry_left hT]
  exact measure_eq_zero_iff_ae_notMem.2 hω

/-- If `f` maps the product `μ.prod ν` to `ρ`, then `((z, x), y) ↦ (z, f (x, y))` maps
`(π.prod μ).prod ν` to `π.prod ρ`, for s-finite measures `π`, `μ` and `ν`. -/
theorem MeasureTheory.MeasurePreserving.id_prod_comp_prodAssoc {α β γ δ : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {mδ : MeasurableSpace δ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν]
    {f : α × β → γ} (hf : MeasurePreserving f (μ.prod ν) ρ) (π : Measure δ) [SFinite π] :
    MeasurePreserving (fun p : (δ × α) × β ↦ (p.1.1, f (p.1.2, p.2)))
      ((π.prod μ).prod ν) (π.prod ρ) :=
  ((MeasurePreserving.id π).prod hf).comp (measurePreserving_prodAssoc π μ ν)

namespace MeasureTheory.Measure

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- Under the image of `μ` by `a ↦ (a, b)`, the second coordinate is almost surely `b`. -/
lemma ae_map_prodMk_right_snd_eq [MeasurableSingletonClass β] (μ : Measure α) (b : β) :
    ∀ᵐ p ∂(μ.map fun a ↦ (a, b)), p.2 = b :=
  (ae_map_iff measurable_prodMk_right.aemeasurable
    (measurable_snd (measurableSet_singleton b))).2 (.of_forall fun _ ↦ rfl)

/-- Let `β` be countable and let `F` be a finite set of points of `β`. If a measure on `α × β` gives
mass `0` to `C ×ˢ {y}` for `y ∉ F`, and mass at most `b` for `y ∈ F ∩ D`, then it gives mass at most
`#F * b` to `C ×ˢ D`. The sets `C` and `D` need not be measurable. -/
lemma apply_prod_le_card_mul [Countable β] {ρ : Measure (α × β)} {C : Set α} {D : Set β}
    {F : Finset β} {b : ℝ≥0∞} (h0 : ∀ y ∉ F, ρ (C ×ˢ {y}) = 0)
    (h : ∀ y ∈ F, y ∈ D → ρ (C ×ˢ {y}) ≤ b) : ρ (C ×ˢ D) ≤ F.card * b := by
  calc ρ (C ×ˢ D)
  _ ≤ ∑' y, ρ (C ×ˢ ({y} ∩ D)) := by
    refine (measure_mono fun p hp ↦ ?_).trans (measure_iUnion_le _)
    exact mem_iUnion.2 ⟨p.2, hp.1, rfl, hp.2⟩
  _ = ∑ y ∈ F, ρ (C ×ˢ ({y} ∩ D)) :=
    tsum_eq_sum fun y hy ↦ measure_mono_null (prod_mono_right inter_subset_left) (h0 y hy)
  _ ≤ F.card * b := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul F _ _ fun y hy ↦ ?_
    by_cases hyD : y ∈ D
    · exact (measure_mono (prod_mono_right inter_subset_left)).trans (h y hy hyD)
    · simp [singleton_inter_eq_empty.2 hyD]

/-- If almost every section `{y | (x, y) ∈ s}` of a measurable set `s` has `ν`-measure at least
`c`, then `s` has product measure at least `c * μ univ`. -/
lemma le_prod_apply_of_ae_le {μ : Measure α} {ν : Measure β} [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) {c : ℝ≥0∞} (h : ∀ᵐ x ∂μ, c ≤ ν (Prod.mk x ⁻¹' s)) :
    c * μ univ ≤ μ.prod ν s := by
  rw [prod_apply hs, ← lintegral_const]
  exact lintegral_mono_ae h

/-- If almost every section `{x | (x, y) ∈ s}` of a measurable set `s` has `μ`-measure at least
`c`, then `s` has product measure at least `c * ν univ`. -/
lemma le_prod_apply_of_ae_le_symm {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set (α × β)} (hs : MeasurableSet s) {c : ℝ≥0∞}
    (h : ∀ᵐ y ∂ν, c ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)) : c * ν univ ≤ μ.prod ν s := by
  rw [prod_apply_symm hs, ← lintegral_const]
  exact lintegral_mono_ae h

/-- A measurable set `s` has product measure at most `ν univ` times the `μ`-measure of the points
`x` whose section `{y | (x, y) ∈ s}` has `ν`-measure at least `a`, plus `a * μ univ`. -/
lemma prod_apply_le_mul_measure_add {μ : Measure α} {ν : Measure β} [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) (a : ℝ≥0∞) :
    μ.prod ν s ≤ ν univ * μ {x | a ≤ ν (Prod.mk x ⁻¹' s)} + a * μ univ := by
  set A : Set α := {x | a ≤ ν (Prod.mk x ⁻¹' s)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_measure_prodMk_left hs)
  calc μ.prod ν s
  _ = ∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ := prod_apply hs
  _ ≤ ∫⁻ x, A.indicator (fun _ ↦ ν univ) x + a ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ A
    · simpa [hx] using le_add_right (measure_mono (subset_univ _))
    · simpa [hx] using (not_le.1 (notMem_ofPred_iff.1 hx)).le
  _ = ν univ * μ A + a * μ univ := by simp [lintegral_add_right, lintegral_indicator_const hA]

/-- A measurable set `s` has product measure at most `μ univ` times the `ν`-measure of the points
`y` whose section `{x | (x, y) ∈ s}` has `μ`-measure at least `a`, plus `a * ν univ`. -/
lemma prod_apply_le_mul_measure_add_symm {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set (α × β)} (hs : MeasurableSet s) (a : ℝ≥0∞) :
    μ.prod ν s ≤ μ univ * ν {y | a ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)} + a * ν univ := by
  rw [← prod_swap, map_apply measurable_swap hs]
  simpa only [preimage_preimage, Prod.swap_prod_mk] using
    prod_apply_le_mul_measure_add (μ := ν) (ν := μ) (measurable_swap hs) a

/-- For a measurable set `s`, let `m` be the `μ`-measure of the points `x` whose section
`{y | (x, y) ∈ s}` has `ν`-measure at least `t`. Then the `ν`-measure of the points `y` whose
section `{x | (x, y) ∈ s}` has `μ`-measure at least `a`, multiplied by `a - m`, is at most
`t * μ univ`. -/
lemma tsub_mul_measure_le_mul_measure_univ {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set (α × β)} (hs : MeasurableSet s) (a t : ℝ≥0∞) :
    (a - μ {x | t ≤ ν (Prod.mk x ⁻¹' s)}) * ν {y | a ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)}
      ≤ t * μ univ := by
  set A : Set α := {x | t ≤ ν (Prod.mk x ⁻¹' s)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_measure_prodMk_left hs)
  -- Remove from `s` the points whose first coordinate is in `A`.
  have hs' : MeasurableSet (s \ Prod.fst ⁻¹' A) := hs.diff (measurable_fst hA)
  calc (a - μ A) * ν {y | a ≤ μ ((fun x ↦ (x, y)) ⁻¹' s)}
  _ ≤ (a - μ A) * ν {y | a - μ A ≤ μ ((fun x ↦ (x, y)) ⁻¹' (s \ Prod.fst ⁻¹' A))} := by
    gcongr (a - μ A) * ν ?_
    intro y hy
    rw [mem_ofPred_eq] at hy ⊢
    calc a - μ A
    _ ≤ μ ((fun x ↦ (x, y)) ⁻¹' s) - μ A := tsub_le_tsub_right hy _
    _ ≤ μ ((fun x ↦ (x, y)) ⁻¹' s \ A) := le_measure_sdiff
  _ ≤ ∫⁻ y, μ ((fun x ↦ (x, y)) ⁻¹' (s \ Prod.fst ⁻¹' A)) ∂ν :=
    mul_meas_ge_le_lintegral (measurable_measure_prodMk_right hs') _
  _ = ∫⁻ x, ν (Prod.mk x ⁻¹' (s \ Prod.fst ⁻¹' A)) ∂μ := by
    rw [← prod_apply_symm hs', prod_apply hs']
  _ ≤ ∫⁻ _, t ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp [preimage_sdiff, preimage_preimage, hx]
    · exact (measure_mono (preimage_mono sdiff_subset)).trans (not_le.1 (notMem_ofPred_iff.1 hx)).le
  _ = t * μ univ := lintegral_const t

/-- A product measure charges a measurable set `s` exactly when `ν` charges the set of points `y`
whose slice `(·, y) ⁻¹' s` is charged by `μ`. Mathlib's `MeasureTheory.Measure.measure_prod_null` is
the statement for the slices `Prod.mk x ⁻¹' s`. -/
lemma prod_apply_ne_zero_iff_symm {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set (α × β)} (hs : MeasurableSet s) :
    μ.prod ν s ≠ 0 ↔ ν (Function.support fun y ↦ μ ((fun x ↦ (x, y)) ⁻¹' s)) ≠ 0 := by
  rw [← pos_iff_ne_zero, ← pos_iff_ne_zero, prod_apply_symm hs,
    lintegral_pos_iff_support (measurable_measure_prodMk_right hs)]

/-- Let `f` be a measurable function of a pair of law `μ.prod ν` and `g` one of a pair of law
`μ'.prod ν`, for s-finite measures. If for `ν`-almost every value of the second coordinate, `f` and
`g` have the same law as functions of the first coordinate, then they have the same law. -/
lemma map_prod_eq_of_ae_map_eq_symm {α' γ : Type*} {mα' : MeasurableSpace α'}
    {mγ : MeasurableSpace γ} {μ : Measure α} {μ' : Measure α'} {ν : Measure β} [SFinite μ]
    [SFinite μ'] [SFinite ν] {f : α × β → γ} {g : α' × β → γ} (hf : Measurable f)
    (hg : Measurable g)
    (h : ∀ᵐ b ∂ν, μ.map (fun a ↦ f (a, b)) = μ'.map fun a ↦ g (a, b)) :
    (μ.prod ν).map f = (μ'.prod ν).map g := by
  ext s hs
  rw [map_apply hf hs, map_apply hg hs, prod_apply_symm (hf hs), prod_apply_symm (hg hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with b hb
  have hbs := congr($hb s)
  rwa [map_apply (by fun_prop) hs, map_apply (by fun_prop) hs] at hbs

/-- On a space with measurable diagonal, the product measure of the complement of the diagonal is
`∫⁻ x, ν {x}ᶜ ∂μ`: for probability measures, the probability that independent draws from `μ` and
`ν` differ. -/
lemma prod_compl_diagonal_eq_lintegral [MeasurableEq α] (μ ν : Measure α) [SFinite ν] :
    μ.prod ν (diagonal α)ᶜ = ∫⁻ x, ν {x}ᶜ ∂μ := by
  rw [prod_apply measurableSet_diagonal.compl]
  refine lintegral_congr fun x ↦ congrArg ν ?_
  ext y
  simp [eq_comm]

/-- On a space with measurable diagonal, two independent draws from a probability measure `μ`
differ with positive probability exactly when `μ` is not a point mass. -/
lemma prod_self_compl_diagonal_ne_zero_iff [MeasurableEq α] {μ : Measure α}
    [IsProbabilityMeasure μ] : μ.prod μ (diagonal α)ᶜ ≠ 0 ↔ ∀ x, μ ≠ dirac x := by
  refine ⟨fun h x hx ↦ h ?_, fun h h0 ↦ ?_⟩
  · rw [hx, dirac_prod_dirac, dirac_apply' _ measurableSet_diagonal.compl]
    simp
  -- a point `x` with `μ {x}ᶜ = 0`, so that `μ` is the point mass at `x`
  obtain ⟨x, hx⟩ := ((measure_prod_null measurableSet_diagonal.compl).1 h0).exists
  have hx' : μ {x}ᶜ = 0 := by
    convert hx using 2
    ext y
    simp [eq_comm]
  refine h x ?_
  rw [← restrict_eq_self_of_ae_mem (μ := μ) (s := {x}) (mem_ae_iff.2 hx'), restrict_singleton,
    (prob_compl_eq_zero_iff (measurableSet_singleton x)).1 hx', one_smul]

section Marginals

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β] {ρ : Measure (α × β)}

/-- The real mass of a point under the first marginal of a measure on `α × β`, with `β` finite, is
the sum of the real masses of the points of its row: Tau Ceti's
`MeasureTheory.Measure.map_fst_real_singleton` for `Measure.fst`. -/
theorem fst_real_singleton [Fintype β] (a : α) (h : ∀ b, ρ {(a, b)} ≠ ∞ := by finiteness) :
    ρ.fst.real {a} = ∑ b, ρ.real {(a, b)} := by
  rw [fst, map_fst_real_singleton a h]

/-- The real mass of a point under the second marginal of a measure on `α × β`, with `α` finite, is
the sum of the real masses of the points of its column: Tau Ceti's
`MeasureTheory.Measure.map_snd_real_singleton` for `Measure.snd`. -/
theorem snd_real_singleton [Fintype α] (b : β) (h : ∀ a, ρ {(a, b)} ≠ ∞ := by finiteness) :
    ρ.snd.real {b} = ∑ a, ρ.real {(a, b)} := by
  rw [snd, map_snd_real_singleton b h]

/-- On countable types with measurable singletons, an s-finite measure on `α × β` is absolutely
continuous with respect to the product of its marginals. -/
theorem absolutelyContinuous_fst_prod_snd [Countable α] [Countable β] [SFinite ρ] :
    ρ ≪ ρ.fst.prod ρ.snd := by
  refine absolutelyContinuous_iff_forall_singleton.2 fun p hp ↦ ?_
  have h : ρ.fst {p.1} * ρ.snd {p.2} = 0 := by rwa [← prod_prod, singleton_prod_singleton]
  rcases mul_eq_zero.1 h with h | h
  · rw [fst_apply (measurableSet_singleton _)] at h
    exact measure_mono_null (by simp) h
  · rw [snd_apply (measurableSet_singleton _)] at h
    exact measure_mono_null (by simp) h

end Marginals

end MeasureTheory.Measure
