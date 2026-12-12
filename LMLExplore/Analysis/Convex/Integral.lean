/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import LMLExplore.Analysis.Convex.Face
import LMLExplore.Analysis.Convex.Intrinsic
import LMLExplore.MeasureTheory.Measure.Weighted
import TauCeti.Analysis.Convex.Extreme
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean of a function with values in a convex set, and Jensen's inequality for nonnegative
concave functions, strictly convex or concave functions on `ℝ≥0∞`, the square root and the
exponential

Mathlib's `Convex.integral_mem` places the mean of a function in a *closed* convex set containing
its values. In finite dimension closedness is not needed, so the means of a vector statistic are
exactly the points of the convex hull of its range. This fails in infinite dimension: for the
weights `2 ^ (-n)`, `n ≥ 1`, the mean of an orthonormal sequence of a Hilbert space is not a finite
convex combination of its terms.

## Main statements

* `Convex.integral_mem_of_finiteDimensional`, `Convex.average_mem_of_finiteDimensional`,
  `Convex.set_average_mem_of_finiteDimensional`: in finite dimension, the mean of an integrable
  function with values almost everywhere in a convex set, closed or not, lies in this set.
* `Convex.ae_mem_of_integral_mem_of_isExtreme`: in finite dimension, if the mean of an integrable
  function with values almost surely in a convex set `s` lies in an extreme subset `F` of `s`, then
  the function has its values almost surely in `F`.
* `MeasureTheory.mem_convexHull_range_iff`: the convex hull of the range of a strongly measurable
  function `f` with values in a finite-dimensional space is the set of the means of `f` under the
  probability measures for which it is integrable [Cle26b, Lemma 7].
* `ConcaveOn.lintegral_ofReal_le_ofReal_map_integral`: Jensen's inequality
  `∫⁻ g (f x) ∂μ ≤ g (∫ f ∂μ)` for `g` concave, continuous and nonnegative, with no integrability
  assumption on `g ∘ f`.
* `StrictConvexOn.lintegral_comp_mul_add_mul_lt`,
  `StrictConcaveOn.lt_lintegral_comp_mul_add_mul`: the strict Jensen inequalities
  `∫⁻ φ (a f + b g) < a ∫⁻ φ ∘ f + b ∫⁻ φ ∘ g` for `φ : ℝ≥0∞ → ℝ≥0∞` measurable and strictly convex,
  and its reverse for `φ` strictly concave, for functions `f` and `g` with values in the domain of
  strictness that are not almost everywhere equal, with `∫⁻ φ ∘ f` and `∫⁻ φ ∘ g` finite, and
  weights `a, b > 0` in `ℝ≥0` of sum `1`.
* `MeasureTheory.integral_mem_Icc_of_ae_mem_Icc`: the mean of a function with values in `[l, u]`
  almost everywhere under a probability measure lies in `[l, u]`, by `Convex.integral_mem`.
* `MeasureTheory.integral_id_mem_Icc_of_ae_mem_Icc`: the mean of a probability measure on `ℝ`
  concentrated on `[l, u]` lies in `[l, u]`.
* `MeasureTheory.integral_sqrt_le_sqrt_measureReal_mul_integral`: Jensen's inequality for the
  square root, `∫ √g ∂μ ≤ √(μ(univ) ∫ g ∂μ)` for a finite measure `μ` and an integrable `g ≥ 0`,
  by `ConcaveOn.le_map_average`.
* `MeasureTheory.ofReal_measureReal_mul_exp_average_le_lintegral`: Jensen's inequality for the
  exponential, `μ(univ) exp (⨍ f ∂μ) ≤ ∫⁻ exp f ∂μ` for a finite measure `μ` and an integrable
  `f`, with no integrability assumption on `exp f`, by `exp t ≥ exp a (1 + t - a)`.

## Implementation notes

The results on means in finite dimension are adapted from
`Clerico2025Optimality/ForLMLExplore/Analysis/Convex/MeanHull.lean` in
`RemyDegenne/Clerico2025Optimality` at commit `f7d0286826ba7fa71e003c4fc23028230e5e2140`. The
proof of `Convex.integral_mem_of_finiteDimensional` is a strong induction on the dimension of the
convex set: if the mean were outside it, a functional properly separating the two would be almost
surely constant on the values of the function, which would lie in a convex set of smaller dimension.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

/-- **Jensen's inequality for a concave function that is a.e. nonnegative**, in the form of a lower
integral: for a probability measure `μ`, an integrable `f` with values in a closed set `s` almost
everywhere, and `g` concave and continuous on `s` with `g ∘ f` a.e.-measurable and a.e.
nonnegative, `∫⁻ g (f x) ∂μ ≤ g (∫ f ∂μ)`. The function `g ∘ f` is not assumed integrable: this
is a consequence. -/
theorem ConcaveOn.lintegral_ofReal_le_ofReal_map_integral {α E : Type*} {mα : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set E} {g : E → ℝ} {f : α → E} (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousOn g s) (hsc : IsClosed s) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g (f x)) (hgm : AEMeasurable (fun x ↦ g (f x)) μ) :
    ∫⁻ x, ENNReal.ofReal (g (f x)) ∂μ ≤ ENNReal.ofReal (g (∫ x, f x ∂μ)) := by
  -- Jensen's inequality for the truncation `min g n`, which is bounded, hence integrable
  have htrunc (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (min (g (f x)) n) ∂μ ≤ ENNReal.ofReal (g (∫ x, f x ∂μ)) := by
    have hint : Integrable (fun x ↦ min (g (f x)) n) μ :=
      Integrable.of_mem_Icc 0 n (hgm.min aemeasurable_const) <| hg0.mono fun x hx ↦
        ⟨le_min hx n.cast_nonneg, min_le_right _ _⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (hg0.mono fun x hx ↦ le_min hx n.cast_nonneg)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (min_le_left _ (n : ℝ)))
    exact (hg.inf (concaveOn_const (n : ℝ) hg.1)).le_map_integral
      (hgc.inf continuousOn_const) hsc hfs hfi hint
  -- the truncations increase to `g ∘ f`
  have hsup (x : α) : ENNReal.ofReal (g (f x)) = ⨆ n : ℕ, ENNReal.ofReal (min (g (f x)) n) := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (g (f x))
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  simp_rw [hsup]
  rw [lintegral_iSup' (fun n ↦ (hgm.min aemeasurable_const).ennreal_ofReal)
    (Filter.Eventually.of_forall fun x m n hmn ↦ by dsimp only; gcongr)]
  exact iSup_le htrunc

/-- **Strict Jensen's inequality for two functions**, in the form of lower integrals: for `φ`
measurable and strictly convex on `s ⊆ ℝ≥0∞`, functions `f` and `g` with values in `s` almost
everywhere that are not almost everywhere equal, with `∫⁻ φ ∘ f` and `∫⁻ φ ∘ g` finite, and weights
`a, b > 0` with `a + b = 1`, `∫⁻ φ (a f + b g) < a ∫⁻ φ ∘ f + b ∫⁻ φ ∘ g`. -/
theorem StrictConvexOn.lintegral_comp_mul_add_mul_lt {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {s : Set ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : StrictConvexOn ℝ≥0 s φ)
    (hφm : Measurable φ) {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hgs : ∀ᵐ x ∂μ, g x ∈ s) (hfg : ¬f =ᵐ[μ] g) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hf_top : ∫⁻ x, φ (f x) ∂μ ≠ ∞)
    (hg_top : ∫⁻ x, φ (g x) ∂μ ≠ ∞) :
    ∫⁻ x, φ (a * f x + b * g x) ∂μ < a * ∫⁻ x, φ (f x) ∂μ + b * ∫⁻ x, φ (g x) ∂μ := by
  have h_mean : ∫⁻ x, a * φ (f x) + b * φ (g x) ∂μ
      = a * ∫⁻ x, φ (f x) ∂μ + b * ∫⁻ x, φ (g x) ∂μ := by
    rw [lintegral_add_left' (by fun_prop),
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have h_le : (fun x ↦ φ (a * f x + b * g x)) ≤ᵐ[μ] fun x ↦ a * φ (f x) + b * φ (g x) := by
    filter_upwards [hfs, hgs] with x hfx hgx
    simpa only [ENNReal.smul_def, smul_eq_mul] using hφ.convexOn.2 hfx hgx ha.le hb.le hab
  have h_freq : ∃ᵐ x ∂μ, φ (a * f x + b * g x) ≠ a * φ (f x) + b * φ (g x) := by
    refine ((Filter.not_eventually.1 hfg).and_eventually (hfs.and hgs)).mono ?_
    rintro x ⟨hx, hfx, hgx⟩
    refine ne_of_lt ?_
    simpa only [ENNReal.smul_def, smul_eq_mul] using hφ.2 hfx hgx hx ha hb hab
  have h_top : ∫⁻ x, a * φ (f x) + b * φ (g x) ∂μ ≠ ∞ := by
    rw [h_mean]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hf_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hg_top⟩
  rw [← h_mean]
  exact lintegral_strict_mono_of_ae_le_of_frequently_ae_lt (by fun_prop)
    (ne_top_of_le_ne_top h_top (lintegral_mono_ae h_le)) h_le h_freq

/-- **Strict Jensen's inequality for two functions and a concave function**, in the form of lower
integrals: for `φ` measurable and strictly concave on `s ⊆ ℝ≥0∞`, functions `f` and `g` with
values in `s` almost everywhere that are not almost everywhere equal, with `∫⁻ φ ∘ f` and
`∫⁻ φ ∘ g` finite, and weights `a, b > 0` with `a + b = 1`,
`a ∫⁻ φ ∘ f + b ∫⁻ φ ∘ g < ∫⁻ φ (a f + b g)`. -/
theorem StrictConcaveOn.lt_lintegral_comp_mul_add_mul {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {s : Set ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : StrictConcaveOn ℝ≥0 s φ)
    (hφm : Measurable φ) {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hgs : ∀ᵐ x ∂μ, g x ∈ s) (hfg : ¬f =ᵐ[μ] g) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hf_top : ∫⁻ x, φ (f x) ∂μ ≠ ∞)
    (hg_top : ∫⁻ x, φ (g x) ∂μ ≠ ∞) :
    a * ∫⁻ x, φ (f x) ∂μ + b * ∫⁻ x, φ (g x) ∂μ < ∫⁻ x, φ (a * f x + b * g x) ∂μ := by
  have h_mean : ∫⁻ x, a * φ (f x) + b * φ (g x) ∂μ
      = a * ∫⁻ x, φ (f x) ∂μ + b * ∫⁻ x, φ (g x) ∂μ := by
    rw [lintegral_add_left' (by fun_prop),
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have h_le : (fun x ↦ a * φ (f x) + b * φ (g x)) ≤ᵐ[μ] fun x ↦ φ (a * f x + b * g x) := by
    filter_upwards [hfs, hgs] with x hfx hgx
    simpa only [ENNReal.smul_def, smul_eq_mul] using hφ.concaveOn.2 hfx hgx ha.le hb.le hab
  have h_freq : ∃ᵐ x ∂μ, a * φ (f x) + b * φ (g x) ≠ φ (a * f x + b * g x) := by
    refine ((Filter.not_eventually.1 hfg).and_eventually (hfs.and hgs)).mono ?_
    rintro x ⟨hx, hfx, hgx⟩
    refine ne_of_lt ?_
    simpa only [ENNReal.smul_def, smul_eq_mul] using hφ.2 hfx hgx hx ha hb hab
  rw [← h_mean]
  refine lintegral_strict_mono_of_ae_le_of_frequently_ae_lt (by fun_prop) ?_ h_le h_freq
  rw [h_mean]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hf_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top hg_top⟩

section FiniteDimensional

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} {f : α → E}

/-- In a finite-dimensional space, the mean of an integrable function with values almost surely in a
convex set `s`, under a probability measure, lies in `s`. The set `s` need not be closed, as it is
in `Convex.integral_mem`. -/
theorem Convex.integral_mem_of_finiteDimensional [IsProbabilityMeasure μ] (hs : Convex ℝ s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) : ∫ x, f x ∂μ ∈ s := by
  induction hn : Module.finrank ℝ (vectorSpan ℝ s) using Nat.strong_induction_on
    generalizing s with
  | _ n ih =>
  by_contra hm
  -- Step 1: a functional `L` properly separates the mean from `s`.
  obtain ⟨x₀, hx₀⟩ := hfs.exists
  obtain ⟨L, hL, y, hy, hLy⟩ := (hs.notMem_intrinsicInterior_iff ⟨_, hx₀⟩).1
    fun h ↦ hm (intrinsicInterior_subset h)
  -- Step 2: `L ∘ f` is almost surely equal to its mean `L (∫ f ∂μ)`.
  have hLf : ∀ᵐ x ∂μ, L (f x) = L (∫ x, f x ∂μ) := by
    refine (integral_eq_iff_of_ae_le (L.integrable_comp hfi) (integrable_const _)
      (hfs.mono fun x hx ↦ hL _ hx)).1 ?_
    rw [L.integral_comp_comm hfi, integral_const, probReal_univ, one_smul]
  -- Step 3: `f` has its values almost surely in a convex subset of smaller dimension.
  have hlt : vectorSpan ℝ (s ∩ {z | L z = L (∫ x, f x ∂μ)}) < vectorSpan ℝ s := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ Set.inter_subset_left) fun h ↦ ?_
    obtain ⟨x₁, hx₁, hLx₁⟩ := (hfs.and hLf).exists
    have hle : vectorSpan ℝ (s ∩ {z | L z = L (∫ x, f x ∂μ)}) ≤ LinearMap.ker (L : E →ₗ[ℝ] ℝ) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ⟨-, ha⟩, b, ⟨-, hb⟩, rfl⟩
      rw [Set.mem_ofPred_eq] at ha hb
      simp [ha, hb]
    have := hle (h ▸ vsub_mem_vectorSpan ℝ hy hx₁)
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, ContinuousLinearMap.coe_coe, hLx₁] at this
    linarith
  exact hm (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt)
    (hs.inter (convex_hyperplane L.isLinear _)) (hfs.and hLf) rfl).1

/-- In a finite-dimensional space, the average of an integrable function with values almost
everywhere in a convex set `s`, closed or not, under a nonzero finite measure, lies in `s`. -/
theorem Convex.average_mem_of_finiteDimensional [IsFiniteMeasure μ] [NeZero μ] (hs : Convex ℝ s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) : ⨍ x, f x ∂μ ∈ s :=
  hs.integral_mem_of_finiteDimensional (Measure.smul_absolutelyContinuous.ae_le hfs) hfi.to_average

/-- In a finite-dimensional space, the average over a set `t` of positive finite measure of a
function integrable on `t`, with values almost everywhere on `t` in a convex set `s`, closed or not,
lies in `s`. -/
theorem Convex.set_average_mem_of_finiteDimensional {t : Set α} (hs : Convex ℝ s) (h0 : μ t ≠ 0)
    (ht : μ t ≠ ∞) (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s) (hfi : IntegrableOn f t μ) :
    ⨍ x in t, f x ∂μ ∈ s :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hs.average_mem_of_finiteDimensional hfs hfi

/-- In a finite-dimensional space, let `f` be an integrable function with values almost surely in a
convex set `s`, under a probability measure. If the mean of `f` lies in an extreme subset `F` of
`s`, then `f` has its values almost surely in `F`. No measurability of `F` is assumed. -/
theorem Convex.ae_mem_of_integral_mem_of_isExtreme [IsProbabilityMeasure μ] (hs : Convex ℝ s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) {F : Set E} (hF : IsExtreme ℝ s F)
    (hm : ∫ x, f x ∂μ ∈ F) : ∀ᵐ x ∂μ, f x ∈ F := by
  -- Step 1: it is enough to prove that `f - ∫ f` is almost surely a face direction of the mean.
  have hms := hF.subset hm
  obtain ⟨⟨hG, hmG⟩, hleast⟩ := hs.isLeast_setOf_sub_mem_faceDirection hms
  suffices h : ∀ᵐ x ∂μ, f x - ∫ x, f x ∂μ ∈ hs.faceDirection hms by
    filter_upwards [hfs, h] with x hx hx' using hleast ⟨hF, hm⟩ ⟨hx, hx'⟩
  borelize E
  set t := {x | f x - ∫ x, f x ∂μ ∈ hs.faceDirection hms}
  have ht : NullMeasurableSet t μ :=
    (hfi.aemeasurable.sub_const _).nullMeasurableSet_preimage
      (Submodule.isClosed_of_finiteDimensional _).measurableSet
  by_contra h
  have htc : μ tᶜ ≠ 0 := by rwa [ae_iff] at h
  set G := {y ∈ s | y - ∫ x, f x ∂μ ∈ hs.faceDirection hms}
  have hmc : ⨍ x in tᶜ, f x ∂μ ∈ convexHull ℝ (s \ G) := by
    refine (convex_convexHull ℝ _).set_average_mem_of_finiteDimensional htc (measure_ne_top μ _) ?_
      hfi.integrableOn
    rw [ae_restrict_iff'₀ ht.compl]
    filter_upwards [hfs] with x hx hxt using subset_convexHull ℝ _ ⟨hx, fun h ↦ hxt h.2⟩
  have hmcG : ⨍ x in tᶜ, f x ∂μ ∈ G := by
    by_cases ht0 : μ t = 0
    · rwa [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 ht0),
        average_eq_integral]
    · refine hG.right_mem_of_mem_openSegment (x := ⨍ x in t, f x ∂μ)
        (hs.set_average_mem_of_finiteDimensional ht0 (measure_ne_top μ _) (ae_restrict_of_ae hfs)
          hfi.integrableOn) (hs.convexHull_subset_iff.2 Set.sdiff_subset hmc) hmG ?_
      rw [← average_eq_integral μ f]
      exact average_mem_openSegment_compl_self ht ht0 htc hfi
  simpa using hG.convexHull_inter_subset (hs.convexHull_subset_iff.2 Set.sdiff_subset) ⟨hmc, hmcG⟩

/-- **The means of a vector statistic fill the convex hull of its range** [Cle26b, Lemma 7]: for a
strongly measurable function `f` with values in a finite-dimensional space, a point lies in the
convex hull of the range of `f` exactly when it is the mean of `f` under a probability measure for
which `f` is integrable. -/
theorem MeasureTheory.mem_convexHull_range_iff (hf : StronglyMeasurable f) {y : E} :
    y ∈ convexHull ℝ (Set.range f) ↔
      ∃ μ : Measure α, IsProbabilityMeasure μ ∧ Integrable f μ ∧ ∫ x, f x ∂μ = y := by
  constructor
  · rw [mem_convexHull_iff_exists_fintype]
    rintro ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩
    choose x hx using hz
    refine ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i),
      LMLExplore.isProbabilityMeasure_sum_smul_dirac hw₀ hw₁ x,
      integrable_finsetSum_measure.2 fun i _ ↦
        (integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top, ?_⟩
    simp [LMLExplore.integral_sum_smul_dirac hw₀ hf, hx]
  · rintro ⟨μ, _, hfi, rfl⟩
    exact (convex_convexHull ℝ _).integral_mem_of_finiteDimensional
      (ae_of_all _ fun x ↦ subset_convexHull ℝ _ (Set.mem_range_self x)) hfi

end FiniteDimensional

namespace MeasureTheory

/-- The mean of a real function with values in `[l, u]` almost everywhere under a probability
measure lies in `[l, u]`. -/
theorem integral_mem_Icc_of_ae_mem_Icc {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {l u : ℝ} (hf : AEMeasurable f μ)
    (h : ∀ᵐ x ∂μ, f x ∈ Set.Icc l u) : ∫ x, f x ∂μ ∈ Set.Icc l u :=
  (convex_Icc l u).integral_mem isClosed_Icc h (Integrable.of_mem_Icc l u hf h)

/-- The mean of a probability measure on `ℝ` concentrated on `[l, u]` lies in `[l, u]`. -/
theorem integral_id_mem_Icc_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {l u : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Set.Icc l u) : ∫ x, id x ∂μ ∈ Set.Icc l u :=
  integral_mem_Icc_of_ae_mem_Icc aemeasurable_id h

/-- **Jensen's inequality for the square root**: for a finite measure `μ` and an integrable
function `g ≥ 0`, `∫ √g ∂μ ≤ √(μ(univ) ∫ g ∂μ)`. For a probability measure, this is
`∫ √g ∂μ ≤ √(∫ g ∂μ)`. -/
theorem integral_sqrt_le_sqrt_measureReal_mul_integral {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ) :
    ∫ x, √(g x) ∂μ ≤ √(μ.real Set.univ * ∫ x, g x ∂μ) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hm : 0 < μ.real Set.univ := measureReal_univ_pos
  -- `√g ≤ g + 1` makes `√g` integrable.
  have hsqrt : Integrable (fun x ↦ √(g x)) μ := by
    refine (hgi.add (integrable_const 1)).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hgi.aestronglyMeasurable) ?_
    filter_upwards [hg] with x (hx : 0 ≤ g x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h := Real.strictConcaveOn_sqrt.concaveOn.le_map_average Real.continuous_sqrt.continuousOn
    isClosed_Ici hg hgi hsqrt
  simp only [average_eq, smul_eq_mul] at h
  calc ∫ x, √(g x) ∂μ = μ.real Set.univ * ((μ.real Set.univ)⁻¹ * ∫ x, √(g x) ∂μ) := by
        field_simp
    _ ≤ μ.real Set.univ * √((μ.real Set.univ)⁻¹ * ∫ x, g x ∂μ) := by gcongr
    _ = √(μ.real Set.univ * ∫ x, g x ∂μ) := by
        rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
        congr 1
        field_simp

/-- **Jensen's inequality for the exponential**, in the form of a lower integral: for a finite
measure `μ` and an integrable function `f`, `μ(univ) exp (⨍ f ∂μ) ≤ ∫⁻ exp f ∂μ`. The function
`exp f` need not be integrable. The proof integrates `exp a (1 + (f - a)) ≤ exp f` for the mean
`a` of `f`. -/
theorem ofReal_measureReal_mul_exp_average_le_lintegral {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (μ.real Set.univ * Real.exp (⨍ x, f x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hc : 0 < μ.real Set.univ := measureReal_univ_pos
  set a := ⨍ x, f x ∂μ
  have ha : ∫ x, f x ∂μ = μ.real Set.univ * a := by
    simp only [a, average_eq, smul_eq_mul]
    field_simp
  calc ENNReal.ofReal (μ.real Set.univ * Real.exp a)
  _ = ENNReal.ofReal (∫ x, Real.exp a * (1 + (f x - a)) ∂μ) := by
    have h : ∫ x, (1 + (f x - a)) ∂μ = μ.real Set.univ := by
      have h' : ∫ x, (1 + (f x - a)) ∂μ = ∫ _, (1 - a) ∂μ + ∫ x, f x ∂μ := by
        rw [← integral_add (integrable_const _) hf]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [h', integral_const, ha, smul_eq_mul]
      ring
    rw [integral_const_mul, h, mul_comm]
  _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp a * (1 + (f x - a))) ∂μ :=
    TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
  _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := lintegral_mono fun x ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp a * (1 + (f x - a)) ≤ Real.exp a * Real.exp (f x - a) := by
          gcongr
          linarith [Real.add_one_le_exp (f x - a)]
    _ = Real.exp (f x) := by rw [← Real.exp_add, add_sub_cancel]

end MeasureTheory
