/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Normed.Lp.Measurable
public import LMLExplore.Probability.Moments.SubGaussian.Bounded
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LMLExplore.MeasureTheory.Measure.Real

/-!
# Hoeffding's inequality uniformly over a class of functions with a finite cover

Let `Y i` be independent random variables in a measurable space `β`, with a common law `ν` for the
indices `i` of a finite set `s`, and let `𝒱` be a class of real functions on `β`. Hoeffding's
inequality bounds the deviation of the empirical mean `(∑ i ∈ s, V (Y i)) / #s` of one function
`V` from its mean `∫ V dν`; a union bound extends it to finitely many functions at once. When
`𝒱` is infinite but has a finite `ε`-cover in the sup norm, a finite set `N` of functions such
that every `V ∈ 𝒱` is within `ε` of some `W ∈ N` at every point, the deviations of the functions
of `𝒱` are within `2 ε` of those of the functions of `N`. For `N` with values in `[l, u]`, with
probability at least `1 - δ`, every `V ∈ 𝒱` satisfies

`|(∑ i ∈ s, V (Y i)) / #s - ∫ V dν| ≤ (u - l) √(log (2 #N / δ) / (2 #s)) + 2 ε`.

The cover is stated pointwise, with an arbitrary finite set of functions, so that it applies on
every measurable space. With Mathlib's covering numbers (`Metric.coveringNumber`), the bound holds
for a class of bounded measurable functions (`LMLExplore.boundedMeasurable β`, with the sup norm)
with values in `[l, u]` `ν`-almost everywhere and with `ε`-covering number at most `K`, with `K` in
place of `#N`. Classes of functions with finitely many parameters, such as the value functions of
linear function approximation, have covers of this kind: by Tau Ceti's volumetric bound
(`TauCeti.coveringNumber_le_of_subset_closedBall`), the parameters in a ball have small covers, and
a Lipschitz parametrization carries them to covers of the class (`Metric.IsCover.image_lipschitz`).

## Main statements

Both statements are in the namespace `ProbabilityTheory`.

* `iIndepFun.one_sub_le_measureReal_forall_abs_sum_div_sub_integral_le`:
  the uniform Hoeffding bound over a class with a finite `ε`-cover in the sup norm.
* `iIndepFun.one_sub_le_measureReal_forall_abs_sum_div_sub_integral_le_of_coveringNumber_le`:
  the same bound for a class of bounded measurable functions with `ε`-covering number at most
  `K`.

## References

* [R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018], §4.2 for
  covering numbers and nets
-/

public section

open MeasureTheory Finset
open Real (log)
open scoped ENNReal NNReal lp

namespace ProbabilityTheory.iIndepFun

variable {Ω ι β : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {mβ : MeasurableSpace β}
  {ν : Measure β} {Y : ι → Ω → β} {s : Finset ι} {l u δ : ℝ}

/-- **Uniform Hoeffding bound over a class with a finite cover.** Let the `Y i` be independent,
with law `ν` for `i ∈ s`, let `s` be nonempty and `δ > 0`. Let `𝒱` be a class of a.e.-measurable
real functions on `β`, and `N` a finite set of measurable functions with values in `[l, u]`
`ν`-almost everywhere, such that every `V ∈ 𝒱` is within `ε` of some `W ∈ N` at every point. Then
with probability at least `1 - δ`, every `V ∈ 𝒱` has an empirical mean
`(∑ i ∈ s, V (Y i)) / #s` within `(u - l) √(log (2 #N / δ) / (2 #s)) + 2 ε` of its mean
`∫ V dν`. -/
theorem one_sub_le_measureReal_forall_abs_sum_div_sub_integral_le (h_indep : iIndepFun Y μ)
    (hY : ∀ i ∈ s, HasLaw (Y i) ν μ) {𝒱 : Set (β → ℝ)} (h𝒱 : ∀ V ∈ 𝒱, AEMeasurable V ν)
    {N : Finset (β → ℝ)} (hNm : ∀ W ∈ N, Measurable W)
    (hNb : ∀ W ∈ N, ∀ᵐ y ∂ν, W y ∈ Set.Icc l u) {ε : ℝ}
    (hN : ∀ V ∈ 𝒱, ∃ W ∈ N, ∀ y, |V y - W y| ≤ ε) (hs : s.Nonempty) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ V ∈ 𝒱, |(∑ i ∈ s, V (Y i ω)) / #s - ∫ y, V y ∂ν| ≤
      (u - l) * √(log (2 * #N / δ) / (2 * #s)) + 2 * ε} := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨j, hj⟩ := id hs
  have : IsProbabilityMeasure ν := (hY j hj).isProbabilityMeasure_iff.1 ‹_›
  have hn : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  set r := (u - l) * √(log (2 * #N / δ) / (2 * #s))
  -- the bad event of a function of the cover, of probability at most `δ / #N` by Hoeffding's
  -- inequality
  set bad : N → Set Ω := fun W ↦
    {ω | r < |(∑ i ∈ s, (((W : β → ℝ) ∘ Y i) ω - μ[(W : β → ℝ) ∘ Y i])) / #s|}
  have h_bad (W : N) : μ.real (bad W) ≤ δ / Fintype.card N := by
    rw [Fintype.card_coe]
    have hNpos : (0 : ℝ) < #N := by exact_mod_cast card_pos.2 ⟨(W : β → ℝ), W.property⟩
    have h := (h_indep.comp (fun _ ↦ (W : β → ℝ)) fun _ ↦ hNm W W.property)
      |>.measureReal_lt_abs_sum_sub_integral_div_le (s := s)
        (fun i hi ↦ (hNm W W.property).comp_aemeasurable (hY i hi).aemeasurable)
        (fun i hi ↦ ae_of_ae_map (hY i hi).aemeasurable ((hY i hi).map_eq ▸ hNb W W.property))
        hs (div_pos hδ hNpos)
    rwa [div_div_eq_mul_div] at h
  refine (LMLExplore.one_sub_le_measureReal_compl_iUnion hδ.le h_bad).trans (measureReal_mono ?_)
  -- outside the bad events, compare each `V ∈ 𝒱` with a function `W` of the cover within `ε`
  intro ω hω V hV
  obtain ⟨W, hWN, hVW⟩ := hN V hV
  have hW_mean (i : ι) (hi : i ∈ s) : μ[W ∘ Y i] = ∫ y, W y ∂ν :=
    (hY i hi).integral_comp (hNm W hWN).aestronglyMeasurable
  -- the empirical means of `V` and `W` differ by at most `ε`
  have h_emp : |(∑ i ∈ s, V (Y i ω)) / #s - (∑ i ∈ s, W (Y i ω)) / #s| ≤ ε := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc |∑ i ∈ s, (V (Y i ω) - W (Y i ω))| ≤ ∑ i ∈ s, |V (Y i ω) - W (Y i ω)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ s, ε := sum_le_sum fun i _ ↦ hVW (Y i ω)
      _ = ε * #s := by rw [sum_const, nsmul_eq_mul, mul_comm]
  -- the empirical mean of `W` is within `r` of its mean, outside the bad event of `W`
  have h_dev : |(∑ i ∈ s, W (Y i ω)) / #s - ∫ y, W y ∂ν| ≤ r := by
    have hω' : ω ∉ bad ⟨W, hWN⟩ := by
      simpa using fun h ↦ hω (Set.mem_iUnion.2 ⟨⟨W, hWN⟩, h⟩)
    rw [Set.mem_ofPred_eq, not_lt, sum_congr rfl fun i hi ↦ by rw [hW_mean i hi]] at hω'
    convert hω' using 2
    simp only [Function.comp_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  -- the means of `V` and `W` differ by at most `ε`
  have h_int : |∫ y, V y ∂ν - ∫ y, W y ∂ν| ≤ ε := by
    have hW_int : Integrable W ν :=
      .of_bound (hNm W hWN).aestronglyMeasurable (max |l| |u|) <| by
        filter_upwards [hNb W hWN] with y hy
        exact (Real.norm_eq_abs _).trans_le (abs_le_max_abs_abs hy.1 hy.2)
    have hVW_int : Integrable (V - W) ν :=
      .of_bound ((h𝒱 V hV).sub (hNm W hWN).aemeasurable).aestronglyMeasurable ε
        (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hVW y))
    have hV_int : Integrable V ν := by simpa using hVW_int.add hW_int
    rw [← integral_sub hV_int hW_int]
    simpa using norm_integral_le_of_norm_le_const (μ := ν)
      (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hVW y))
  rw [abs_le] at h_emp h_dev h_int ⊢
  constructor <;> linarith

/-- **Uniform Hoeffding bound over a class with a bounded covering number.** Let the `Y i` be
independent, with law `ν` for `i ∈ s`, let `s` be nonempty and `δ > 0`. Let `𝒱` be a class of
bounded measurable functions on `β` with values in `[l, u]` `ν`-almost everywhere, whose
`ε`-covering number for the sup norm is at most `K`. Then with probability at least `1 - δ`, every
`V ∈ 𝒱` has an empirical mean `(∑ i ∈ s, V (Y i)) / #s` within
`(u - l) √(log (2 K / δ) / (2 #s)) + 2 ε` of its mean `∫ V dν`. -/
theorem one_sub_le_measureReal_forall_abs_sum_div_sub_integral_le_of_coveringNumber_le
    (h_indep : iIndepFun Y μ) (hY : ∀ i ∈ s, HasLaw (Y i) ν μ)
    {𝒱 : Set (LMLExplore.boundedMeasurable β)}
    (h𝒱 : ∀ V ∈ 𝒱, ∀ᵐ y ∂ν, (V : ℓ^∞(β, ℝ)) y ∈ Set.Icc l u) {ε : ℝ≥0} {K : ℕ}
    (hK : Metric.coveringNumber ε 𝒱 ≤ K) (hs : s.Nonempty) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ V ∈ 𝒱, |(∑ i ∈ s, (V : ℓ^∞(β, ℝ)) (Y i ω)) / #s -
      ∫ y, (V : ℓ^∞(β, ℝ)) y ∂ν| ≤ (u - l) * √(log (2 * K / δ) / (2 * #s)) + 2 * ε} := by
  classical
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases 𝒱.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
  · simp [hδ.le]
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.2 hδ1).trans measureReal_nonneg
  -- a minimal `ε`-cover `C ⊆ 𝒱`, of at most `K` elements, and the set `N` of their values
  obtain ⟨C, hC𝒱, hC_fin, hC, hC_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber (hK.trans_lt (ENat.natCast_lt_top K)).ne
  set N := hC_fin.toFinset.image fun V : LMLExplore.boundedMeasurable β ↦ ⇑(V : ℓ^∞(β, ℝ))
  have hNK : (#N : ℝ) ≤ K := by
    have h : (#hC_fin.toFinset : ℕ∞) ≤ K := by
      rw [← hC_fin.encard_eq_coe_toFinset_card, hC_card]
      exact hK
    exact_mod_cast card_image_le.trans (by exact_mod_cast h)
  have hNpos : (0 : ℝ) < #N := by
    obtain ⟨V, hV⟩ := hC.nonempty ⟨V₀, hV₀⟩
    exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (hC_fin.mem_toFinset.2 hV)⟩
  have hlu : l ≤ u := by
    obtain ⟨j, hj⟩ := hs
    have : IsProbabilityMeasure ν := (hY j hj).isProbabilityMeasure_iff.1 ‹_›
    obtain ⟨y, hy⟩ := (h𝒱 V₀ hV₀).exists
    exact hy.1.trans hy.2
  have h := one_sub_le_measureReal_forall_abs_sum_div_sub_integral_le h_indep hY
    (𝒱 := (fun V : LMLExplore.boundedMeasurable β ↦ ⇑(V : ℓ^∞(β, ℝ))) '' 𝒱)
    (by
      rintro _ ⟨V, -, rfl⟩
      exact (LMLExplore.boundedMeasurable.measurable V).aemeasurable)
    (N := N)
    (by
      intro W hW
      obtain ⟨V, -, rfl⟩ := mem_image.1 hW
      exact LMLExplore.boundedMeasurable.measurable V)
    (by
      intro W hW
      obtain ⟨V, hV, rfl⟩ := mem_image.1 hW
      exact h𝒱 V (hC𝒱 (hC_fin.mem_toFinset.1 hV)))
    (by
      rintro _ ⟨V, hV, rfl⟩
      obtain ⟨V', hV'C, hVV'⟩ :=
        Set.mem_iUnion₂.1 (Metric.isCover_iff_subset_iUnion_closedBall.1 hC hV)
      refine ⟨_, mem_image_of_mem _ (hC_fin.mem_toFinset.2 hV'C), fun y ↦ ?_⟩
      exact (LMLExplore.boundedMeasurable.abs_sub_apply_le_dist V V' y).trans
        (Metric.mem_closedBall.1 hVV'))
    hs hδ
  refine h.trans (measureReal_mono fun ω hω V hV ↦ ?_)
  -- the radius is monotone in the number of functions of the cover
  have h_rad : (u - l) * √(log (2 * #N / δ) / (2 * #s)) ≤
      (u - l) * √(log (2 * K / δ) / (2 * #s)) := by
    gcongr
  exact (hω _ ⟨V, hV, rfl⟩).trans (by linarith)

end ProbabilityTheory.iIndepFun
