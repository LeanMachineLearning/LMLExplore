/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import LMLExplore.Analysis.Calculus.FDeriv.Measurable
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration by parts against a measure on a half-line

Let `μ` be a measure on `ℝ` with a finite mass on the intervals `(a, s]`, and `g` a function with
values in a real normed space that tends to `0` at infinity, with a derivative `g'` on `(a, ∞)`. If
`μ (a, s] • g' s` is integrable on `(a, ∞)`, then `∫_{(a, ∞)} g dμ = ∫_a^∞ μ (a, s] • -g'(s) ds`.

## Main statements

* `MeasureTheory.setIntegral_Ioi_eq_integral_measureReal_Ioc_smul_neg_deriv`: this integration by
  parts.
* `MeasureTheory.setIntegral_Ioi_comp_div_eq_integral_measureReal_Ioc_smul_neg_deriv`: for `a = 0`,
  the same at the scale `x > 0`, `∫_{(0, ∞)} g (y / x) dμ(y) = ∫_0^∞ μ (0, s x] • -g'(s) ds`.

## Implementation notes

The masses are those of the intervals `(a, s]`, so that `g` need not have a limit at `a`: near `a`,
only the product `μ (a, s] • g' s` has to be integrable.

The proofs are adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {g g' : ℝ → E}

/-- If `μ (a, s] • g' s` is integrable on `(a, ∞)` and `μ (a, l] ≠ 0`, then `g'` is integrable on
`(l, ∞)`. -/
private lemma integrableOn_Ioi_of_measureReal_Ioc_smul {a l : ℝ} (hal : a ≤ l)
    (hμ : ∀ s, μ (Ioc a s) ≠ ∞) (hl : μ (Ioc a l) ≠ 0)
    (hg' : AEStronglyMeasurable g' (volume.restrict (Ioi a)))
    (hint : IntegrableOn (fun s ↦ μ.real (Ioc a s) • g' s) (Ioi a)) : IntegrableOn g' (Ioi l) := by
  have hUl : 0 < μ.real (Ioc a l) := ENNReal.toReal_pos hl (hμ l)
  have hsub : Ioi l ⊆ Ioi a := Ioi_subset_Ioi hal
  refine Integrable.mono' ((hint.mono_set hsub).norm.mul_const (μ.real (Ioc a l))⁻¹)
    (hg'.mono_measure (Measure.restrict_mono_set _ hsub)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← div_eq_mul_inv, le_div_iff₀' hUl, norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  gcongr
  · exact hμ s
  · exact le_of_lt hs

/-- The integral over `(a, ∞)` of the function equal to `c` on `(-∞, s]` and to `0` elsewhere. -/
private lemma setIntegral_Ioi_indicator_Iic_const [CompleteSpace E] (a s : ℝ) (c : E) :
    ∫ l in Ioi a, (Iic s).indicator (fun _ ↦ c) l ∂μ = μ.real (Ioc a s) • c := by
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    setIntegral_const, inter_comm, Ioi_inter_Iic]

/-- **Integration by parts** against a measure on `ℝ` with a finite mass on the intervals `(a, s]`:
if `g`, with values in a real normed space, has the derivative `g'` on `(a, ∞)` and tends to `0` at
infinity, and `μ (a, s] • g' s` is integrable on `(a, ∞)`, then
`∫_{(a, ∞)} g dμ = ∫_a^∞ μ (a, s] • -g'(s) ds`. -/
theorem setIntegral_Ioi_eq_integral_measureReal_Ioc_smul_neg_deriv {a : ℝ}
    (hμ : ∀ s, μ (Ioc a s) ≠ ∞) (hg : ∀ s ∈ Ioi a, HasDerivAt g (g' s) s)
    (hg0 : Tendsto g atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ μ.real (Ioc a s) • g' s) (Ioi a)) :
    ∫ l in Ioi a, g l ∂μ = ∫ s in Ioi a, μ.real (Ioc a s) • -g' s := by
  by_cases hE : CompleteSpace E; swap; · simp only [integral_of_not_completeSpace hE]
  have : SigmaFinite (μ.restrict (Ioi a)) := ⟨⟨{
    set := fun n ↦ Iic (n : ℝ)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact (hμ n).lt_top
    spanning := iUnion_eq_univ_iff.2 fun x ↦ exists_nat_ge x }⟩⟩
  have hg'm : AEStronglyMeasurable g' (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_restrict_of_hasDerivAt volume measurableSet_Ioi hg
  have h1 (l s : ℝ) :
      (Iic s).indicator (fun _ ↦ -g' s) l = (Ici l).indicator (fun s ↦ -g' s) s := by
    simp only [indicator, mem_Ici, mem_Iic]
  -- `g l` is the integral of `-g'` over `[l, ∞)`, for `μ`-almost every `l`
  have h2 : ∀ᵐ l ∂(μ.restrict (Ioi a)),
      g l = ∫ s in Ioi a, (Iic s).indicator (fun _ ↦ -g' s) l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_Ioi_measure_Ioc_ne_zero μ a]
      with l hl hμl
    simp only [h1]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.2 fun s hs ↦ lt_of_lt_of_le hl hs, integral_Ici_eq_integral_Ioi,
      integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto
        (hg l hl).continuousAt.continuousWithinAt (fun s hs ↦ hg s (lt_trans hl hs))
        (integrableOn_Ioi_of_measureReal_Ioc_smul (le_of_lt hl) hμ hμl hg'm hint) hg0,
      zero_sub, neg_neg]
  have h3 : (Function.uncurry fun l s ↦ (Iic s).indicator (fun _ ↦ -g' s) l) =
      {q : ℝ × ℝ | q.1 ≤ q.2}.indicator fun q ↦ (-g') q.2 := by
    ext ⟨l, s⟩
    simp [indicator]
  have hprod : Integrable (Function.uncurry fun l s ↦ (Iic s).indicator (fun _ ↦ -g' s) l)
      ((μ.restrict (Ioi a)).prod (volume.restrict (Ioi a))) := by
    refine (integrable_prod_iff' ?_).2 ⟨.of_forall fun s ↦ ?_, ?_⟩
    · rw [h3]
      exact hg'm.neg.comp_snd.indicator (measurableSet_le measurable_fst measurable_snd)
    · refine (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_const (C := -g' s) ?_)
      rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact hμ s
    · simp only [Function.uncurry_apply_pair, norm_indicator_eq_indicator_norm,
        setIntegral_Ioi_indicator_Iic_const]
      refine hint.norm.congr (.of_forall fun s ↦ ?_)
      simp only [norm_smul, norm_neg, Real.norm_of_nonneg measureReal_nonneg, smul_eq_mul]
  rw [integral_congr_ae h2, integral_integral_swap hprod]
  simp only [setIntegral_Ioi_indicator_Iic_const]

/-- Integration by parts at the scale `x > 0`: under the hypotheses of
`setIntegral_Ioi_eq_integral_measureReal_Ioc_smul_neg_deriv` for the image of `μ` by `y ↦ y / x`,
`∫_{(0, ∞)} g (y / x) dμ(y) = ∫_0^∞ μ (0, s x] • -g'(s) ds`. -/
theorem setIntegral_Ioi_comp_div_eq_integral_measureReal_Ioc_smul_neg_deriv {x : ℝ} (hx : 0 < x)
    (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞) (hg : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s)
    (hg0 : Tendsto g atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ μ.real (Ioc 0 (s * x)) • g' s) (Ioi 0)) :
    ∫ y in Ioi 0, g (y / x) ∂μ = ∫ s in Ioi 0, μ.real (Ioc 0 (s * x)) • -g' s := by
  have he : MeasurableEmbedding fun y : ℝ ↦ y / x := by
    simpa only [div_eq_mul_inv] using measurableEmbedding_mulRight₀ (inv_ne_zero hx.ne')
  have hpre : (fun y : ℝ ↦ y / x) ⁻¹' Ioi 0 = Ioi 0 := by
    ext y
    simp [div_pos_iff_of_pos_right hx]
  have hmap (s : ℝ) : (μ.map fun y ↦ y / x) (Ioc 0 s) = μ (Ioc 0 (s * x)) := by
    rw [he.map_apply]
    congr 1
    ext y
    simp [div_pos_iff_of_pos_right hx, div_le_iff₀ hx]
  have h := setIntegral_Ioi_eq_integral_measureReal_Ioc_smul_neg_deriv
    (μ := μ.map fun y ↦ y / x) (fun s ↦ (hmap s).trans_ne (hμ _)) hg hg0
    (by simpa only [Measure.real, hmap] using hint)
  rw [he.setIntegral_map, hpre] at h
  simpa only [Measure.real, hmap] using h

end MeasureTheory
