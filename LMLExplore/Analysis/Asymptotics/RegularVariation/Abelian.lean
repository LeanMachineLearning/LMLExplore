/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import LMLExplore.Analysis.Asymptotics.RegularVariation.UniformConvergence
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Abelian theorems for measures with a regularly varying mass

Let `μ` be a measure on `ℝ` with `μ (0, s] < ∞` for every `s`, and `R` a function that is regularly
varying of index `β`, at `0⁺` or at `∞`, such that `μ (0, x] / R x → q`. For a differentiable
function `g` whose derivative decreases fast enough at infinity, the integrals of `g` at the scale
`x` satisfy `(∫_{(0, ∞)} g (l / x) dμ(l)) / R x → q ∫_0^∞ -g'(s) s ^ β ds`, at the same end. For
`g s = exp (-s)` and `β > -1`, this is the direct (Abelian) half of Karamata's theorem for
Laplace–Stieltjes transforms [BGT87, §1.7].

## Main statements

* `MeasureTheory.setIntegral_Ioi_eq_integral_neg_deriv_mul_measureReal_Ioc`: integration by parts,
  `∫_{(a, ∞)} g dμ = ∫_a^∞ -g'(s) μ (a, s] ds`.
* `MeasureTheory.setIntegral_Ioi_comp_div_eq_integral_neg_deriv_mul_measureReal_Ioc`: the same at
  the scale `x`, `∫_{(0, ∞)} g (y / x) dμ(y) = ∫_0^∞ -g'(s) μ (0, s x] ds`.
* `MeasureTheory.tendsto_setIntegral_comp_div_div_atTop`,
  `MeasureTheory.tendsto_setIntegral_comp_div_div_nhdsGT_zero`: the limit of the integrals of `g` at
  the scale `x`, for `x → ∞` and for `x → 0⁺`.
* `MeasureTheory.tendsto_setIntegral_exp_neg_mul_div_nhdsGT_zero`,
  `MeasureTheory.tendsto_setIntegral_exp_neg_mul_div_atTop`: **Karamata's theorem**, direct half:
  the Laplace transform of `μ` at `c`, divided by `R c⁻¹`, tends to `q Γ(β + 1)`, for `c → 0⁺` and
  for `c → ∞`.

## Implementation notes

After an integration by parts for the image of `μ` by `l ↦ l / x`, the limit is an instance of the
dominated convergence theorem, and Potter's bounds give the domination.

The masses are those of the intervals `(0, x]`, so that `g` need not have a limit at `0`. For a
measure on `[0, ∞)`, an atom at `0` adds the constant `g 0 * μ.real {0}` to the integral.

The proofs are adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [BGT87] N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987.
-/

public section

open Filter Set
open scoped Topology ENNReal

/-! ### Domination -/

namespace Asymptotics.IsRegularlyVarying

variable {U R : ℝ → ℝ} {β p q : ℝ}

/-- Potter's bound for the ratios `R (s * x) / R x` with `s ≥ 1`, on a set of the filter. -/
private lemma exists_mem_forall_comp_mul_div_le {l : Filter ℝ} (hl : ∀ᶠ x in l, 0 < x)
    (hp : β < p) (h : ∀ᶠ y : ℝ × ℝ in l ×ˢ l,
      R y.2 / R y.1 ≤ 2 * max ((y.2 / y.1) ^ (β + (p - β))) ((y.2 / y.1) ^ (β - (p - β)))) :
    ∃ t ∈ l, ∀ x ∈ t, ∀ s, 1 ≤ s → s * x ∈ t → R (s * x) / R x ≤ 2 * s ^ p := by
  obtain ⟨t, ht, hP⟩ := mem_prod_self_iff.1 h
  refine ⟨t ∩ {x | 0 < x}, inter_mem ht hl, fun x hx s hs hsx ↦ ?_⟩
  have h1 : R (s * x) / R x ≤
      2 * max ((s * x / x) ^ (β + (p - β))) ((s * x / x) ^ (β - (p - β))) :=
    hP (mk_mem_prod hx.1 hsx.1)
  rwa [mul_div_cancel_right₀ s (ne_of_gt hx.2), add_sub_cancel,
    max_eq_left (Real.rpow_le_rpow_of_exponent_le hs (by linarith))] at h1

/-- If `U` is monotone and `U x / R x` has a finite limit at `∞`, where `R` is regularly varying of
index `β` at `∞`, then `U (s * x) / R x ≤ C * max 1 s ^ p` for all `s > 0` and all large `x`, for
every exponent `p > β`. -/
lemma exists_eventually_comp_mul_div_le_atTop (hR : IsRegularlyVarying R β atTop)
    (hU : Monotone U) (hlim : Tendsto (fun x ↦ U x / R x) atTop (𝓝 q)) (hp : β < p) :
    ∃ C, ∀ᶠ x in atTop, ∀ s, 0 < s → U (s * x) / R x ≤ C * max 1 s ^ p := by
  obtain ⟨t, ht, hP⟩ := exists_mem_forall_comp_mul_div_le (eventually_gt_atTop 0) hp
    (hR.eventually_div_le_mul_max one_lt_two (sub_pos.2 hp))
  have hlim' : ∀ᶠ x in atTop, U x / R x ≤ |q| + 1 :=
    (hlim.eventually_lt_const (lt_add_of_le_of_pos (le_abs_self q) one_pos)).mono fun _ h ↦ h.le
  obtain ⟨X, hX⟩ := eventually_atTop.1 (((hlim'.and hR.eventually_pos).and ht).and
    (eventually_gt_atTop 0))
  refine ⟨(|q| + 1) * 2, (eventually_ge_atTop X).mono fun x hx s hs ↦ ?_⟩
  obtain ⟨⟨⟨hUx, hRx⟩, hxt⟩, hx0⟩ := hX x hx
  rcases le_total s 1 with hs1 | hs1
  · rw [max_eq_left hs1, Real.one_rpow, mul_one]
    calc U (s * x) / R x ≤ U x / R x := by
          gcongr
          exact hU (mul_le_of_le_one_left hx0.le hs1)
      _ ≤ (|q| + 1) * 2 := by linarith [abs_nonneg q]
  · obtain ⟨⟨⟨hUs, hRs⟩, hst⟩, -⟩ := hX (s * x) (hx.trans (le_mul_of_one_le_left hx0.le hs1))
    have h := hP x hxt s hs1 hst
    rw [max_eq_right hs1, ← div_mul_div_cancel₀ hRs.ne', mul_assoc]
    gcongr

/-- If `U` is monotone and nonnegative and `U s = O(s ^ p)` at `∞` with `p ≥ 0`, then
`U y ≤ K * y ^ p` on `[X, ∞)`, for every `X > 0`, with a constant `K` that depends on `X`. -/
private lemma exists_forall_le_mul_rpow (hU : Monotone U) (hU0 : ∀ x, 0 ≤ U x) (hp0 : 0 ≤ p)
    (hUp : U =O[atTop] fun s ↦ s ^ p) {X : ℝ} (hX : 0 < X) :
    ∃ K, 0 ≤ K ∧ ∀ y, X ≤ y → U y ≤ K * y ^ p := by
  have hXp : 0 < X ^ p := Real.rpow_pos_of_pos hX p
  obtain ⟨c, hc⟩ := hUp.bound
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hc
  have hUY : 0 ≤ U Y / X ^ p := div_nonneg (hU0 Y) hXp.le
  refine ⟨|c| + U Y / X ^ p, add_nonneg (abs_nonneg c) hUY, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := hX.le.trans hy
  have hyp : X ^ p ≤ y ^ p := Real.rpow_le_rpow hX.le hy hp0
  rw [add_mul]
  rcases le_total Y y with h | h
  · have h1 := hY y h
    rw [Real.norm_of_nonneg (hU0 y), Real.norm_of_nonneg (by positivity)] at h1
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) (hXp.le.trans hyp),
      mul_nonneg hUY (hXp.le.trans hyp)]
  · have h1 : U Y ≤ U Y / X ^ p * y ^ p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hXp]
      exact mul_le_mul_of_nonneg_left hyp (hU0 Y)
    have h2 : 0 ≤ |c| * y ^ p := by positivity
    linarith [hU h]

/-- If `U` is monotone and nonnegative, `U x / R x` has a finite limit at `0⁺`, where `R` is
regularly varying of index `β` at `0⁺`, and `U s = O(s ^ p)` at `∞` for an exponent `p ≥ 0` with
`p > β`, then `U (s * x) / R x ≤ C * max 1 s ^ p` for all `s > 0` and all small `x > 0`. -/
lemma exists_eventually_comp_mul_div_le_nhdsGT_zero (hR : IsRegularlyVarying R β (𝓝[>] 0))
    (hU : Monotone U) (hU0 : ∀ x, 0 ≤ U x) (hlim : Tendsto (fun x ↦ U x / R x) (𝓝[>] 0) (𝓝 q))
    (hp0 : 0 ≤ p) (hp : β < p) (hUp : U =O[atTop] fun s ↦ s ^ p) :
    ∃ C, ∀ᶠ x in 𝓝[>] 0, ∀ s, 0 < s → U (s * x) / R x ≤ C * max 1 s ^ p := by
  obtain ⟨t, ht, hP⟩ := exists_mem_forall_comp_mul_div_le self_mem_nhdsWithin hp
    (hR.eventually_div_le_mul_max_nhdsGT_zero one_lt_two (sub_pos.2 hp))
  have hlim' : ∀ᶠ x in 𝓝[>] 0, U x / R x ≤ |q| + 1 :=
    (hlim.eventually_lt_const (lt_add_of_le_of_pos (le_abs_self q) one_pos)).mono fun _ h ↦ h.le
  obtain ⟨X, hX0, hX⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((hlim'.and hR.eventually_pos).and ht)
  rw [mem_Ioi] at hX0
  obtain ⟨⟨-, hRX⟩, hXt⟩ := hX (right_mem_Ioc.2 hX0)
  have hXp : 0 < X ^ p := Real.rpow_pos_of_pos hX0 p
  obtain ⟨K, hK0, hK⟩ := exists_forall_le_mul_rpow hU hU0 hp0 hUp hX0
  have hC : 0 ≤ 2 * K * X ^ p / R X := by positivity
  refine ⟨(|q| + 1) * 2 + 2 * K * X ^ p / R X, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hX0] with x hx s hs
  obtain ⟨⟨hUx, hRx⟩, hxt⟩ := hX hx
  have hsx : 0 < s * x := mul_pos hs hx.1
  rcases le_total s 1 with hs1 | hs1
  · rw [max_eq_left hs1, Real.one_rpow, mul_one]
    calc U (s * x) / R x ≤ U x / R x := by
          gcongr
          exact hU (mul_le_of_le_one_left hx.1.le hs1)
      _ ≤ (|q| + 1) * 2 + 2 * K * X ^ p / R X := by linarith [abs_nonneg q]
  rw [max_eq_right hs1, add_mul]
  rcases le_total (s * x) X with h | h
  · obtain ⟨⟨hUs, hRs⟩, hst⟩ := hX (mem_Ioc.2 ⟨hsx, h⟩)
    have h1 := hP x hxt s hs1 hst
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← div_mul_div_cancel₀ hRs.ne', mul_assoc]
    gcongr
  · have h1 := hP x hxt (X / x) ((one_le_div hx.1).2 hx.2)
    rw [div_mul_cancel₀ X hx.1.ne'] at h1
    replace h1 := h1 hXt
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc U (s * x) / R x
      _ ≤ K * (s * x) ^ p / R x := by
          gcongr
          exact hK _ h
      _ = K * (s * x) ^ p / R X * (R X / R x) := by field_simp
      _ ≤ K * (s * x) ^ p / R X * (2 * (X / x) ^ p) := by gcongr
      _ = 2 * K * X ^ p / R X * s ^ p := by
          have h2 : (s * x) ^ p * (X / x) ^ p = X ^ p * s ^ p := by
            rw [← Real.mul_rpow hsx.le (div_nonneg hX0.le hx.1.le),
              ← Real.mul_rpow hX0.le hs.le]
            congr 1
            field_simp [hx.1.ne']
          linear_combination (2 * K / R X) * h2

end Asymptotics.IsRegularlyVarying

namespace MeasureTheory

variable {μ : Measure ℝ} {g g' R : ℝ → ℝ} {β p q : ℝ}

/-! ### Integration by parts -/

/-- A derivative on `(a, ∞)` is almost everywhere strongly measurable there. -/
private lemma aestronglyMeasurable_of_hasDerivAt_Ioi {a : ℝ}
    (hg : ∀ s ∈ Ioi a, HasDerivAt g (g' s) s) :
    AEStronglyMeasurable g' (volume.restrict (Ioi a)) :=
  (aestronglyMeasurable_deriv g _).congr <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (hg s hs).deriv

/-- If `g' s * μ (a, s]` is integrable on `(a, ∞)` and `μ (a, l] ≠ 0`, then `g'` is integrable on
`(l, ∞)`. -/
private lemma integrableOn_Ioi_of_mul_measureReal_Ioc {a l : ℝ} (hal : a ≤ l)
    (hμ : ∀ s, μ (Ioc a s) ≠ ∞) (hl : μ (Ioc a l) ≠ 0)
    (hg' : AEStronglyMeasurable g' (volume.restrict (Ioi a)))
    (hint : IntegrableOn (fun s ↦ g' s * μ.real (Ioc a s)) (Ioi a)) : IntegrableOn g' (Ioi l) := by
  have hUl : 0 < μ.real (Ioc a l) := ENNReal.toReal_pos hl (hμ l)
  have hsub : Ioi l ⊆ Ioi a := Ioi_subset_Ioi hal
  refine Integrable.mono' ((hint.mono_set hsub).norm.mul_const (μ.real (Ioc a l))⁻¹)
    (hg'.mono_measure (Measure.restrict_mono_set _ hsub)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← div_eq_mul_inv, le_div_iff₀ hUl, norm_mul, Real.norm_of_nonneg measureReal_nonneg]
  gcongr
  · exact hμ s
  · exact le_of_lt hs

/-- **Integration by parts** against a measure on `ℝ` with a finite mass on the intervals `(a, s]`:
if `g` has the derivative `g'` on `(a, ∞)` and tends to `0` at infinity, and `g' s * μ (a, s]` is
integrable, then `∫_{(a, ∞)} g dμ = ∫_a^∞ -g'(s) μ (a, s] ds`. -/
theorem setIntegral_Ioi_eq_integral_neg_deriv_mul_measureReal_Ioc {a : ℝ}
    (hμ : ∀ s, μ (Ioc a s) ≠ ∞) (hg : ∀ s ∈ Ioi a, HasDerivAt g (g' s) s)
    (hg0 : Tendsto g atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ g' s * μ.real (Ioc a s)) (Ioi a)) :
    ∫ l in Ioi a, g l ∂μ = ∫ s in Ioi a, -g' s * μ.real (Ioc a s) := by
  have : SigmaFinite (μ.restrict (Ioi a)) := ⟨⟨{
    set := fun n ↦ Iic (n : ℝ)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact (hμ n).lt_top
    spanning := iUnion_eq_univ_iff.2 fun x ↦ exists_nat_ge x }⟩⟩
  have hg'm : AEStronglyMeasurable g' (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_of_hasDerivAt_Ioi hg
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
        (integrableOn_Ioi_of_mul_measureReal_Ioc (le_of_lt hl) hμ hμl hg'm hint) hg0]
    ring
  have h3 (s c : ℝ) : ∫ l in Ioi a, (Iic s).indicator (fun _ ↦ c) l ∂μ = c * μ.real (Ioc a s) := by
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      setIntegral_const, smul_eq_mul, mul_comm, inter_comm, Ioi_inter_Iic]
  have h4 : (Function.uncurry fun l s ↦ (Iic s).indicator (fun _ ↦ -g' s) l) =
      {q : ℝ × ℝ | q.1 ≤ q.2}.indicator fun q ↦ (-g') q.2 := by
    ext ⟨l, s⟩
    simp [indicator]
  have hprod : Integrable (Function.uncurry fun l s ↦ (Iic s).indicator (fun _ ↦ -g' s) l)
      ((μ.restrict (Ioi a)).prod (volume.restrict (Ioi a))) := by
    refine (integrable_prod_iff' ?_).2 ⟨.of_forall fun s ↦ ?_, ?_⟩
    · rw [h4]
      exact hg'm.neg.comp_snd.indicator (measurableSet_le measurable_fst measurable_snd)
    · refine (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_const (C := -g' s) ?_)
      rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact hμ s
    · simp only [Function.uncurry_apply_pair, norm_indicator_eq_indicator_norm, h3]
      refine hint.norm.congr (.of_forall fun s ↦ ?_)
      simp only [norm_mul, norm_neg, Real.norm_of_nonneg measureReal_nonneg]
  rw [integral_congr_ae h2, integral_integral_swap hprod]
  simp only [h3]

/-- Integration by parts at the scale `x > 0`: under the hypotheses of
`setIntegral_Ioi_eq_integral_neg_deriv_mul_measureReal_Ioc` for the image of `μ` by `y ↦ y / x`,
`∫_{(0, ∞)} g (y / x) dμ(y) = ∫_0^∞ -g'(s) μ (0, s x] ds`. -/
theorem setIntegral_Ioi_comp_div_eq_integral_neg_deriv_mul_measureReal_Ioc {x : ℝ} (hx : 0 < x)
    (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞) (hg : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s)
    (hg0 : Tendsto g atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ g' s * μ.real (Ioc 0 (s * x))) (Ioi 0)) :
    ∫ y in Ioi 0, g (y / x) ∂μ = ∫ s in Ioi 0, -g' s * μ.real (Ioc 0 (s * x)) := by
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
  have h := setIntegral_Ioi_eq_integral_neg_deriv_mul_measureReal_Ioc
    (μ := μ.map fun y ↦ y / x) (fun s ↦ (hmap s).trans_ne (hμ _)) hg hg0
    (by simpa only [Measure.real, hmap] using hint)
  rw [he.setIntegral_map, hpre] at h
  simpa only [Measure.real, hmap] using h

/-! ### The limits -/

private lemma monotone_measureReal_Ioc (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞) :
    Monotone fun s ↦ μ.real (Ioc 0 s) :=
  fun _ t hst ↦ measureReal_mono (Ioc_subset_Ioc_right hst) (hμ t)

/-- The common part of the limits at `0⁺` and at `∞`, with a domination as a hypothesis. -/
private lemma tendsto_setIntegral_comp_div_div {l : Filter ℝ} [l.IsCountablyGenerated] {C : ℝ}
    (hl : ∀ᶠ x in l, 0 < x) (hmul : ∀ s, 0 < s → Tendsto (fun x ↦ s * x) l l)
    (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞) (hR : Asymptotics.IsRegularlyVarying R β l)
    (hlim : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) l (𝓝 q))
    (hC : ∀ᶠ x in l, ∀ s, 0 < s → μ.real (Ioc 0 (s * x)) / R x ≤ C * max 1 s ^ p)
    (hg : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s) (hg0 : Tendsto g atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ g' s * max 1 s ^ p) (Ioi 0)) :
    Tendsto (fun x ↦ (∫ y in Ioi 0, g (y / x) ∂μ) / R x) l
      (𝓝 (q * ∫ s in Ioi 0, -g' s * s ^ β)) := by
  have hg'm : AEStronglyMeasurable g' (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_hasDerivAt_Ioi hg
  have hmono (x : ℝ) (hx : 0 < x) : Monotone fun s ↦ μ.real (Ioc 0 (s * x)) :=
    (monotone_measureReal_Ioc hμ).comp fun _ _ h ↦ mul_le_mul_of_nonneg_right h hx.le
  have hbound : ∀ᶠ x in l, ∀ᵐ s ∂(volume.restrict (Ioi 0)),
      ‖-g' s * (μ.real (Ioc 0 (s * x)) / R x)‖ ≤ C * ‖g' s * max 1 s ^ p‖ := by
    filter_upwards [hC, hR.eventually_pos] with x hx hRx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h1 : 0 ≤ max 1 s ^ p := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) p
    rw [norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg (div_nonneg measureReal_nonneg hRx.le),
      Real.norm_of_nonneg h1, mul_left_comm]
    gcongr
    exact hx s hs
  have hmeas (x : ℝ) (hx : 0 < x) : AEStronglyMeasurable
      (fun s ↦ -g' s * (μ.real (Ioc 0 (s * x)) / R x)) (volume.restrict (Ioi 0)) :=
    hg'm.neg.mul ((hmono x hx).measurable.div_const _).aestronglyMeasurable
  -- the integral at the scale `x`, after an integration by parts
  have h1 : ∀ᶠ x in l, ∫ s in Ioi 0, -g' s * (μ.real (Ioc 0 (s * x)) / R x) =
      (∫ y in Ioi 0, g (y / x) ∂μ) / R x := by
    filter_upwards [hl, hR.eventually_pos, hbound] with x hx hRx hb
    have hi : IntegrableOn (fun s ↦ -g' s * (μ.real (Ioc 0 (s * x)) / R x)) (Ioi 0) :=
      Integrable.mono' (hint.norm.const_mul C) (hmeas x hx) hb
    rw [setIntegral_Ioi_comp_div_eq_integral_neg_deriv_mul_measureReal_Ioc hx hμ hg hg0,
      ← integral_div]
    · simp only [mul_div_assoc]
    · refine (hi.integrable.mul_const (-R x)).congr (.of_forall fun s ↦ ?_)
      field_simp [hRx.ne']
  refine Tendsto.congr' h1 ?_
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ C * ‖g' s * max 1 s ^ p‖)
    (hl.mono hmeas) hbound (hint.norm.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [mul_left_comm]
  refine Tendsto.const_mul _ (((hlim.comp (hmul s hs)).mul (hR.tendsto_div s hs)).congr' ?_)
  filter_upwards [hR.eventually_pos_const_mul hs] with x hx
  exact div_mul_div_cancel₀ hx.ne'

/-- For a finite measure `μ`, `μ (a, s] = O(s ^ p)` as `s → ∞`, for every `p ≥ 0`. -/
lemma isBigO_measureReal_Ioc_rpow [IsFiniteMeasure μ] (a : ℝ) (hp : 0 ≤ p) :
    (fun s ↦ μ.real (Ioc a s)) =O[atTop] fun s ↦ s ^ p := by
  refine .of_bound (μ.real univ) ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have h1 : 1 ≤ s ^ p := Real.one_le_rpow hs hp
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (zero_le_one.trans h1)]
  exact (measureReal_mono (subset_univ _)).trans (le_mul_of_one_le_right measureReal_nonneg h1)

/-- **Abelian theorem at `∞`.** Let `μ` be a measure on `ℝ` with `μ (0, s] < ∞` for every `s` and
`μ (0, x] / R x → q` as `x → ∞`, where `R` is regularly varying of index `β` at `∞`. Let `g` be a
function that tends to `0` at infinity, with a derivative `g'` on `(0, ∞)` such that
`g' s * max 1 s ^ p` is integrable for an exponent `p > β`. Then
`(∫_{(0, ∞)} g (y / x) dμ(y)) / R x` tends to `q ∫_0^∞ -g'(s) s ^ β ds`. -/
theorem tendsto_setIntegral_comp_div_div_atTop (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞)
    (hR : Asymptotics.IsRegularlyVarying R β atTop)
    (hlim : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) atTop (𝓝 q)) (hp : β < p)
    (hg : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s) (hg0 : Tendsto g atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ g' s * max 1 s ^ p) (Ioi 0)) :
    Tendsto (fun x ↦ (∫ y in Ioi 0, g (y / x) ∂μ) / R x) atTop
      (𝓝 (q * ∫ s in Ioi 0, -g' s * s ^ β)) := by
  obtain ⟨C, hC⟩ :=
    hR.exists_eventually_comp_mul_div_le_atTop (monotone_measureReal_Ioc hμ) hlim hp
  exact tendsto_setIntegral_comp_div_div (eventually_gt_atTop 0)
    (fun s hs ↦ tendsto_id.const_mul_atTop hs) hμ hR hlim hC hg hg0 hint

/-- **Abelian theorem at `0⁺`.** Let `μ` be a measure on `ℝ` with `μ (0, s] < ∞` for every `s` and
`μ (0, x] / R x → q` as `x → 0⁺`, where `R` is regularly varying of index `β` at `0⁺`. Let
`p ≥ 0` be an exponent with `p > β`, such that `μ (0, s] = O(s ^ p)` as `s → ∞`: every finite
measure satisfies this, by `isBigO_measureReal_Ioc_rpow`. Let `g` be a function that tends to `0` at
infinity, with a derivative `g'` on `(0, ∞)` such that `g' s * max 1 s ^ p` is integrable. Then
`(∫_{(0, ∞)} g (y / x) dμ(y)) / R x` tends to `q ∫_0^∞ -g'(s) s ^ β ds`. -/
theorem tendsto_setIntegral_comp_div_div_nhdsGT_zero (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞)
    (hR : Asymptotics.IsRegularlyVarying R β (𝓝[>] 0))
    (hlim : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) (𝓝[>] 0) (𝓝 q)) (hp0 : 0 ≤ p) (hp : β < p)
    (hμp : (fun s ↦ μ.real (Ioc 0 s)) =O[atTop] fun s ↦ s ^ p)
    (hg : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s) (hg0 : Tendsto g atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ g' s * max 1 s ^ p) (Ioi 0)) :
    Tendsto (fun x ↦ (∫ y in Ioi 0, g (y / x) ∂μ) / R x) (𝓝[>] 0)
      (𝓝 (q * ∫ s in Ioi 0, -g' s * s ^ β)) := by
  obtain ⟨C, hC⟩ := hR.exists_eventually_comp_mul_div_le_nhdsGT_zero (monotone_measureReal_Ioc hμ)
    (fun _ ↦ measureReal_nonneg) hlim hp0 hp hμp
  exact tendsto_setIntegral_comp_div_div self_mem_nhdsWithin
    (fun s hs _ h ↦ eventually_nhdsGT_zero_mul_left hs h) hμ hR hlim hC hg hg0 hint

/-! ### Laplace transforms -/

private lemma integrableOn_neg_exp_neg_mul_max_rpow (hp : 0 ≤ p) :
    IntegrableOn (fun s : ℝ ↦ -Real.exp (-s) * max 1 s ^ p) (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent one_pos
  have h2 := Real.GammaIntegral_convergent (s := p + 1) (by linarith)
  refine (h1.add h2).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s ^ p := Real.rpow_nonneg (le_of_lt hs) p
  have h3 : max 1 s ^ p ≤ 1 + s ^ p := by
    rcases le_total s 1 with h | h
    · rw [max_eq_left h, Real.one_rpow]
      linarith
    · rw [max_eq_right h]
      linarith
  have h4 : 0 ≤ max 1 s ^ p := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) p
  simp only [Pi.add_apply, sub_self, Real.rpow_zero, add_sub_cancel_right, norm_mul, norm_neg,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg h4, ← mul_add]
  gcongr

private lemma integral_neg_neg_exp_neg_mul_rpow (hβ : -1 < β) :
    ∫ s in Ioi 0, -(-Real.exp (-s)) * s ^ β = Real.Gamma (β + 1) := by
  simp only [neg_neg, Real.Gamma_eq_integral (neg_lt_iff_pos_add.1 hβ), add_sub_cancel_right]

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
  simpa using (hasDerivAt_neg s).exp

/-- **Karamata's theorem** for Laplace–Stieltjes transforms, direct half at `0⁺`
[BGT87, Theorem 1.7.1]. Let `μ` be a measure on `ℝ` with `μ (0, s] < ∞` for every `s` and
`μ (0, x] / R x → q` as `x → ∞`, where `R` is regularly varying of index `β > -1` at `∞`. Then the
Laplace transform `∫_{(0, ∞)} exp (-c y) dμ(y)`, divided by `R c⁻¹`, tends to `q Γ(β + 1)` as
`c → 0⁺`. -/
theorem tendsto_setIntegral_exp_neg_mul_div_nhdsGT_zero (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞)
    (hR : Asymptotics.IsRegularlyVarying R β atTop) (hβ : -1 < β)
    (hlim : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) atTop (𝓝 q)) :
    Tendsto (fun c ↦ (∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ) / R c⁻¹) (𝓝[>] 0)
      (𝓝 (q * Real.Gamma (β + 1))) := by
  have h := (tendsto_setIntegral_comp_div_div_atTop hμ hR hlim (lt_add_one β)
    (fun s _ ↦ hasDerivAt_exp_neg s) Real.tendsto_exp_neg_atTop_nhds_zero
    (integrableOn_neg_exp_neg_mul_max_rpow (by linarith))).comp tendsto_inv_nhdsGT_zero
  rw [integral_neg_neg_exp_neg_mul_rpow hβ] at h
  simpa only [Function.comp_def, div_inv_eq_mul, mul_comm] using h

/-- The mass of `(0, x]` for the density `exp (-(c * y))`, with `c ≥ 0`, divided by `R x`, has the
same limit at `0⁺` as without a density. -/
private lemma tendsto_measureReal_withDensity_exp_div {c : ℝ} (hc : 0 ≤ c)
    (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞) (hR : ∀ᶠ x in 𝓝[>] 0, 0 < R x)
    (hlim : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun x ↦ ((μ.restrict (Ioi 0)).withDensity
      fun y ↦ ENNReal.ofReal (Real.exp (-(c * y)))).real (Ioc 0 x) / R x) (𝓝[>] 0) (𝓝 q) := by
  have hexp : Tendsto (fun x ↦ Real.exp (-(c * x)) * (μ.real (Ioc 0 x) / R x)) (𝓝[>] 0) (𝓝 q) := by
    have h : Tendsto (fun x ↦ Real.exp (-(c * x))) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun x ↦ Real.exp (-(c * x))) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h.mul hlim
  have hν (x : ℝ) : ((μ.restrict (Ioi 0)).withDensity
      fun y ↦ ENNReal.ofReal (Real.exp (-(c * y)))) (Ioc 0 x) =
        ∫⁻ y in Ioc 0 x, ENNReal.ofReal (Real.exp (-(c * y))) ∂μ := by
    rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 Ioc_subset_Ioi_self]
  have hle (x : ℝ) : ∫⁻ y in Ioc 0 x, ENNReal.ofReal (Real.exp (-(c * y))) ∂μ ≤ μ (Ioc 0 x) := by
    rw [← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_
    simpa using mul_nonneg hc hy.1.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp hlim ?_ ?_
  · filter_upwards [hR] with x hx
    rw [← mul_div_assoc, Measure.real, Measure.real, hν]
    gcongr
    refine (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top (hμ x) (hle x))).1 ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hμ x), ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_
    gcongr
    exact hy.2
  · filter_upwards [hR] with x hx
    rw [Measure.real, Measure.real, hν]
    gcongr
    exacts [hμ x, hle x]

/-- The direct half of Karamata's theorem at `∞`, for a finite measure. -/
private lemma tendsto_setIntegral_exp_neg_div_div [IsFiniteMeasure μ]
    (hR : Asymptotics.IsRegularlyVarying R β (𝓝[>] 0)) (hβ : -1 < β)
    (hlim : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun x ↦ (∫ y in Ioi 0, Real.exp (-(y / x)) ∂μ) / R x) (𝓝[>] 0)
      (𝓝 (q * Real.Gamma (β + 1))) := by
  have hβ' : 0 ≤ β + 1 := by linarith
  rw [← integral_neg_neg_exp_neg_mul_rpow hβ]
  exact tendsto_setIntegral_comp_div_div_nhdsGT_zero (fun _ ↦ measure_ne_top _ _) hR hlim hβ'
    (lt_add_one β) (isBigO_measureReal_Ioc_rpow 0 hβ') (fun s _ ↦ hasDerivAt_exp_neg s)
    Real.tendsto_exp_neg_atTop_nhds_zero (integrableOn_neg_exp_neg_mul_max_rpow hβ')

/-- A measure on `(0, ∞)` with a finite Laplace transform at `c ≥ 0` has a finite mass on every
`(0, s]`. -/
private lemma measure_Ioc_ne_top_of_integrableOn_exp_neg_mul {c : ℝ} (hc : 0 ≤ c)
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) μ) (s : ℝ) : μ (Ioc 0 s) ≠ ∞ := by
  have hs : Ioc 0 s ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have h := (hμ.mono_set hs).measure_ge_lt_top (Real.exp_pos (-(c * s)))
  rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_right.2] at h
  · exact h.ne
  · intro y hy
    rw [mem_ofPred_eq]
    gcongr
    exact hy.2

private lemma tendsto_inv_sub_div_inv_atTop (a : ℝ) :
    Tendsto (fun c ↦ (c - a)⁻¹ / c⁻¹) atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).const_mul a).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop a] with c hc
  have : c - a ≠ 0 := (sub_pos.2 hc).ne'
  simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg]
  field_simp
  ring

/-- **Karamata's theorem** for Laplace–Stieltjes transforms, direct half at `∞`
[BGT87, Theorem 1.7.1']. Let `μ` be a measure on `ℝ` whose Laplace transform is finite at one point
`c₀`, with `μ (0, x] / R x → q` as `x → 0⁺`, where `R` is regularly varying of index `β > -1` at
`0⁺`. Then the Laplace transform `∫_{(0, ∞)} exp (-c y) dμ(y)`, divided by `R c⁻¹`, tends to
`q Γ(β + 1)` as `c → ∞`. -/
theorem tendsto_setIntegral_exp_neg_mul_div_atTop {c₀ : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c₀ * y))) (Ioi 0) μ)
    (hR : Asymptotics.IsRegularlyVarying R β (𝓝[>] 0)) (hβ : -1 < β)
    (hlim : Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun c ↦ (∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ) / R c⁻¹) atTop
      (𝓝 (q * Real.Gamma (β + 1))) := by
  -- the density `exp (-(c₁ * y))` makes the measure finite
  set c₁ := max c₀ 0
  have hc₁ : 0 ≤ c₁ := le_max_right _ _
  have hint : IntegrableOn (fun y ↦ Real.exp (-(c₁ * y))) (Ioi 0) μ := by
    refine hμ.integrable.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hy : 0 ≤ y := le_of_lt hy
    gcongr
    exact le_max_left _ _
  have hfin (s : ℝ) : μ (Ioc 0 s) ≠ ∞ := measure_Ioc_ne_top_of_integrableOn_exp_neg_mul hc₁ hint s
  set ν := (μ.restrict (Ioi 0)).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-(c₁ * y)))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint.integrable.2
  have h1 := tendsto_setIntegral_exp_neg_div_div hR hβ
    (tendsto_measureReal_withDensity_exp_div hc₁ hfin hR.eventually_pos hlim)
  have h2 (c : ℝ) : ∫ y in Ioi 0, Real.exp (-(y / (c - c₁)⁻¹)) ∂ν =
      ∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _
      measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_self]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add,
      div_inv_eq_mul]
    ring_nf
  -- the change of the scale from `(c - c₁)⁻¹` to `c⁻¹`
  have hinv : Tendsto (fun c ↦ (c - c₁)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h3 := (h1.comp hinv).mul
    (hR.tendsto_comp_div_nhdsGT_zero tendsto_inv_atTop_nhdsGT_zero one_pos
      (tendsto_inv_sub_div_inv_atTop c₁))
  rw [Real.one_rpow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [hinv.eventually hR.eventually_pos] with c hc
  rw [Function.comp_apply, h2, div_mul_div_cancel₀ hc.ne']

end MeasureTheory
