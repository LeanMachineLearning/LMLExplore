/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import LMLExplore.Analysis.Asymptotics.RegularVariation.Abelian
import LMLExplore.MeasureTheory.Integral.ExpDecay
import LMLExplore.MeasureTheory.Measure.LaplaceTransform
import LMLExplore.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Integral.Exp.Damped
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Karamata's theorem for Laplace–Stieltjes transforms

Let `μ` be a measure on `ℝ` with a finite Laplace transform `∫_{(0, ∞)} exp (-c y) dμ(y)` at every
`c > 0`, `R` a function that is regularly varying of index `β > -1` at `∞`, and `q` a real number.
Karamata's theorem [BGT87, Theorem 1.7.1] says that `μ (0, x] / R x → q` as `x → ∞` if and only if
the Laplace transform, divided by `R c⁻¹`, tends to `q Γ(β + 1)` as `c → 0⁺`. The same holds with
`0⁺` and `∞` exchanged, if the Laplace transform is finite at one point. The direct (Abelian) halves
are in `LMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean`. This file proves the
converse (Tauberian) halves, which use that the function `x ↦ μ (0, x]` is monotone, and states the
equivalences.

It follows that the mass of `(0, x]` is regularly varying at one end if and only if the Laplace
transform is regularly varying at the other end, with the opposite index. For the mass at `∞`, this
needs no hypothesis on `μ`, since each side implies that the Laplace transform is finite at every
`c > 0`.

## Main statements

* `MeasureTheory.tendsto_measureReal_Ioc_div_atTop_iff`,
  `MeasureTheory.tendsto_measureReal_Ioc_div_nhdsGT_zero_iff`: **Karamata's theorem**, for the mass
  of `(0, x]` as `x → ∞` and as `x → 0⁺`.
* `MeasureTheory.isRegularlyVarying_measureReal_Ioc_atTop_iff`,
  `MeasureTheory.isRegularlyVarying_measureReal_Ioc_nhdsGT_zero_iff`: the regular variation of the
  mass of `(0, x]` is equivalent to that of the Laplace transform.

## Implementation notes

The proof of the converse halves is that of Feller [Fel71, §XIII.5]. Divide by `R x` the image of
`μ` on `(0, ∞)` by `y ↦ y / x`. The Laplace transform of this measure converges at every `c > 0` to
`q Γ(β + 1) c ^ (-β)`. This is the Laplace transform of `q` times the measure with density
`β y ^ (β - 1)` on `(0, ∞)`, or of `q` times the Dirac mass at `0` for `β = 0`. By the continuity
theorem for Laplace transforms (`LMLExplore/MeasureTheory/Measure/LaplaceTransform.lean`), the
masses of `(-∞, 1]` converge, and they are `μ (0, x] / R x` and `q`.

The statement of [BGT87] is for `β ≥ 0`. For `-1 < β < 0`, each side of the equivalence implies that
`q = 0`, and a regularly varying mass has an index `β ≥ 0`.

As for the direct halves, the integrals are over `(0, ∞)`: for a measure on `[0, ∞)`, an atom at `0`
adds the constant `μ.real {0}` to the Laplace transform and to the mass.

## References

* [BGT87] N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987.
* [Fel71] W. Feller, *An Introduction to Probability Theory and Its Applications*, Volume II, 2nd
  ed., Wiley, 1971.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {μ : Measure ℝ} {R : ℝ → ℝ} {β q : ℝ}

/-! ### The measures with Laplace transform `q Γ(β + 1) c ^ (-β)` -/

/-- For `β > 0`, there is a measure on `[0, ∞)` with the Laplace transform `Γ(β + 1) c ^ (-β)`,
without an atom at `1`, that gives the mass `1` to `[0, 1]`. -/
private lemma exists_measure_integral_exp_neg_mul_eq_of_pos (hβ : 0 < β) :
    ∃ ν : Measure ℝ, (∀ᵐ x ∂ν, 0 ≤ x) ∧ ν {1} = 0 ∧ ν (Iic 1) = 1 ∧ ∀ c, 0 < c →
      ∫ x, Real.exp (-(c * x)) ∂ν = Real.Gamma (β + 1) * c ^ (-β) := by
  -- the measure with density `β * x ^ (β - 1)` on `(0, ∞)`
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (β * x ^ (β - 1)) := by fun_prop
  refine ⟨(volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (β * x ^ (β - 1)),
    ?_, ?_, ?_, fun c hc ↦ ?_⟩
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using le_of_lt hx
  · exact withDensity_absolutelyContinuous _ _ (by simp)
  · have hint : IntervalIntegrable (fun x : ℝ ↦ β * x ^ (β - 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul β
    have hone : ∫ x in Ioc 0 1, β * x ^ (β - 1) = 1 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (.inl (by linarith))]
      simp [hβ.ne']
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint), hone,
      ENNReal.ofReal_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := hx.1.le
    positivity
  · rw [integral_withDensity_eq_integral_toReal_smul hmeas (by simp)]
    have h : ∀ x ∈ Ioi (0 : ℝ), (ENNReal.ofReal (β * x ^ (β - 1))).toReal • Real.exp (-(c * x)) =
        β * (x ^ (β - 1) * Real.exp (-(c * x))) := fun x hx ↦ by
      have := (mem_Ioi.1 hx).le
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hc, Real.Gamma_add_one hβ.ne', one_div,
      Real.inv_rpow hc.le, Real.rpow_neg hc.le]
    ring

/-- For `q ≥ 0`, and `β ≥ 0` unless `q = 0`, there is a measure on `[0, ∞)` with the Laplace
transform `q Γ(β + 1) c ^ (-β)`, without an atom at `1`, that gives the mass `q` to `[0, 1]`. -/
private lemma exists_measure_integral_exp_neg_mul_eq (hq : 0 ≤ q) (hβ : q ≠ 0 → 0 ≤ β) :
    ∃ ν : Measure ℝ, (∀ᵐ x ∂ν, 0 ≤ x) ∧ ν {1} = 0 ∧ ν (Iic 1) = ENNReal.ofReal q ∧
      Integrable (fun x ↦ Real.exp (-(1 * x))) ν ∧
      ∀ c, 0 < c → ∫ x, Real.exp (-(c * x)) ∂ν = q * Real.Gamma (β + 1) * c ^ (-β) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, by simp⟩
  obtain ⟨ν, hν0, hν1, hνI, hν⟩ : ∃ ν : Measure ℝ, (∀ᵐ x ∂ν, 0 ≤ x) ∧ ν {1} = 0 ∧ ν (Iic 1) = 1 ∧
      ∀ c, 0 < c → ∫ x, Real.exp (-(c * x)) ∂ν = Real.Gamma (β + 1) * c ^ (-β) := by
    rcases (hβ hq0).eq_or_lt with rfl | hβ
    · exact ⟨Measure.dirac 0, by simp [ae_dirac_eq]⟩
    · exact exists_measure_integral_exp_neg_mul_eq_of_pos hβ
  refine ⟨ENNReal.ofReal q • ν, Measure.ae_smul_measure hν0 _, by simp [hν1], by simp [hνI],
    .smul_measure (.of_integral_ne_zero ?_) ENNReal.ofReal_ne_top, fun c hc ↦ ?_⟩
  · have h := hν 1 one_pos
    rw [Real.one_rpow, mul_one] at h
    rw [h]
    exact (Real.Gamma_pos_of_pos (by linarith [hβ hq0])).ne'
  · rw [integral_smul_measure, hν c hc, ENNReal.toReal_ofReal hq, smul_eq_mul, mul_assoc]

/-! ### The Laplace transform as a function of the scale `x = c⁻¹` -/

private lemma integrableOn_exp_neg_mul_of_le {c₀ c : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c₀ * y))) (Ioi 0) μ) (hc : c₀ ≤ c) :
    IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) μ := by
  have h := TauCeti.integrable_exp_neg_mul_smul_of_le (G := fun _ ↦ (1 : ℝ))
    (by simpa using hμ.integrable) ((ae_restrict_mem measurableSet_Ioi).mono fun _ ↦ le_of_lt) hc
  simpa [IntegrableOn] using h

/-- The Laplace transform is finite on `(0, ∞)` if its value, which is `0` where the integral
diverges, is not `0` near `0⁺`. -/
private lemma integrableOn_exp_neg_mul_of_eventually_ne_zero
    (h : ∀ᶠ c in 𝓝[>] 0, ∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ ≠ 0) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) μ := by
  obtain ⟨c', hc', hc'c⟩ := (h.and (Ioc_mem_nhdsGT hc)).exists
  exact integrableOn_exp_neg_mul_of_le (.of_integral_ne_zero hc') hc'c.2

private lemma eventually_integrableOn_exp_neg_div_atTop
    (hμ : ∀ c, 0 < c → IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) μ) :
    ∀ᶠ x in atTop, IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ := by
  filter_upwards [eventually_gt_atTop 0] with x hx
  simpa only [div_eq_inv_mul] using hμ x⁻¹ (inv_pos.2 hx)

private lemma eventually_integrableOn_exp_neg_div_nhdsGT_zero {c₀ : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c₀ * y))) (Ioi 0) μ) :
    ∀ᶠ x in 𝓝[>] 0, IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ := by
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop c₀)] with x hx
  simpa only [div_eq_inv_mul] using integrableOn_exp_neg_mul_of_le hμ hx

/-- The mass of `(0, x]` is a measurable function of `x`, if the Laplace transform of `μ` is finite
at one point. -/
private lemma measurable_measureReal_Ioc {x : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ) :
    Measurable fun x ↦ μ.real (Ioc 0 x) :=
  (monotone_measureReal_Ioc (measure_Ioc_ne_top_of_integrableOn_exp_neg_mul (c := x⁻¹)
    (by simpa only [← div_eq_inv_mul] using hμ))).measurable

/-- The Laplace transform of `μ` is measurable, if it is finite at one point. -/
private lemma measurable_setIntegral_exp_neg_div {x : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ) :
    Measurable fun x ↦ ∫ y in Ioi 0, Real.exp (-(y / x)) ∂μ := by
  have : IsLocallyFiniteMeasure (μ.restrict (Ioi 0)) :=
    Measure.isLocallyFiniteMeasure_of_integrable_of_continuous (by fun_prop)
      (fun y ↦ Real.exp_pos (-(y / x))) hμ
  have h : Measurable fun p : ℝ × ℝ ↦ Real.exp (-(p.2 / p.1)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The Laplace transform is monotone in the scale. -/
private lemma setIntegral_exp_neg_div_half_mul_le {x : ℝ} (hx : 0 < x)
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ) :
    ∫ y in Ioi 0, Real.exp (-(y / (2⁻¹ * x))) ∂μ ≤ ∫ y in Ioi 0, Real.exp (-(y / x)) ∂μ := by
  refine integral_mono_of_nonneg (.of_forall fun y ↦ (Real.exp_pos _).le) hμ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have := (mem_Ioi.1 hy).le
  gcongr
  linarith

/-! ### The rescaled measures -/

/-- The image by `y ↦ y / x` of the restriction of `μ` to `(0, ∞)`, divided by `r`. -/
private noncomputable def rescale (μ : Measure ℝ) (x r : ℝ) : Measure ℝ :=
  ENNReal.ofReal r⁻¹ • (μ.restrict (Ioi 0)).map fun y ↦ y / x

private lemma ae_rescale_nonneg {x : ℝ} (hx : 0 < x) (r : ℝ) : ∀ᵐ y ∂rescale μ x r, 0 ≤ y := by
  refine Measure.ae_smul_measure ((ae_map_iff (by fun_prop) measurableSet_Ici).2 ?_) _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact div_nonneg (le_of_lt hy) hx.le

private lemma integrable_exp_neg_rescale {x : ℝ}
    (hx : IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ) (r : ℝ) :
    Integrable (fun y ↦ Real.exp (-(1 * y))) (rescale μ x r) := by
  simp only [one_mul]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 hx

private lemma integral_exp_neg_mul_rescale (c x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ y, Real.exp (-(c * y)) ∂rescale μ x r =
      (∫ y in Ioi 0, Real.exp (-(y / (c⁻¹ * x))) ∂μ) / r := by
  rw [rescale, integral_smul_measure, integral_map (by fun_prop) (by fun_prop),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm, mul_comm _ r⁻¹]

private lemma toReal_rescale_Iic_one {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    (rescale μ x r (Iic 1)).toReal = μ.real (Ioc 0 x) / r := by
  have hpre : (fun y ↦ y / x) ⁻¹' Iic 1 ∩ Ioi 0 = Ioc 0 x := by
    ext y
    simp [div_le_one hx, and_comm]
  rw [rescale, smul_apply, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)), hpre]
  simp [measureReal_def, div_eq_inv_mul, hr.le]

/-! ### The Tauberian theorem -/

/-- The common part of the Tauberian theorems at `∞` and at `0⁺`, with the scale `x = c⁻¹` as the
variable of the Laplace transform. -/
private lemma tendsto_measureReal_Ioc_div {l : Filter ℝ} [l.NeBot]
    (hl : ∀ᶠ x in l, 0 < x) (hmul : ∀ s, 0 < s → Tendsto (fun x ↦ s * x) l l)
    (hμ : ∀ᶠ x in l, IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ)
    (hR : Asymptotics.IsRegularlyVarying R β l) (hβ : -1 < β)
    (hlim : Tendsto (fun x ↦ (∫ y in Ioi 0, Real.exp (-(y / x)) ∂μ) / R x) l
      (𝓝 (q * Real.Gamma (β + 1)))) :
    Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) l (𝓝 q) := by
  have hΓ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hq : 0 ≤ q := by
    refine nonneg_of_mul_nonneg_left (ge_of_tendsto hlim ?_) hΓ
    filter_upwards [hR.eventually_pos] with x hx
    exact div_nonneg (integral_nonneg fun y ↦ (Real.exp_pos _).le) hx.le
  -- Step 1: the limit of the Laplace transform at the scale `s * x`.
  have hscale (s : ℝ) (hs : 0 < s) :
      Tendsto (fun x ↦ (∫ y in Ioi 0, Real.exp (-(y / (s * x))) ∂μ) / R x) l
        (𝓝 (q * Real.Gamma (β + 1) * s ^ β)) :=
    hR.tendsto_comp_const_mul_div hlim hs (hmul s hs)
  -- Step 2: a measure `ν` with this limit as Laplace transform.
  have hβ0 (hq0 : q ≠ 0) : 0 ≤ β := by
    obtain ⟨x, hx⟩ := hμ.exists
    exact (hR.of_tendsto_div (measurable_setIntegral_exp_neg_div hx)
      (mul_pos (hq.lt_of_ne' hq0) hΓ) hlim hmul).index_nonneg (by norm_num) two_inv_lt_one
      ((hl.and hμ).mono fun x hx ↦ setIntegral_exp_neg_div_half_mul_le hx.1 hx.2).frequently
  obtain ⟨ν, hν0, hν1, hνI, hνint, hν⟩ := exists_measure_integral_exp_neg_mul_eq hq hβ0
  -- Step 3: the continuity theorem, for the rescaled measures.
  have h : Tendsto (fun x ↦ rescale μ x (R x) (Iic 1)) l (𝓝 (ν (Iic 1))) := by
    refine tendsto_measure_Iic_of_tendsto_integral_exp_neg
      (hl.mono fun x hx ↦ ae_rescale_nonneg hx _) hν0
      (hμ.mono fun x hx ↦ integrable_exp_neg_rescale hx _) hνint (fun n ↦ ?_) hν1
    have hn : (0 : ℝ) < 1 + n := by positivity
    rw [hν _ hn, Real.rpow_neg hn.le, ← Real.inv_rpow hn.le]
    refine (hscale _ (inv_pos.2 hn)).congr' ?_
    filter_upwards [hR.eventually_pos] with x hx using (integral_exp_neg_mul_rescale _ x hx).symm
  rw [hνI] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal hq] at h'
  refine h'.congr' ?_
  filter_upwards [hl, hR.eventually_pos] with x hx hRx using toReal_rescale_Iic_one hx hRx

/-- **Karamata's theorem** for Laplace–Stieltjes transforms at `0⁺`, in both directions
[BGT87, Theorem 1.7.1]. Let `μ` be a measure on `ℝ` with a finite Laplace transform
`∫_{(0, ∞)} exp (-c y) dμ(y)` at every `c > 0`, and `R` a function that is regularly varying of
index `β > -1` at `∞`. Then `μ (0, x] / R x` tends to `q` as `x → ∞` if and only if the Laplace
transform, divided by `R c⁻¹`, tends to `q Γ(β + 1)` as `c → 0⁺`. -/
theorem tendsto_measureReal_Ioc_div_atTop_iff
    (hμ : ∀ c, 0 < c → IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) μ)
    (hR : Asymptotics.IsRegularlyVarying R β atTop) (hβ : -1 < β) :
    Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) atTop (𝓝 q) ↔
      Tendsto (fun c ↦ (∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ) / R c⁻¹) (𝓝[>] 0)
        (𝓝 (q * Real.Gamma (β + 1))) := by
  refine ⟨tendsto_setIntegral_exp_neg_mul_div_nhdsGT_zero
    (measure_Ioc_ne_top_of_integrableOn_exp_neg_mul (hμ 1 one_pos)) hR hβ, fun h ↦ ?_⟩
  refine tendsto_measureReal_Ioc_div (eventually_gt_atTop 0)
    (fun s hs ↦ tendsto_id.const_mul_atTop hs) (eventually_integrableOn_exp_neg_div_atTop hμ) hR hβ
    ?_
  simpa only [Function.comp_def, inv_inv, ← div_eq_inv_mul] using
    h.comp tendsto_inv_atTop_nhdsGT_zero

/-- **Karamata's theorem** for Laplace–Stieltjes transforms at `∞`, in both directions
[BGT87, Theorem 1.7.1']. Let `μ` be a measure on `ℝ` whose Laplace transform
`∫_{(0, ∞)} exp (-c y) dμ(y)` is finite at one point `c₀`, and `R` a function that is regularly
varying of index `β > -1` at `0⁺`. Then `μ (0, x] / R x` tends to `q` as `x → 0⁺` if and only if the
Laplace transform, divided by `R c⁻¹`, tends to `q Γ(β + 1)` as `c → ∞`. -/
theorem tendsto_measureReal_Ioc_div_nhdsGT_zero_iff {c₀ : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c₀ * y))) (Ioi 0) μ)
    (hR : Asymptotics.IsRegularlyVarying R β (𝓝[>] 0)) (hβ : -1 < β) :
    Tendsto (fun x ↦ μ.real (Ioc 0 x) / R x) (𝓝[>] 0) (𝓝 q) ↔
      Tendsto (fun c ↦ (∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ) / R c⁻¹) atTop
        (𝓝 (q * Real.Gamma (β + 1))) := by
  refine ⟨tendsto_setIntegral_exp_neg_mul_div_atTop hμ hR hβ, fun h ↦ ?_⟩
  refine tendsto_measureReal_Ioc_div self_mem_nhdsWithin
    (fun s hs _ h ↦ eventually_nhdsGT_zero_mul_left hs h)
    (eventually_integrableOn_exp_neg_div_nhdsGT_zero hμ) hR hβ ?_
  simpa only [Function.comp_def, inv_inv, ← div_eq_inv_mul] using h.comp tendsto_inv_nhdsGT_zero

/-! ### Regular variation of the Laplace transform -/

/-- A regularly varying mass has a nonnegative index. -/
private lemma index_nonneg_of_isRegularlyVarying_measureReal_Ioc {l : Filter ℝ} [l.NeBot]
    (hl : ∀ᶠ x in l, 0 < x) (hμ : ∀ s, μ (Ioc 0 s) ≠ ∞)
    (hR : Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Ioc 0 x)) β l) : 0 ≤ β := by
  refine hR.index_nonneg (by norm_num) two_inv_lt_one (Eventually.frequently ?_)
  filter_upwards [hl] with x hx using monotone_measureReal_Ioc hμ (by linarith)

/-- If the mass is regularly varying at `∞`, then the Laplace transform is finite. -/
private lemma integrableOn_exp_neg_mul_of_isRegularlyVarying_measureReal_Ioc
    (hR : Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Ioc 0 x)) β atTop) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) μ := by
  have hfin (s : ℝ) : μ (Ioc 0 s) ≠ ∞ := by
    obtain ⟨x, hx, hsx⟩ := (hR.eventually_pos.and (eventually_ge_atTop s)).exists
    exact measure_ne_top_of_subset (Ioc_subset_Ioc_right hsx)
      fun h ↦ hx.ne' (by simp [measureReal_def, h])
  have hβ := index_nonneg_of_isRegularlyVarying_measureReal_Ioc (eventually_gt_atTop 0) hfin hR
  -- the quotient of the Laplace transform by the mass has a positive limit
  have h := tendsto_setIntegral_exp_neg_mul_div_nhdsGT_zero hfin hR (by linarith)
    (by simpa using hR.tendsto_div 1 one_pos)
  have hΓ : 0 < 1 * Real.Gamma (β + 1) := by
    rw [one_mul]
    exact Real.Gamma_pos_of_pos (by linarith)
  exact integrableOn_exp_neg_mul_of_eventually_ne_zero
    ((h.eventually_ne hΓ.ne').mono fun _ hc' ↦ (div_ne_zero_iff.1 hc').1) hc

/-- The common part of the theorems at `∞` and at `0⁺`, with the direct half as a hypothesis. -/
private lemma isRegularlyVarying_measureReal_Ioc_iff {l : Filter ℝ} [l.NeBot]
    (hl : ∀ᶠ x in l, 0 < x) (hmul : ∀ s, 0 < s → Tendsto (fun x ↦ s * x) l l)
    (hμ : ∀ᶠ x in l, IntegrableOn (fun y ↦ Real.exp (-(y / x))) (Ioi 0) μ)
    (h : Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Ioc 0 x)) β l → -1 < β →
      Tendsto (fun x ↦ μ.real (Ioc 0 x) / μ.real (Ioc 0 x)) l (𝓝 1) →
        Tendsto (fun x ↦ (∫ y in Ioi 0, Real.exp (-(y / x)) ∂μ) / μ.real (Ioc 0 x)) l
          (𝓝 (Real.Gamma (β + 1)))) :
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Ioc 0 x)) β l ↔
      Asymptotics.IsRegularlyVarying (fun x ↦ ∫ y in Ioi 0, Real.exp (-(y / x)) ∂μ) β l := by
  obtain ⟨x₀, hx₀⟩ := hμ.exists
  have hU := measurable_measureReal_Ioc hx₀
  have hΓ (hβ : 0 ≤ β) : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hone {f : ℝ → ℝ} (hf : Asymptotics.IsRegularlyVarying f β l) :
      Tendsto (fun x ↦ f x / f x) l (𝓝 1) := by simpa using hf.tendsto_div 1 one_pos
  refine ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
  · have hβ : 0 ≤ β := index_nonneg_of_isRegularlyVarying_measureReal_Ioc hl
      (measure_Ioc_ne_top_of_integrableOn_exp_neg_mul (c := x₀⁻¹)
        (by simpa only [← div_eq_inv_mul] using hx₀)) hR
    exact hR.of_tendsto_div (measurable_setIntegral_exp_neg_div hx₀) (hΓ hβ)
      (h hR (by linarith) (hone hR)) hmul
  · have hβ : 0 ≤ β := hR.index_nonneg (by norm_num) two_inv_lt_one
      ((hl.and hμ).mono fun x hx ↦ setIntegral_exp_neg_div_half_mul_le hx.1 hx.2).frequently
    refine hR.of_tendsto_div hU (inv_pos.2 (hΓ hβ))
      (tendsto_measureReal_Ioc_div hl hmul hμ hR (by linarith) ?_) hmul
    simpa only [inv_mul_cancel₀ (hΓ hβ).ne'] using hone hR

/-- The equivalence at `∞`, if the Laplace transform of `μ` is finite at every `c > 0`. -/
private lemma isRegularlyVarying_measureReal_Ioc_atTop_iff_of_integrableOn
    (hμ : ∀ c, 0 < c → IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) μ) :
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Ioc 0 x)) β atTop ↔
      Asymptotics.IsRegularlyVarying (fun c ↦ ∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ) (-β)
        (𝓝[>] 0) := by
  rw [← Asymptotics.isRegularlyVarying_comp_inv_atTop_iff, neg_neg]
  simp only [← div_eq_inv_mul]
  refine isRegularlyVarying_measureReal_Ioc_iff (eventually_gt_atTop 0)
    (fun s hs ↦ tendsto_id.const_mul_atTop hs) (eventually_integrableOn_exp_neg_div_atTop hμ)
    fun hR hβ h1 ↦ ?_
  simpa only [Function.comp_def, inv_inv, one_mul, ← div_eq_inv_mul] using
    ((tendsto_measureReal_Ioc_div_atTop_iff hμ hR hβ).1 h1).comp tendsto_inv_atTop_nhdsGT_zero

/-- **Karamata's theorem** for Laplace–Stieltjes transforms, regular variation of the mass at `∞`.
For every measure `μ` on `ℝ`, `x ↦ μ (0, x]` is regularly varying of index `β` at `∞` if and only if
the Laplace transform `c ↦ ∫_{(0, ∞)} exp (-c y) dμ(y)` is regularly varying of index `-β` at `0⁺`.
In these functions, an infinite mass and a divergent integral count as `0`. -/
theorem isRegularlyVarying_measureReal_Ioc_atTop_iff :
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Ioc 0 x)) β atTop ↔
      Asymptotics.IsRegularlyVarying (fun c ↦ ∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ) (-β)
        (𝓝[>] 0) := by
  -- each side implies that the Laplace transform is finite at every `c > 0`
  refine ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
  · exact (isRegularlyVarying_measureReal_Ioc_atTop_iff_of_integrableOn fun c hc ↦
      integrableOn_exp_neg_mul_of_isRegularlyVarying_measureReal_Ioc hR hc).1 hR
  · refine (isRegularlyVarying_measureReal_Ioc_atTop_iff_of_integrableOn fun c hc ↦
      integrableOn_exp_neg_mul_of_eventually_ne_zero ?_ hc).2 hR
    exact hR.eventually_pos.mono fun _ ↦ ne_of_gt

/-- **Karamata's theorem** for Laplace–Stieltjes transforms, regular variation of the mass at `0⁺`.
If the Laplace transform of `μ` is finite at one point `c₀`, then `x ↦ μ (0, x]` is regularly
varying of index `β` at `0⁺` if and only if the Laplace transform `c ↦ ∫_{(0, ∞)} exp (-c y) dμ(y)`
is regularly varying of index `-β` at `∞`. -/
theorem isRegularlyVarying_measureReal_Ioc_nhdsGT_zero_iff {c₀ : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c₀ * y))) (Ioi 0) μ) :
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Ioc 0 x)) β (𝓝[>] 0) ↔
      Asymptotics.IsRegularlyVarying (fun c ↦ ∫ y in Ioi 0, Real.exp (-(c * y)) ∂μ) (-β)
        atTop := by
  rw [← Asymptotics.isRegularlyVarying_comp_inv_nhdsGT_zero_iff, neg_neg]
  simp only [← div_eq_inv_mul]
  refine isRegularlyVarying_measureReal_Ioc_iff self_mem_nhdsWithin
    (fun s hs _ h ↦ eventually_nhdsGT_zero_mul_left hs h)
    (eventually_integrableOn_exp_neg_div_nhdsGT_zero hμ) fun hR hβ h1 ↦ ?_
  simpa only [Function.comp_def, inv_inv, one_mul, ← div_eq_inv_mul] using
    ((tendsto_measureReal_Ioc_div_nhdsGT_zero_iff hμ hR hβ).1 h1).comp tendsto_inv_nhdsGT_zero

end MeasureTheory
