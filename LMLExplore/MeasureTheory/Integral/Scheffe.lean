/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Scheffé's lemma for functions with values in `[0, ∞]`, and on varying spaces

**Scheffé's lemma**: if almost everywhere measurable functions `f i` with values in `[0, ∞]`
converge almost everywhere to `g`, along a countably generated filter `l`, and if their integrals
converge to that of `g`, which is finite, then the real values of `f i` converge to those of `g` in
`L¹`. Tau Ceti has this statement for integrable real functions
(`TauCeti.MeasureTheory.Integral.Scheffe`). Here the integral of `f i` may be infinite for some `i`,
but it is finite eventually along `l`.

When the limit is a constant `x`, the functions may live on probability spaces that change with `i`:
if random variables `Z i ≥ 0` are, asymptotically, at least `x` in probability and at most `x` in
mean, then they converge to `x` in mean.

## Main statements

* `MeasureTheory.tendsto_eLpNorm_toReal_sub_toReal_of_tendsto_lintegral`: Scheffé's lemma for
  almost everywhere measurable functions with values in `[0, ∞]`.
* `MeasureTheory.tendsto_integral_abs_sub_of_tendsto_measureReal_le`: if integrable random variables
  `Z i ≥ 0` satisfy `P(Z i ≤ c) → 0` for every `c < x` and, eventually, `𝔼[Z i] ≤ c` for every
  `c > x`, then `𝔼|Z i - x| → 0`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α} {l : Filter ι}

/-- **Scheffé's lemma** for functions with values in `[0, ∞]`. If the functions `f i` converge
almost everywhere to `g` and their integrals converge to that of `g`, which is finite, then the real
values of `f i` converge in `L¹` to those of `g`. -/
lemma tendsto_eLpNorm_toReal_sub_toReal_of_tendsto_lintegral [l.IsCountablyGenerated]
    {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (hg : AEMeasurable g μ)
    (hg_fin : ∫⁻ x, g x ∂μ ≠ ∞) (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hint : Tendsto (fun i ↦ ∫⁻ x, f i x ∂μ) l (𝓝 (∫⁻ x, g x ∂μ))) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ (f i x).toReal - (g x).toReal) 1 μ) l (𝓝 0) := by
  -- The functions of infinite integral, which do not occur eventually, are replaced by `0`.
  obtain ⟨F, hFm, hF_fin, hF⟩ : ∃ F : ι → α → ℝ≥0∞, (∀ i, AEMeasurable (F i) μ) ∧
      (∀ i, ∫⁻ x, F i x ∂μ ≠ ∞) ∧ ∀ᶠ i in l, F i = f i := by
    refine ⟨fun i ↦ if ∫⁻ x, f i x ∂μ = ∞ then 0 else f i, fun i ↦ ?_, fun i ↦ ?_,
      (hint.eventually_ne hg_fin).mono fun i hi ↦ ite_eq_right hi⟩
    · dsimp only
      split_ifs
      exacts [aemeasurable_zero, hf i]
    · dsimp only
      split_ifs with hi
      exacts [by simp, hi]
  have hFi (i : ι) : Integrable (fun x ↦ (F i x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hFm i) (hF_fin i)
  have hgi : Integrable (fun x ↦ (g x).toReal) μ := integrable_toReal_of_lintegral_ne_top hg hg_fin
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun i ↦ (F i x).toReal) l (𝓝 (g x).toReal) := by
    filter_upwards [hlim, ae_lt_top' hg hg_fin] with x hx hgx
    exact (ENNReal.tendsto_toReal hgx.ne).comp (hx.congr' (hF.mono fun i hi ↦ congrFun hi.symm x))
  have hint' : Tendsto (fun i ↦ ∫ x, (F i x).toReal ∂μ) l (𝓝 (∫ x, (g x).toReal ∂μ)) := by
    simp only [integral_toReal (hFm _) (ae_lt_top' (hFm _) (hF_fin _)),
      integral_toReal hg (ae_lt_top' hg hg_fin)]
    exact (ENNReal.tendsto_toReal hg_fin).comp (hint.congr' (hF.mono fun i hi ↦ by simp only [hi]))
  have h := ENNReal.tendsto_ofReal (tendsto_integral_norm_sub_of_tendsto_integral hFi hgi
    (fun i ↦ ae_of_all _ fun x ↦ ENNReal.toReal_nonneg) hlim' hint')
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' (hF.mono fun i hi ↦ ?_)
  have hsub := (hFi i).sub hgi
  simp only [← hi]
  exact (ofReal_integral_norm_eq_lintegral_eNorm hsub).trans
    (eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable).symm

/-- **Convergence in mean to a constant, on varying spaces.** Let `Z i ≥ 0` be integrable random
variables on probability spaces that may change with `i`, and let `x ≥ 0`. If the probability that
`Z i ≤ c` tends to `0` for every `c < x`, and if `𝔼[Z i]` is eventually at most `c` for every
`c > x`, then `𝔼|Z i - x|` tends to `0`. -/
lemma tendsto_integral_abs_sub_of_tendsto_measureReal_le {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Z : ∀ i, Ω i → ℝ} {x : ℝ} (hx : 0 ≤ x) (hZ : ∀ᶠ i in l, Integrable (Z i) (P i))
    (hZ0 : ∀ᶠ i in l, 0 ≤ᵐ[P i] Z i)
    (h_lower : ∀ c < x, Tendsto (fun i ↦ (P i).real {ω | Z i ω ≤ c}) l (𝓝 0))
    (h_upper : ∀ c > x, ∀ᶠ i in l, ∫ ω, Z i ω ∂P i ≤ c) :
    Tendsto (fun i ↦ ∫ ω, |Z i ω - x| ∂P i) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun i ↦
    ha.trans_le (integral_nonneg fun ω ↦ abs_nonneg _), fun ε hε ↦ ?_⟩
  have hη : ∀ᶠ i in l, 2 * x * (P i).real {ω | Z i ω ≤ x - ε / 4} < ε / 4 := by
    refine Tendsto.eventually_lt_const (v := 0) (by positivity) ?_
    simpa using (h_lower (x - ε / 4) (by linarith)).const_mul (2 * x)
  filter_upwards [hZ, hZ0, hη, h_upper (x + ε / 8) (by linarith)] with i hZi hZ0i hηi hi
  set E := {ω | Z i ω ≤ x - ε / 4}
  have hE : NullMeasurableSet E (P i) :=
    nullMeasurableSet_le hZi.aestronglyMeasurable.aemeasurable aemeasurable_const
  -- `|z - x| ≤ (z - x) + 2 (x - c) + 2 x 𝟙{z ≤ c}` for `z ≥ 0` and `c ≤ x`
  have h_int : Integrable (E.indicator fun _ ↦ 2 * x) (P i) := (integrable_const _).indicator₀ hE
  have h_int' : Integrable (fun ω ↦ Z i ω + (ε / 2 - x)) (P i) := hZi.add (integrable_const _)
  calc ∫ ω, |Z i ω - x| ∂P i
  _ ≤ ∫ ω, (Z i ω + (ε / 2 - x) + E.indicator (fun _ ↦ 2 * x) ω) ∂P i := by
      refine integral_mono_ae (hZi.sub (integrable_const x)).abs (h_int'.add h_int) ?_
      filter_upwards [hZ0i] with ω (hω : 0 ≤ Z i ω)
      by_cases hωE : ω ∈ E
      · rw [Set.indicator_of_mem hωE]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [Set.indicator_of_notMem hωE]
        have : x - ε / 4 < Z i ω := not_le.1 hωE
        exact abs_le.2 ⟨by linarith, by linarith⟩
  _ = ∫ ω, Z i ω ∂P i + (ε / 2 - x) + 2 * x * (P i).real E := by
      rw [integral_add h_int' h_int, integral_add hZi (integrable_const _), integral_indicator₀ hE]
      simp [mul_comm]
  _ < ε := by linarith

end MeasureTheory
