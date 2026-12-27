/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Scheffé's lemma for functions with values in `[0, ∞]`

**Scheffé's lemma**: if almost everywhere measurable functions `f i` with values in `[0, ∞]`
converge almost everywhere to `g`, along a countably generated filter `l`, and if their integrals
converge to that of `g`, which is finite, then the real values of `f i` converge to those of `g` in
`L¹`. Tau Ceti has this statement for integrable real functions
(`TauCeti.MeasureTheory.Integral.Scheffe`). Here the integral of `f i` may be infinite for some `i`,
but it is finite eventually along `l`.

## Main statements

* `MeasureTheory.tendsto_eLpNorm_toReal_sub_toReal_of_tendsto_lintegral`: Scheffé's lemma for
  almost everywhere measurable functions with values in `[0, ∞]`.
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

end MeasureTheory
