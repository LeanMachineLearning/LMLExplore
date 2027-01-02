/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Integrability and likelihood ratios under exponential tilts

The integrability of `exp g` under the tilt `μ.tilted f` is that of `exp (f + g)` under `μ`, and if
`f` is almost surely bounded above, then the functions integrable under `μ` are integrable under the
tilt.

For `μ ≪ ν` and a function `f`, the integral of the likelihood ratio `μ.rnDeriv ν` under the tilt
`ν.tilted f` compares the exponential moments of `f` under `μ` and `ν`.

## Main statements

* `MeasureTheory.integrable_exp_tilted_iff`: if `exp f` is integrable under `μ`, then `exp g` is
  integrable under `μ.tilted f` if and only if `exp (f + g)` is integrable under `μ`.
* `MeasureTheory.Integrable.tilted_of_ae_le`: if `f ≤ C` almost surely, a function integrable under
  `μ` is integrable under `μ.tilted f`.
* `MeasureTheory.lintegral_rnDeriv_tilted`: the integral of `μ.rnDeriv ν` under `ν.tilted f` is
  `(∫⁻ exp f ∂μ) / ∫⁻ exp f ∂ν`.
* `MeasureTheory.lintegral_rnDeriv_tilted_le_one_iff`: it is at most `1` if and only if the
  exponential moment of `f` under `μ` is at most that under `ν`.
-/

public section

open Real
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} {f : α → ℝ}

/-- If `exp f` is integrable under `μ`, then `exp g` is integrable under the tilt of `μ` by `f` if
and only if `exp (f + g)` is integrable under `μ`. -/
lemma integrable_exp_tilted_iff {g : α → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ) :
    Integrable (fun x ↦ exp (g x)) (μ.tilted f) ↔ Integrable (fun x ↦ exp ((f + g) x)) μ := by
  simp only [integrable_tilted_iff hf, smul_eq_mul, ← exp_add, Pi.add_apply]

/-- If `f` is almost surely bounded above under `μ`, every function integrable under `μ` is
integrable under the tilt of `μ` by `f`. -/
lemma Integrable.tilted_of_ae_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α → E}
    {C : ℝ} (hg : Integrable g μ) (hf : ∀ᵐ x ∂μ, f x ≤ C) : Integrable g (μ.tilted f) := by
  by_cases h_int : Integrable (fun x ↦ exp (f x)) μ
  · refine (integrable_tilted_iff h_int g).2 (hg.bdd_smul (exp C) h_int.aestronglyMeasurable ?_)
    filter_upwards [hf] with x hx
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 hx
  · simp [tilted_of_not_integrable h_int]

/-- The integral of the likelihood ratio of `μ ≪ ν` under the tilt of `ν` by `f` is the ratio of the
exponential moments of `f` under `μ` and `ν`. It is `0` when `exp f` is not `ν`-integrable. -/
theorem lintegral_rnDeriv_tilted [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν)
    (hf : AEMeasurable f ν) :
    ∫⁻ x, μ.rnDeriv ν x ∂(ν.tilted f) =
      (∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ) / ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂ν := by
  by_cases h_int : Integrable (fun x ↦ exp (f x)) ν
  swap
  · have h_top := not_ne_iff.1 <| (lintegral_ofReal_ne_top_iff_integrable
      hf.exp.aestronglyMeasurable (ae_of_all _ fun _ ↦ (exp_pos _).le)).not.2 h_int
    rw [tilted_of_not_integrable h_int, lintegral_zero_measure, h_top, ENNReal.div_top]
  rcases eq_zero_or_neZero ν with rfl | hν
  · simp [Measure.absolutelyContinuous_zero_iff.1 hμν]
  have h_pos := integral_exp_pos h_int
  simp_rw [lintegral_tilted, ENNReal.ofReal_div_of_pos h_pos, div_eq_mul_inv, mul_right_comm _ _⁻¹]
  rw [lintegral_mul_const'' _ (by fun_prop), ← lintegral_rnDeriv_mul hμν (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  simp_rw [mul_comm (μ.rnDeriv ν _)]

/-- The likelihood ratio of `μ ≪ ν` has integral at most `1` under the tilt of `ν` by `f` if and
only if the exponential moment of `f` under `μ` is at most that under `ν`. -/
theorem lintegral_rnDeriv_tilted_le_one_iff [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν)
    (hf : AEMeasurable f ν) :
    ∫⁻ x, μ.rnDeriv ν x ∂(ν.tilted f) ≤ 1 ↔
      ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂ν := by
  rw [lintegral_rnDeriv_tilted hμν hf, ENNReal.div_le_iff_le_mul (.inr ENNReal.one_ne_top)
    (.inr one_ne_zero), one_mul]

end MeasureTheory
