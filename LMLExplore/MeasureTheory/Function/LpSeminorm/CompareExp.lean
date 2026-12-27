/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Convergence of uniformly bounded functions in `Lᵖ`

For functions bounded by one constant, convergence to zero in `L^q` implies convergence to zero in
`Lᵖ` for every exponent `p` with `q ≤ p < ∞`, on every measure space. In the other direction, from a
large exponent to a small one, no bound on the functions is needed but the measure has to be finite
(`TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm`).

## Main statements

* `LMLExplore.tendsto_eLpNorm_of_tendsto_eLpNorm_of_ae_norm_le`: if eventually `‖F i‖ ≤ C` almost
  everywhere, and `F i` tends to `0` in `L^q`, then it tends to `0` in `Lᵖ`, for `0 < q ≤ p < ∞`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace LMLExplore

/-- **Convergence to zero of uniformly bounded functions, from a small exponent to a large one**:
if `‖F i‖ ≤ C` almost everywhere, eventually along `l`, and `eLpNorm (F i) q μ` tends to `0`, then
`eLpNorm (F i) p μ` tends to `0` for every `p` with `q ≤ p < ∞`, where `q ≠ 0`. The measure is
arbitrary. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_of_ae_norm_le {α E ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] {l : Filter ι} {F : ι → α → E} {p q : ℝ≥0∞}
    (hq : q ≠ 0) (hqp : q ≤ p) (hp : p ≠ ∞) {C : ℝ}
    (hF : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C) (h : Tendsto (fun i ↦ eLpNorm (F i) q μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) p μ) l (𝓝 0) := by
  have hq' : q ≠ ∞ := ne_top_of_le_ne_top hp hqp
  -- `‖F i‖ ≤ (K ‖F i‖) ^ r` for the ratio `r` of the exponents and `K = |C| ^ ((1 - r) / r)`
  have hqp1 : q / p ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  set r : ℝ := (q / p).toReal
  have hr0 : 0 < r := ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hq, hp⟩)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hqp1)
  have hr1 : r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hqp1)
  set K : ℝ := |C| ^ ((1 - r) / r)
  have hK : K ^ r = |C| ^ (1 - r) := by
    rw [← Real.rpow_mul (abs_nonneg C), div_mul_cancel₀ _ hr0.ne']
  have hle : ∀ᶠ i in l, eLpNorm (F i) p μ ≤ (‖K‖ₑ * eLpNorm (F i) q μ) ^ r := by
    filter_upwards [hF, h.eventually_lt_const ENNReal.zero_lt_top] with i hi hi'
    have hm := aestronglyMeasurable_of_eLpNorm_ne_top hi'.ne
    have hK' : ‖K‖ₑ * eLpNorm (F i) q μ = eLpNorm (K • fun x ↦ ‖F i x‖) q μ := by
      rw [eLpNorm_const_smul, eLpNorm_norm _ hm]
    rw [hK']
    refine TauCeti.eLpNorm_le_eLpNorm_rpow hr0.le hm ?_ (hi.mono fun x hx ↦ ?_)
    · rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hqp1), div_eq_mul_inv,
        mul_right_comm]
      simp [ENNReal.mul_inv_cancel hq hq']
    · calc ‖F i x‖
      _ = ‖F i x‖ ^ (1 - r) * ‖F i x‖ ^ r := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.2 hr1) hr0.le, sub_add_cancel,
          Real.rpow_one]
      _ ≤ |C| ^ (1 - r) * ‖F i x‖ ^ r := by
        gcongr
        exact hx.trans (le_abs_self C)
      _ = ‖(K • fun x ↦ ‖F i x‖) x‖ ^ r := by
        simp only [Pi.smul_apply, norm_smul, norm_norm]
        rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _), hK]
  have hlim := (ENNReal.continuous_rpow_const (y := r)).tendsto _ |>.comp
    (ENNReal.Tendsto.const_mul h (.inr (eNorm_ne_top (x := K))))
  rw [mul_zero, ENNReal.zero_rpow_of_pos hr0] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) hle

end LMLExplore
