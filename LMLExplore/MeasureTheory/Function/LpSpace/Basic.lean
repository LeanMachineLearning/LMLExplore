/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Representatives of finite linear combinations in `Lᵖ`

If the elements `F i` of `Lᵖ` are almost everywhere equal to functions `f i`, a finite linear
combination of the `F i` is almost everywhere equal to the same linear combination of the `f i`.

## Main statements

* `MeasureTheory.Lp.coeFn_sum_smul_ae_eq_of_ae_eq`: the representative of `∑ i ∈ s, c i • F i`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- If `F i` is almost everywhere equal to `f i` for every `i` in a finite set `s`, then
`∑ i ∈ s, c i • F i` is almost everywhere equal to `x ↦ ∑ i ∈ s, c i • f i x`. -/
theorem coeFn_sum_smul_ae_eq_of_ae_eq {α E 𝕜 ι : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {s : Finset ι} {F : ι → Lp E p μ} {f : ι → α → E} (c : ι → 𝕜)
    (h : ∀ i ∈ s, F i =ᵐ[μ] f i) :
    ⇑(∑ i ∈ s, c i • F i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i • f i x := by
  have hc : ∀ᵐ x ∂μ, ∀ i ∈ s, (c i • F i) x = c i • f i x :=
    (ae_ball_iff s.countable_toSet).2 fun i hi ↦ coeFn_smul_ae_eq_of_ae_eq (c i) (h i hi)
  filter_upwards [coeFn_fun_finsetSum s fun i ↦ c i • F i, hc] with x hx hcx
  rw [hx, Finset.sum_congr rfl hcx]

end MeasureTheory.Lp
