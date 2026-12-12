/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.Null.Basic
public import Mathlib.Analysis.Asymptotics.LinearGrowth
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.MeasureTheory.Integral.EReal

/-!
# The lower rate of a process and cash-hedged e-processes

The observations are the coordinates of `ℕ → 𝓧`, with the i.i.d. laws
`Measure.infinitePi fun _ ↦ Q` and the filtration `Filtration.piLT`. The *lower rate* of a process
`E` at `Q` is the lower linear growth rate (`LinearGrowth.linearGrowthInf`) of its expected
logarithm under the i.i.d. law of `Q`, `lowerRate E Q = liminf (1/n) 𝔼_Q[log (E n)]`
(`ProbabilityTheory.lowerRate`). A *cash-hedged* e-process for a null `S₁` is an e-process for the
i.i.d. null that keeps a cash reserve: its values are at least `1/2`
(`ProbabilityTheory.IsCashHedged`). A process bounded below by a positive constant, a cash-hedged
e-process in particular, has a nonnegative lower rate at every measure.

## Main definitions

* `ProbabilityTheory.lowerRate E Q`: the lower linear growth rate `liminf (1/n) 𝔼_Q[log (E n)]`
  of the expected logarithm of `E` under the i.i.d. law of `Q`.
* `ProbabilityTheory.IsCashHedged E S₁`: `E` is an e-process for the i.i.d. null of `S₁`, in the
  filtration `Filtration.piLT`, with values at least `1/2`.

## Main statements

* `ProbabilityTheory.lowerRate_mono`, `ProbabilityTheory.lowerRate_le_of_const_mul_le`: a process
  at least `E`, or at least `c * E` for a constant `0 < c < ∞`, has a lower rate at least that
  of `E`.
* `ProbabilityTheory.lowerRate_nonneg_of_const_le`,
  `ProbabilityTheory.IsCashHedged.lowerRate_nonneg`: a process at least a constant `c ≠ 0`, and a
  cash-hedged e-process, have a nonnegative lower rate at every measure.
* `ProbabilityTheory.IsEProcess.isCashHedged_inv_two_add_inv_two_mul`: `1/2 + E/2` is cash-hedged
  for every e-process `E` for the i.i.d. null.

## Implementation notes

[Ram26] calls `lowerRate E Q` the lower expected growth rate `g_E(Q)`. The definitions are adapted
from `growthRate` and `IsCashHedged` of `Ramdas2026Complete/Ram2026/Defs.lean`, and the statement
of `ProbabilityTheory.IsCashHedged.lowerRate_nonneg` from `IsCashHedged.growthRate_nonneg` of
`Ramdas2026Complete/Ram2026/Proposition3_27.lean` (commit `de071d9`), in the paper project
`RemyDegenne/Ramdas2026Complete`, rewritten on the API of LMLExplore.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}
  {E F : ℕ → (ℕ → 𝓧) → ℝ≥0∞} {Q : Measure 𝓧}

/-! ### The lower rate -/

variable (E Q) in
/-- **The lower rate** of a process `E` at `Q` [Ram26, §3.6]: the lower linear growth rate
`liminf (1/n) 𝔼_Q[log (E n)]` of its expected logarithm under the i.i.d. law of `Q`. -/
noncomputable def lowerRate : EReal :=
  LinearGrowth.linearGrowthInf fun n ↦
    ∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)

variable (E Q) in
lemma lowerRate_def : lowerRate E Q = LinearGrowth.linearGrowthInf fun n ↦
    ∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
  (rfl)

variable (E Q) in
/-- The lower rate is the `liminf` of `(1/n) 𝔼_Q[log (E n)]` under the i.i.d. law of `Q`. -/
lemma lowerRate_eq_liminf : lowerRate E Q = liminf (fun n : ℕ ↦
    (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop :=
  (rfl)

variable (E) in
/-- The lower rate at a measure that is not a probability measure is `0`. -/
lemma lowerRate_of_not_isProbabilityMeasure (hQ : ¬ IsProbabilityMeasure Q) :
    lowerRate E Q = 0 := by
  simp [lowerRate_def, LinearGrowth.linearGrowthInf_const,
    Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ Q) (i := 0) hQ]

/-- **Monotonicity of the lower rate.** If `E ≤ F` pointwise, the lower rate of `F` is at least
that of `E`. -/
@[gcongr]
theorem lowerRate_mono (hEF : ∀ n ω, E n ω ≤ F n ω) : lowerRate E Q ≤ lowerRate F Q :=
  LinearGrowth.linearGrowthInf_monotone fun n ↦ eintegral_mono fun ω ↦ ENNReal.log_le_log (hEF n ω)

/-- **The lower rate up to a constant factor.** If `c * E ≤ F` for a constant `0 < c < ∞`, then
the lower rate of `F` is at least that of `E`, for `E` almost everywhere measurable under the
i.i.d. law of `Q`. -/
theorem lowerRate_le_of_const_mul_le {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (hE : ∀ n, AEMeasurable (E n) (Measure.infinitePi fun _ : ℕ ↦ Q))
    (hEF : ∀ n ω, c * E n ω ≤ F n ω) : lowerRate E Q ≤ lowerRate F Q := by
  by_cases hQ : IsProbabilityMeasure Q
  swap
  · rw [lowerRate_of_not_isProbabilityMeasure E hQ, lowerRate_of_not_isProbabilityMeasure F hQ]
  -- a constant does not change the growth rate, and `log (F n) ≥ log (E n) + log c`
  rw [lowerRate_def, lowerRate_def]
  refine (LinearGrowth.linearGrowthInf_le_of_eventually_le
    (v := fun n ↦ (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) +
      Real.log c.toReal) (b := ((-Real.log c.toReal : ℝ) : EReal)) (EReal.coe_ne_top _)
    (.of_forall fun n ↦ ?_)).trans (LinearGrowth.linearGrowthInf_monotone fun n ↦ ?_)
  · rw [EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]
  rw [← ENNReal.log_pos_real hc₀ hc, ← eintegral_log_const_mul hc₀ hc (hE n)]
  exact eintegral_mono fun ω ↦ ENNReal.log_le_log (hEF n ω)

/-- The constant process `1` has lower rate `0`. -/
@[simp]
lemma lowerRate_one : lowerRate (1 : ℕ → (ℕ → 𝓧) → ℝ≥0∞) Q = 0 := by
  simp [lowerRate_def, LinearGrowth.linearGrowthInf_const]

/-- A process at least a constant `c ≠ 0` has a nonnegative lower rate at every measure. -/
theorem lowerRate_nonneg_of_const_le {c : ℝ≥0∞} (hc : c ≠ 0) (hE : ∀ n ω, c ≤ E n ω) :
    0 ≤ lowerRate E Q := by
  -- compare with the constant process `1`, up to the factor `min c 1`
  rw [← lowerRate_one (Q := Q)]
  exact lowerRate_le_of_const_mul_le (c := min c 1) (lt_min (pos_iff_ne_zero.2 hc) one_pos).ne'
    ((min_le_right c 1).trans_lt ENNReal.one_lt_top).ne (fun _ ↦ aemeasurable_const)
    fun n ω ↦ by simpa using (min_le_left c 1).trans (hE n ω)

/-! ### Cash-hedged e-processes -/

/-- **A cash-hedged e-process** [Ram26, §3.6]: an e-process for the i.i.d. null of `S₁`, in the
filtration `Filtration.piLT` of the observations, that keeps a cash reserve: its values are at
least `1/2`. -/
structure IsCashHedged (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (S₁ : Set (Measure 𝓧)) : Prop where
  /-- A cash-hedged process is an e-process for the i.i.d. null. -/
  isEProcess : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)
  /-- A cash-hedged process keeps a cash reserve: its values are at least `1/2`. -/
  inv_two_le (n : ℕ) (ω : ℕ → 𝓧) : 2⁻¹ ≤ E n ω

/-- A process is cash-hedged if and only if it is an e-process for the i.i.d. null with values at
least `1/2`. -/
theorem isCashHedged_iff : IsCashHedged E S₁ ↔
    IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧ ∀ n ω, 2⁻¹ ≤ E n ω :=
  ⟨fun h ↦ ⟨h.isEProcess, h.inv_two_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Hedging an e-process.** Keeping half of the wealth in cash and betting the other half on an
e-process `E` for the i.i.d. null, `1/2 + E/2`, gives a cash-hedged e-process. -/
theorem IsEProcess.isCashHedged_inv_two_add_inv_two_mul
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)) :
    IsCashHedged (fun n ω ↦ 2⁻¹ + 2⁻¹ * E n ω) S₁ :=
  ⟨hE.inv_two_add_inv_two_mul (measure_univ_le_one_of_mem_iidNull S₁), fun _ _ ↦ le_self_add⟩

/-- The constant process `1` is cash-hedged. -/
theorem isCashHedged_one : IsCashHedged (1 : ℕ → (ℕ → 𝓧) → ℝ≥0∞) S₁ :=
  ⟨isEProcess_one _ (measure_univ_le_one_of_mem_iidNull S₁), fun _ _ ↦ by
    rw [Pi.one_apply, Pi.one_apply]
    exact ENNReal.inv_le_one.2 one_le_two⟩

/-- A cash-hedged e-process has a nonnegative lower rate at every measure. -/
theorem IsCashHedged.lowerRate_nonneg (hE : IsCashHedged E S₁) (Q : Measure 𝓧) :
    0 ≤ lowerRate E Q :=
  lowerRate_nonneg_of_const_le (by simp) hE.inv_two_le

end ProbabilityTheory
