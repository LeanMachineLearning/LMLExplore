/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EVariable
public import LMLExplore.Probability.Martingale.CondEVariable
public import Mathlib.Probability.ConditionalProbability
import LeanMachineLearning.ForMathlib.Probability.ConditionalProbability

/-!
# Conditional e-variables are the e-variables of the conditional null

For a σ-algebra `m` on `Ω` and a null `S : Set (Measure Ω)`, the conditional null `condNull m S`
is the set of the conditional laws `P[|s]` of the members `P ∈ S` given the `m`-measurable sets
`s` with `P s ≠ 0`. A measurable `X : Ω → ℝ≥0∞` is a conditional e-variable given `m` for `S`,
`∫⁻ ω in s, X ω ∂P ≤ P s` for every `P ∈ S` and every `m`-measurable `s`, exactly when it is an
e-variable for `condNull m S`, with no hypothesis on the null and none on `m`: on a set of infinite
measure the conditional law is `0`, and both sides hold there. Conditional e-variables are thus the
e-variables of one null, and the theory of e-variables applies to them: they form a convex set,
closed under `liminf`.

For a null of probability measures, conditioning on `univ` returns the member, so the null is
contained in its conditional null, and the conditional null given the trivial σ-algebra `⊥` is the
null itself: the conditional e-variables given `⊥` are the e-variables. For a null of finite
measures, every member of the conditional null is a probability measure, the exact conditional
e-variables are the exact e-variables of the conditional null, and the conditional null has the
quasi-sure filter of the null.

## Main definitions

* `ProbabilityTheory.condNull m S`: the conditional laws `P[|s]` of the members `P ∈ S` given the
  `m`-measurable sets `s` with `P s ≠ 0`.

## Main statements

* `ProbabilityTheory.isCondEVar_iff_isEVar_condNull`: `X` is a conditional e-variable given `m`
  for `S` exactly when it is an e-variable for `condNull m S`.
* `ProbabilityTheory.isExactCondEVar_iff_isExactEVar_condNull`: for a null of finite measures,
  the same for exact conditional e-variables and exact e-variables.
* `ProbabilityTheory.condNull_bot`, `ProbabilityTheory.isCondEVar_bot_iff`: for a null of
  probability measures, the conditional null given `⊥` is the null, and the conditional
  e-variables given `⊥` are the e-variables.
* `ProbabilityTheory.quasiSure_condNull`: for a null of finite measures, the conditional null has
  the quasi-sure filter of the null.
* `ProbabilityTheory.convex_isCondEVar`, `ProbabilityTheory.isCondEVar_liminf`: the conditional
  e-variables form a convex set, closed under `liminf`.

-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {m m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  {S T : Set (Measure Ω)} {P μ : Measure Ω} {X : Ω → ℝ≥0∞} {s : Set Ω}

/-- The conditional null of `S` given the σ-algebra `m`: the conditional laws `P[|s]` of the
members `P ∈ S` given the `m`-measurable sets `s` with `P s ≠ 0`. -/
def condNull (m : MeasurableSpace Ω) (S : Set (@Measure Ω mΩ)) : Set (@Measure Ω mΩ) :=
  {μ | ∃ P ∈ S, ∃ s, MeasurableSet[m] s ∧ P s ≠ 0 ∧ P[|s] = μ}

theorem condNull_def (m : MeasurableSpace Ω) (S : Set (@Measure Ω mΩ)) :
    condNull m S = {μ | ∃ P ∈ S, ∃ s, MeasurableSet[m] s ∧ P s ≠ 0 ∧ P[|s] = μ} := (rfl)

@[simp]
theorem mem_condNull : μ ∈ condNull m S ↔ ∃ P ∈ S, ∃ s, MeasurableSet[m] s ∧ P s ≠ 0 ∧ P[|s] = μ :=
  Iff.rfl

/-- The conditional law of a member given an `m`-measurable set of nonzero measure belongs to the
conditional null. -/
theorem cond_mem_condNull (hP : P ∈ S) (hs : MeasurableSet[m] s) (hPs : P s ≠ 0) :
    P[|s] ∈ condNull m S :=
  ⟨P, hP, s, hs, hPs, rfl⟩

/-- The conditional null grows with the σ-algebra and with the null. -/
@[gcongr]
theorem condNull_mono (hm : m' ≤ m) (hST : S ⊆ T) : condNull m' S ⊆ condNull m T := by
  rintro _ ⟨P, hP, s, hs, hPs, rfl⟩
  exact cond_mem_condNull (hST hP) (hm s hs) hPs

@[simp]
theorem condNull_empty : condNull m (∅ : Set (Measure Ω)) = ∅ := by
  ext
  simp

theorem condNull_union : condNull m (S ∪ T) = condNull m S ∪ condNull m T := by
  ext
  simp only [mem_condNull, mem_union]
  grind

/-- Every member of a conditional null has mass at most one, for every null. -/
theorem measure_univ_le_one_of_mem_condNull (hμ : μ ∈ condNull m S) : μ univ ≤ 1 := by
  obtain ⟨P, -, s, -, -, rfl⟩ := hμ
  exact prob_le_one

/-- For a null of finite measures, the members of the conditional null are probability
measures. -/
theorem isProbabilityMeasure_of_mem_condNull (hS : ∀ P ∈ S, IsFiniteMeasure P)
    (hμ : μ ∈ condNull m S) : IsProbabilityMeasure μ := by
  obtain ⟨P, hP, s, -, hPs, rfl⟩ := hμ
  have := hS P hP
  exact cond_isProbabilityMeasure hPs

/-- For a null of probability measures, the conditional null given the trivial σ-algebra is the
null itself. -/
theorem condNull_bot (hS : ∀ P ∈ S, IsProbabilityMeasure P) : condNull ⊥ S = S := by
  ext μ
  refine ⟨?_, fun hμ ↦ ?_⟩
  · rintro ⟨P, hP, s, hs, hPs, rfl⟩
    have := hS P hP
    -- the `⊥`-measurable sets are `∅` and `univ`, and `P ∅ = 0`
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
    · exact absurd measure_empty hPs
    · rwa [cond_univ]
  · have := hS μ hμ
    simpa using cond_mem_condNull (m := ⊥) hμ MeasurableSet.univ (NeZero.ne (μ univ))

/-- A null of probability measures is contained in its conditional null given every
σ-algebra. -/
theorem subset_condNull (hS : ∀ P ∈ S, IsProbabilityMeasure P) : S ⊆ condNull m S :=
  (condNull_bot hS).symm.subset.trans (condNull_mono bot_le subset_rfl)

/-- **Conditional e-variables are the e-variables of the conditional null.** A function `X` is a
conditional e-variable given `m` for `S` exactly when it is an e-variable for `condNull m S`, for
every null and every σ-algebra `m`. -/
theorem isCondEVar_iff_isEVar_condNull : IsCondEVar X m S ↔ IsEVar X (condNull m S) := by
  refine ⟨fun hX ↦ ⟨hX.measurable, ?_⟩, fun hX ↦ ⟨hX.measurable, fun P hP s hs ↦ ?_⟩⟩
  · rintro _ ⟨P, hP, s, hs, -, rfl⟩
    rw [lintegral_cond]
    calc (P s)⁻¹ * ∫⁻ ω in s, X ω ∂P ≤ (P s)⁻¹ * P s := by
          gcongr
          exact hX.setLIntegral_le P hP s hs
      _ ≤ 1 := ENNReal.inv_mul_le_one _
  · rcases eq_or_ne (P s) 0 with hPs | hPs
    · simp [Measure.restrict_eq_zero.2 hPs]
    rcases eq_or_ne (P s) ∞ with hPs_top | hPs_top
    · simp [hPs_top]
    have h := hX.lintegral_le_one (cond_mem_condNull hP hs hPs)
    rwa [lintegral_cond, ENNReal.inv_mul_le_iff hPs hPs_top, mul_one] at h

/-- For a null of finite measures, a function `X` is an exact conditional e-variable given `m`
for `S` exactly when it is an exact e-variable for `condNull m S`. -/
theorem isExactCondEVar_iff_isExactEVar_condNull (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    IsExactCondEVar X m S ↔ IsExactEVar X (condNull m S) := by
  rw [isExactEVar_iff]
  refine ⟨fun hX ↦ ⟨hX.measurable, ?_⟩, fun hX ↦ ⟨hX.1, fun P hP s hs ↦ ?_⟩⟩
  · rintro _ ⟨P, hP, s, hs, hPs, rfl⟩
    have := hS P hP
    rw [lintegral_cond, hX.setLIntegral_eq P hP s hs]
    exact ENNReal.inv_mul_cancel hPs (measure_ne_top P s)
  · have := hS P hP
    rcases eq_or_ne (P s) 0 with hPs | hPs
    · simp [Measure.restrict_eq_zero.2 hPs, hPs]
    have h := hX.2 _ (cond_mem_condNull hP hs hPs)
    rw [lintegral_cond] at h
    rw [← ENNReal.mul_inv_cancel_left hPs (measure_ne_top P s) (b := ∫⁻ ω in s, X ω ∂P), h, mul_one]

/-- For a null of probability measures, the conditional e-variables given the trivial
σ-algebra are exactly the e-variables. -/
theorem isCondEVar_bot_iff (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    IsCondEVar X ⊥ S ↔ IsEVar X S := by
  rw [isCondEVar_iff_isEVar_condNull, condNull_bot hS]

/-! ### The quasi-sure filter -/

/-- A property that holds quasi-surely for a null holds quasi-surely for its conditional null. -/
theorem quasiSure_condNull_le : quasiSure (condNull m S) ≤ quasiSure S := by
  refine quasiSure_le_iff.2 ?_
  rintro _ ⟨P, hP, s, -, -, rfl⟩
  exact cond_absolutelyContinuous.ae_le.trans (ae_le_quasiSure hP)

/-- For a null of finite measures, the conditional null has the quasi-sure filter of the null. -/
theorem quasiSure_condNull (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    quasiSure (condNull m S) = quasiSure S := by
  refine quasiSure_condNull_le.antisymm (quasiSure_le_iff.2 fun P hP ↦ ?_)
  have := hS P hP
  rcases eq_or_ne (P univ) 0 with hP0 | hP0
  · simp [Measure.measure_univ_eq_zero.1 hP0]
  -- `P` is absolutely continuous with respect to its conditional law given `univ`
  exact absolutelyContinuous_cond_univ.ae_le.trans
    (ae_le_quasiSure (cond_mem_condNull hP MeasurableSet.univ hP0))

/-! ### Consequences of the theory of e-variables -/

/-- The conditional e-variables given `m` for `S` form a convex set. -/
theorem convex_isCondEVar (m : MeasurableSpace Ω) (S : Set (@Measure Ω mΩ)) :
    Convex ℝ≥0∞ {X : Ω → ℝ≥0∞ | IsCondEVar X m S} := by
  simpa only [isCondEVar_iff_isEVar_condNull] using convex_isEVar (condNull m S)

/-- The `liminf` of a sequence of conditional e-variables given `m` for `S` is a conditional
e-variable. -/
theorem isCondEVar_liminf {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, IsCondEVar (X n) m S) :
    IsCondEVar (fun ω ↦ liminf (X · ω) atTop) m S :=
  isCondEVar_iff_isEVar_condNull.2 (isEVar_liminf fun n ↦ isCondEVar_iff_isEVar_condNull.1 (hX n))

end ProbabilityTheory
