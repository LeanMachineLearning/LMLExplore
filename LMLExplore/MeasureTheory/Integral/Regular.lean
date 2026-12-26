/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-!
# Masses of open sets and integrals of compactly supported functions

On a locally compact regular space, the mass of an open set for a measure that is inner regular for
compact sets is approximated by the integrals of continuous functions with compact support in this
set and values in `[0, 1]`. Mathlib's `IsOpen.measure_eq_biSup_integral_continuous` is a similar
statement for a finite measure on a normal Hausdorff space, with functions that vanish outside the
open set but whose support need not be compact.

## Main statements

* `IsOpen.exists_compactlySupported_measureReal_sub_integral_lt`: for `U` open of finite mass and
  `η > 0`, some `χ : C_c(X, ℝ)` with support in `U` and values in `[0, 1]` satisfies
  `μ.real U - ∫ x, χ x ∂μ < η`. The measure `μ` is finite on compact sets, and inner regular for
  compact sets on the measurable sets of finite mass.
-/

public section

open MeasureTheory Set
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X]
  {mX : MeasurableSpace X} [OpensMeasurableSpace X] {μ : Measure X}

/-- On a locally compact regular space, let `μ` be a measure finite on compact sets, and inner
regular for compact sets on the measurable sets of finite mass. The mass of an open set `U` with
`μ U ≠ ∞` is approximated by the integrals of the continuous functions with compact support in `U`
and values in `[0, 1]`. -/
theorem IsOpen.exists_compactlySupported_measureReal_sub_integral_lt
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] {U : Set X} (hU : IsOpen U)
    (hμU : μ U ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ χ : C_c(X, ℝ), tsupport χ ⊆ U ∧ (∀ x, χ x ∈ Icc 0 1) ∧ μ.real U - ∫ x, χ x ∂μ < η := by
  obtain ⟨K, hKU, hK, hKη⟩ := hU.measurableSet.exists_isCompact_lt_add hμU
    (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨χ, hχ1, hχU, hχ⟩ :
      ∃ χ : C_c(X, ℝ), EqOn χ 1 K ∧ tsupport χ ⊆ U ∧ ∀ x, χ x ∈ Icc 0 1 :=
    let ⟨χ, hχ1, hχc, hχU, hχ⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    ⟨⟨χ, hχc⟩, hχ1, hχU, hχ⟩
  refine ⟨χ, hχU, hχ, sub_lt_iff_lt_add'.2 (ENNReal.toReal_lt_of_lt_ofReal ?_)⟩
  rw [ENNReal.ofReal_add (integral_nonneg fun x ↦ (hχ x).1) hη.le]
  refine hKη.trans_le ?_
  gcongr
  exact χ.integrable.measure_le_integral (.of_forall fun x ↦ (hχ x).1) fun x hx ↦ (hχ1 hx).ge
