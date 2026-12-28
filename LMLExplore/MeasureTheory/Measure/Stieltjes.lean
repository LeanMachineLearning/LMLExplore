/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.Cadlag

/-!
# Stieltjes functions are càdlàg, and their finite sums

Mathlib's `StieltjesFunction` bundles the monotone and right-continuous real functions of a linear
order. They have left limits, so they are càdlàg, in the sense of Mathlib's `IsCadlag`. This file
also computes the values of a finite sum of Stieltjes functions and of a multiple of a Stieltjes
function, and the measure of a finite sum.

## Main statements

* `StieltjesFunction.isCadlag`: a Stieltjes function is càdlàg.
* `StieltjesFunction.smul_apply`, `StieltjesFunction.sum_apply`: the values of `c • f` and
  of `∑ i ∈ s, f i`.
* `StieltjesFunction.measure_sum`: the measure of a finite sum is the sum of the measures.
-/

public section

open MeasureTheory
open scoped NNReal

namespace StieltjesFunction

variable {R ι : Type*} [LinearOrder R] [TopologicalSpace R]

/-- A Stieltjes function is right-continuous with left limits. -/
theorem isCadlag [OrderTopology R] (f : StieltjesFunction R) : IsCadlag f where
  isRightContinuous := isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous
  tendsto_nhdsLT x := ⟨_, f.mono.tendsto_leftLim x⟩

/-- The values of a multiple of a Stieltjes function. -/
@[simp]
protected theorem smul_apply (c : ℝ≥0) (f : StieltjesFunction R) (x : R) :
    (c • f) x = c * f x :=
  -- the scalar multiplication is defined by its values
  rfl

/-- The values of a finite sum of Stieltjes functions. -/
@[simp]
protected theorem sum_apply (s : Finset ι) (f : ι → StieltjesFunction R) (x : R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- The measure of a finite sum of Stieltjes functions is the sum of their measures. -/
@[simp]
theorem measure_sum [OrderTopology R] [CompactIccSpace R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] [DenselyOrdered R] (s : Finset ι) (f : ι → StieltjesFunction R) :
    (∑ i ∈ s, f i).measure = ∑ i ∈ s, (f i).measure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end StieltjesFunction
