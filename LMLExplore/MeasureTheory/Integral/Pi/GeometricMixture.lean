/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Integral.Pi.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Algebra.Order.Rearrangement
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Integrals over a product measure from bounds with geometric mixtures

Let `S z`, for `z` in a finite type, be finite measures, and `t i z`, `i : ι`, nonnegative functions
of integral at most one for `S z`, almost everywhere measurable. Let `X` be a nonnegative function
on the product space, not necessarily measurable, with `∫ X * ∏ z, t i z ∂(∏ z, S z) ≤ 1` for all
`i`. If some convex combinations of the functions `log (t i z)`, with the same weights for all `z`,
are almost nonnegative, then `∫ X ∂(∏ z, S z) ≤ 1`.

## Main statements

* `MeasureTheory.lintegral_pi_add_le_of_convexCombination_log`: the bound for `X ≤ b` and one convex
  combination, with the logarithms truncated from below at a level `c` and an error `ε` for the
  negative parts.
* `MeasureTheory.lintegral_pi_le_one_of_forall_exists_convexCombination_log`: the bound for every
  `X`, when there are such convex combinations for all `c > 0` and `ε > 0`.

## Implementation notes

For weights `w i` of sum one and `G z = ∑ i, w i * log (t i z)`, the number `1` is at most
`exp (∑ z, G z)` plus the sum of the negative parts of the numbers `G z`, and the convexity of the
exponential bounds the first term by `∑ i, w i * ∏ z, t i z`. The bound on the integral of `X`
follows by multiplying by `X` and integrating. The truncation replaces `t i z` by
`max (t i z) c ≤ t i z + c`.

Adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Integral/PiGeometricMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measures are on the same space.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {Z ι : Type*} [Fintype Z] {𝓧 : Z → Type*} {m𝓧 : ∀ z, MeasurableSpace (𝓧 z)}
  {S : ∀ z, Measure (𝓧 z)} [∀ z, IsFiniteMeasure (S z)]

/-- Let `t z` be nonnegative almost everywhere measurable functions of integral at most one and
`X ≤ b` a function on the product space with `∫ X * ∏ z, t z ≤ 1`. When a constant `c` is
added to the functions `t z`, the integral exceeds `1` by at most
`b * (∏ z, (1 + c * S z univ) - 1)`. -/
private lemma lintegral_pi_mul_prod_add_const_add_le {t : ∀ z, 𝓧 z → ℝ≥0∞}
    (ht : ∀ z, AEMeasurable (t z) (S z)) (ht1 : ∀ z, ∫⁻ x, t z x ∂S z ≤ 1)
    {X : (∀ z, 𝓧 z) → ℝ≥0∞} {b : ℝ≥0} (hXb : ∀ y, X y ≤ b)
    (hXt : ∫⁻ y, X y * ∏ z, t z (y z) ∂Measure.pi S ≤ 1) (c : ℝ≥0) :
    ∫⁻ y, X y * ∏ z, (t z (y z) + c) ∂Measure.pi S + b ≤ 1 + b * ∏ z, (1 + c * S z univ) := by
  have htc (z : Z) : AEMeasurable (fun x ↦ t z x + c) (S z) := (ht z).add_const _
  have htm := aemeasurable_prod_comp_eval (s := Finset.univ) fun z _ ↦ ht z
  have htcm := aemeasurable_prod_comp_eval (s := Finset.univ) fun z _ ↦ htc z
  -- integrate the rearrangement inequality for `X y ≤ b` and `t z (y z) ≤ t z (y z) + c`
  have h2 := lintegral_mono (μ := Measure.pi S) fun y ↦
    TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (hXb y)
      (Finset.prod_le_prod fun z (_ : z ∈ Finset.univ) ↦
        le_self_add (a := t z (y z)) (b := (c : ℝ≥0∞)))
  rw [lintegral_add_right' _ (htm.const_mul _), lintegral_add_right' _ (htcm.const_mul _),
    lintegral_const_mul'' _ htm, lintegral_const_mul'' _ htcm] at h2
  rw [TauCeti.lintegral_fintype_prod_eq_prod₀ S ht,
    TauCeti.lintegral_fintype_prod_eq_prod₀ S htc] at h2
  simp only [lintegral_add_right _ measurable_const, lintegral_const] at h2
  have hfin : (b : ℝ≥0∞) * ∏ z, ∫⁻ x, t z x ∂S z ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.prod_ne_top fun z _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (ht1 z))
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc ∫⁻ y, X y * ∏ z, (t z (y z) + c) ∂Measure.pi S + b + b * ∏ z, ∫⁻ x, t z x ∂S z
  _ = ∫⁻ y, X y * ∏ z, (t z (y z) + c) ∂Measure.pi S + b * ∏ z, ∫⁻ x, t z x ∂S z + b := by ring
  _ ≤ 1 + b * ∏ z, (∫⁻ x, t z x ∂S z + c * S z univ) + b :=
    add_le_add (h2.trans (add_le_add hXt le_rfl)) le_rfl
  _ = b * (∏ z, (∫⁻ x, t z x ∂S z + c * S z univ) + 1) + 1 := by ring
  _ ≤ b * (∏ z, ∫⁻ x, t z x ∂S z + ∏ z, (1 + c * S z univ)) + 1 :=
    add_le_add (mul_le_mul_right (ENNReal.prod_add_add_one_le _ fun z _ ↦ ht1 z) _) le_rfl
  _ = _ := by ring

/-- The pointwise inequality behind `MeasureTheory.lintegral_pi_add_le_of_convexCombination_log`:
for weights `w i` of sum one and numbers `t i z`, with `G z = ∑ i, w i * log (max (t i z) c)`, the
number `1` is at most `∑ i, w i * ∏ z, (t i z + c)` plus the sum of the negative parts of the
numbers `G z`. -/
private lemma one_le_sum_mul_prod_add_sum_negPart {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {c : ℝ≥0} (hc : 0 < c) (t : ι → Z → ℝ≥0∞) :
    1 ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * ∏ z, (t i z + c) +
      ∑ z, ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z).toReal c)) 0) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hpos (i : ι) (z : Z) : 0 < max (t i z).toReal c := lt_max_of_lt_right hc'
  have hprod (i : ι) : 0 ≤ ∏ z, max (t i z).toReal c := Finset.prod_nonneg fun z _ ↦ (hpos i z).le
  -- the inequality for real numbers, from `1 + s ≤ exp s` and the convexity of `exp`
  have hreal : 1 ≤ ∑ i ∈ s, w i * ∏ z, max (t i z).toReal c +
      ∑ z, max (-∑ i ∈ s, w i * Real.log (max (t i z).toReal c)) 0 := by
    have h1 := Real.add_one_le_exp (∑ z, ∑ i ∈ s, w i * Real.log (max (t i z).toReal c))
    have h2 : Real.exp (∑ z, ∑ i ∈ s, w i * Real.log (max (t i z).toReal c)) ≤
        ∑ i ∈ s, w i * ∏ z, max (t i z).toReal c := by
      have h3 (i : ι) : Real.exp (∑ z, Real.log (max (t i z).toReal c)) =
          ∏ z, max (t i z).toReal c := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun z _ ↦ Real.exp_log (hpos i z)
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← h3]
      exact convexOn_exp.map_sum_le hw hw1 fun i _ ↦ mem_univ _
    have h4 : -∑ z, ∑ i ∈ s, w i * Real.log (max (t i z).toReal c) ≤
        ∑ z, max (-∑ i ∈ s, w i * Real.log (max (t i z).toReal c)) 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun z _ ↦ le_max_left _ _
    linarith
  calc (1 : ℝ≥0∞)
  _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  _ ≤ ENNReal.ofReal (∑ i ∈ s, w i * ∏ z, max (t i z).toReal c +
      ∑ z, max (-∑ i ∈ s, w i * Real.log (max (t i z).toReal c)) 0) :=
    ENNReal.ofReal_le_ofReal hreal
  _ = ∑ i ∈ s, ENNReal.ofReal (w i) * ∏ z, ENNReal.ofReal (max (t i z).toReal c) +
      ∑ z, ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z).toReal c)) 0) := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hprod i))
        (Finset.sum_nonneg fun z _ ↦ le_max_right _ _),
      ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hprod i),
      ENNReal.ofReal_sum_of_nonneg fun z _ ↦ le_max_right _ _]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_mul (hw i hi), ENNReal.ofReal_prod_of_nonneg fun z _ ↦ (hpos i z).le]
  _ ≤ _ := by
    gcongr with i _ z _
    refine (ENNReal.ofReal_le_ofReal (max_le_add_of_nonneg ENNReal.toReal_nonneg hc'.le)).trans ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hc'.le, ENNReal.ofReal_coe_nnreal]
    gcongr
    exact ENNReal.ofReal_toReal_le

/-- **Integrals over a product measure from a bound with a geometric mixture.** Let `S z` be finite
measures and `t i z`, for `i` in a finite set `s`, nonnegative almost everywhere measurable
functions of integral at most one for `S z`. Let `X ≤ b` be a function on the product space with
`∫ X * ∏ z, t i z ≤ 1` for all `i ∈ s`, and `w i`, `i ∈ s`, nonnegative weights of sum one. If for
each `z` the negative part of `∑ i ∈ s, w i * log (max (t i z) c)` has an integral at most `ε` for
`S z`, where `c > 0`, then `∫ X` exceeds `1` by at most `b * (∏ z, (1 + c * S z univ) - 1)` plus
`b * ε * ∑ z, ∏ z' ≠ z, S z' univ` [EVR26, Note 58, proof of Theorem 9]. -/
theorem lintegral_pi_add_le_of_convexCombination_log [DecidableEq Z] {s : Finset ι}
    {t : ι → ∀ z, 𝓧 z → ℝ≥0∞} (ht : ∀ i ∈ s, ∀ z, AEMeasurable (t i z) (S z))
    (ht1 : ∀ i ∈ s, ∀ z, ∫⁻ x, t i z x ∂S z ≤ 1) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) {X : (∀ z, 𝓧 z) → ℝ≥0∞} {b : ℝ≥0} (hXb : ∀ y, X y ≤ b)
    (hXt : ∀ i ∈ s, ∫⁻ y, X y * ∏ z, t i z (y z) ∂Measure.pi S ≤ 1)
    {c ε : ℝ≥0} (hc : 0 < c) (hε : ∀ z, ∫⁻ x,
      ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z x).toReal c)) 0) ∂S z ≤ ε) :
    ∫⁻ y, X y ∂Measure.pi S + b ≤ 1 + b * ∏ z, (1 + c * S z univ) +
      b * ∑ z, ε * ∏ z' ∈ Finset.univ.erase z, S z' univ := by
  -- it suffices to prove the bound for a measurable function below `X` with the same integral
  wlog hX : Measurable X generalizing X
  · obtain ⟨X', hX', hle, heq⟩ := exists_measurable_le_lintegral_eq (Measure.pi S) X
    rw [heq]
    refine this (fun y ↦ (hle y).trans (hXb y)) (fun i hi ↦ le_trans ?_ (hXt i hi)) hX'
    gcongr with y
    exact hle y
  set g : ∀ z, 𝓧 z → ℝ≥0∞ := fun z x ↦
    ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z x).toReal c)) 0)
  have hg (z : Z) : AEMeasurable (g z) (S z) :=
    ((Finset.aemeasurable_fun_sum _ fun i hi ↦ (((ht i hi z).ennreal_toReal.max
      aemeasurable_const).log.const_mul (w i))).neg.max aemeasurable_const).ennreal_ofReal
  have hgz (z : Z) : AEMeasurable (fun y : ∀ z, 𝓧 z ↦ g z (y z)) (Measure.pi S) :=
    (hg z).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval S z)
  have htm (i : ι) (hi : i ∈ s) :
      AEMeasurable (fun y : ∀ z, 𝓧 z ↦ X y * ∏ z, (t i z (y z) + c)) (Measure.pi S) :=
    hX.aemeasurable.mul (aemeasurable_prod_comp_eval fun z _ ↦ (ht i hi z).add_const _)
  have hw1' : ∑ i ∈ s, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg hw, hw1, ENNReal.ofReal_one]
  -- the pointwise inequality, multiplied by `X`
  have hpt (y : ∀ z, 𝓧 z) : X y ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * (X y * ∏ z, (t i z (y z) + c)) + b * ∑ z, g z (y z) := by
    calc X y
    _ ≤ X y * (∑ i ∈ s, ENNReal.ofReal (w i) * ∏ z, (t i z (y z) + c) + ∑ z, g z (y z)) :=
      le_mul_of_one_le_right' (one_le_sum_mul_prod_add_sum_negPart hw hw1 hc fun i z ↦ t i z (y z))
    _ = ∑ i ∈ s, ENNReal.ofReal (w i) * (X y * ∏ z, (t i z (y z) + c)) + X y * ∑ z, g z (y z) := by
      simp only [mul_add, Finset.mul_sum, mul_left_comm (X y)]
    _ ≤ _ := by
      gcongr
      exact hXb y
  -- the integrals of the negative parts
  have hgint (z : Z) : ∫⁻ y, g z (y z) ∂Measure.pi S ≤
      ε * ∏ z' ∈ Finset.univ.erase z, S z' univ := by
    rw [lintegral_pi_comp_eval S (hg z), mul_comm]
    gcongr
    exact hε z
  calc ∫⁻ y, X y ∂Measure.pi S + b
  _ ≤ ∫⁻ y, (∑ i ∈ s, ENNReal.ofReal (w i) * (X y * ∏ z, (t i z (y z) + c)) + b * ∑ z, g z (y z))
      ∂Measure.pi S + b := by
    gcongr with y
    exact hpt y
  _ = ∑ i ∈ s, ENNReal.ofReal (w i) * (∫⁻ y, X y * ∏ z, (t i z (y z) + c) ∂Measure.pi S + b) +
      b * ∑ z, ∫⁻ y, g z (y z) ∂Measure.pi S := by
    have hgs := Finset.aemeasurable_fun_sum Finset.univ fun z _ ↦ hgz z
    rw [lintegral_add_right' _ (hgs.const_mul _), lintegral_const_mul'' _ hgs,
      lintegral_finsetSum' _ fun z _ ↦ hgz z,
      lintegral_finsetSum' _ fun i hi ↦ (htm i hi).const_mul _,
      Finset.sum_congr rfl fun i hi ↦ lintegral_const_mul'' _ (htm i hi)]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1', one_mul]
    ring
  _ ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * (1 + b * ∏ z, (1 + c * S z univ)) +
      b * ∑ z, ε * ∏ z' ∈ Finset.univ.erase z, S z' univ := by
    refine add_le_add (Finset.sum_le_sum fun i hi ↦ mul_le_mul_right ?_ _)
      (mul_le_mul_right (Finset.sum_le_sum fun z _ ↦ hgint z) _)
    exact lintegral_pi_mul_prod_add_const_add_le (ht i hi) (ht1 i hi) hXb (hXt i hi) c
  _ = _ := by rw [← Finset.sum_mul, hw1', one_mul]

/-- **Integrals over a product measure from bounds with geometric mixtures.** Let `S z` be finite
measures and `t i z` nonnegative almost everywhere measurable functions of integral at most one for
`S z`. Suppose that for all
`c > 0` and `ε > 0`, there is a convex combination of the functions `log (max (t i z) c)`, with the
same weights for all `z`, whose negative part has an integral at most `ε` for each `S z`. Then a
function `X ≥ 0` on the product space with `∫ X * ∏ z, t i z ≤ 1` for all `i` satisfies `∫ X ≤ 1`
[EVR26, Note 58, proof of Theorem 9]. -/
theorem lintegral_pi_le_one_of_forall_exists_convexCombination_log {t : ι → ∀ z, 𝓧 z → ℝ≥0∞}
    (ht : ∀ i z, AEMeasurable (t i z) (S z)) (ht1 : ∀ i z, ∫⁻ x, t i z x ∂S z ≤ 1)
    (h : ∀ c ε : ℝ≥0, 0 < c → 0 < ε → ∃ (s : Finset ι) (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧
      ∑ i ∈ s, w i = 1 ∧ ∀ z, ∫⁻ x,
        ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z x).toReal c)) 0) ∂S z ≤ ε)
    {X : (∀ z, 𝓧 z) → ℝ≥0∞} (hXt : ∀ i, ∫⁻ y, X y * ∏ z, t i z (y z) ∂Measure.pi S ≤ 1) :
    ∫⁻ y, X y ∂Measure.pi S ≤ 1 := by
  classical
  -- it suffices to bound the integrals of the truncations of `X`
  rw [lintegral_eq_iSup_lintegral_min_natCast]
  refine iSup_le fun b ↦ ?_
  set m : Z → ℝ≥0 := fun z ↦ measureUnivNNReal (S z)
  have hm (z : Z) : (m z : ℝ≥0∞) = S z univ := coe_measureUnivNNReal (S z)
  -- the bound with the convex combination of the level `r` and the error `r`, for every `r > 0`
  have hr (r : ℝ≥0) (hr : 0 < r) : ∫⁻ y, min (X y) b ∂Measure.pi S + b ≤
      ((1 + b * ∏ z, (1 + r * m z) + b * ∑ z, r * ∏ z' ∈ Finset.univ.erase z, m z' : ℝ≥0) :
        ℝ≥0∞) := by
    obtain ⟨s, w, hw, hw1, hg⟩ := h r r hr hr
    have hXi (i : ι) : ∫⁻ y, min (X y) b * ∏ z, t i z (y z) ∂Measure.pi S ≤ 1 := by
      refine le_trans ?_ (hXt i)
      gcongr
      exact min_le_left _ _
    refine (lintegral_pi_add_le_of_convexCombination_log (b := b) (fun i _ ↦ ht i) (fun i _ ↦ ht1 i)
      hw hw1 (fun y ↦ min_le_right _ _) (fun i _ ↦ hXi i) hr hg).trans_eq ?_
    simp [hm]
  -- let `r` tend to zero
  have hlim : Tendsto (fun r : ℝ≥0 ↦
      ((1 + b * ∏ z, (1 + r * m z) + b * ∑ z, r * ∏ z' ∈ Finset.univ.erase z, m z' : ℝ≥0) :
        ℝ≥0∞)) (𝓝[>] 0) (𝓝 ((1 + b : ℝ≥0) : ℝ≥0∞)) := by
    refine ENNReal.tendsto_coe.2 (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have hcont : Continuous fun r : ℝ≥0 ↦
        1 + b * ∏ z, (1 + r * m z) + b * ∑ z, r * ∏ z' ∈ Finset.univ.erase z, m z' := by
      fun_prop
    simpa using hcont.tendsto 0
  have h1 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr0 ↦ hr r hr0)
  rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_natCast] at h1
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top b)).1 h1

end MeasureTheory
