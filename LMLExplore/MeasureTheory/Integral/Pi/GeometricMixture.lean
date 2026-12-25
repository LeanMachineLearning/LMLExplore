/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Integrals over a product measure from bounds with geometric mixtures

Let `S z`, for `z` in a finite type, be finite measures, and `t i z`, `i : ι`, nonnegative functions
of integral at most one for `S z`. Let `X` be a nonnegative function on the product space with
`∫ X * ∏ z, t i z ∂(∏ z, S z) ≤ 1` for all `i`. If some convex combinations of the functions
`log (t i z)`, with the same weights for all `z`, are almost nonnegative, then
`∫ X ∂(∏ z, S z) ≤ 1`.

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

/-- For numbers `u i ≤ 1`, the increase of the product `∏ i, u i` when numbers `v i` are added to
its factors is largest at `u = 1`. -/
private lemma prod_add_add_one_le {ι : Type*} (s : Finset ι) {u v : ι → ℝ≥0∞}
    (hu : ∀ i ∈ s, u i ≤ 1) :
    ∏ i ∈ s, (u i + v i) + 1 ≤ ∏ i ∈ s, u i + ∏ i ∈ s, (1 + v i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hs (i : ι) (hi : i ∈ s) : i ∈ Finset.cons a s ha := Finset.mem_cons_of_mem hi
    have h := ih fun i hi ↦ hu i (hs i hi)
    have hU : ∏ i ∈ s, u i ≤ 1 := Finset.prod_le_one fun i hi ↦ hu i (hs i hi)
    have hW : 1 ≤ ∏ i ∈ s, (1 + v i) := Finset.one_le_prod fun i _ ↦ le_self_add
    rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons]
    obtain ⟨a', ha'⟩ := exists_add_of_le (hu a (Finset.mem_cons_self a s))
    rcases eq_or_ne (v a) ∞ with hv | hv
    · have htop : (1 + v a) * ∏ i ∈ s, (1 + v i) = ∞ := by
        rw [hv, add_top, ENNReal.top_mul (zero_lt_one.trans_le hW).ne']
      rw [htop, add_top]
      exact le_top
    refine (ENNReal.add_le_add_iff_right hv).1 ?_
    calc (u a + v a) * ∏ i ∈ s, (u i + v i) + 1 + v a
    _ = (u a + v a) * ∏ i ∈ s, (u i + v i) + (u a + a') + v a := by rw [← ha']
    _ = (u a + v a) * (∏ i ∈ s, (u i + v i) + 1) + a' * 1 := by ring
    _ ≤ (u a + v a) * (∏ i ∈ s, u i + ∏ i ∈ s, (1 + v i)) + a' * ∏ i ∈ s, (1 + v i) := by gcongr
    _ = u a * ∏ i ∈ s, u i + (u a + a' + v a) * ∏ i ∈ s, (1 + v i) + v a * ∏ i ∈ s, u i := by ring
    _ ≤ _ := by
      rw [← ha']
      gcongr
      exact mul_le_of_le_one_right' hU

variable {Z ι : Type*} [Fintype Z] {𝓧 : Z → Type*} {m𝓧 : ∀ z, MeasurableSpace (𝓧 z)}
  {S : ∀ z, Measure (𝓧 z)} [∀ z, IsFiniteMeasure (S z)]

/-- Let `t z` be nonnegative functions of integral at most one and `X ≤ b` a function on the product
space with `∫ X * ∏ z, t z ≤ 1`. When a constant `c` is added to the functions `t z`, the integral
increases by at most `b * (∏ z, (1 + c * S z univ) - 1)`. -/
private lemma lintegral_pi_mul_prod_add_const_add_le {t : ∀ z, 𝓧 z → ℝ≥0∞}
    (ht : ∀ z, Measurable (t z)) (ht1 : ∀ z, ∫⁻ x, t z x ∂S z ≤ 1) {X : (∀ z, 𝓧 z) → ℝ≥0∞}
    (hX : Measurable X) {b : ℝ≥0} (hXb : ∀ y, X y ≤ b)
    (hXt : ∫⁻ y, X y * ∏ z, t z (y z) ∂Measure.pi S ≤ 1) (c : ℝ≥0) :
    ∫⁻ y, X y * ∏ z, (t z (y z) + c) ∂Measure.pi S + b ≤ 1 + b * ∏ z, (1 + c * S z univ) := by
  have htm : Measurable fun y : ∀ z, 𝓧 z ↦ ∏ z, t z (y z) :=
    Finset.measurable_fun_prod _ fun z _ ↦ (ht z).comp (measurable_pi_apply z)
  have htcm : Measurable fun y : ∀ z, 𝓧 z ↦ ∏ z, (t z (y z) + c) :=
    Finset.measurable_fun_prod _ fun z _ ↦ ((ht z).comp (measurable_pi_apply z)).add_const _
  have h1 (y : ∀ z, 𝓧 z) : X y * ∏ z, (t z (y z) + c) + b * ∏ z, t z (y z) ≤
      b * ∏ z, (t z (y z) + c) + X y * ∏ z, t z (y z) := by
    obtain ⟨d, hd⟩ := exists_add_of_le (hXb y)
    obtain ⟨e, he⟩ := exists_add_of_le (Finset.prod_le_prod fun z (_ : z ∈ Finset.univ) ↦
      le_self_add (a := t z (y z)) (b := (c : ℝ≥0∞)))
    rw [he, hd]
    calc X y * (∏ z, t z (y z) + e) + (X y + d) * ∏ z, t z (y z)
    _ ≤ X y * (∏ z, t z (y z) + e) + (X y + d) * ∏ z, t z (y z) + d * e := le_self_add
    _ = _ := by ring
  -- the integrals of the products
  have h2 := lintegral_mono (μ := Measure.pi S) h1
  have hXm : Measurable fun y ↦ X y * ∏ z, t z (y z) := hX.mul htm
  rw [lintegral_add_right _ (htm.const_mul _), lintegral_add_right _ hXm,
    lintegral_const_mul _ htm, lintegral_const_mul _ htcm,
    TauCeti.lintegral_fintype_prod_eq_prod S ht,
    TauCeti.lintegral_fintype_prod_eq_prod S fun z ↦ (ht z).add_const _] at h2
  simp only [lintegral_add_right _ measurable_const, lintegral_const] at h2
  have hfin : (b : ℝ≥0∞) * ∏ z, ∫⁻ x, t z x ∂S z ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.prod_ne_top fun z _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (ht1 z))
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc ∫⁻ y, X y * ∏ z, (t z (y z) + c) ∂Measure.pi S + b + b * ∏ z, ∫⁻ x, t z x ∂S z
  _ = ∫⁻ y, X y * ∏ z, (t z (y z) + c) ∂Measure.pi S + b * ∏ z, ∫⁻ x, t z x ∂S z + b := by ring
  _ ≤ b * ∏ z, (∫⁻ x, t z x ∂S z + c * S z univ) + 1 + b :=
    add_le_add (h2.trans (add_le_add le_rfl hXt)) le_rfl
  _ = b * (∏ z, (∫⁻ x, t z x ∂S z + c * S z univ) + 1) + 1 := by ring
  _ ≤ b * (∏ z, ∫⁻ x, t z x ∂S z + ∏ z, (1 + c * S z univ)) + 1 :=
    add_le_add (mul_le_mul_right (prod_add_add_one_le _ fun z _ ↦ ht1 z) _) le_rfl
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
measures and `t i z` nonnegative functions of integral at most one for `S z`. Let `X ≤ b` be a
function on the product space with `∫ X * ∏ z, t i z ≤ 1` for all `i`, and `w i` nonnegative weights
of sum one. If for each `z` the negative part of `∑ i, w i * log (max (t i z) c)` has an integral at
most `ε` for `S z`, then `∫ X` exceeds `1` by at most `b * (∏ z, (1 + c * S z univ) - 1)` plus
`b * ε * ∑ z, ∏ z' ≠ z, S z' univ` [EVR26, Note 58, proof of Theorem 9]. -/
theorem lintegral_pi_add_le_of_convexCombination_log [DecidableEq Z] {t : ι → ∀ z, 𝓧 z → ℝ≥0∞}
    (ht : ∀ i z, Measurable (t i z)) (ht1 : ∀ i z, ∫⁻ x, t i z x ∂S z ≤ 1) {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {X : (∀ z, 𝓧 z) → ℝ≥0∞}
    (hX : Measurable X) {b : ℝ≥0} (hXb : ∀ y, X y ≤ b)
    (hXt : ∀ i, ∫⁻ y, X y * ∏ z, t i z (y z) ∂Measure.pi S ≤ 1) {c ε : ℝ≥0} (hc : 0 < c)
    (hε : ∀ z, ∫⁻ x,
      ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z x).toReal c)) 0) ∂S z ≤ ε) :
    ∫⁻ y, X y ∂Measure.pi S + b ≤ 1 + b * ∏ z, (1 + c * S z univ) +
      b * ∑ z, ε * ∏ z' ∈ Finset.univ.erase z, S z' univ := by
  set g : ∀ z, 𝓧 z → ℝ≥0∞ := fun z x ↦
    ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z x).toReal c)) 0)
  have hg (z : Z) : Measurable (g z) :=
    ((Finset.measurable_fun_sum _ fun i _ ↦ (((ht i z).ennreal_toReal.max
      measurable_const).log.const_mul (w i))).neg.max measurable_const).ennreal_ofReal
  have hgz (z : Z) : Measurable fun y : ∀ z, 𝓧 z ↦ g z (y z) := (hg z).comp (measurable_pi_apply z)
  have htm (i : ι) : Measurable fun y : ∀ z, 𝓧 z ↦ X y * ∏ z, (t i z (y z) + c) :=
    hX.mul (Finset.measurable_fun_prod _ fun z _ ↦
      ((ht i z).comp (measurable_pi_apply z)).add_const _)
  have hw1' : ∑ i ∈ s, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg hw, hw1, ENNReal.ofReal_one]
  -- the pointwise inequality, multiplied by `X`
  have hpt (y : ∀ z, 𝓧 z) : X y ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * (X y * ∏ z, (t i z (y z) + c)) + b * ∑ z, g z (y z) := by
    calc X y
    _ ≤ X y * (∑ i ∈ s, ENNReal.ofReal (w i) * ∏ z, (t i z (y z) + c) + ∑ z, g z (y z)) :=
      le_mul_of_one_le_right' (one_le_sum_mul_prod_add_sum_negPart hw hw1 hc fun i z ↦ t i z (y z))
    _ = ∑ i ∈ s, ENNReal.ofReal (w i) * (X y * ∏ z, (t i z (y z) + c)) + X y * ∑ z, g z (y z) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ _ := by
      gcongr
      exact hXb y
  -- the integral of a function of one coordinate
  have hgint (z : Z) : ∫⁻ y, g z (y z) ∂Measure.pi S ≤
      ε * ∏ z' ∈ Finset.univ.erase z, S z' univ := by
    calc ∫⁻ y, g z (y z) ∂Measure.pi S
    _ = ∫⁻ x, g z x ∂(Measure.pi S).map (Function.eval z) :=
      (lintegral_map (hg z) (measurable_pi_apply z)).symm
    _ = (∏ z' ∈ Finset.univ.erase z, S z' univ) * ∫⁻ x, g z x ∂S z := by
      rw [Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm]
      gcongr
      exact hε z
  calc ∫⁻ y, X y ∂Measure.pi S + b
  _ ≤ ∫⁻ y, (∑ i ∈ s, ENNReal.ofReal (w i) * (X y * ∏ z, (t i z (y z) + c)) + b * ∑ z, g z (y z))
      ∂Measure.pi S + b := by
    gcongr with y
    exact hpt y
  _ = ∑ i ∈ s, ENNReal.ofReal (w i) * (∫⁻ y, X y * ∏ z, (t i z (y z) + c) ∂Measure.pi S + b) +
      b * ∑ z, ∫⁻ y, g z (y z) ∂Measure.pi S := by
    rw [lintegral_add_right _ ((Finset.measurable_fun_sum _ fun z _ ↦ hgz z).const_mul _),
      lintegral_const_mul _ (Finset.measurable_fun_sum _ fun z _ ↦ hgz z),
      lintegral_finsetSum _ fun z _ ↦ hgz z,
      lintegral_finsetSum _ fun i _ ↦ (htm i).const_mul _]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1', one_mul,
      lintegral_const_mul _ (htm _)]
    ring
  _ ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * (1 + b * ∏ z, (1 + c * S z univ)) +
      b * ∑ z, ε * ∏ z' ∈ Finset.univ.erase z, S z' univ := by
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_right ?_ _)
      (mul_le_mul_right (Finset.sum_le_sum fun z _ ↦ hgint z) _)
    exact lintegral_pi_mul_prod_add_const_add_le (ht i) (ht1 i) hX hXb (hXt i) c
  _ = _ := by rw [← Finset.sum_mul, hw1', one_mul]

/-- **Integrals over a product measure from bounds with geometric mixtures.** Let `S z` be finite
measures and `t i z` nonnegative functions of integral at most one for `S z`. Suppose that for all
`c > 0` and `ε > 0`, there is a convex combination of the functions `log (max (t i z) c)`, with the
same weights for all `z`, whose negative part has an integral at most `ε` for each `S z`. Then a
function `X ≥ 0` on the product space with `∫ X * ∏ z, t i z ≤ 1` for all `i` satisfies `∫ X ≤ 1`
[EVR26, Note 58, proof of Theorem 9]. -/
theorem lintegral_pi_le_one_of_forall_exists_convexCombination_log {t : ι → ∀ z, 𝓧 z → ℝ≥0∞}
    (ht : ∀ i z, Measurable (t i z)) (ht1 : ∀ i z, ∫⁻ x, t i z x ∂S z ≤ 1)
    (h : ∀ c ε : ℝ≥0, 0 < c → 0 < ε → ∃ (s : Finset ι) (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧
      ∑ i ∈ s, w i = 1 ∧ ∀ z, ∫⁻ x,
        ENNReal.ofReal (max (-∑ i ∈ s, w i * Real.log (max (t i z x).toReal c)) 0) ∂S z ≤ ε)
    {X : (∀ z, 𝓧 z) → ℝ≥0∞} (hX : Measurable X)
    (hXt : ∀ i, ∫⁻ y, X y * ∏ z, t i z (y z) ∂Measure.pi S ≤ 1) :
    ∫⁻ y, X y ∂Measure.pi S ≤ 1 := by
  classical
  -- it suffices to bound the integrals of the truncations of `X`
  rw [lintegral_eq_iSup_lintegral_min_natCast]
  refine iSup_le fun b ↦ ?_
  set m : Z → ℝ≥0 := fun z ↦ measureUnivNNReal (S z)
  -- the bound with the convex combination of the level `r` and the error `r`, for every `r > 0`
  have hr (r : ℝ≥0) (hr : 0 < r) : ∫⁻ y, min (X y) b ∂Measure.pi S + b ≤
      ((1 + b * ∏ z, (1 + r * m z) + b * ∑ z, r * ∏ z' ∈ Finset.univ.erase z, m z' : ℝ≥0) :
        ℝ≥0∞) := by
    obtain ⟨s, w, hw, hw1, hg⟩ := h r r hr hr
    have hXi (i : ι) : ∫⁻ y, min (X y) b * ∏ z, t i z (y z) ∂Measure.pi S ≤ 1 := by
      refine le_trans ?_ (hXt i)
      gcongr
      exact min_le_left _ _
    refine (lintegral_pi_add_le_of_convexCombination_log (b := b) ht ht1 hw hw1
      (hX.min measurable_const) (fun y ↦ min_le_right _ _) hXi hr hg).trans_eq ?_
    push_cast [m, coe_measureUnivNNReal]
    rfl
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
