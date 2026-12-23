/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
import LMLExplore.Probability.ProductMeasure

/-!
# A null of conditional laws given pairwise independent bits

Let `Q` be the law of `(Y, B)` on `𝓨 × (ℕ → Bool)`, with `Y` of law `ν` and independent fair bits
`B k`, and let `P_k = Q[|B k = 1]` be `Q` conditioned on its `k`-th bit being `1`: under `P_k`,
the `k`-th bit is `1` almost surely and the other coordinates keep their law under `Q`. Each
`P_k` differs from `Q`, yet the bipolar rate of `Q` against the i.i.d. null of the laws `P_k` is
zero, the first claim of [Ram26, Example 4.21]: for every `n ≥ 1`, the `n`-fold products
`P_k ^ n` converge setwise to `Q ^ n` as `k → ∞`, because the events `{B k = 1}` are pairwise
independent, so that `Q ^ n` is in the effective null of the `n`-sample null and no e-variable of
`n` observations grows under it. In [Ram26], `𝓨 = [0, 1]` and `ν` is the uniform law, whose
coordinate the alarms of the example read.

## Main statements

* `ProbabilityTheory.infinitePi_uniformOn_setOf_eq_true`,
  `ProbabilityTheory.prod_infinitePi_uniformOn_setOf_snd_eq_true`: each of the fair bits is `1` with
  probability `1 / 2`, alone or next to a coordinate of law `ν`.
* `ProbabilityTheory.infinitePi_uniformOn_cond_setOf_eq_true`: conditioned on the `k`-th bit being
  `1`, the `k`-th bit is `1` almost surely and every other bit is `1` with probability `1 / 2`.
* `ProbabilityTheory.bipolarRate_prod_infinitePi_uniformOn_cond_eq_zero`: the bipolar rate of
  `Q = ν ⊗ (fair bits)` against the i.i.d. null of the laws `Q[|B k = 1]` is zero (the first claim
  of [Ram26, Example 4.21], for any law `ν` of the first coordinate).

## Implementation notes

The general fact is `ProbabilityTheory.mem_iidSaturation_range_cond`: a probability measure is
in the i.i.d. saturation of its conditional laws given pairwise independent events whose
probabilities are bounded away from `0`, by Bessel's inequality in `L²(Q ^ n)`
(`ProbabilityTheory.tendsto_measureReal_inter_sub_mul_of_pairwise`). The null laws are written as
the conditional laws `Q[|B k = 1]`; [Ram26] writes them as the products in which the `k`-th bit is
`1` almost surely, which are the same laws by the independence of the coordinates under `Q`. This
identification is not formalized here.

The statement is adapted from `bipolarRate_lawQ_eq_zero` in
`Ramdas2026Complete/Ram2026/Example4_21.lean` at commit `9770e47` of
`RemyDegenne/Ramdas2026Complete` (Apache 2.0), stated there for `𝓨 = [0, 1]` with the uniform law
and the laws `P_k` written as products. The rest of [Ram26, Example 4.21], an alarm family whose
ordinary average run lengths are calibrated and whose robust Lorden delay is at most `2`, is in
`LMLExplore/EValues/Examples/EDetector/OrdinaryAverageRunLength.lean`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}

/-- The event that the `k`-th bit of a sequence of bits is `1` is measurable. -/
lemma measurableSet_setOf_apply_eq_true (k : ℕ) : MeasurableSet {z : ℕ → Bool | z k = true} :=
  measurableSet_eq_fun (measurable_pi_apply k) measurable_const

/-- The event that the `k`-th bit of the second coordinate is `1` is measurable. -/
lemma measurableSet_setOf_snd_eq_true (k : ℕ) :
    MeasurableSet {x : 𝓨 × (ℕ → Bool) | x.2 k = true} :=
  measurableSet_eq_fun (by fun_prop) measurable_const

/-- Among independent fair bits, each bit is `1` with probability `1 / 2`. -/
lemma infinitePi_uniformOn_setOf_eq_true (k : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ uniformOn (univ : Set Bool)) {z | z k = true} = 2⁻¹ := by
  refine ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformOn (univ : Set Bool))
    k).measure_preimage (measurableSet_singleton true).nullMeasurableSet).trans ?_
  rw [uniformOn_univ]
  simp

/-- Under the product of a probability measure and of independent fair bits, each bit is `1` with
probability `1 / 2`. -/
lemma prod_infinitePi_uniformOn_setOf_snd_eq_true (ν : Measure 𝓨) [IsProbabilityMeasure ν]
    (k : ℕ) : ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool))
      {x | x.2 k = true} = 2⁻¹ :=
  (measurePreserving_snd.measure_preimage
    (measurableSet_setOf_apply_eq_true k).nullMeasurableSet).trans
    (infinitePi_uniformOn_setOf_eq_true k)

/-- For independent fair bits conditioned on the `k`-th bit being `1`, the `k`-th bit is `1` almost
surely, and every other bit is `1` with probability `1 / 2`. -/
lemma infinitePi_uniformOn_cond_setOf_eq_true (j k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|{z | z k = true}]
      {z | z j = true} = if j = k then 1 else 2⁻¹ := by
  rw [cond_apply (measurableSet_setOf_apply_eq_true k)]
  split_ifs with hjk
  · rw [hjk, inter_self, infinitePi_uniformOn_setOf_eq_true]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · have h := (indepSet_eval_preimage_infinitePi (fun _ : ℕ ↦ uniformOn (univ : Set Bool))
      (Ne.symm hjk) (measurableSet_singleton true)
      (measurableSet_singleton true)).measure_inter_eq_mul
    -- the two events are the preimages of `{true}` by the coordinates `k` and `j`
    change Measure.infinitePi _ ({z : ℕ → Bool | z k = true} ∩ {z : ℕ → Bool | z j = true}) =
      Measure.infinitePi _ {z : ℕ → Bool | z k = true} *
        Measure.infinitePi _ {z : ℕ → Bool | z j = true} at h
    rw [h, infinitePi_uniformOn_setOf_eq_true, infinitePi_uniformOn_setOf_eq_true, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **Conditioning on a fair bit leaves the bipolar rate at zero**. Let `Q` be the product of a
probability measure `ν` on `𝓨` and of independent fair bits on `ℕ → Bool`. The bipolar rate of
`Q` against the i.i.d. null of the conditional laws `Q[|{x | x.2 k = true}]`, `k : ℕ`, is zero.
This is the first claim of [Ram26, Example 4.21], where `ν` is the uniform law on `[0, 1]`. -/
theorem bipolarRate_prod_infinitePi_uniformOn_cond_eq_zero (ν : Measure 𝓨)
    [IsProbabilityMeasure ν] :
    bipolarRate (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))
      (range fun k : ℕ ↦ (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
        {x | x.2 k = true}]) = 0 := by
  set B := Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)
  -- the events `{x | x.2 k = true}` read the `k`-th bit through the second coordinate
  have hF (k : ℕ) : {x : 𝓨 × (ℕ → Bool) | x.2 k = true} =
      Prod.snd ⁻¹' ((fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true}) := by
    ext
    simp
  have hsnd (s : Set (ℕ → Bool)) : ν.prod B (Prod.snd ⁻¹' s) = B s := by
    rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul]
  have hQF (k : ℕ) : ν.prod B {x | x.2 k = true} = 2⁻¹ :=
    prod_infinitePi_uniformOn_setOf_snd_eq_true ν k
  have hindep : Pairwise fun j k ↦
      IndepSet {x : 𝓨 × (ℕ → Bool) | x.2 j = true} {x | x.2 k = true} (ν.prod B) := by
    intro j k hjk
    rw [indepSet_iff_measure_inter_eq_mul (measurableSet_setOf_snd_eq_true j)
      (measurableSet_setOf_snd_eq_true k) (ν.prod B)]
    simp only [hF, ← preimage_inter, hsnd]
    exact (indepSet_eval_preimage_infinitePi _ hjk (measurableSet_singleton true)
      (measurableSet_singleton true)).measure_inter_eq_mul
  have hS : ∀ P ∈ range fun k : ℕ ↦ (ν.prod B)[|{x | x.2 k = true}], P univ ≤ 1 := by
    rintro _ ⟨k, rfl⟩
    have := cond_isProbabilityMeasure (μ := ν.prod B) (s := {x | x.2 k = true}) (by simp [hQF k])
    exact prob_le_one
  rw [bipolarRate_eq_zero_iff_mem_iidSaturation _ hS]
  exact mem_iidSaturation_range_cond _ measurableSet_setOf_snd_eq_true hindep (by simp)
    (.of_forall fun k ↦ (hQF k).ge)

end ProbabilityTheory
