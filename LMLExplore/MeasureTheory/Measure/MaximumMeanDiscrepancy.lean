/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable

/-!
# The centered kernel and the maximum mean discrepancy

For a function `k : 𝓧 → 𝓧 → ℝ` (a kernel, in the sense of kernel methods) and a measure `Q` on
`𝓧`, the kernel centered at `Q` is
`k_Q x y = k x y - ∫ k x z dQ(z) - ∫ k z y dQ(z) + ∫∫ k z z' dQ(z) dQ(z')`, and the squared
maximum mean discrepancy between `P` and `Q` is its mean `MMD²(P, Q) = ∫ k_Q dP^{⊗2}`. For
probability measures `P` and `Q` and a bounded measurable symmetric positive definite kernel,
`MMD²(P, Q)` is the squared distance between the kernel mean embeddings of `P` and `Q` [GBRSS12].

When `k` is bounded and measurable and `P` and `Q` are probability measures,
`MMD²(P, Q) = ∫ k d(P ⊗ P) - ∫ k d(P ⊗ Q) - ∫ k d(Q ⊗ P) + ∫ k d(Q ⊗ Q)`, so that
`MMD²(Q, Q) = 0`, and `∫ (c - k_Q) d(P ⊗ P) = c - MMD²(P, Q)`. Hence, if the maximum mean
discrepancy from `Q` to the laws of a null `S` has a positive infimum `r`, then `r ^ 2 - k_Q` is a
certificate of `Q` against `S` of two observations: a bounded
measurable function with nonpositive mean under `P ⊗ P` for every `P ∈ S` and positive mean under
`Q ⊗ Q`. Such certificates of single alternatives are the input of the assembly criteria of
sequential testing with power one [Ram26, Section 3].

## Main definitions

* `MeasureTheory.centeredKernel k Q`: the kernel `k` centered at the measure `Q`.
* `MeasureTheory.mmdSq k P Q`: the squared maximum mean discrepancy `∫ k_Q d(P ⊗ P)`.

## Main statements

* `MeasureTheory.measurable_centeredKernel`, `MeasureTheory.abs_centeredKernel_le`,
  `MeasureTheory.centeredKernel_comm`: the centered kernel of a measurable kernel is measurable, it
  is bounded by `4 * C` when `|k| ≤ C`, and symmetric when `k` is.
* `MeasureTheory.continuous_centeredKernel`: the centered kernel of a measurable, bounded and
  continuous kernel on a first-countable space is continuous; the continuity part of [Ram26,
  Lemma 3.16].
* `MeasureTheory.mmdSq_eq`: the squared maximum mean discrepancy between probability measures is
  `∫ k d(P ⊗ P) - ∫ k d(P ⊗ Q) - ∫ k d(Q ⊗ P) + ∫ k d(Q ⊗ Q)`, for a measurable bounded kernel.
* `MeasureTheory.mmdSq_self`: `MMD²(Q, Q) = 0`.
* `MeasureTheory.integral_const_sub_centeredKernel`: `∫ (c - k_Q) d(P ⊗ P) = c - MMD²(P, Q)`.
* `MeasureTheory.integral_sq_iInf_sub_centeredKernel_nonpos_and_pos`: the certificate inequalities
  of [Ram26, Lemma 3.16], for the two-observation certificate `r ^ 2 - k_Q`.

## Implementation notes

As in [Ram26], `MMD(P, Q)` is the nonnegative square root `√(mmdSq k P Q)`, and the null `S` is a
set of probability measures, over which the infimum `r` is taken as an infimum over the subtype.
The statements need neither the symmetry nor the positive definiteness of `k`, which [Ram26,
Lemma 3.16] assumes: positive definiteness only makes `mmdSq k P Q` nonnegative, and the condition
`0 < r` already makes it at least `r ^ 2` on the null. Symmetry makes the certificate symmetric
(`MeasureTheory.centeredKernel_comm`). The continuity of the centered kernel holds on every
first-countable space, of which [Ram26] uses the metrizable ones.

The definitions and proofs are adapted from `Ram2026/Defs.lean` and `Ram2026/Lemma3_16.lean`
(commit `ed1af87`) in the paper project `RemyDegenne/Ramdas2026Complete`.

## References

* [GBRSS12] A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, *A kernel
  two-sample test*, Journal of Machine Learning Research 13 (2012).
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open Function

namespace MeasureTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {k : 𝓧 → 𝓧 → ℝ} {P Q : Measure 𝓧} {C : ℝ}

/-- The kernel `k` **centered at** the measure `Q`:
`k_Q x y = k x y - ∫ k x z dQ(z) - ∫ k z y dQ(z) + ∫ k d(Q ⊗ Q)`. -/
noncomputable def centeredKernel (k : 𝓧 → 𝓧 → ℝ) (Q : Measure 𝓧) (x y : 𝓧) : ℝ :=
  k x y - ∫ z, k x z ∂Q - ∫ z, k z y ∂Q + ∫ p, k p.1 p.2 ∂(Q.prod Q)

lemma centeredKernel_def (k : 𝓧 → 𝓧 → ℝ) (Q : Measure 𝓧) (x y : 𝓧) :
    centeredKernel k Q x y =
      k x y - ∫ z, k x z ∂Q - ∫ z, k z y ∂Q + ∫ p, k p.1 p.2 ∂(Q.prod Q) := (rfl)

/-- The **squared maximum mean discrepancy** `MMD²(P, Q) = ∫ k_Q d(P ⊗ P)` between `P` and `Q`,
for the kernel `k`. -/
noncomputable def mmdSq (k : 𝓧 → 𝓧 → ℝ) (P Q : Measure 𝓧) : ℝ :=
  ∫ p, centeredKernel k Q p.1 p.2 ∂(P.prod P)

lemma mmdSq_def (k : 𝓧 → 𝓧 → ℝ) (P Q : Measure 𝓧) :
    mmdSq k P Q = ∫ p, centeredKernel k Q p.1 p.2 ∂(P.prod P) := (rfl)

/-- The integral of a measurable kernel in its second argument against an s-finite measure is
measurable in the first argument. -/
private lemma measurable_integral_left [SFinite Q] (hk : Measurable (uncurry k)) :
    Measurable fun x ↦ ∫ z, k x z ∂Q :=
  hk.stronglyMeasurable.integral_prod_right.measurable

/-- The integral of a measurable kernel in its first argument against an s-finite measure is
measurable in the second argument. -/
private lemma measurable_integral_right [SFinite Q] (hk : Measurable (uncurry k)) :
    Measurable fun y ↦ ∫ z, k z y ∂Q :=
  hk.stronglyMeasurable.integral_prod_left.measurable

/-- The kernel centered at an s-finite measure of a measurable kernel is measurable. -/
lemma measurable_centeredKernel [SFinite Q] (hk : Measurable (uncurry k)) :
    Measurable (uncurry (centeredKernel k Q)) := by
  simp_rw [uncurry_def, centeredKernel_def]
  exact ((hk.sub ((measurable_integral_left hk).comp measurable_fst)).sub
    ((measurable_integral_right hk).comp measurable_snd)).add_const _

/-- The kernel centered at a probability measure of a kernel bounded by `C` in absolute value is
bounded by `4 * C` in absolute value. -/
lemma abs_centeredKernel_le [IsProbabilityMeasure Q] (hC : ∀ x y, |k x y| ≤ C) (x y : 𝓧) :
    |centeredKernel k Q x y| ≤ 4 * C := by
  have h0 := abs_le.1 (hC x y)
  have h1 := abs_le.1 (LMLExplore.abs_integral_le_of_abs_le (μ := Q) (hC x))
  have h2 := abs_le.1 (LMLExplore.abs_integral_le_of_abs_le (μ := Q) fun z ↦ hC z y)
  have h3 := abs_le.1 (LMLExplore.abs_integral_le_of_abs_le (μ := Q.prod Q) fun p ↦ hC p.1 p.2)
  rw [centeredKernel_def]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The kernel centered at a measure of a symmetric kernel is symmetric. -/
lemma centeredKernel_comm (hk : ∀ x y, k x y = k y x) (x y : 𝓧) :
    centeredKernel k Q x y = centeredKernel k Q y x := by
  have h (a : 𝓧) : ∫ z, k a z ∂Q = ∫ z, k z a ∂Q := congrArg (∫ z, · z ∂Q) (funext (hk a))
  rw [centeredKernel_def, centeredKernel_def, hk x y, h x, h y]
  ring

/-- The kernel centered at a finite measure of a measurable, bounded and continuous kernel on a
first-countable space is continuous. -/
lemma continuous_centeredKernel [TopologicalSpace 𝓧] [FirstCountableTopology 𝓧] [IsFiniteMeasure Q]
    (hk : Measurable (uncurry k)) (hkc : Continuous (uncurry k)) (hC : ∀ x y, |k x y| ≤ C) :
    Continuous (uncurry (centeredKernel k Q)) := by
  -- the partial integrals of `k` are continuous, by dominated convergence
  have h1 : Continuous fun x ↦ ∫ z, k x z ∂Q :=
    continuous_of_dominated (fun x ↦ (hk.comp measurable_prodMk_left).aestronglyMeasurable)
      (fun x ↦ .of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hC x z)) (integrable_const C)
      (.of_forall fun z ↦ hkc.comp (continuous_id.prodMk continuous_const))
  have h2 : Continuous fun y ↦ ∫ z, k z y ∂Q :=
    continuous_of_dominated (fun y ↦ (hk.comp measurable_prodMk_right).aestronglyMeasurable)
      (fun y ↦ .of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hC z y)) (integrable_const C)
      (.of_forall fun z ↦ hkc.comp (continuous_const.prodMk continuous_id))
  simp_rw [uncurry_def, centeredKernel_def]
  exact ((hkc.sub (h1.comp continuous_fst)).sub (h2.comp continuous_snd)).add continuous_const

/-- The kernel centered at a probability measure `Q` of a measurable bounded kernel is integrable
for the square `P ⊗ P` of every finite measure `P`. -/
lemma integrable_centeredKernel [IsFiniteMeasure P] [IsProbabilityMeasure Q]
    (hk : Measurable (uncurry k)) (hC : ∀ x y, |k x y| ≤ C) :
    Integrable (fun p : 𝓧 × 𝓧 ↦ centeredKernel k Q p.1 p.2) (P.prod P) :=
  LMLExplore.integrable_of_abs_le (measurable_centeredKernel hk)
    (fun p ↦ abs_centeredKernel_le hC p.1 p.2) _

/-- The squared maximum mean discrepancy between probability measures `P` and `Q`, for a measurable
bounded kernel `k`, is `∫ k d(P ⊗ P) - ∫ k d(P ⊗ Q) - ∫ k d(Q ⊗ P) + ∫ k d(Q ⊗ Q)`. -/
lemma mmdSq_eq [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hk : Measurable (uncurry k))
    (hC : ∀ x y, |k x y| ≤ C) :
    mmdSq k P Q = ∫ p, k p.1 p.2 ∂(P.prod P) - ∫ p, k p.1 p.2 ∂(P.prod Q) -
      ∫ p, k p.1 p.2 ∂(Q.prod P) + ∫ p, k p.1 p.2 ∂(Q.prod Q) := by
  have hki (μ : Measure (𝓧 × 𝓧)) [IsFiniteMeasure μ] : Integrable (fun p ↦ k p.1 p.2) μ :=
    LMLExplore.integrable_of_abs_le hk (fun p ↦ hC p.1 p.2) μ
  have hi1 : Integrable (fun p : 𝓧 × 𝓧 ↦ ∫ z, k p.1 z ∂Q) (P.prod P) :=
    LMLExplore.integrable_of_abs_le ((measurable_integral_left hk).comp measurable_fst)
      (fun p ↦ LMLExplore.abs_integral_le_of_abs_le (hC p.1)) _
  have hi2 : Integrable (fun p : 𝓧 × 𝓧 ↦ ∫ z, k z p.2 ∂Q) (P.prod P) :=
    LMLExplore.integrable_of_abs_le ((measurable_integral_right hk).comp measurable_snd)
      (fun p ↦ LMLExplore.abs_integral_le_of_abs_le fun z ↦ hC z p.2) _
  -- the two partial means of `k` integrate to the means of `k` under the mixed products
  have h1 : ∫ p, ∫ z, k p.1 z ∂Q ∂(P.prod P) = ∫ p, k p.1 p.2 ∂(P.prod Q) := by
    rw [integral_fun_fst (fun x ↦ ∫ z, k x z ∂Q), integral_prod _ (hki (P.prod Q))]
    simp
  have h2 : ∫ p, ∫ z, k z p.2 ∂Q ∂(P.prod P) = ∫ p, k p.1 p.2 ∂(Q.prod P) := by
    rw [integral_fun_snd (fun y ↦ ∫ z, k z y ∂Q), integral_prod_symm _ (hki (Q.prod P))]
    simp
  simp only [mmdSq_def, centeredKernel_def]
  rw [integral_add ?_ (integrable_const _), integral_sub ?_ hi2, integral_sub (hki _) hi1, h1, h2]
  · simp
  · exact (hki _).sub hi1
  · exact ((hki _).sub hi1).sub hi2

/-- The squared maximum mean discrepancy of a probability measure to itself, for a measurable
bounded kernel, is zero: the centered kernel has mean zero. -/
lemma mmdSq_self [IsProbabilityMeasure Q] (hk : Measurable (uncurry k))
    (hC : ∀ x y, |k x y| ≤ C) : mmdSq k Q Q = 0 := by
  rw [mmdSq_eq hk hC]
  ring

/-- The mean under `P ⊗ P` of `c - k_Q`, for probability measures `P` and `Q` and a measurable
bounded kernel `k`, is `c - MMD²(P, Q)`. -/
lemma integral_const_sub_centeredKernel [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hk : Measurable (uncurry k)) (hC : ∀ x y, |k x y| ≤ C) (c : ℝ) :
    ∫ p, (c - centeredKernel k Q p.1 p.2) ∂(P.prod P) = c - mmdSq k P Q := by
  rw [integral_sub (integrable_const c) (integrable_centeredKernel hk hC), integral_const,
    probReal_univ, one_smul, mmdSq_def]

/-- **A two-observation kernel certificate**, the certificate inequalities of [Ram26, Lemma 3.16].
Let `k` be a measurable kernel, bounded in absolute value by `C`, `S` a set of probability measures
and `Q` a probability measure, and let `r` be the infimum over `P ∈ S` of the maximum mean
discrepancy `√(mmdSq k P Q)`. If `0 < r`, then the function `r ^ 2 - k_Q` of two observations has
a nonpositive mean under `P ⊗ P` for every `P ∈ S`, and a positive mean under `Q ⊗ Q`. -/
theorem integral_sq_iInf_sub_centeredKernel_nonpos_and_pos {S : Set (Measure 𝓧)}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hk : Measurable (uncurry k))
    (hC : ∀ x y, |k x y| ≤ C) [IsProbabilityMeasure Q]
    (hr : 0 < ⨅ P : S, √(mmdSq k P Q)) :
    (∀ P ∈ S, ∫ p, ((⨅ P : S, √(mmdSq k P Q)) ^ 2 - centeredKernel k Q p.1 p.2) ∂(P.prod P) ≤ 0) ∧
      0 < ∫ p, ((⨅ P : S, √(mmdSq k P Q)) ^ 2 - centeredKernel k Q p.1 p.2) ∂(Q.prod Q) := by
  set r := ⨅ P : S, √(mmdSq k P Q)
  refine ⟨fun P hP ↦ ?_, ?_⟩
  · -- `0 < r ≤ MMD(P, Q)` gives `r ^ 2 ≤ MMD²(P, Q)`
    have := hS P hP
    have hle : r ≤ √(mmdSq k P Q) :=
      ciInf_le ⟨0, by rintro _ ⟨P', rfl⟩; exact Real.sqrt_nonneg _⟩ (⟨P, hP⟩ : S)
    have hsq : r ^ 2 ≤ mmdSq k P Q := by
      rw [← Real.sq_sqrt (Real.sqrt_pos.1 (hr.trans_le hle)).le]
      gcongr
    rw [integral_const_sub_centeredKernel hk hC]
    linarith
  · rw [integral_const_sub_centeredKernel hk hC, mmdSq_self hk hC, sub_zero]
    positivity

end MeasureTheory
