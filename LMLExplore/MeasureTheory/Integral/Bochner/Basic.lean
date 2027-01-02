/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Algebra.Order.Field.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Basic.ENNReal.Real
import LMLExplore.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Data.Fintype.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation

/-!
# Expectations of suprema, of finite sums, of shifts by constants, of positive parts, of
truncations from above, of products with a weight, of logarithms `log (1 + h / c)`, of functions
that are close outside a small set, under combinations of measures and under Dirac measures

## Main statements

* `MeasureTheory.Integrable.iSup`, `MeasureTheory.iSup_integral_le`: the pointwise supremum of
  finitely many integrable real functions is integrable, and its integral is at least the
  supremum of their integrals. Regrets against the best of finitely many comparators, whose
  expectation is compared with the best expected regret, use them.
* `MeasureTheory.Integrable.iInf`: the pointwise infimum of finitely many integrable real functions
  is integrable.
* `MeasureTheory.integral_iSup_eq_iff_forall_ae_eq_iSup`: for a nonempty family of integrable real
  functions with the same integral `m`, over any index type, almost everywhere bounded above and
  with an integrable pointwise supremum, the integral of the supremum is `m` if and only if each
  function is almost everywhere equal to the supremum.
* `MeasureTheory.integral_iSup_eq_iff_ae_eq`, `MeasureTheory.lt_integral_iSup_iff_not_ae_eq`: for
  finitely many integrable real functions with the same integral `m`, at least one, the integral of
  the pointwise supremum is `m` if the functions are almost everywhere equal, and is larger than
  `m` otherwise.
* `MeasureTheory.integral_finsuppSum_mul`: the integral of a sum of integrable functions weighted
  by a finitely supported function is the weighted sum of their integrals.
* `MeasureTheory.integral_le_mul_integral_of_le_smul`,
  `MeasureTheory.mul_integral_le_integral_of_smul_le`: comparing integrals of a nonnegative real
  function against measures dominated by, or dominating, a multiple `c • μ` with `c : ℝ≥0`.
* `MeasureTheory.measureReal_singleton_mul_le_integral`: the integral of an almost everywhere
  nonnegative integrable real function `f` is at least `μ.real {a} * f a` for every point `a`.
* `MeasureTheory.lintegral_ofReal_mul_le_of_integral_mul_sub_nonpos`: for an almost everywhere
  nonnegative weight `r` with almost everywhere measurable products `r Z` and `r X` and finite
  integral of `r Z`, a nonpositive integral of `r (Z.toReal - X.toReal)` gives
  `∫⁻ r Z ≤ ∫⁻ r X`.
* `MeasureTheory.integral_le_const`: under a probability measure, an integrable real function that
  is almost surely at most `c` has expectation at most `c`.
* `MeasureTheory.integrable_and_integral_le_iff_lintegral_ofReal_add_le`: under a probability
  measure, for an almost everywhere strongly measurable real function `f` with `f + c ≥ 0` almost
  surely and `a + c ≥ 0`, `f` is integrable with expectation at most `a` if and only if
  `∫⁻ (f + c) ≤ a + c`.
* `MeasureTheory.integrable_and_integral_nonpos_iff_lintegral_ofReal_le`: an almost everywhere
  strongly measurable real function is integrable with a nonpositive integral if and only if its
  negative part has a finite integral, at least that of its positive part.
* `MeasureTheory.ae_eq_const_of_ae_le_of_le_integral`: under a probability measure, an integrable
  real function that is almost surely at most `c` and has expectation at least `c` is almost surely
  equal to `c`.
* `MeasureTheory.integral_sub_const`: under a probability measure, the integral of `f - c` is
  `∫ f - c`.
* `MeasureTheory.norm_integral_sub_le_of_norm_sub_le_const`: under a probability measure, the
  integral of an almost everywhere strongly measurable function with values in a Banach space, at
  distance at most `D` of `c` almost surely, is at distance at most `D` of `c`.
* `MeasureTheory.one_sub_le_integral_one_sub`: under a probability measure, if `Y ∈ [0, 1]`
  almost surely has mean at most `m`, then `1 - Y` has mean at least `1 - m`.
* `MeasureTheory.integral_const_sub_sum`: under a probability measure, the expectation of
  `c - ∑ i ∈ s, g i` is `c - ∑ i ∈ s, ∫ g i ∂P`.
* `MeasureTheory.integral_sum_le_add_mul_of_ae_le`: under a probability measure, an almost sure
  bound `∑ i ∈ s, Z i ≤ B + c ∑ i ∈ s, V i` with `c ≥ 0` gives `∫ ∑ i ∈ s, Z i ∂P ≤ B + c C` when
  the expectations of the `V i` sum to at most `C`.
* `MeasureTheory.integrable_min_const`: under a finite measure, the truncation `min f c` of a real
  function whose negative part has a finite mean is integrable.
* `MeasureTheory.tendsto_ofReal_integral_min`: under a finite measure, the means of the
  truncations `min f n` of a real function tend to `𝔼 f⁺ - 𝔼 f⁻` in `ℝ≥0∞`, also when `f⁺` or
  `f⁻` has an infinite mean. Wald's bound on first passage times applies to the truncated
  increments of a random walk whose positive steps need not be integrable.
* `MeasureTheory.Integrable.tendsto_integral_min`: the means of the truncations `min f n` of an
  integrable real function tend to its mean, under any measure.
* `MeasureTheory.norm_integral_sub_integral_smul_le`: under a finite measure `μ`, for an almost
  everywhere strongly measurable function `f` with `‖f‖ ≤ C` almost everywhere and an integrable
  real weight `χ` that is almost everywhere at most `1`, the integrals of `f` and of `χ • f` differ
  by at most `(μ.real univ - ∫ χ) * C`.
* `MeasureTheory.norm_integral_sub_integral_le_add`: under a finite measure `μ`, for `ε ≥ 0`, the
  integrals of two almost everywhere strongly measurable functions `f` and `g` bounded by `C` almost
  everywhere differ by at most `ε * μ.real univ + 2 * C * μ.real {x | ε ≤ ‖f x - g x‖}`.
* `MeasureTheory.posPart_integral_le_integral_posPart`: the positive part of an integral is at
  most the integral of the positive part.
* `MeasureTheory.integral_posPart_sub_posPart_le`: under a probability measure,
  `𝔼 f⁺ - c⁺ ≤ 𝔼 |f - c|`, the positive part being `1`-Lipschitz.
* `MeasureTheory.integral_div_sub_sq_le_integral_log_one_add_div`: under a probability measure,
  for `2 C ≤ c` and a real function `h` with `|h| ≤ C` almost everywhere,
  `𝔼 h / c - (C / c) ^ 2 ≤ 𝔼 log (1 + h / c)`;
  `MeasureTheory.integral_div_two_mul_le_integral_log_one_add_div`: if moreover
  `2 C ^ 2 ≤ c 𝔼 h`, then `𝔼 h / (2 c) ≤ 𝔼 log (1 + h / c)`;
  `MeasureTheory.three_div_sixteen_mul_sq_le_integral_log_one_add_div`: if `𝔼 h ≥ Δ > 0` and
  `2 C ^ 2 ≤ c Δ ≤ 4 C ^ 2`, then `3 / 16 * (Δ / C) ^ 2 ≤ 𝔼 log (1 + h / c)`.
* `MeasureTheory.ae_of_mem_span`, `MeasureTheory.isFiniteMeasure_of_mem_span`,
  `MeasureTheory.integrable_of_mem_span`: almost everywhere properties, finiteness and
  integrability pass from a set `S` of measures to the finite nonnegative combinations of members
  of `S`; `MeasureTheory.ae_of_mem_convexHull`, `MeasureTheory.isFiniteMeasure_of_mem_convexHull`:
  the same for convex combinations.
* `MeasureTheory.integral_eq_zero_of_mem_span`, `MeasureTheory.le_integral_of_mem_convexHull`: a
  function whose integral vanishes (is at least `c`) under every member of `S` has integral `0`
  (at least `c`) under the finite nonnegative (convex) combinations of members of `S`. They are
  used to bound integrals against signed combinations by the total variation
  (`ProbabilityTheory.le_mul_tvDist_of_isExactEVar`).
* `MeasureTheory.AEStronglyMeasurable.integral_dirac`: the integral under the Dirac measure at `a`
  of a function that is almost everywhere strongly measurable for this measure is its value at `a`,
  also when the singleton `{a}` is not measurable.

## Implementation notes

The weighted comparison lemma `lintegral_ofReal_mul_le_of_integral_mul_sub_nonpos` is adapted
from the paper project `nickwkoning/lean_utility_optimal`. The lemmas
`integral_iSup_eq_iff_forall_ae_eq_iSup`, `integral_iSup_eq_iff_ae_eq` and
`lt_integral_iSup_iff_not_ae_eq` are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Integral/Bochner/ISup.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Finset
open scoped NNReal

namespace MeasureTheory

/-- Let `f i` be a nonempty family of integrable real functions with the same integral `m`, over any
index type, that is almost everywhere bounded above and whose pointwise supremum is integrable. The
integral of the supremum is `m` if and only if each function is almost everywhere equal to the
supremum. -/
lemma integral_iSup_eq_iff_forall_ae_eq_iSup {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Nonempty ι] {f : ι → Ω → ℝ} {m : ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hsup : Integrable (fun ω ↦ ⨆ i, f i ω) μ)
    (hbdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun i ↦ f i ω)) (hm : ∀ i, ∫ ω, f i ω ∂μ = m) :
    ∫ ω, ⨆ i, f i ω ∂μ = m ↔ ∀ i, f i =ᵐ[μ] fun ω ↦ ⨆ j, f j ω := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · exact (integral_eq_iff_of_ae_le (hf i) hsup (hbdd.mono fun ω hω ↦ le_ciSup hω i)).1
      ((hm i).trans h.symm)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← hm i, integral_congr_ae (h i)]

section Supremum

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Finite ι] {f : ι → Ω → ℝ}

/-- The pointwise supremum of finitely many integrable real functions is integrable. -/
lemma Integrable.iSup (hf : ∀ i, Integrable (f i) μ) : Integrable (fun ω ↦ ⨆ i, f i ω) μ := by
  have := Fintype.ofFinite ι
  refine Integrable.mono' (integrable_finsetSum univ fun i _ ↦ (hf i).abs)
    (AEMeasurable.iSup fun i ↦ (hf i).aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ f i ω)
  rw [← hj, Real.norm_eq_abs]
  exact single_le_sum (f := fun i ↦ |f i ω|) (fun i _ ↦ abs_nonneg _) (mem_univ j)

/-- The pointwise infimum of finitely many integrable real functions is integrable. -/
lemma Integrable.iInf (hf : ∀ i, Integrable (f i) μ) : Integrable (fun ω ↦ ⨅ i, f i ω) μ := by
  have h := (Integrable.iSup fun i ↦ (hf i).mul_const (-1)).mul_const (-1)
  simp_rw [← Real.iInf_mul_of_nonpos (neg_one_lt_zero (R := ℝ)).le] at h
  simpa using h

/-- The supremum of the integrals of finitely many integrable real functions is at most the
integral of their pointwise supremum. -/
lemma iSup_integral_le (hf : ∀ i, Integrable (f i) μ) :
    ⨆ i, ∫ ω, f i ω ∂μ ≤ ∫ ω, ⨆ i, f i ω ∂μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  exact ciSup_le fun i ↦ integral_mono (hf i) (Integrable.iSup hf) fun ω ↦
    Finite.le_ciSup (f · ω) i

/-- For finitely many integrable real functions with the same integral `m`, at least one, the
integral of their pointwise supremum is `m` if and only if the functions are almost everywhere
equal. -/
lemma integral_iSup_eq_iff_ae_eq [Nonempty ι] {m : ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hm : ∀ i, ∫ ω, f i ω ∂μ = m) :
    ∫ ω, ⨆ i, f i ω ∂μ = m ↔ ∀ᵐ ω ∂μ, ∀ i j, f i ω = f j ω := by
  rw [integral_iSup_eq_iff_forall_ae_eq_iSup hf (Integrable.iSup hf)
    (ae_of_all _ fun ω ↦ (Set.finite_range _).bddAbove) hm]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 h] with ω hω i j
    exact (hω i).trans (hω j).symm
  · filter_upwards [h] with ω hω
    simp only [hω _ i, ciSup_const]

/-- For finitely many integrable real functions with the same integral `m`, at least one, the
integral of their pointwise supremum is larger than `m` if and only if the functions are not almost
everywhere equal. -/
lemma lt_integral_iSup_iff_not_ae_eq [Nonempty ι] {m : ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hm : ∀ i, ∫ ω, f i ω ∂μ = m) :
    m < ∫ ω, ⨆ i, f i ω ∂μ ↔ ¬ ∀ᵐ ω ∂μ, ∀ i j, f i ω = f j ω := by
  have hle : m ≤ ∫ ω, ⨆ i, f i ω ∂μ := by simpa [hm] using iSup_integral_le hf
  rw [hle.lt_iff_ne', ne_eq, integral_iSup_eq_iff_ae_eq hf hm]

end Supremum

section FinsuppSum

variable {α ι 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

/-- The integral of the sum of finitely many integrable functions, weighted by the values of a
finitely supported function `q`, is the weighted sum of their integrals. -/
theorem integral_finsuppSum_mul (q : ι →₀ 𝕜) {f : ι → α → 𝕜}
    (hf : ∀ i ∈ q.support, Integrable (f i) μ) :
    ∫ a, (q.sum fun i c ↦ c * f i a) ∂μ = q.sum fun i c ↦ c * ∫ a, f i a ∂μ := by
  simp only [Finsupp.sum, integral_finsetSum _ fun i hi ↦ (hf i hi).const_mul _,
    integral_const_mul]

end FinsuppSum

section PositivePart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The positive part of an integral is at most the integral of the positive part. -/
lemma posPart_integral_le_integral_posPart (f : Ω → ℝ) :
    (∫ ω, f ω ∂μ)⁺ ≤ ∫ ω, (f ω)⁺ ∂μ := by
  rw [posPart_def]
  refine sup_le ?_ (integral_nonneg fun ω ↦ posPart_nonneg _)
  by_cases hf : Integrable f μ
  · exact integral_mono hf hf.pos_part fun ω ↦ le_posPart _
  · rw [integral_undef hf]
    exact integral_nonneg fun ω ↦ posPart_nonneg _

end PositivePart

section SMulMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {f : Ω → ℝ} {c : ℝ≥0}

/-- If `ν ≤ c • μ`, then the integral against `ν` of a nonnegative integrable real function is at
most `c` times its integral against `μ`. -/
lemma integral_le_mul_integral_of_le_smul (h : ν ≤ c • μ) (hf0 : 0 ≤ᵐ[c • μ] f)
    (hf : Integrable f (c • μ)) : ∫ ω, f ω ∂ν ≤ c * ∫ ω, f ω ∂μ :=
  (integral_mono_measure h hf0 hf).trans_eq <| by
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

/-- If `c • μ ≤ ν`, then `c` times the integral against `μ` of a nonnegative integrable real
function is at most its integral against `ν`. -/
lemma mul_integral_le_integral_of_smul_le (h : c • μ ≤ ν) (hf0 : 0 ≤ᵐ[ν] f)
    (hf : Integrable f ν) : c * ∫ ω, f ω ∂μ ≤ ∫ ω, f ω ∂ν :=
  (integral_mono_measure h hf0 hf).trans_eq' <| by
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

end SMulMeasure

/-- The integral of an almost everywhere nonnegative integrable real function `f` is at least the
contribution `μ.real {a} * f a` of each point `a`. -/
lemma measureReal_singleton_mul_le_integral {α : Type*} {mα : MeasurableSpace α}
    [MeasurableSingletonClass α] {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) (a : α) : μ.real {a} * f a ≤ ∫ x, f x ∂μ := by
  rw [← smul_eq_mul, ← integral_singleton]
  exact setIntegral_le_integral hf hf0

section WeightedComparison

open scoped ENNReal

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Let `r` be nonnegative almost everywhere and let the weighted functions `r Z` and `r X` be
almost everywhere measurable, with `∫⁻ r Z` finite. If the integral of the real gain
`r (Z.toReal - X.toReal)` is nonpositive, then `∫⁻ r Z ≤ ∫⁻ r X`. -/
lemma lintegral_ofReal_mul_le_of_integral_mul_sub_nonpos {r : α → ℝ} {Z X : α → ℝ≥0∞}
    (hr : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hZ : AEMeasurable (fun x ↦ ENNReal.ofReal (r x) * Z x) μ)
    (hX : AEMeasurable (fun x ↦ ENNReal.ofReal (r x) * X x) μ)
    (hZfin : (∫⁻ x, ENNReal.ofReal (r x) * Z x ∂μ) ≠ ∞)
    (hgain : (∫ x, r x * ((Z x).toReal - (X x).toReal) ∂μ) ≤ 0) :
    (∫⁻ x, ENNReal.ofReal (r x) * Z x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (r x) * X x ∂μ := by
  by_cases hXfin : (∫⁻ x, ENNReal.ofReal (r x) * X x ∂μ) = ∞
  · simp [hXfin]
  -- When both integrals are finite, compare their real values through the integral of the gain.
  refine (ENNReal.toReal_le_toReal hZfin hXfin).mp ?_
  rw [← integral_toReal hZ (ae_lt_top' hZ hZfin), ← integral_toReal hX (ae_lt_top' hX hXfin),
    ← sub_nonpos, ← integral_sub (integrable_toReal_of_lintegral_ne_top hZ hZfin)
      (integrable_toReal_of_lintegral_ne_top hX hXfin)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hgain
  filter_upwards [hr] with x hx
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx, mul_sub]

end WeightedComparison

/-- An almost everywhere strongly measurable real function `f` is integrable with a nonpositive
integral if and only if its negative part has a finite integral, at least the integral of its
positive part. -/
lemma integrable_and_integral_nonpos_iff_lintegral_ofReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ 0 ↔ ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ ≠ ⊤ ∧
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ := by
  have h (hfi : Integrable f μ) : ∫ ω, f ω ∂μ ≤ 0 ↔
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi, sub_nonpos]
    exact ENNReal.toReal_le_toReal hfi.lintegral_lt_top.ne hfi.neg.lintegral_lt_top.ne
  refine ⟨fun ⟨hfi, hf0⟩ ↦ ⟨hfi.neg.lintegral_lt_top.ne, (h hfi).1 hf0⟩, fun ⟨hneg, hle⟩ ↦ ?_⟩
  have hfi := integrable_of_lintegral_ofReal_ne_top hf (ne_top_of_le_ne_top hneg hle) hneg
  exact ⟨hfi, (h hfi).2 hle⟩

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {s : Finset ι}

/-- Under a probability measure, the expectation of an integrable real function that is almost
surely at most `c` is at most `c`. -/
lemma integral_le_const {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P) (h : ∀ᵐ ω ∂P, f ω ≤ c) :
    ∫ ω, f ω ∂P ≤ c :=
  (integral_mono_ae hf (integrable_const c) h).trans_eq (by simp)

/-- Under a probability measure, an integrable real function that is almost surely at most `c` and
whose expectation is at least `c` is almost surely equal to `c`. -/
lemma ae_eq_const_of_ae_le_of_le_integral {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P)
    (h : ∀ᵐ ω ∂P, f ω ≤ c) (hc : c ≤ ∫ ω, f ω ∂P) : ∀ᵐ ω ∂P, f ω = c :=
  (integral_eq_iff_of_ae_le hf (integrable_const c) h).1 <| by
    simpa using (integral_le_const hf h).antisymm hc

/-- Under a probability measure, let `f` be an almost everywhere strongly measurable real function
with `0 ≤ f + c` almost surely, and let `0 ≤ a + c`. Then `f` is integrable with expectation at most
`a` if and only if the lower Lebesgue integral of `f + c` is at most `a + c`. -/
lemma integrable_and_integral_le_iff_lintegral_ofReal_add_le {f : Ω → ℝ} {a c : ℝ}
    (hf : AEStronglyMeasurable f P) (hfc : ∀ᵐ ω ∂P, 0 ≤ f ω + c) (hac : 0 ≤ a + c) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ a ↔
      ∫⁻ ω, ENNReal.ofReal (f ω + c) ∂P ≤ ENNReal.ofReal (a + c) := by
  have h (hfi : Integrable f P) :
      ∫⁻ ω, ENNReal.ofReal (f ω + c) ∂P = ENNReal.ofReal (∫ ω, f ω ∂P + c) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_add_const_iff.2 hfi) hfc,
      integral_add hfi (integrable_const c)]
    simp
  refine ⟨fun ⟨hfi, hfa⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [h hfi]
    gcongr
  · have hfi : Integrable f P := integrable_add_const_iff.1 <|
      (lintegral_ofReal_ne_top_iff_integrable (hf.add aestronglyMeasurable_const) hfc).1
        (hle.trans_lt ENNReal.ofReal_lt_top).ne
    rw [h hfi, ENNReal.ofReal_le_ofReal_iff hac] at hle
    exact ⟨hfi, by linarith⟩

section Const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E}

/-- Under a probability measure, the integral of an integrable function minus a constant is the
integral of the function minus the constant. -/
lemma integral_sub_const (hf : Integrable f P) (c : E) :
    ∫ ω, (f ω - c) ∂P = ∫ ω, f ω ∂P - c := by
  rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul]

/-- Under a probability measure, if an almost everywhere strongly measurable function with values in
a Banach space is almost surely at distance at most `D` of `c`, then its integral is at distance at
most `D` of `c`. -/
lemma norm_integral_sub_le_of_norm_sub_le_const (hf : AEStronglyMeasurable f P) {c : E} {D : ℝ}
    (hD : ∀ᵐ ω ∂P, ‖f ω - c‖ ≤ D) : ‖∫ ω, f ω ∂P - c‖ ≤ D := by
  have hi : Integrable f P := integrable_of_norm_sub_le hf (integrable_const c) (integrable_const D)
    (hD.mono fun ω hω ↦ by rwa [norm_sub_rev])
  rw [← integral_sub_const hi]
  simpa using norm_integral_le_of_norm_le_const hD

end Const

/-- Under a probability measure, if `Y ∈ [0, 1]` almost surely has mean at most `m`, then `1 - Y`
has mean at least `1 - m`. -/
lemma one_sub_le_integral_one_sub {Y : Ω → ℝ} {m : ℝ} (hYm : AEMeasurable Y P)
    (hY : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc 0 1) (h : ∫ ω, Y ω ∂P ≤ m) :
    1 - m ≤ ∫ ω, 1 - Y ω ∂P := by
  rw [integral_const_sub (.of_mem_Icc 0 1 hYm hY), probReal_univ, one_smul]
  linarith

/-- Under a probability measure, the expectation of a constant minus a finite sum of integrable
real functions is the constant minus the sum of their expectations. -/
lemma integral_const_sub_sum (c : ℝ) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (c - ∑ i ∈ s, g i ω) ∂P = c - ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  rw [integral_const_sub (integrable_finsetSum _ hg), probReal_univ, one_smul,
    integral_finsetSum _ hg]

/-- If almost surely `∑ i ∈ s, Z i ≤ B + c ∑ i ∈ s, V i` with `c ≥ 0`, where the `Z i` and `V i`
are integrable and the expectations of the `V i` sum to at most `C`, then the expectation of
`∑ i ∈ s, Z i` is at most `B + c C`. The analyses of Exp3 and Exp4 use it to turn pathwise bounds
into bounds on the expected estimated regret. -/
lemma integral_sum_le_add_mul_of_ae_le {Z V : ι → Ω → ℝ} {B c C : ℝ} (hc : 0 ≤ c)
    (hZ : ∀ i ∈ s, Integrable (Z i) P) (hV : ∀ i ∈ s, Integrable (V i) P)
    (hVC : ∑ i ∈ s, ∫ ω, V i ω ∂P ≤ C)
    (hZV : ∀ᵐ ω ∂P, ∑ i ∈ s, Z i ω ≤ B + c * ∑ i ∈ s, V i ω) :
    ∫ ω, ∑ i ∈ s, Z i ω ∂P ≤ B + c * C := by
  calc ∫ ω, ∑ i ∈ s, Z i ω ∂P
  _ ≤ ∫ ω, B + c * ∑ i ∈ s, V i ω ∂P := by
      refine integral_mono_ae (integrable_finsetSum _ hZ)
        ((integrable_const _).add ((integrable_finsetSum _ hV).const_mul _)) ?_
      filter_upwards [hZV] with ω hω
      exact hω
  _ = B + c * ∑ i ∈ s, ∫ ω, V i ω ∂P := by
      rw [integral_add (integrable_const _) ((integrable_finsetSum _ hV).const_mul _),
        integral_const_mul, integral_finsetSum _ hV, integral_const, probReal_univ, one_smul]
  _ ≤ B + c * C := by gcongr

/-- Under a probability measure, `𝔼 f⁺ - c⁺ ≤ 𝔼 |f - c|` for an integrable real function `f`,
since the positive part is `1`-Lipschitz. -/
lemma integral_posPart_sub_posPart_le {f : Ω → ℝ} (hf : Integrable f P) (c : ℝ) :
    ∫ ω, (f ω)⁺ ∂P - c⁺ ≤ ∫ ω, |f ω - c| ∂P := by
  have hf' : Integrable (fun ω ↦ (f ω)⁺) P := hf.pos_part
  rw [← integral_sub_const hf']
  refine integral_mono (hf'.sub (integrable_const _)) (hf.sub (integrable_const c)).abs
    fun ω ↦ (le_abs_self _).trans ?_
  simpa [← Real.dist_eq] using lipschitzWith_posPart.dist_le_mul (f ω) c

/-- Under a probability measure, for `2 C ≤ c`, the logarithm of `1 + h / c` of an almost
everywhere measurable real function `h` with `|h| ≤ C` almost everywhere has mean at least
`𝔼 h / c - (C / c) ^ 2`. -/
lemma integral_div_sub_sq_le_integral_log_one_add_div {h : Ω → ℝ} {C c : ℝ}
    (hh : AEMeasurable h P) (hCc : 2 * C ≤ c) (hhC : ∀ᵐ ω ∂P, |h ω| ≤ C) :
    (∫ ω, h ω ∂P) / c - (C / c) ^ 2 ≤ ∫ ω, Real.log (1 + h ω / c) ∂P := by
  have hhint : Integrable h P := .of_bound hh.aestronglyMeasurable C hhC
  have hhc : ∀ᵐ ω ∂P, |h ω / c| ≤ C / c ∧ C / c ≤ 1 / 2 := by
    filter_upwards [hhC] with ω hω
    have hC : 0 ≤ C := (abs_nonneg _).trans hω
    have hc : 0 ≤ c := by linarith
    rw [abs_div, abs_of_nonneg hc]
    exact ⟨by gcongr, (le_abs_self _).trans
      (LMLExplore.abs_div_le_half_of_two_mul_abs_le (by rwa [abs_of_nonneg hC]))⟩
  have hpt : ∀ᵐ ω ∂P, h ω / c - (C / c) ^ 2 ≤ Real.log (1 + h ω / c) :=
    hhc.mono fun _ hω ↦ Real.sub_sq_le_log_one_add_of_abs_le hω.1 hω.2
  have hlint : Integrable (fun ω ↦ Real.log (1 + h ω / c)) P :=
    .of_bound (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add (hh.div_const c))).aestronglyMeasurable (Real.log 2) <| by
      filter_upwards [hhc] with ω hω
      rw [Real.norm_eq_abs]
      exact Real.abs_log_one_add_le_log_two (hω.1.trans hω.2)
  refine le_of_eq_of_le ?_ (integral_mono_ae (f := fun ω ↦ h ω / c - (C / c) ^ 2)
    ((hhint.div_const c).sub (integrable_const _)) hlint hpt)
  rw [integral_sub_const (hhint.div_const c), integral_div]

/-- Under a probability measure, for `2 C ≤ c` and an almost everywhere measurable real function
`h` with `|h| ≤ C` almost everywhere and `2 C ^ 2 ≤ c 𝔼 h`, the logarithm of `1 + h / c` has mean
at least `𝔼 h / (2 c)`. -/
lemma integral_div_two_mul_le_integral_log_one_add_div {h : Ω → ℝ} {C c : ℝ}
    (hh : AEMeasurable h P) (hCc : 2 * C ≤ c) (hhC : ∀ᵐ ω ∂P, |h ω| ≤ C)
    (hCh : 2 * C ^ 2 ≤ c * ∫ ω, h ω ∂P) :
    (∫ ω, h ω ∂P) / (2 * c) ≤ ∫ ω, Real.log (1 + h ω / c) ∂P := by
  refine le_trans ?_ (integral_div_sub_sq_le_integral_log_one_add_div hh hCc hhC)
  obtain ⟨ω, hω⟩ := hhC.exists
  rcases (by linarith [(abs_nonneg (h ω)).trans hω] : 0 ≤ c).eq_or_lt with rfl | hc
  · simp
  -- `(C / c) ^ 2 ≤ 𝔼 h / (2 c)` is `2 C ^ 2 ≤ c 𝔼 h`
  have : (C / c) ^ 2 ≤ (∫ ω, h ω ∂P) / (2 * c) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith [(by field_simp : (∫ ω, h ω ∂P) / c = 2 * ((∫ ω, h ω ∂P) / (2 * c)))]

/-- Under a probability measure, let `h` be an almost everywhere measurable real function with
`|h| ≤ C` almost everywhere and mean at least `Δ > 0`. For a scale `c` with
`2 C ^ 2 ≤ c Δ ≤ 4 C ^ 2`, the logarithm of `1 + h / c` has mean at least `3 / 16 * (Δ / C) ^ 2`. -/
lemma three_div_sixteen_mul_sq_le_integral_log_one_add_div {h : Ω → ℝ} {C c Δ : ℝ}
    (hh : AEMeasurable h P) (hhC : ∀ᵐ ω ∂P, |h ω| ≤ C) (hΔ : 0 < Δ) (hΔh : Δ ≤ ∫ ω, h ω ∂P)
    (hc : 2 * C ^ 2 ≤ c * Δ) (hc' : c * Δ ≤ 4 * C ^ 2) :
    3 / 16 * (Δ / C) ^ 2 ≤ ∫ ω, Real.log (1 + h ω / c) ∂P := by
  have hΔC : Δ ≤ C := hΔh.trans ((le_abs_self _).trans
    (by simpa using norm_integral_le_of_norm_le_const (f := h) hhC))
  have hC : 0 < C := hΔ.trans_le hΔC
  have hc0 : 0 < c := pos_of_mul_pos_left ((by positivity : 0 < 2 * C ^ 2).trans_le hc) hΔ.le
  refine le_trans ?_ (integral_div_sub_sq_le_integral_log_one_add_div hh (by nlinarith) hhC)
  calc 3 / 16 * (Δ / C) ^ 2
  _ ≤ Δ / c - (C / c) ^ 2 := by
    -- with `y = c Δ`, this is `(3 y - 4 C ^ 2) (4 C ^ 2 - y) ≥ 0`
    rw [← sub_nonneg]
    have h : Δ / c - (C / c) ^ 2 - 3 / 16 * (Δ / C) ^ 2 =
        (3 * (c * Δ) - 4 * C ^ 2) * (4 * C ^ 2 - c * Δ) / (16 * c ^ 2 * C ^ 2) := by
      field_simp
      ring
    rw [h]
    exact div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by positivity)
  _ ≤ (∫ ω, h ω ∂P) / c - (C / c) ^ 2 := by gcongr

section Combination

open scoped NNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  {S : Set (Measure Ω)} {f : Ω → ℝ} {g : Ω → E} {c : ℝ} {μ : Measure Ω}

/-- A property that holds almost everywhere for every member of a set `S` of measures holds
almost everywhere for every finite nonnegative combination of members of `S`. -/
theorem ae_of_mem_span {p : Ω → Prop} (hS : ∀ P ∈ S, ∀ᵐ x ∂P, p x)
    (hμ : μ ∈ Submodule.span ℝ≥0 S) : ∀ᵐ x ∂μ, p x := by
  induction hμ using Submodule.span_induction with
  | mem P hP => exact hS P hP
  | zero => simp
  | add μ ν _ _ hμ hν => exact ae_add_measure_iff.2 ⟨hμ, hν⟩
  | smul r μ _ hμ => exact Measure.ae_smul_measure hμ r

/-- A property that holds almost everywhere for every member of a set `S` of measures holds
almost everywhere for every convex combination of members of `S`. -/
theorem ae_of_mem_convexHull {p : Ω → Prop} (hS : ∀ P ∈ S, ∀ᵐ x ∂P, p x)
    (hμ : μ ∈ convexHull ℝ≥0 S) : ∀ᵐ x ∂μ, p x :=
  ae_of_mem_span hS (convexHull_min Submodule.subset_span (Submodule.convex _) hμ)

/-- A finite nonnegative combination of finite measures is a finite measure. -/
theorem isFiniteMeasure_of_mem_span (hS : ∀ P ∈ S, IsFiniteMeasure P)
    (hμ : μ ∈ Submodule.span ℝ≥0 S) : IsFiniteMeasure μ := by
  induction hμ using Submodule.span_induction with
  | mem P hP => exact hS P hP
  | zero | add | smul => infer_instance

/-- A convex combination of finite measures is a finite measure. -/
theorem isFiniteMeasure_of_mem_convexHull (hS : ∀ P ∈ S, IsFiniteMeasure P)
    (hμ : μ ∈ convexHull ℝ≥0 S) : IsFiniteMeasure μ :=
  isFiniteMeasure_of_mem_span hS (convexHull_min Submodule.subset_span (Submodule.convex _) hμ)

/-- A function integrable under every member of a set `S` of measures is integrable under every
finite nonnegative combination of members of `S`. -/
theorem integrable_of_mem_span (hS : ∀ P ∈ S, Integrable g P) (hμ : μ ∈ Submodule.span ℝ≥0 S) :
    Integrable g μ := by
  induction hμ using Submodule.span_induction with
  | mem P hP => exact hS P hP
  | zero => exact integrable_zero_measure
  | add μ ν _ _ hμ hν => exact hμ.add_measure hν
  | smul r μ _ hμ => exact hμ.smul_measure_nnreal

/-- **Integrals against nonnegative combinations of measures**: a function that is integrable with
integral `0` under every member of a set `S` of measures has integral `0` under every finite
nonnegative combination of members of `S`. -/
theorem integral_eq_zero_of_mem_span [NormedSpace ℝ E] (hS : ∀ P ∈ S, Integrable g P)
    (hS0 : ∀ P ∈ S, ∫ x, g x ∂P = 0) (hμ : μ ∈ Submodule.span ℝ≥0 S) : ∫ x, g x ∂μ = 0 := by
  induction hμ using Submodule.span_induction with
  | mem P hP => exact hS0 P hP
  | zero => simp
  | add μ ν hμ' hν' hμ hν =>
    rw [integral_add_measure (integrable_of_mem_span hS hμ') (integrable_of_mem_span hS hν'), hμ,
      hν, add_zero]
  | smul r μ _ hμ => rw [integral_smul_nnreal_measure, hμ, smul_zero]

/-- **Integrals against convex combinations of measures**: a real function that is integrable
with integral at least `c` under every member of a set `S` of measures has integral at least `c`
under every convex combination of members of `S`. -/
theorem le_integral_of_mem_convexHull (hS : ∀ P ∈ S, Integrable f P)
    (hSc : ∀ P ∈ S, c ≤ ∫ x, f x ∂P) (hμ : μ ∈ convexHull ℝ≥0 S) : c ≤ ∫ x, f x ∂μ := by
  refine (convexHull_min (t := {ν | Integrable f ν ∧ c ≤ ∫ x, f x ∂ν})
    (fun P hP ↦ ⟨hS P hP, hSc P hP⟩) ?_ hμ).2
  rintro ν₁ ⟨hν₁, h1c⟩ ν₂ ⟨hν₂, h2c⟩ a b - - hab
  refine ⟨hν₁.smul_measure_nnreal.add_measure hν₂.smul_measure_nnreal, ?_⟩
  rw [integral_add_measure hν₁.smul_measure_nnreal hν₂.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    smul_eq_mul, smul_eq_mul]
  have hab' : c = a * c + b * c := by
    rw [← add_mul, ← NNReal.coe_add, hab, NNReal.coe_one, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1c a.coe_nonneg, mul_le_mul_of_nonneg_left h2c b.coe_nonneg]

end Combination

section Truncation

open Filter Topology
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Under a finite measure, the truncation `min f c` of a real function `f` from above is
integrable when the negative part of `f` has a finite mean, whether or not its positive part
does. -/
theorem integrable_min_const [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ)
    (hq : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ ≠ ∞) (c : ℝ) :
    Integrable (fun ω ↦ min (f ω) c) μ := by
  refine Integrable.mono' ((integrable_const |c|).add
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp_aemeasurable hf.neg) hq))
    (hf.min aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Function.comp_apply, Pi.neg_apply, ENNReal.toReal_ofReal',
    Real.norm_eq_abs, abs_le]
  -- `-|c| - (f ω)⁻ ≤ min (f ω) c ≤ |c|`
  exact ⟨le_min (by linarith [le_max_left (-f ω) 0, abs_nonneg c])
      (by linarith [neg_abs_le c, le_max_right (-f ω) 0]),
    by linarith [min_le_right (f ω) c, le_abs_self c, le_max_right (-f ω) 0]⟩

/-- **Monotone convergence for truncations from above.** Under a finite measure, the means of the
truncations `min f n` of a real function `f` tend to `𝔼 f⁺ - 𝔼 f⁻` in `ℝ≥0∞`, where `f⁺` may have
an infinite mean. When `f⁻` has an infinite mean, the truncations are not integrable, their
Bochner integrals vanish and so does the limit. -/
theorem tendsto_ofReal_integral_min [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ ω, min (f ω) n ∂μ)) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ - ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ)) := by
  set q := ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ
  by_cases hq : q = ∞
  · rw [hq, ENNReal.sub_top]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [integral_undef fun hint ↦ ?_, ENNReal.ofReal_zero]
    have h := hint.neg.lintegral_lt_top
    -- truncating at `n ≥ 0` does not change the negative part
    simp only [Pi.neg_apply, ENNReal.ofReal_neg_min_of_nonneg n.cast_nonneg] at h
    exact h.ne hq
  -- the truncation at `n` has mean `𝔼[min f⁺ n] - 𝔼 f⁻`
  have hmean (n : ℕ) :
      ENNReal.ofReal (∫ ω, min (f ω) n ∂μ) = ∫⁻ ω, ENNReal.ofReal (min (f ω) n) ∂μ - q := by
    have hn : ∫⁻ _, ENNReal.ofReal n ∂μ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
    have hfin : ∫⁻ ω, ENNReal.ofReal (min (f ω) n) ∂μ ≠ ∞ :=
      ((lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt hn).ne
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_min_const hf hq n)]
    simp_rw [ENNReal.ofReal_neg_min_of_nonneg n.cast_nonneg]
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_toReal hq]
  simp_rw [hmean]
  refine ENNReal.Tendsto.sub ?_ tendsto_const_nhds (Or.inr hq)
  simpa only [Function.comp_def, ENNReal.coe_natCast, ENNReal.ofReal_min, ENNReal.ofReal_natCast]
    using (TauCeti.tendsto_lintegral_min_atTop (μ := μ) (f := fun ω ↦ ENNReal.ofReal (f ω))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ≥0))

/-- **Monotone convergence for truncations from above, for an integrable function.** The means of
the truncations `min f n` of an integrable real function `f` tend to the mean of `f`. -/
theorem Integrable.tendsto_integral_min {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, min (f ω) n ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  refine integral_tendsto_of_tendsto_of_monotone (fun n ↦ hf.mono
      (hf.aemeasurable.min aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)) hf
    (ae_of_all _ fun ω n n' h ↦ min_le_min_left _ (mod_cast h))
    (ae_of_all _ fun ω ↦ tendsto_nhds_of_eventually_eq ?_)
  · -- `|min (f ω) n| ≤ |f ω|`, as `n ≥ 0`
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.2 (abs_nonneg _)).trans n.cast_nonneg),
      (min_le_left _ _).trans (le_abs_self _)⟩
  · filter_upwards [eventually_ge_atTop ⌈f ω⌉₊] with n hn
    exact min_eq_left ((Nat.le_ceil _).trans (mod_cast hn))

end Truncation

section Weight

variable {α E : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {f : α → E} {χ : α → ℝ} {C : ℝ}

/-- Under a finite measure `μ`, multiplying an almost everywhere strongly measurable function `f`
with `‖f‖ ≤ C` almost everywhere by an integrable real weight `χ` that is almost everywhere at most
`1` changes its integral by at most `(μ.real univ - ∫ χ) * C`. -/
theorem norm_integral_sub_integral_smul_le [IsFiniteMeasure μ] (hf : AEStronglyMeasurable f μ)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hχ : Integrable χ μ) (hχ1 : ∀ᵐ x ∂μ, χ x ≤ 1) :
    ‖∫ x, f x ∂μ - ∫ x, χ x • f x ∂μ‖ ≤ (μ.real Set.univ - ∫ x, χ x ∂μ) * C := by
  have h1 : μ.real Set.univ - ∫ x, χ x ∂μ = ∫ x, 1 - χ x ∂μ := by
    simp [integral_sub (integrable_const _) hχ]
  have hχf : Integrable (fun x ↦ χ x • f x) μ := hχ.smul_bdd C hf hfC
  rw [← integral_sub (.of_bound hf C hfC) hχf, h1, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((integrable_const _).sub hχ).mul_const C) ?_
  filter_upwards [hfC, hχ1] with x hx hx1
  have h2 : f x - χ x • f x = (1 - χ x) • f x := by rw [sub_smul, one_smul]
  rw [h2, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hx1)]
  exact mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hx1)

end Weight

section BoundedFunctions

variable {α E : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {f g : α → E} {C ε : ℝ}

/-- Under a finite measure `μ`, the integrals of two almost everywhere strongly measurable functions
bounded by `C` almost everywhere differ by at most `ε * μ.real univ`, plus `2 * C` times the mass of
the set where the functions are at distance at least `ε`, for `ε ≥ 0`. -/
theorem norm_integral_sub_integral_le_add [IsFiniteMeasure μ] (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hgC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C)
    (hε : 0 ≤ ε) :
    ‖∫ x, f x ∂μ - ∫ x, g x ∂μ‖ ≤
      ε * μ.real Set.univ + 2 * C * μ.real {x | ε ≤ ‖f x - g x‖} := by
  set s := {x | ε ≤ ‖f x - g x‖}
  have hs : NullMeasurableSet s μ :=
    nullMeasurableSet_le aemeasurable_const (hf.sub hg).norm.aemeasurable
  have hi : Integrable (s.indicator fun _ ↦ 2 * C) μ := (integrable_const _).indicator₀ hs
  rw [← integral_sub (.of_bound hf C hfC) (.of_bound hg C hgC)]
  calc ‖∫ x, f x - g x ∂μ‖
      ≤ ∫ x, ε + s.indicator (fun _ ↦ 2 * C) x ∂μ := by
        refine norm_integral_le_of_norm_le ((integrable_const _).add hi) ?_
        filter_upwards [hfC, hgC] with x hfx hgx
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx]
          linarith [norm_sub_le_of_le hfx hgx]
        · rw [Set.indicator_of_notMem hx, add_zero]
          exact (not_le.1 hx).le
    _ = _ := by
        rw [integral_add (integrable_const _) hi, integral_indicator₀ hs, setIntegral_const]
        simp [mul_comm]

end BoundedFunctions

section Dirac

variable {α E : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {f : α → E} {a : α}

/-- The integral under the Dirac measure at `a` of a function that is almost everywhere strongly
measurable for this measure is its value at `a`. The singleton `{a}` need not be measurable. -/
theorem AEStronglyMeasurable.integral_dirac (hf : AEStronglyMeasurable f (Measure.dirac a)) :
    ∫ x, f x ∂(Measure.dirac a) = f a := by
  rw [integral_congr_ae hf.ae_eq_mk, integral_dirac' _ _ hf.stronglyMeasurable_mk]
  -- a set of outer measure zero for the Dirac measure at `a` does not contain `a`
  by_contra h
  have h_le := Measure.le_dirac_apply (s := {x | f x ≠ hf.mk f x}) (a := a)
  rw [Set.indicator_of_mem (by simpa using Ne.symm h), ae_iff.1 hf.ae_eq_mk] at h_le
  simp at h_le

end Dirac

end MeasureTheory
