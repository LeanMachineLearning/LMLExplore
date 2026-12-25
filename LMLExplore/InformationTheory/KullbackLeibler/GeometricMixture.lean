/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral
import LMLExplore.InformationTheory.KullbackLeibler.RNDeriv
import LMLExplore.MeasureTheory.Function.L2Space.ConvexCombination
import LMLExplore.MeasureTheory.Function.SpecialFunctions.Log

/-!
# Geometric mixtures from inequalities between relative entropies

Let `S a`, for `a` in a finite type, be finite measures, and `T i`, `i : ι`, families of measures
`T i a` of mass at most one. Suppose that for all weights `x a ≥ 0` and all probability measures
`μ a` with a square integrable density with respect to `S a`, some family `T i` is at least as close
to `μ` as `S`, for the weighted sum of the relative entropies: `∑ a, x a * klIntegral (μ a) (T i a)`
is at most `∑ a, x a * klIntegral (μ a) (S a)`. Then `S` is almost below a geometric mixture of the
families `T i`: some convex combination of the logarithms of the densities of `T i a` with respect
to `S a`, truncated from below, has a negative part with an arbitrarily small integral.

## Main statements

* `ProbabilityTheory.exists_convexCombination_log_rnDeriv`: the geometric mixture.

## Implementation notes

The relative entropies from `μ` to `S` and to `T` differ by the integral of `log (dT/dS)` under `μ`
(`ProbabilityTheory.integral_log_rnDeriv_eq_toReal_klIntegral_sub`), so the hypothesis says that
every nonnegative weight in `L²` gives a nonnegative integral to the logarithm of a density
`dT i/dS`. The minimax statement `MeasureTheory.exists_convexCombination_integral_negPart_le` then
gives the convex combination. The truncation puts the logarithms in `L²`.

Adapted from `EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/GeometricMixture.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`, where the measures are on the same space.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Density

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {μ S T : Measure 𝓧} {q : 𝓧 → ℝ}

/-- The measure with density `q / ∫ q`, for a nonnegative square integrable function `q` with a
nonzero integral, is a probability measure. -/
private lemma isProbabilityMeasure_withDensity_div_integral [IsFiniteMeasure S]
    (hq0 : ∀ x, 0 ≤ q x) (hq2 : MemLp q 2 S) (hI : ∫ x, q x ∂S ≠ 0) :
    IsProbabilityMeasure (S.withDensity fun x ↦ ENNReal.ofReal (q x / ∫ y, q y ∂S)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((hq2.integrable one_le_two).div_const _)
      (ae_of_all _ fun x ↦ div_nonneg (hq0 x) (integral_nonneg hq0)),
    integral_div, div_self hI, ENNReal.ofReal_one]

/-- The density of the measure with density `q / ∫ q` is square integrable. -/
private lemma lintegral_rnDeriv_withDensity_div_integral_sq_ne_top [IsFiniteMeasure S]
    (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq2 : MemLp q 2 S) :
    ∫⁻ x, (S.withDensity fun x ↦ ENNReal.ofReal (q x / ∫ y, q y ∂S)).rnDeriv S x ^ 2 ∂S ≠ ⊤ := by
  have hrn := Measure.rnDeriv_withDensity S (hq.div_const (∫ y, q y ∂S)).ennreal_ofReal
  rw [lintegral_congr_ae (hrn.mono fun x hx ↦ by
    rw [hx, ← ENNReal.ofReal_pow (div_nonneg (hq0 x) (integral_nonneg hq0))])]
  have hp2 : MemLp (fun x ↦ q x / ∫ y, q y ∂S) 2 S := by
    simpa only [div_eq_inv_mul] using hq2.const_mul (∫ y, q y ∂S)⁻¹
  exact hp2.integrable_sq.lintegral_lt_top.ne

/-- For a measure `μ` with density `q / ∫ q` with respect to `S`, the integral of `q` times the
truncated logarithm of the density of `T` is at least `∫ q` times the difference of the relative
entropies from `μ` to `S` and to `T`. -/
private lemma integral_mul_toReal_klIntegral_sub_le [IsFiniteMeasure S] [IsFiniteMeasure T]
    [IsFiniteMeasure μ] (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hI : ∫ x, q x ∂S ≠ 0)
    (hμ : μ = S.withDensity fun x ↦ ENNReal.ofReal (q x / ∫ y, q y ∂S))
    (hS : klIntegral μ S ≠ ⊤) (hT : klIntegral μ T ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    (∫ x, q x ∂S) * ((klIntegral μ S).toReal - (klIntegral μ T).toReal) ≤
      ∫ x, q x * Real.log (max (T.rnDeriv S x).toReal c) ∂S := by
  have hint := integrable_log_rnDeriv_of_klIntegral_ne_top hS hT
  have hac := absolutelyContinuous_of_klIntegral_ne_top hS
  set I := ∫ y, q y ∂S
  have hI0 : 0 < I := (integral_nonneg hq0).lt_of_ne' hI
  -- the density of `T` is positive `μ`-almost everywhere
  have hpos : ∀ᵐ x ∂μ, 0 < (T.rnDeriv S x).toReal := by
    have hμT := absolutelyContinuous_of_klIntegral_ne_top hT
    filter_upwards [hac.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := S) hμT), Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_ne_top T S)] with x h1 h2 h3
    rw [← h1, Pi.mul_apply] at h2
    exact ENNReal.toReal_pos (right_ne_zero_of_mul h2.ne') h3
  have hmax : (fun x ↦ Real.log (max (T.rnDeriv S x).toReal c)) =ᵐ[μ]
      fun x ↦ max (Real.log (T.rnDeriv S x).toReal) (Real.log c) := by
    filter_upwards [hpos] with x hx
    exact Real.strictMonoOn_log.monotoneOn.map_max hx hc
  calc I * ((klIntegral μ S).toReal - (klIntegral μ T).toReal)
  _ ≤ I * ∫ x, Real.log (max (T.rnDeriv S x).toReal c) ∂μ := by
    rw [← integral_log_rnDeriv_eq_toReal_klIntegral_sub hS hT, integral_congr_ae hmax]
    have hsup : Integrable (fun x ↦ max (Real.log (T.rnDeriv S x).toReal) (Real.log c)) μ :=
      hint.sup (integrable_const _)
    exact mul_le_mul_of_nonneg_left (integral_mono hint hsup fun x ↦ le_max_left _ _) hI0.le
  _ = ∫ x, q x * Real.log (max (T.rnDeriv S x).toReal c) ∂S := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul (hq.div_const I).ennreal_ofReal
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (div_nonneg (hq0 x) hI0.le), smul_eq_mul]
    field_simp

end Density

variable {α ι : Type*} [Fintype α] {𝓧 : α → Type*} {m𝓧 : ∀ a, MeasurableSpace (𝓧 a)}
  {S : ∀ a, Measure (𝓧 a)} {T : ι → ∀ a, Measure (𝓧 a)}

/-- The integral form of an inequality between weighted sums of relative entropies: if
`∑ a, I a * klIntegral (μ a) (R a) ≤ ∑ a, I a * klIntegral (μ a) (S a)` with weights `I a ≥ 0`,
nonnegative terms on the left, and finite relative entropies from `μ a` to `S a` when `I a ≠ 0`,
then the relative entropies on the left are finite too when `I a ≠ 0`, and the inequality holds for
the real numbers. -/
private lemma ne_top_and_sum_mul_toReal_sub_nonneg {I : α → ℝ} (hI0 : ∀ a, 0 ≤ I a)
    {s t : α → EReal} (hs : ∀ a, I a ≠ 0 → s a ≠ ⊤) (hs' : ∀ a, s a ≠ ⊥) (ht : ∀ a, 0 ≤ t a)
    (h : ∑ a, (I a : EReal) * t a ≤ ∑ a, (I a : EReal) * s a) :
    (∀ a, I a ≠ 0 → t a ≠ ⊤) ∧ 0 ≤ ∑ a, I a * ((s a).toReal - (t a).toReal) := by
  have hcoe {u : α → EReal} (hu : ∀ a, I a ≠ 0 → u a ≠ ⊤) (hu' : ∀ a, u a ≠ ⊥) (a : α) :
      (I a : EReal) * u a = ((I a * (u a).toReal : ℝ) : EReal) := by
    rcases eq_or_ne (I a) 0 with ha | ha
    · simp [ha]
    · rw [EReal.coe_mul, EReal.coe_toReal (hu a ha) (hu' a)]
  simp only [hcoe hs hs', ← EReal.coe_finsetSum] at h
  have ht_top (a : α) (ha : I a ≠ 0) : t a ≠ ⊤ := by
    intro htop
    have h1 := (Finset.single_le_sum (f := fun a ↦ (I a : EReal) * t a)
      (fun a _ ↦ mul_nonneg (EReal.coe_nonneg.2 (hI0 a)) (ht a)) (Finset.mem_univ a)).trans h
    rw [htop, EReal.coe_mul_top_of_pos ((hI0 a).lt_of_ne' ha), top_le_iff] at h1
    exact EReal.coe_ne_top _ h1
  refine ⟨ht_top, ?_⟩
  simp only [hcoe ht_top fun a ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (ht a),
    ← EReal.coe_finsetSum, EReal.coe_le_coe_iff] at h
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using h

/-- **Geometric mixtures from inequalities between relative entropies.** Let `S a`, for `a` in a
finite type, be finite measures, and `T i`, `i : ι`, families of measures `T i a` of mass at most
one. Suppose that for all weights `x a ≥ 0` and all probability measures `μ a` such that `μ a` has a
square integrable density with respect to `S a` when `x a ≠ 0`, there is an index `i` with
`∑ a, x a * klIntegral (μ a) (T i a) ≤ ∑ a, x a * klIntegral (μ a) (S a)`. Then for all levels
`c > 0` and `ε > 0`, there is a convex combination of the functions
`log (max (d(T i a)/d(S a)) c)`, with the same indices and weights for all `a`, whose negative part
has an integral at most `ε` for each of the measures `S a`
[EVR26, Note 58, proof of Theorem 9]. -/
theorem exists_convexCombination_log_rnDeriv [∀ a, Nonempty (𝓧 a)] [∀ a, IsFiniteMeasure (S a)]
    (hT : ∀ i a, T i a univ ≤ 1)
    (h : ∀ (x : α → ℝ≥0) (μ : ∀ a, Measure (𝓧 a)), (∀ a, IsProbabilityMeasure (μ a)) →
      (∀ a, x a ≠ 0 → μ a ≪ S a ∧ ∫⁻ z, (μ a).rnDeriv (S a) z ^ 2 ∂S a ≠ ⊤) →
      ∃ i, ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (T i a) ≤
        ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (S a))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ (s : Finset ι) (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      ∀ a, ∫ x, max (-∑ i ∈ s, w i * Real.log (max ((T i a).rnDeriv (S a) x).toReal c)) 0 ∂S a ≤
        ε := by
  have hTfin (i : ι) (a : α) : IsFiniteMeasure (T i a) := ⟨(hT i a).trans_lt ENNReal.one_lt_top⟩
  refine exists_convexCombination_integral_negPart_le
    (f := fun i a x ↦ Real.log (max ((T i a).rnDeriv (S a) x).toReal c))
    (fun i a ↦ Measure.integrable_toReal_rnDeriv.memLp_log_max hc ENNReal.ofNat_ne_top)
    (fun q hq hq0 hq2 ↦ ?_) hε
  classical
  -- the probability measures with densities proportional to the weights `q a`
  set I : α → ℝ := fun a ↦ ∫ x, q a x ∂S a
  have hI0 (a : α) : 0 ≤ I a := integral_nonneg (hq0 a)
  set μ : ∀ a, Measure (𝓧 a) := fun a ↦ if I a = 0 then Measure.dirac (Classical.arbitrary _) else
    (S a).withDensity fun x ↦ ENNReal.ofReal (q a x / ∫ y, q a y ∂S a)
  have hμ (a : α) (ha : I a ≠ 0) :
      μ a = (S a).withDensity fun x ↦ ENNReal.ofReal (q a x / ∫ y, q a y ∂S a) := ite_eq_right ha
  have hμS (a : α) (ha : I a ≠ 0) : μ a ≪ S a ∧ ∫⁻ z, (μ a).rnDeriv (S a) z ^ 2 ∂S a ≠ ⊤ := by
    rw [hμ a ha]
    exact ⟨withDensity_absolutelyContinuous _ _,
      lintegral_rnDeriv_withDensity_div_integral_sq_ne_top (hq a) (hq0 a) (hq2 a)⟩
  have hprob (a : α) : IsProbabilityMeasure (μ a) := by
    by_cases ha : I a = 0
    · simp only [μ, ite_eq_left ha]
      infer_instance
    · rw [hμ a ha]
      exact isProbabilityMeasure_withDensity_div_integral (hq0 a) (hq2 a) ha
  have hS_top (a : α) (ha : I a ≠ 0) : klIntegral (μ a) (S a) ≠ ⊤ :=
    klIntegral_ne_top_of_lintegral_rnDeriv_sq_ne_top (hμS a ha).1 (hμS a ha).2
  obtain ⟨i, hi⟩ := h (fun a ↦ (I a).toNNReal) μ hprob fun a ha ↦
    hμS a fun h ↦ ha (by simp [h])
  simp only [Real.coe_toNNReal _ (hI0 _)] at hi
  obtain ⟨hT_top, hsum⟩ := ne_top_and_sum_mul_toReal_sub_nonneg hI0 hS_top
    (fun a ↦ klIntegral_ne_bot _ _) (fun a ↦ klIntegral_nonneg (by simpa using hT i a)) hi
  refine ⟨i, hsum.trans (Finset.sum_le_sum fun a _ ↦ ?_)⟩
  by_cases ha : I a = 0
  · -- a weight with a zero integral is zero almost everywhere
    have h0 := (integral_eq_zero_iff_of_nonneg (hq0 a) ((hq2 a).integrable one_le_two)).1 ha
    rw [ha, zero_mul, integral_eq_zero_of_ae]
    filter_upwards [h0] with x hx
    simp only [hx, Pi.zero_apply, zero_mul]
  · exact integral_mul_toReal_klIntegral_sub_le (hq a) (hq0 a) ha (hμ a ha) (hS_top a ha)
      (hT_top a ha) hc

end ProbabilityTheory
