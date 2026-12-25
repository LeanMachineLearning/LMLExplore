/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import LMLExplore.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Convex combinations with a small negative part

A minimax statement in `L²`. Let `f i`, `i : ι`, be square integrable functions such that every
nonnegative square integrable weight `q` gives a nonnegative integral `∫ q * f i` for some `i`. Then
some convex combinations of the functions `f i` have an arbitrarily small negative part in `L¹`. The
statement is for a finite family of measures `m a`, on spaces that may depend on `a`: the same
convex combination is then good for all the measures.

## Main statements

* `MeasureTheory.exists_convexCombination_integral_negPart_le`: the convex combination.

## Implementation notes

By the Riesz representation theorem, the continuous linear functionals on `∀ a, L²(m a)` that are
nonnegative on the cone of nonnegative functions are the integrals against nonnegative weights. The
hypothesis on the weights thus says that each of them takes a nonnegative value on the convex hull
of the functions `f i`, which is then at distance zero from the cone
(`PointedCone.zero_mem_closure_sub_of_forall_exists_nonneg`).

This is the minimax step of [EVR26, Note 58, proof of Theorem 9], adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Function/L2Space/ConvexCombination.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measures are on the same space.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*.
-/

public section

open Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace MeasureTheory

/-- The `L¹` norm of an element of `L²` is at most its `L²` norm times the square root of the mass
of the measure. -/
lemma Lp.integral_norm_le_norm_mul_sqrt {𝓧 E : Type*} {m𝓧 : MeasurableSpace 𝓧} {μ : Measure 𝓧}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ * √(μ.real univ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
    (Lp.aestronglyMeasurable f)
  rw [show (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at h
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def, Real.sqrt_eq_rpow,
    measureReal_def, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))) h

variable {α ι : Type*} [Fintype α] {𝓧 : α → Type*} {m𝓧 : ∀ a, MeasurableSpace (𝓧 a)}
  {m : ∀ a, Measure (𝓧 a)}

/-- A continuous linear functional on a finite product of spaces `L²(m a)` that is nonnegative on
the nonnegative functions is the sum of the integrals against nonnegative weights. -/
private lemma exists_nonneg_forall_eq_sum_integral_mul (ℓ : StrongDual ℝ (∀ a, Lp ℝ 2 (m a)))
    (hℓ : ∀ p, 0 ≤ p → 0 ≤ ℓ p) :
    ∃ g : ∀ a, Lp ℝ 2 (m a), (∀ a, 0 ≤ g a) ∧ ∀ v, ℓ v = ∑ a, ∫ x, g a x * v a x ∂m a := by
  classical
  set g : ∀ a, Lp ℝ 2 (m a) := fun a ↦ (InnerProductSpace.toDual ℝ (Lp ℝ 2 (m a))).symm
    (ℓ.comp (ContinuousLinearMap.single ℝ (fun a ↦ Lp ℝ 2 (m a)) a))
  have hg (a : α) (v : Lp ℝ 2 (m a)) : ℓ (Pi.single a v) = ∫ x, g a x * v x ∂m a := by
    rw [← ContinuousLinearMap.single_apply ℝ, ← ContinuousLinearMap.comp_apply,
      ← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  refine ⟨g, fun a ↦ ?_, fun v ↦ ?_⟩
  · -- the integral against the negative part of the weight is nonnegative
    have hneg : 0 ≤ Lp.negPart (g a) := (Lp.coeFn_nonneg _).1 <| by
      filter_upwards [Lp.coeFn_negPart_eq_max (g a)] with x hx
      exact hx ▸ le_max_right _ _
    have h1 := hℓ (Pi.single a (Lp.negPart (g a))) (Pi.single_nonneg.2 hneg)
    have h2 : (fun x ↦ g a x * Lp.negPart (g a) x) =ᵐ[m a] fun x ↦ -max (-g a x) 0 ^ 2 := by
      filter_upwards [Lp.coeFn_negPart_eq_max (g a)] with x hx
      rw [hx]
      rcases le_total 0 (g a x) with h | h
      · simp [h]
      · rw [max_eq_left (neg_nonneg.2 h)]
        ring
    rw [hg, integral_congr_ae h2, integral_neg, neg_nonneg] at h1
    have h3 := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
      (Lp.memLp (g a)).neg.pos_part.integrable_sq).1
      (h1.antisymm (integral_nonneg fun x ↦ sq_nonneg _))
    refine (Lp.coeFn_nonneg _).1 ?_
    filter_upwards [h3] with x hx
    simpa using hx
  · conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hg a (v a)

/-- **Convex combinations with a small negative part.** Let `f i a`, for `i : ι` and `a` in a finite
type, be functions with `f i a` square integrable for the finite measure `m a`. Suppose that for all
nonnegative weights `q a`, square integrable for `m a`, there is an index `i` with
`0 ≤ ∑ a, ∫ q a * f i a ∂(m a)`. Then for every `ε > 0` there is a convex combination of the
families `f i` whose negative part has an integral at most `ε` for each of the measures `m a`
[EVR26, Note 58, proof of Theorem 9]. -/
theorem exists_convexCombination_integral_negPart_le [∀ a, IsFiniteMeasure (m a)]
    {f : ι → ∀ a, 𝓧 a → ℝ} (hf : ∀ i a, MemLp (f i a) 2 (m a))
    (h : ∀ q : ∀ a, 𝓧 a → ℝ, (∀ a, Measurable (q a)) → (∀ a x, 0 ≤ q a x) →
      (∀ a, MemLp (q a) 2 (m a)) → ∃ i, 0 ≤ ∑ a, ∫ x, q a x * f i a x ∂m a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ι) (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      ∀ a, ∫ x, max (-∑ i ∈ s, w i * f i a x) 0 ∂m a ≤ ε := by
  -- the functions as points of the product of the spaces `L²(m a)`
  set F : ι → ∀ a, Lp ℝ 2 (m a) := fun i a ↦ (hf i a).toLp (f i a)
  have hF (i : ι) (a : α) : F i a =ᵐ[m a] f i a := (hf i a).coeFn_toLp
  set K := PointedCone.positive ℝ (∀ a, Lp ℝ 2 (m a))
  have h0 := K.zero_mem_closure_sub_of_forall_exists_nonneg (convex_convexHull ℝ (range F))
    fun ℓ hℓ ↦ by
      obtain ⟨g, hg0, hg⟩ := exists_nonneg_forall_eq_sum_integral_mul ℓ
        fun p hp ↦ hℓ p ((PointedCone.mem_positive ℝ _).2 hp)
      have hq (a : α) : (fun x ↦ max (g a x) 0) =ᵐ[m a] g a := by
        filter_upwards [(Lp.coeFn_nonneg (g a)).2 (hg0 a)] with x hx
        exact max_eq_left hx
      obtain ⟨i, hi⟩ := h (fun a x ↦ max (g a x) 0)
        (fun a ↦ (Lp.stronglyMeasurable (g a)).measurable.max measurable_const)
        (fun a x ↦ le_max_right _ _) fun a ↦ (memLp_congr_ae (hq a)).2 (Lp.memLp (g a))
      refine ⟨F i, subset_convexHull ℝ _ (mem_range_self i), hi.trans_eq ?_⟩
      rw [hg]
      refine Finset.sum_congr rfl fun a _ ↦ integral_congr_ae ?_
      filter_upwards [hq a, hF i a] with x h1 h2
      rw [h1, h2]
  -- a point of the convex hull close to the cone
  set M : ℝ := ∑ a, √((m a).real univ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ Real.sqrt_nonneg _
  obtain ⟨_, ⟨c, hc, p, hp, rfl⟩, hcp⟩ := Metric.mem_closure_iff.1 h0 (ε / (1 + M)) (by positivity)
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw, hw1, rfl⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, dist_zero_left] at hcp
  refine ⟨s, w, hw, hw1, fun a ↦ ?_⟩
  set v := ∑ i ∈ s, w i • F i - p
  have hv : ∀ᵐ x ∂m a, max (-∑ i ∈ s, w i * f i a x) 0 ≤ ‖v a x‖ := by
    have hva : v a = ∑ i ∈ s, w i • F i a - p a := by simp [v]
    have hsum : (∑ i ∈ s, w i • F i a : Lp ℝ 2 (m a)) =ᵐ[m a] fun x ↦ ∑ i ∈ s, w i * f i a x := by
      have h1 : ∀ᵐ x ∂m a, ∀ i ∈ s, (w i • F i a : Lp ℝ 2 (m a)) x = w i * f i a x := by
        refine (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ?_
        filter_upwards [Lp.coeFn_smul (w i) (F i a), hF i a] with x h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      filter_upwards [h1, Lp.coeFn_finsetSum s fun i ↦ (w i • F i a : Lp ℝ 2 (m a))] with x h1 h2
      rw [h2, Finset.sum_apply, Finset.sum_congr rfl h1]
    have hp0 : 0 ≤ p a := (PointedCone.mem_positive ℝ _).1 hp a
    rw [hva]
    filter_upwards [hsum, (Lp.coeFn_nonneg _).2 hp0,
      Lp.coeFn_sub (∑ i ∈ s, w i • F i a) (p a)] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, Real.norm_eq_abs, abs_sub_comm]
    refine max_le (le_trans ?_ (le_abs_self _)) (abs_nonneg _)
    rw [Pi.zero_apply] at h2
    linarith
  calc ∫ x, max (-∑ i ∈ s, w i * f i a x) 0 ∂m a
  _ ≤ ∫ x, ‖v a x‖ ∂m a := integral_mono_of_nonneg (ae_of_all _ fun x ↦ le_max_right _ _)
    (((Lp.memLp (v a)).integrable one_le_two).norm) hv
  _ ≤ ‖v a‖ * √((m a).real univ) := Lp.integral_norm_le_norm_mul_sqrt _
  _ ≤ ε / (1 + M) * (1 + M) := by
    gcongr
    · exact (norm_le_pi_norm v a).trans hcp.le
    · refine le_add_of_nonneg_of_le zero_le_one ?_
      exact Finset.single_le_sum (f := fun a ↦ √((m a).real univ))
        (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ a)
  _ = ε := div_mul_cancel₀ _ (by positivity)

end MeasureTheory
