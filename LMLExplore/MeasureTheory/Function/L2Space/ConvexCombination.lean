/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import LMLExplore.Analysis.Convex.Cone.Dual
import LMLExplore.MeasureTheory.Function.L2Space.Dual
import LMLExplore.MeasureTheory.Function.LpOrder
import LMLExplore.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Convex combinations with a small negative part

A minimax statement in `L²`. Let `f i`, `i : ι`, be square integrable functions such that every
nonnegative square integrable weight `q` gives a nonnegative integral `∫ q * f i` for some `i`. Then
some convex combinations of the functions `f i` have an arbitrarily small negative part in `L¹`. The
statement is for a finite family of finite measures `m a`, on spaces that may depend on `a`: the
same convex combination is then good for all the measures.

## Main statements

* `MeasureTheory.exists_convexCombination_integral_negPart_le`: the convex combination.

## Implementation notes

By the Riesz representation theorem, the continuous linear functionals on `∀ a, L²(m a)` that are
nonnegative on the cone of nonnegative functions are the integrals against nonnegative weights
(`MeasureTheory.L2.exists_nonneg_forall_eq_sum_integral_mul_of_nonneg`). The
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
open scoped ENNReal Pointwise

namespace MeasureTheory

variable {α ι : Type*} [Fintype α] {𝓧 : α → Type*} {m𝓧 : ∀ a, MeasurableSpace (𝓧 a)}
  {m : ∀ a, Measure (𝓧 a)}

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
      obtain ⟨g, hg0, hg⟩ := L2.exists_nonneg_forall_eq_sum_integral_mul_of_nonneg ℓ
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
  set C : α → ℝ := fun a ↦ (m a univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
  have hC (a : α) : 0 ≤ C a := ENNReal.toReal_nonneg
  set M : ℝ := ∑ a, C a
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ hC a
  obtain ⟨_, ⟨c, hc, p, hp, rfl⟩, hcp⟩ := Metric.mem_closure_iff.1 h0 (ε / (1 + M)) (by positivity)
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw, hw1, rfl⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, dist_zero_left] at hcp
  refine ⟨s, w, hw, hw1, fun a ↦ ?_⟩
  set v := ∑ i ∈ s, w i • F i - p
  have hv : ∀ᵐ x ∂m a, max (-∑ i ∈ s, w i * f i a x) 0 ≤ ‖v a x‖ := by
    have hva : v a = ∑ i ∈ s, w i • F i a - p a := by simp [v]
    rw [hva]
    filter_upwards [Lp.coeFn_sum_smul_ae_eq_of_ae_eq w fun i (_ : i ∈ s) ↦ hF i a,
      Lp.ae_max_neg_zero_le_norm_sub (∑ i ∈ s, w i • F i a)
        ((PointedCone.mem_positive ℝ _).1 hp a)] with x h1 h2
    simpa only [h1, smul_eq_mul] using h2
  calc ∫ x, max (-∑ i ∈ s, w i * f i a x) 0 ∂m a
  _ ≤ ∫ x, ‖v a x‖ ∂m a := integral_mono_of_nonneg (ae_of_all _ fun x ↦ le_max_right _ _)
    (((Lp.memLp (v a)).integrable one_le_two).norm) hv
  _ ≤ C a * ‖v a‖ := Lp.integral_norm_le_mul_norm _
  _ ≤ (1 + M) * (ε / (1 + M)) := by
    gcongr
    · exact le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (fun a _ ↦ hC a) (Finset.mem_univ a))
    · exact (norm_le_pi_norm v a).trans hcp.le
  _ = ε := mul_div_cancel₀ _ (by positivity)

end MeasureTheory
