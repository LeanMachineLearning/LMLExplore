/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MeanNull.Basic
public import LMLExplore.Order.Filter.CompleteClass
import LMLExplore.Analysis.Convex.Intrinsic
import LMLExplore.Analysis.Convex.StdSimplex
import LMLExplore.Basic.ENNReal.BigOperators
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The complete class for a mean in a convex set

Let `Φ : 𝓧 → V` be a measurable statistic on any measurable space `𝓧`, with values in a
finite-dimensional real inner product space, and let `S ⊆ V` be a convex set, not necessarily closed
or measurable. The e-variables for the null `ProbabilityTheory.meanNull Φ S` of a mean of `Φ` in `S`
are exactly the measurable functions that are at most, at every point, the affine e-variable
`ProbabilityTheory.affineEVar Φ S l` of some bet `l` [Cle26b, Proposition 1]. For `σ` the support
function of the null, this affine e-variable is `1 + ⟪l, Φ x⟫ - σ l` on the effective domain, the
set of the points charged by some member of the null, and `∞` elsewhere, where the null puts no
constraint on an e-variable.

The domination only uses the finitely supported members of the null, and holds for functions that
are not assumed measurable. This is the form that a sequential argument needs, where the function to
dominate is a supremum of means over the possible continuations of an experiment.

## Main statements

* `ProbabilityTheory.exists_mem_meanBets_le_affineEVar`: a function, measurable or not, whose mean
  is at most `1` under the finitely supported members of the null is at most the affine e-variable
  of some bet.
* `ProbabilityTheory.isEVar_meanNull_iff`: the e-variables for the null of a mean in a convex set
  are the measurable functions below the affine e-variable of a bet [Cle26b, Proposition 1].
* `ProbabilityTheory.isCompleteClass_affineEVar`: the affine e-variables of the bets form a complete
  class, for the pointwise order.
* `ProbabilityTheory.isEVar_meanNull_singleton_iff`: the e-variables for the null of a mean equal to
  `m` are the measurable functions that are at most `1 + ⟪l, Φ x - m⟫` on the effective domain, for
  some `l` for which this is nonnegative there.

## Implementation notes

[Cle26b] derives Proposition 1 from the sequential complete class [Cle26b, Theorem 1], whose
proof contains the separation argument. Here Proposition 1 is proved directly. The convex hull `G`
of the graph of the function over the effective domain has height at most `1` above `S`, since each
of its points is a mean under a finitely supported law. Some member of the null has its mean in the
intrinsic interior of the projection of `G`
(`ProbabilityTheory.exists_mem_meanNull_integral_mem_intrinsicInterior`), so that
`Convex.exists_forall_snd_le_add_map_sub` separates `G` from the points of height above `1` over `S`
by a hyperplane that is not vertical, whose slope is the bet. [Cle26b] assumes that `𝓧` is a
standard Borel space and that `S` is not empty; neither is needed.

The statements are adapted from
`Clerico2026Sequential/ForLMLExplore/EValues/MeanNull/CompleteClass.lean` in
`RemyDegenne/Clerico2026Sequential` at commit `d77bc2019d5c`, with finite sums in place of the
integrals under the finitely supported members, which removes the assumption that the singletons of
`𝓧` are measurable.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory Set LMLExplore
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V] {Φ : 𝓧 → V} {S : Set V}
  {E : 𝓧 → ℝ≥0∞}

/-- **One-step domination by affine e-variables**: let `Φ` be a measurable statistic with values in
a finite-dimensional inner product space and `S` a convex set. If a function `g`, measurable or not,
has mean `∑ y ∈ s, p y * g y` at most `1` under every finitely supported member
`∑ y ∈ s, p y • δ y` of the null of a mean in `S`, then `g` is at most the affine e-variable of some
bet at every point. This is the separation argument of [Cle26b, proof of Lemma 4]. -/
theorem exists_mem_meanBets_le_affineEVar (hΦ : Measurable Φ) (hS : Convex ℝ S) {g : 𝓧 → ℝ≥0∞}
    (hg : ∀ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞), ∑ y ∈ s, p y • Measure.dirac y ∈ meanNull Φ S →
      ∑ y ∈ s, p y * g y ≤ 1) :
    ∃ l ∈ meanBets Φ S, g ≤ affineEVar Φ S l := by
  set D := effectiveDomain (meanNull Φ S)
  rcases (meanNull Φ S).eq_empty_or_nonempty with h0 | hne
  · exact ⟨0, zero_mem_meanBets, fun x ↦ by simp [h0]⟩
  -- Step 1: `g` is finite on the effective domain.
  have hgfin (x : 𝓧) (hx : x ∈ D) : g x ≠ ∞ := fun htop ↦ by
    obtain ⟨s, p, hp, hxs, hpx⟩ := exists_sum_smul_dirac_mem_meanNull_of_mem_effectiveDomain hΦ hx
    have := (Finset.single_le_sum_of_canonicallyOrdered (f := fun y ↦ p y * g y) hxs).trans
      (hg s p hp)
    simp [htop, ENNReal.mul_top hpx] at this
  -- Step 2: the convex hull `G` of the graph of `g` over `D` has height at most `1` above `S`.
  set G := convexHull ℝ ((fun x ↦ (Φ x, (g x).toReal)) '' D) with hG
  have hGS : ∀ q ∈ G, q.1 ∈ S → q.2 ≤ 1 := fun q hq hqS ↦ by
    obtain ⟨w, hwD, rfl⟩ := mem_convexHull_image_iff.1 hq
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hqS ⊢
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hqS ⊢
    refine ENNReal.ofReal_le_one.1 ?_
    rw [ENNReal.ofReal_sum_mul_toReal (fun x _ ↦ w.nonneg x) fun x hx ↦ hgfin x (hwD hx)]
    exact hg _ _ ((sum_support_smul_dirac_mem_meanNull_iff hΦ.stronglyMeasurable w).2
      (by rwa [Finsupp.linearCombination_apply, Finsupp.sum]))
  -- Step 3: separate, and read the bet off the functional.
  have hfst : Prod.fst '' G = convexHull ℝ (Φ '' D) := by
    rw [hG, ← LinearMap.coe_fst (R := ℝ), LinearMap.image_convexHull, image_image]
    simp
  obtain ⟨μ, hμ, hm⟩ := exists_mem_meanNull_integral_mem_intrinsicInterior hΦ hS hne
  rw [← hfst] at hm
  obtain ⟨φ, hφ⟩ := (convex_convexHull ℝ _).exists_forall_snd_le_add_map_sub hS
    ⟨_, integral_mem_of_mem_meanNull hμ, hm⟩ hGS
  set l := (InnerProductSpace.toDual ℝ V).symm φ
  have hl (x : 𝓧) (hx : x ∈ D) (y : V) (hy : y ∈ S) (hyA : y ∈ meanSpan Φ S) :
      (g x).toReal ≤ 1 + ⟪l, Φ x - y⟫ := by
    rw [InnerProductSpace.toDual_symm_apply]
    refine hφ _ (subset_convexHull ℝ _ (mem_image_of_mem _ hx)) y ⟨hy, ?_⟩
    rwa [hfst, affineSpan_convexHull, ← meanSpan_def]
  refine ⟨l, mem_meanBets_iff_forall_inner_le.2 fun x hx y hy hyA ↦ ?_, fun x ↦ ?_⟩
  · linarith [hl x hx y hy hyA, inner_sub_right (𝕜 := ℝ) l (Φ x) y,
      ENNReal.toReal_nonneg (a := g x)]
  · by_cases hx : x ∈ D
    · rw [← ENNReal.ofReal_toReal (hgfin x hx)]
      exact ofReal_le_affineEVar (hl x hx)
    · simp [affineEVar_of_notMem hx]

/-- **The e-variables for a mean in a convex set** [Cle26b, Proposition 1]: for a measurable
statistic `Φ` with values in a finite-dimensional inner product space and a convex set `S`, the
e-variables for the null of a mean in `S` are the measurable functions that are at most the affine
e-variable of some bet at every point. -/
theorem isEVar_meanNull_iff (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    IsEVar E (meanNull Φ S) ↔ Measurable E ∧ ∃ l ∈ meanBets Φ S, E ≤ affineEVar Φ S l := by
  refine ⟨fun h ↦ ⟨h.measurable, exists_mem_meanBets_le_affineEVar hΦ hS fun s p hp ↦ ?_⟩,
    fun ⟨hE, l, hl, hle⟩ ↦ (isEVar_affineEVar hΦ hS hl).mono hE hle⟩
  simpa [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac' _ h.measurable]
    using h.lintegral_le_one hp

/-- For a measurable statistic `Φ` with values in a finite-dimensional inner product space and a
convex set `S`, the affine e-variables of the bets form a complete class of e-variables for the null
of a mean in `S`: they are e-variables, and every e-variable is at most one of them at every
point. -/
theorem isCompleteClass_affineEVar (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    Filter.IsCompleteClass ⊤ {E | IsEVar E (meanNull Φ S)} (affineEVar Φ S '' meanBets Φ S) where
  subset := image_subset_iff.2 fun _ ↦ isEVar_affineEVar hΦ hS
  exists_eventuallyLE E hE := by
    obtain ⟨-, l, hl, hle⟩ := (isEVar_meanNull_iff hΦ hS).1 hE
    exact ⟨_, mem_image_of_mem _ hl, .of_forall hle⟩

/-- **The e-variables for a mean equal to `m`**, the case `S = {m}` of [Cle26b, Proposition 1]: for
a measurable statistic `Φ` with values in a finite-dimensional inner product space, the e-variables
for the null of a mean equal to `m` are the measurable functions that are at most
`1 + ⟪l, Φ x - m⟫` at every point `x` of the effective domain, for some `l` for which this is
nonnegative at all these points. -/
theorem isEVar_meanNull_singleton_iff (hΦ : Measurable Φ) {m : V} :
    IsEVar E (meanNull Φ {m}) ↔ Measurable E ∧ ∃ l : V, ∀ x ∈ effectiveDomain (meanNull Φ {m}),
      0 ≤ 1 + ⟪l, Φ x - m⟫ ∧ E x ≤ ENNReal.ofReal (1 + ⟪l, Φ x - m⟫) := by
  rw [isEVar_meanNull_iff hΦ (convex_singleton m)]
  refine and_congr_right fun _ ↦ exists_congr fun l ↦ ?_
  rw [forall₂_and]
  refine and_congr ?_ ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · refine mem_meanBets_iff.trans (forall₂_congr fun x hx ↦ ?_)
    obtain ⟨μ, hμ, -⟩ := mem_effectiveDomain_iff.1 hx
    rw [meanSupport_singleton hΦ ⟨μ, hμ⟩, EReal.coe_le_coe_iff, inner_sub_right, ← add_sub_assoc,
      sub_nonneg]
  · rw [← affineEVar_singleton_of_mem hΦ hx]
    exact h x
  · by_cases hx : x ∈ effectiveDomain (meanNull Φ {m})
    · rw [affineEVar_singleton_of_mem hΦ hx]
      exact h x hx
    · simp [hx]

end ProbabilityTheory
