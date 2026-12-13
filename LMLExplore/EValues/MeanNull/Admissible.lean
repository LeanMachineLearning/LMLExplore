/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MeanNull.Basic
public import LMLExplore.Order.Filter.CompleteClass
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import LMLExplore.Analysis.InnerProductSpace.Dual
import LMLExplore.EValues.Admissible
import LMLExplore.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Maximal bets for a mean in a convex set

Let `Φ : 𝓧 → V` be a measurable statistic with values in a finite-dimensional real inner product
space, and `S ⊆ V`. The bets `ProbabilityTheory.meanBets Φ S` of the null of a mean of `Φ` in `S`
have affine e-variables `ProbabilityTheory.affineEVar Φ S l`, and some of these can be strictly
below others. This file proves that every bet is dominated, at every point, by a *maximal* one,
whose affine e-variable is strictly below that of no bet. This is the pointwise form of
[Cle26b, Lemma 6], without the measurability in the bet `l` of the choice of the maximal one. When
`S` is convex, the e-variables for the null are the measurable functions below the affine e-variable
of a bet [Cle26b, Proposition 1], which is why keeping only the maximal bets loses nothing.

For an equality constraint `S = {m}` every bet is maximal, in a stronger sense: its affine
e-variable is strictly below no e-variable at all, whether affine or not.

Here an e-variable is strictly below another one when it is at most the other at every point and
the two are different, with no exceptional set.

## Main statements

The statistic `Φ` is measurable, with values in a finite-dimensional space, in all these statements
but the first.

* `ProbabilityTheory.upperSemicontinuous_affineEVar`: the affine e-variable at a point is an upper
  semicontinuous function of the bet.
* `ProbabilityTheory.isCompact_meanBets_inter_direction`: the bets in the direction of the affine
  span `ProbabilityTheory.meanSpan Φ S` form a compact set.
* `ProbabilityTheory.exists_finset_forall_affineEVar_eq`: finitely many points detect that one bet
  is strictly below another.
* `ProbabilityTheory.exists_maximalFor_affineEVar_le`: the affine e-variable of every bet is at most
  that of a maximal bet, for any set `S`, the pointwise form of [Cle26b, Lemma 6].
* `ProbabilityTheory.isAdmissible_affineEVar_singleton`: for `S = {m}`, the affine e-variable of
  every bet is maximal among the e-variables, the case of one observation in [Cle26b, Corollary 1].

## Implementation notes

[Cle26b] takes, among the bets that dominate a given one, a bet whose affine function
`1 + ⟪l, y⟫ - σ l`, for `σ` the support function, is the largest at a point `y` of `S` in the
relative interior of the convex hull of the values of `Φ` on the effective domain. Such a point
exists when `S` is convex. Here the objective is instead the sum of the affine e-variables at
finitely many points of the effective domain, chosen such that an affine function of `Φ` that
vanishes at these points vanishes on the effective domain. This is the objective that
`LMLExplore.EValues.ConstraintNull.Admissible` uses for finitely many constraints. It needs no
convexity of `S`. The bets in the direction of the affine span are bounded because each point of
the effective domain is charged by a member of the null, which bounds the affine e-variables there.

The statements are adapted from `Clerico2026Sequential/ForLMLExplore/EValues/MeanNull/Maximal.lean`
in `RemyDegenne/Clerico2026Sequential` at commit `d77bc2019d5c3e131ab38271fa9e7ad156007832`.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory Set LMLExplore
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Φ : 𝓧 → V} {S : Set V} {l : V} {x : 𝓧}

/-! ### The affine e-variable as a function of the bet -/

/-- The affine e-variable of `l` at a point `x` is an upper semicontinuous function of `l`. -/
theorem upperSemicontinuous_affineEVar (Φ : 𝓧 → V) (S : Set V) (x : 𝓧) :
    UpperSemicontinuous fun l ↦ affineEVar Φ S l x := by
  by_cases hx : x ∈ effectiveDomain (meanNull Φ S)
  · simp_rw [affineEVar_eq_iInf hx]
    exact upperSemicontinuous_biInf fun y _ ↦
      (ENNReal.continuous_ofReal.comp (by fun_prop)).upperSemicontinuous
  · simpa [affineEVar_of_notMem hx] using upperSemicontinuous_const

section Projection

variable [(meanSpan Φ S).direction.HasOrthogonalProjection]

/-- The inner products of `l` with the directions of `meanSpan Φ S` only depend on the projection of
`l`. -/
private theorem inner_starProjection_direction_meanSpan {y z : V} (hy : y ∈ meanSpan Φ S)
    (hz : z ∈ meanSpan Φ S) (l : V) :
    ⟪(meanSpan Φ S).direction.starProjection l, z - y⟫ = ⟪l, z - y⟫ := by
  have h : z - y ∈ (meanSpan Φ S).direction := AffineSubspace.vsub_mem_direction hz hy
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 h]

/-- The projection of `l` on the direction of `meanSpan Φ S` has the same affine e-variable as
`l`. -/
@[simp]
theorem affineEVar_starProjection (l : V) :
    affineEVar Φ S ((meanSpan Φ S).direction.starProjection l) = affineEVar Φ S l := by
  ext x
  by_cases hx : x ∈ effectiveDomain (meanNull Φ S)
  · simp only [affineEVar_eq_iInf hx]
    refine iInf_congr fun y ↦ iInf_congr fun hy ↦ ?_
    rw [inner_starProjection_direction_meanSpan hy.2 (map_mem_meanSpan hx)]
  · simp [hx]

/-- The projection of `l` on the direction of `meanSpan Φ S` is a bet exactly when `l` is. -/
@[simp]
theorem starProjection_mem_meanBets_iff :
    (meanSpan Φ S).direction.starProjection l ∈ meanBets Φ S ↔ l ∈ meanBets Φ S := by
  simp only [mem_meanBets_iff_forall_inner_le]
  refine forall₂_congr fun x hx ↦ forall₃_congr fun y _ hyA ↦ ?_
  have h := inner_starProjection_direction_meanSpan hyA (map_mem_meanSpan hx) l
  rw [inner_sub_right, inner_sub_right] at h
  constructor <;> intro _ <;> linarith

end Projection

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-! ### Compactness of the bets -/

/-- For two points `x` and `x'` of the effective domain, `⟪l, Φ x - Φ x'⟫` is bounded above over the
bets `l`. -/
private theorem exists_forall_inner_sub_le (hΦ : Measurable Φ) {x' : 𝓧}
    (hx : x ∈ effectiveDomain (meanNull Φ S)) (hx' : x' ∈ effectiveDomain (meanNull Φ S)) :
    ∃ C : ℝ, ∀ l ∈ meanBets Φ S, ⟪l, Φ x - Φ x'⟫ ≤ C := by
  -- for a member `μ` of mean `m` that charges `x`, the mean of `1 + ⟪l, Φ - m⟫` is `1`, which
  -- bounds its value at `x`, and its value at `x'` is nonnegative
  obtain ⟨μ, hμ, hμx⟩ := mem_effectiveDomain_iff.1 hx
  set m := ∫ x, Φ x ∂μ
  refine ⟨(μ {x})⁻¹.toReal, fun l hl ↦ ?_⟩
  have hmeas : Measurable fun y ↦ ENNReal.ofReal (1 + ⟪l, Φ y - m⟫) := by
    have : Continuous fun v : V ↦ 1 + ⟪l, v - m⟫ := by fun_prop
    exact (this.measurable.comp hΦ).ennreal_ofReal
  have h1 : ENNReal.ofReal (1 + ⟪l, Φ x - m⟫) * μ {x} ≤ 1 := by
    rw [← lintegral_ofReal_one_add_inner_sub_integral hΦ hl hμ, ← lintegral_singleton' hmeas]
    exact setLIntegral_le_lintegral _ _
  have h2 : 1 + ⟪l, Φ x - m⟫ ≤ (μ {x})⁻¹.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ENNReal.inv_ne_top.2 hμx)).1
      (ENNReal.le_inv_iff_mul_le.2 h1)
  have h3 := mem_meanBets_iff_forall_inner_le.1 hl x' hx' m (integral_mem_of_mem_meanNull hμ)
    (integral_mem_meanSpan hΦ hμ)
  rw [inner_sub_right] at h2 ⊢
  linarith

/-- For a measurable statistic `Φ` with values in a finite-dimensional inner product space, the bets
in the direction of `meanSpan Φ S` form a compact set. -/
theorem isCompact_meanBets_inter_direction (hΦ : Measurable Φ) :
    IsCompact (meanBets Φ S ∩ (meanSpan Φ S).direction) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_meanBets.inter (Submodule.isClosed_of_finiteDimensional _)) ?_
  rw [meanSpan_def, direction_affineSpan, vectorSpan_def]
  refine isBounded_of_forall_exists_abs_inner_le inter_subset_right ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
  obtain ⟨C, hC⟩ := exists_forall_inner_sub_le hΦ hx hx'
  obtain ⟨C', hC'⟩ := exists_forall_inner_sub_le hΦ hx' hx
  refine ⟨max C C', fun l hl ↦ abs_le'.2 ⟨(hC l hl.1).trans (le_max_left _ _), ?_⟩⟩
  rw [← inner_neg_right, neg_vsub_eq_vsub_rev]
  exact (hC' l hl.1).trans (le_max_right _ _)

/-! ### Every bet is dominated by a maximal one -/

/-- For a measurable statistic `Φ` with values in a finite-dimensional inner product space,
some finite set `t` of points detects strict domination between bets: if the affine e-variable of a
bet `l'` is at least that of a bet `l` at every point, and its sum over `t` is at most that of `l`,
then the two affine e-variables are equal. -/
theorem exists_finset_forall_affineEVar_eq (hΦ : Measurable Φ) (S : Set V) :
    ∃ t : Finset 𝓧, ∀ l ∈ meanBets Φ S, ∀ l' ∈ meanBets Φ S,
      affineEVar Φ S l ≤ affineEVar Φ S l' →
        ∑ x ∈ t, affineEVar Φ S l' x ≤ ∑ x ∈ t, affineEVar Φ S l x →
          affineEVar Φ S l = affineEVar Φ S l' := by
  set D := effectiveDomain (meanNull Φ S)
  -- on `D`, the affine e-variable of a bet is a combination of `1` and of the coordinates of `Φ`
  let b := stdOrthonormalBasis ℝ V
  let a : Option (Fin (Module.finrank ℝ V)) → 𝓧 → ℝ := fun i x ↦ i.elim 1 fun j ↦ ⟪b j, Φ x⟫
  let ρ : V → Option (Fin (Module.finrank ℝ V)) → ℝ := fun l i ↦
    i.elim (1 - (meanSupport Φ S l).toReal) fun j ↦ ⟪l, b j⟫
  have hρ (l : V) (x : 𝓧) :
      ∑ i, ρ l i * a i x = 1 + ⟪l, Φ x⟫ - (meanSupport Φ S l).toReal := by
    simp only [ρ, a, Fintype.sum_option, Option.elim_none, Option.elim_some, mul_one,
      b.sum_inner_mul_inner]
    ring
  have h0 (l : V) (hl : l ∈ meanBets Φ S) (x : 𝓧) (hx : x ∈ D) : 0 ≤ ∑ i, ρ l i * a i x := by
    rw [hρ]
    linarith [toReal_meanSupport_le hΦ hl hx]
  have hE (l : V) (hl : l ∈ meanBets Φ S) (x : 𝓧) (hx : x ∈ D) :
      affineEVar Φ S l x = ENNReal.ofReal (∑ i, ρ l i * a i x) := by
    rw [hρ, affineEVar_eq_ofReal hΦ hl hx]
  obtain ⟨t, htD, ht⟩ := exists_finset_forall_sum_mul_eq_zero a D
  refine ⟨t, fun l hl l' hl' hle hsum ↦ ?_⟩
  have h := forall_sum_mul_eq_of_forall_le_of_sum_le htD ht (ρ := ρ l) (ρ' := ρ l')
    (fun x hx ↦ ?_) ?_
  · ext x
    by_cases hx : x ∈ D
    · rw [hE l hl x hx, hE l' hl' x hx, h x hx]
    · rw [affineEVar_of_notMem hx, affineEVar_of_notMem hx]
  · rw [← ENNReal.ofReal_le_ofReal_iff (h0 l' hl' x hx), ← hE l hl x hx, ← hE l' hl' x hx]
    exact hle x
  · rw [Finset.sum_congr rfl fun x hx ↦ hE l hl x (htD hx),
      Finset.sum_congr rfl fun x hx ↦ hE l' hl' x (htD hx),
      ← ENNReal.ofReal_sum_of_nonneg fun x hx ↦ h0 l hl x (htD hx),
      ← ENNReal.ofReal_sum_of_nonneg fun x hx ↦ h0 l' hl' x (htD hx)] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun x hx ↦ h0 l hl x (htD hx))).1 hsum

/-- **Every bet is dominated by a maximal one**, the pointwise form of [Cle26b, Lemma 6]: for a
measurable statistic `Φ` with values in a finite-dimensional inner product space and any set `S`,
the affine e-variable of a bet `l` is at most, at every point, that of a maximal bet `l'`: every bet
whose affine e-variable is at least that of `l'` at every point has the same one. -/
theorem exists_maximalFor_affineEVar_le (hΦ : Measurable Φ) (hl : l ∈ meanBets Φ S) :
    ∃ l', MaximalFor (· ∈ meanBets Φ S) (affineEVar Φ S) l' ∧
      affineEVar Φ S l ≤ affineEVar Φ S l' := by
  obtain ⟨t, ht⟩ := exists_finset_forall_affineEVar_eq hΦ S
  -- the bets above `l` in the direction of `meanSpan Φ S` form a compact set `K`, which contains
  -- the projection of every bet above `l`
  set K := meanBets Φ S ∩ (meanSpan Φ S).direction ∩ {η | affineEVar Φ S l ≤ affineEVar Φ S η}
  have hK : IsCompact K := by
    refine (isCompact_meanBets_inter_direction hΦ).inter_right ?_
    simp only [Pi.le_def, ofPred_forall]
    exact isClosed_iInter fun x ↦ (upperSemicontinuous_affineEVar Φ S x).isClosed_preimage _
  have hPK {η : V} (hη : η ∈ meanBets Φ S) (hlη : affineEVar Φ S l ≤ affineEVar Φ S η) :
      (meanSpan Φ S).direction.starProjection η ∈ K :=
    ⟨⟨starProjection_mem_meanBets_iff.2 hη, Submodule.starProjection_apply_mem _ η⟩,
      hlη.trans_eq (affineEVar_starProjection η).symm⟩
  -- a bet of `K` with the largest sum of values at the detecting points is maximal
  obtain ⟨η, ⟨⟨hη, -⟩, hlη⟩, hmax⟩ :=
    UpperSemicontinuousOn.exists_isMaxOn (f := fun η ↦ ∑ x ∈ t, affineEVar Φ S η x)
      ⟨_, hPK hl le_rfl⟩ hK ((upperSemicontinuous_sum fun x _ ↦
        upperSemicontinuous_affineEVar Φ S x).upperSemicontinuousOn K)
  refine ⟨η, ⟨hη, fun η' hη' hle ↦ (ht η hη η' hη' hle ?_).ge⟩, hlη⟩
  simpa using isMaxOn_iff.1 hmax _ (hPK hη' (hlη.trans hle))

/-! ### Equality constraints -/

/-- **For an equality constraint, every bet is maximal**, the case of one observation in
[Cle26b, Corollary 1]: for a measurable statistic `Φ` with values in a finite-dimensional inner
product space, the affine e-variable of a bet is maximal among the e-variables for the null of a
mean equal to `m`, for the order at every point. -/
theorem isAdmissible_affineEVar_singleton (hΦ : Measurable Φ) {m : V} (hl : l ∈ meanBets Φ {m}) :
    Filter.IsAdmissible ⊤ {E | IsEVar E (meanNull Φ {m})} (affineEVar Φ {m} l) := by
  have h := isExactEVar_affineEVar_singleton hΦ hl
  refine h.isAdmissible_top_of_forall_exists_lintegral_eq_one fun x hx ↦ ?_
  obtain ⟨μ, hμ, hμx⟩ := mem_effectiveDomain_iff.1
    (not_not.1 (mt (affineEVar_of_notMem · l) hx))
  exact ⟨μ, hμ, hμx, h.lintegral_eq_one hμ⟩

end ProbabilityTheory
