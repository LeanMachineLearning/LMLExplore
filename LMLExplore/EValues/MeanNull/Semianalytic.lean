/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MeanNull.Basic
public import LMLExplore.EValues.Null.Polar
public import LMLExplore.MeasureTheory.Constructions.Polish.Semianalytic
import LMLExplore.Analysis.Convex.Intrinsic
import LMLExplore.EValues.Null.FinitaryUpperExp
import LMLExplore.MeasureTheory.Measure.Weighted

/-!
# Upper semianalytic functions and the null of a mean in a convex set

Let `Φ : 𝓧 → V` be a Borel statistic on a Polish space, with values in a finite-dimensional real
normed space, and `S ⊆ V` a convex set. For an upper semianalytic function `u : Z × 𝓧 → ℝ≥0∞` on a
product of Polish spaces, this file shows that the largest mean of `y ↦ u (z, y)` under the finitely
supported members of the null `ProbabilityTheory.meanNull Φ S` is an upper semianalytic function of
`z`. The continuation envelope of an e-process against a conditional mean in `S` is obtained by
repeating this operation. Its upper semianalyticity [Cle26b, Proposition 3] is what allows a Borel
choice of the bets that dominate the e-process.

When `S` is Borel, so is the set of the weights and locations of the finitely supported members, and
`ProbabilityTheory.upperSemianalytic_upperExp_finSupp` applies. A convex set need not be Borel, but
it can be replaced by a smaller Borel set.

## Main statements

* `ProbabilityTheory.exists_measurableSet_forall_upperExp_finSupp_meanNull_eq`: for a convex set
  `S`, some Borel set `T ⊆ S` gives the same upper expectations over finitely supported members.
* `ProbabilityTheory.upperSemianalytic_upperExp_finSupp_meanNull`: for a Borel statistic and a
  convex set `S`, the largest mean of `y ↦ u (z, y)` under the finitely supported members of the
  null is upper semianalytic in `z`, if `u` is upper semianalytic.

## Implementation notes

The set `T` is the intrinsic interior of the convex set `K` of the means of the finitely supported
members of the null. A member `μ` is a limit of the mixtures `c • μ + (1 - c) • ν` as `c` tends to
`1`, for `ν` a finitely supported member with mean in `T`, and these mixtures have their means in
`T`. This plays the part of [Cle26b, Lemma 11], which replaces `S` by the relative interior of its
intersection with the affine span of the values of `Φ` on the effective domain.

This file is adapted from `Clerico2026Sequential/ForLMLExplore/EValues/MeanNull/SemiAnalytic.lean`
in `RemyDegenne/Clerico2026Sequential` at commit `d77bc2019d5c3e131ab38271fa9e7ad156007832`.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory Set LMLExplore
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Φ : 𝓧 → V} {S : Set V}

/-- The means of `Φ` under the finitely supported members of the null of a mean in a convex set form
a convex set. -/
private theorem convex_image_integral_finSupp_meanNull (hS : Convex ℝ S) :
    Convex ℝ ((fun μ : Measure 𝓧 ↦ ∫ x, Φ x ∂μ) ''
      {μ ∈ meanNull Φ S | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0}) := by
  rintro _ ⟨μ, ⟨hμ, hμs⟩, rfl⟩ _ ⟨ν, ⟨hν, hνs⟩, rfl⟩ a b ha hb hab
  have hmem := smul_add_smul_mem_meanNull hμ hν (a := .ofReal a) (b := .ofReal b)
    (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]) (mem_singleton _)
  rw [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hmem
  exact ⟨_, ⟨meanNull_mono (singleton_subset_iff.2 (hS (integral_mem_of_mem_meanNull hμ)
    (integral_mem_of_mem_meanNull hν) ha hb hab)) hmem,
    exists_finset_smul_add_smul_compl_eq_zero hμs hνs _ _⟩, integral_mem_of_mem_meanNull hmem⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Reduction to a Borel set of means**: for a statistic `Φ` with values in a finite-dimensional
space and a convex set `S`, there is a Borel set `T ⊆ S` such that every function has the same upper
expectation over the finitely supported members of the null of a mean in `T` and over those of the
null of a mean in `S`. -/
theorem exists_measurableSet_forall_upperExp_finSupp_meanNull_eq (Φ : 𝓧 → V) (hS : Convex ℝ S) :
    ∃ T ⊆ S, MeasurableSet T ∧ ∀ g : 𝓧 → ℝ≥0∞,
      upperExp {μ ∈ meanNull Φ T | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} g =
        upperExp {μ ∈ meanNull Φ S | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} g := by
  -- `T` is the intrinsic interior of the set `K` of the means of the finitely supported members
  have hK := convex_image_integral_finSupp_meanNull (Φ := Φ) hS
  set K : Set V := (fun μ : Measure 𝓧 ↦ ∫ x, Φ x ∂μ) ''
    {μ ∈ meanNull Φ S | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0}
  have hTS : intrinsicInterior ℝ K ⊆ S := intrinsicInterior_subset.trans <|
    image_subset_iff.2 fun μ hμ ↦ integral_mem_of_mem_meanNull hμ.1
  refine ⟨intrinsicInterior ℝ K, hTS, measurableSet_intrinsicInterior K, fun g ↦ le_antisymm
    (upperExp_mono_set fun μ hμ ↦ ⟨meanNull_mono hTS hμ.1, hμ.2⟩)
    (upperExp_le_iff.2 fun μ hμ ↦ ?_)⟩
  -- mix `μ` with a finitely supported member `ν` whose mean is in `T`
  obtain ⟨_, hb⟩ := Set.Nonempty.intrinsicInterior hK ⟨_, mem_image_of_mem _ hμ⟩
  obtain ⟨ν, hν, rfl⟩ := intrinsicInterior_subset hb
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc₀
  · simp
  have hmem : c • μ + (1 - c) • ν ∈ meanNull Φ (intrinsicInterior ℝ K) := by
    refine smul_add_smul_mem_meanNull hμ.1 hν.1 (add_tsub_cancel_of_le hc.le) ?_
    refine hK.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hb
      (subset_intrinsicClosure (mem_image_of_mem _ hμ))
      ⟨(1 - c).toReal, c.toReal, ?_, ?_, ?_, add_comm _ _⟩
    · exact ENNReal.toReal_pos (tsub_pos_of_lt hc).ne' (by simp)
    · exact ENNReal.toReal_pos hc₀ hc.ne_top
    · rw [← ENNReal.toReal_add (by simp) hc.ne_top, tsub_add_cancel_of_le hc.le, ENNReal.toReal_one]
  calc c * ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂(c • μ + (1 - c) • ν) := by
        rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
        exact le_self_add
    _ ≤ upperExp {μ ∈ meanNull Φ (intrinsicInterior ℝ K) | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} g :=
        lintegral_le_upperExp
          ⟨hmem, exists_finset_smul_add_smul_compl_eq_zero hμ.2 hν.2 c (1 - c)⟩

/-- **The finitary upper expectation of the null of a mean in a convex set preserves upper
semianalytic functions**: let `Z` and `𝓧` be Polish spaces, `Φ` a Borel statistic on `𝓧` with
values in a finite-dimensional space, and `S` a convex set, not necessarily Borel. If
`u : Z × 𝓧 → ℝ≥0∞` is upper semianalytic, then so is the function that maps `z` to the largest mean
of `y ↦ u (z, y)` under the finitely supported members of the null of a mean in `S`. -/
theorem upperSemianalytic_upperExp_finSupp_meanNull {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧] {u : Z × 𝓧 → ℝ≥0∞}
    (hΦ : Measurable Φ) (hS : Convex ℝ S) (hu : UpperSemianalytic u) :
    UpperSemianalytic fun z ↦
      upperExp {μ ∈ meanNull Φ S | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} fun y ↦ u (z, y) := by
  obtain ⟨T, -, hT, hTS⟩ := exists_measurableSet_forall_upperExp_finSupp_meanNull_eq Φ hS
  simp_rw [← hTS]
  exact upperSemianalytic_upperExp_finSupp (fun n ↦ (measurable_sum_smul_dirac
    (measurableSet_meanNull hΦ.stronglyMeasurable hT)).analyticSet) hu

end ProbabilityTheory
