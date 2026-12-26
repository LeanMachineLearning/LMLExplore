/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
import LMLExplore.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Measures that charge small balls as another measure does

A measure `μ` on a pseudometric space *charges small balls as `ν` does*, uniformly on bounded sets,
if for every bounded set `B` there is `c > 0` with `c * ν (closedBall x r) ≤ μ (closedBall x r)` for
all `x ∈ B` and all small enough `r > 0`. On a real normed space of finite dimension `d`, for a Haar
measure `ν`, this says that the balls of radius `r` centered in `B` have mass at least a constant
times `r ^ d`, for all `r ∈ [0, 1]`, or in `[0, R]` for any `R`.

This is a condition on the priors of the method of mixtures. In a regular exponential family with
`d` parameters, the likelihood of `n` observations is of the order of its maximum on a ball of
radius of order `1 / √n` around the maximum likelihood estimate. For a prior that charges small
balls as the volume does, the mixture of the likelihoods is then at least the maximum of the
likelihood divided by a multiple of `n ^ (d / 2)`, as long as the estimate stays in a compact set of
natural parameters [EVR26, Note 67].

On a proper space, for every nonzero measure `ν` that is finite on compact sets, there is a
probability measure that charges small balls as `ν` does. This applies to the Haar measures on a
real normed space of finite dimension.

## Main definitions

* `MeasureTheory.Measure.ChargesSmallBallsLike μ ν`: `μ` charges small balls as `ν` does.

## Main statements

In the namespace `MeasureTheory.Measure`:

* `ChargesSmallBallsLike.trans`, `ChargesSmallBallsLike.mono`, `ChargesSmallBallsLike.smul`: the
  property is transitive, and passes to a larger `μ`, a smaller `ν` and nonzero multiples of `μ`.
* `ChargesSmallBallsLike.prod`, `ChargesSmallBallsLike.pi`: it passes to finite products.
* `chargesSmallBallsLike_of_smul_restrict_le`: it holds if on every bounded set `μ` is at least a
  positive multiple of `ν`.
* `chargesSmallBallsLike_withDensity`: it holds for `ν.withDensity f` if on every bounded set `f` is
  almost everywhere at least a positive constant. On a proper space it is enough that `f` is lower
  semicontinuous and does not vanish
  (`chargesSmallBallsLike_withDensity_of_lowerSemicontinuous`).
* `exists_isProbabilityMeasure_chargesSmallBallsLike`: on a proper space, for every nonzero `ν` that
  is finite on compact sets, there is a probability measure that charges small balls as `ν` does.
* `ChargesSmallBallsLike.exists_ofReal_mul_pow_finrank_le` and
  `chargesSmallBallsLike_iff_exists_ofReal_mul_pow_finrank_le`: the lower bound `c * r ^ d` for a
  Haar measure `ν` on a real normed space of finite dimension `d`.
* `ChargesSmallBallsLike.exists_ofReal_mul_pow_finrank_le_restrict`: the same lower bound for the
  restriction of `μ` to a set `U`, for small balls centered in a compact set in the interior of `U`.

## Implementation notes

The comparison with a measure `ν`, in place of a power of the radius, makes sense on any
pseudometric space and avoids the dimension. In the statements on products the distance is the
maximum of the distances between the coordinates, for which the balls are products of balls.

The probability measure of the existence theorem is the mixture, with geometric weights, of `ν`
conditioned on the balls of radius `N + n` around a point, for an `N` such that these balls have
positive mass.

This file is adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/Haar/PriorBall.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`, which has the existence only, for the volume
on a normed space of finite dimension and with an explicit density.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*.
-/

public section

open Bornology Filter Metric Module Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory.Measure

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] {μ μ' ν ν' ρ : Measure X}

/-- A measure `μ` *charges small balls as `ν` does*, uniformly on bounded sets, if for every bounded
set `B` there is a constant `c > 0` such that, for all small enough radii `r > 0`, the closed balls
of radius `r` centered in `B` satisfy `c * ν (closedBall x r) ≤ μ (closedBall x r)`. -/
def ChargesSmallBallsLike (μ ν : Measure X) : Prop :=
  ∀ ⦃B : Set X⦄, IsBounded B → ∃ c : ℝ≥0, 0 < c ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ B, c * ν (closedBall x r) ≤ μ (closedBall x r)

/-- The definition of `ChargesSmallBallsLike`. -/
lemma chargesSmallBallsLike_iff :
    μ.ChargesSmallBallsLike ν ↔ ∀ ⦃B : Set X⦄, IsBounded B → ∃ c : ℝ≥0, 0 < c ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ B, c * ν (closedBall x r) ≤ μ (closedBall x r) :=
  Iff.rfl

/-- If on every bounded set `μ` is at least a positive multiple of `ν`, then `μ` charges small balls
as `ν` does. -/
lemma chargesSmallBallsLike_of_smul_restrict_le
    (h : ∀ ⦃B : Set X⦄, IsBounded B → ∃ c : ℝ≥0, 0 < c ∧ c • ν.restrict B ≤ μ) :
    μ.ChargesSmallBallsLike ν := by
  intro B hB
  obtain ⟨c, hc, hle⟩ := h (hB.cthickening (δ := 1))
  refine ⟨c, hc, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr x hx
  have hsub : closedBall x r ⊆ cthickening 1 B :=
    (closedBall_subset_closedBall hr.2).trans (closedBall_subset_cthickening hx 1)
  have h1 := hle (closedBall x r)
  rwa [smul_apply, restrict_eq_self ν hsub, ENNReal.smul_def, smul_eq_mul] at h1

namespace ChargesSmallBallsLike

/-- Every measure charges small balls as itself. -/
@[refl]
protected lemma refl (μ : Measure X) : μ.ChargesSmallBallsLike μ :=
  fun _ _ ↦ ⟨1, one_pos, by simp⟩

/-- If `μ` charges small balls as `ν` does, and `ν` as `ρ` does, then `μ` does as `ρ` does. -/
@[trans]
protected lemma trans (h : μ.ChargesSmallBallsLike ν) (h' : ν.ChargesSmallBallsLike ρ) :
    μ.ChargesSmallBallsLike ρ := by
  intro B hB
  obtain ⟨c, hc, hμ⟩ := h hB
  obtain ⟨c', hc', hν⟩ := h' hB
  refine ⟨c * c', by positivity, ?_⟩
  filter_upwards [hμ, hν] with r hμr hνr x hx
  grw [ENNReal.coe_mul, mul_assoc, hνr x hx, hμr x hx]

/-- The property passes to a larger `μ` and to a smaller `ν`. -/
lemma mono (h : μ.ChargesSmallBallsLike ν) (hμ : μ ≤ μ') (hν : ν' ≤ ν) :
    μ'.ChargesSmallBallsLike ν' := by
  intro B hB
  obtain ⟨c, hc, hle⟩ := h hB
  refine ⟨c, hc, ?_⟩
  filter_upwards [hle] with r hr x hx
  grw [hν, hr x hx, hμ]

/-- The property passes to the multiples of `μ` by a constant `a ≠ 0`. -/
lemma smul (h : μ.ChargesSmallBallsLike ν) {a : ℝ≥0∞} (ha : a ≠ 0) :
    (a • μ).ChargesSmallBallsLike ν := by
  intro B hB
  obtain ⟨c, hc, hle⟩ := h hB
  obtain ⟨b, hb, hba⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 ha)
  refine ⟨b * c, mul_pos (ENNReal.coe_pos.1 hb) hc, ?_⟩
  filter_upwards [hle] with r hr x hx
  rw [smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  grw [hr x hx, hba]

/-- The property passes to products of two measures, for the maximum of the distances. -/
protected lemma prod {μ₂ ν₂ : Measure Y} [SFinite μ₂] [SFinite ν₂]
    (h : μ.ChargesSmallBallsLike ν) (h₂ : μ₂.ChargesSmallBallsLike ν₂) :
    (μ.prod μ₂).ChargesSmallBallsLike (ν.prod ν₂) := by
  intro B hB
  obtain ⟨c, hc, hle⟩ := h hB.image_fst
  obtain ⟨c₂, hc₂, hle₂⟩ := h₂ hB.image_snd
  refine ⟨c * c₂, by positivity, ?_⟩
  filter_upwards [hle, hle₂] with r hr hr₂ x hx
  rw [← Prod.mk.eta (p := x), ← closedBall_prod_same, prod_prod, prod_prod]
  rw [ENNReal.coe_mul, mul_mul_mul_comm]
  gcongr
  · exact hr _ (mem_image_of_mem _ hx)
  · exact hr₂ _ (mem_image_of_mem _ hx)

/-- The property passes to finite products, for the maximum of the distances. -/
protected lemma pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, (μ i).ChargesSmallBallsLike (ν i)) :
    (Measure.pi μ).ChargesSmallBallsLike (Measure.pi ν) := by
  intro B hB
  choose c hc hle using fun i ↦ h i (hB.image_eval i)
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ ↦ hc i, ?_⟩
  filter_upwards [eventually_all.2 hle, self_mem_nhdsWithin] with r hr hr0 x hx
  rw [closedBall_pi _ (mem_Ioi.1 hr0).le, pi_pi, pi_pi]
  rw [ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
  gcongr with i
  exact hr i _ (mem_image_of_mem _ hx)

end ChargesSmallBallsLike

/-! ### Measures with a density -/

/-- A measure with a density with respect to `ν` that is, on every bounded set, almost everywhere
at least a positive constant, charges small balls as `ν` does. -/
lemma chargesSmallBallsLike_withDensity {f : X → ℝ≥0∞}
    (hf : ∀ ⦃B : Set X⦄, IsBounded B → ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ x ∂ν.restrict B, c ≤ f x) :
    (ν.withDensity f).ChargesSmallBallsLike ν := by
  refine chargesSmallBallsLike_of_smul_restrict_le fun B hB ↦ ?_
  obtain ⟨c, hc, hle⟩ := hf hB
  refine ⟨c, hc, le_iff.2 fun s hs ↦ ?_⟩
  calc (c • ν.restrict B) s = (ν.restrict B).withDensity (fun _ ↦ (c : ℝ≥0∞)) s := by
        rw [withDensity_const, ENNReal.smul_def]
    _ ≤ (ν.restrict B).withDensity f s := withDensity_mono hle s
    _ ≤ ν.withDensity f s := by
        rw [withDensity_apply _ hs, withDensity_apply _ hs]
        gcongr
        exact restrict_le_self

/-- On a proper space, a measure with a lower semicontinuous density with respect to `ν` that does
not vanish charges small balls as `ν` does. -/
lemma chargesSmallBallsLike_withDensity_of_lowerSemicontinuous [ProperSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) (hf0 : ∀ x, f x ≠ 0) :
    (ν.withDensity f).ChargesSmallBallsLike ν := by
  refine chargesSmallBallsLike_withDensity fun B hB ↦ ?_
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, -, hmin⟩ := (hf.lowerSemicontinuousOn _).exists_isMinOn hne.closure
    hB.isCompact_closure
  obtain ⟨c, hc, hcf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 (hf0 x₀))
  exact ⟨c, ENNReal.coe_pos.1 hc, ae_restrict_of_ae_restrict_of_subset subset_closure
    (ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx ↦
      hcf.le.trans (isMinOn_iff.1 hmin x hx))⟩

/-! ### Existence -/

/-- **A probability measure that charges small balls as `ν` does.** On a proper space, for every
nonzero measure `ν` that is finite on compact sets, there is a probability measure that charges
small balls as `ν` does, uniformly on bounded sets. For instance, `ν` can be a Haar measure on a
real normed space of finite dimension. -/
theorem exists_isProbabilityMeasure_chargesSmallBallsLike [ProperSpace X] (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.ChargesSmallBallsLike ν := by
  obtain ⟨x₀⟩ := ν.nonempty_of_neZero
  obtain ⟨N, hN⟩ := exists_pos_ball x₀ (NeZero.ne ν)
  -- the mixture, with geometric weights, of the laws `ν` conditioned on balls that cover the space
  set K : ℕ → Set X := fun n ↦ closedBall x₀ (N + n)
  have hK (n : ℕ) : ν (K n) ≠ ∞ := isBounded_closedBall.measure_lt_top.ne
  have hK0 (n : ℕ) : ν (K n) ≠ 0 := (hN.trans_le (measure_mono
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by simp))))).ne'
  have (n : ℕ) : IsProbabilityMeasure ν[|K n] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (hK0 n) (hK n)
  refine ⟨Measure.sum fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • ν[|K n], ⟨?_⟩,
    chargesSmallBallsLike_of_smul_restrict_le fun B hB ↦ ?_⟩
  · simp [Measure.sum_apply _ MeasurableSet.univ, ENNReal.tsum_geometric_two_add_one]
  obtain ⟨R, hR⟩ := hB.subset_closedBall x₀
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hBK : B ⊆ K n :=
    hR.trans (closedBall_subset_closedBall (hn.trans (le_add_of_nonneg_left N.cast_nonneg)))
  have hw : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (ν (K n))⁻¹ ≠ 0 := by simp [hK n]
  obtain ⟨c, hc, hcw⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hw)
  refine ⟨c, ENNReal.coe_pos.1 hc, ?_⟩
  calc c • ν.restrict B ≤ ((2⁻¹ : ℝ≥0∞) ^ (n + 1) * (ν (K n))⁻¹) • ν.restrict (K n) := by
        rw [ENNReal.smul_def]
        gcongr
    _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) • ν[|K n] := by rw [ProbabilityTheory.cond, smul_smul]
    _ ≤ _ := le_sum (fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • ν[|K n]) n

end PseudoMetricSpace

/-! ### Comparison with the volume -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [ν.IsAddHaarMeasure]

/-- A multiple of the mass that a Haar measure gives to a closed ball, as a real number. -/
private lemma coe_mul_addHaar_closedBall (c : ℝ≥0) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    c * ν (closedBall x r) =
      ENNReal.ofReal (c * ν.real (ball 0 1) * r ^ finrank ℝ E) := by
  rw [← ofReal_measureReal measure_closedBall_lt_top.ne, addHaar_real_closedBall ν x hr,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  ring_nf

/-- On a real normed space of finite dimension `d`, if `μ` charges small balls as a Haar measure
does, then for every bounded set `B` and every `R` there is `c > 0` such that the closed balls of
radius `r ∈ [0, R]` centered in `B` have mass at least `c * r ^ d`. -/
theorem ChargesSmallBallsLike.exists_ofReal_mul_pow_finrank_le
    (h : μ.ChargesSmallBallsLike ν) {B : Set E} (hB : IsBounded B) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ B, ∀ r ∈ Icc 0 R,
      ENNReal.ofReal (c * r ^ finrank ℝ E) ≤ μ (closedBall x r) := by
  obtain ⟨c, hc, hle⟩ := h hB
  obtain ⟨r₀, hr₀, hle⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hle
  have hle' : ∀ x ∈ B, ∀ r ∈ Ioc 0 r₀,
      ENNReal.ofReal (c * ν.real (ball 0 1) * r ^ finrank ℝ E) ≤ μ (closedBall x r) :=
    fun x hx r hr ↦ (coe_mul_addHaar_closedBall c x hr.1.le).symm.trans_le (hle hr x hx)
  rw [mem_Ioi] at hr₀
  -- the ball of radius `r ≤ R` contains the ball of radius `t * r ≤ r₀` with the same center
  obtain ⟨t, ht0, ht1, htR⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ r ∈ Icc 0 R, t * r ≤ r₀ := by
    refine ⟨min 1 (r₀ / max R 1), by positivity, min_le_left _ _, fun r hr ↦ ?_⟩
    calc min 1 (r₀ / max R 1) * r ≤ r₀ / max R 1 * max R 1 :=
          mul_le_mul (min_le_right _ _) (hr.2.trans (le_max_left _ _)) hr.1 (by positivity)
      _ = r₀ := by field_simp
  have hV : 0 < ν.real (ball 0 1) := measureReal_ball_pos _ _ one_pos
  refine ⟨c * ν.real (ball 0 1) * t ^ finrank ℝ E, by positivity, fun x hx r hr ↦ ?_⟩
  rcases hr.1.eq_or_lt with rfl | hr0
  · rcases subsingleton_or_nontrivial E with hE | hE
    · have h1 := hle' x hx r₀ ⟨hr₀, le_rfl⟩
      rw [closedBall_eq_singleton_of_subsingleton hr₀.le] at h1
      simpa [finrank_zero_of_subsingleton] using h1
    · simp [finrank_pos.ne']
  rw [mul_assoc _ (t ^ _), ← mul_pow]
  exact (hle' x hx (t * r) ⟨by positivity, htR r hr⟩).trans
    (measure_mono (closedBall_subset_closedBall (mul_le_of_le_one_left hr0.le ht1)))

/-- On a real normed space of finite dimension `d`, let `μ` charge small balls as a Haar measure
does, and let `K` be a compact set in the interior of a set `U`. The restriction of `μ` to `U` gives
to the closed balls centered in `K`, of radius `r ∈ [0, R]` for some `R > 0`, a mass at least a
constant times `r ^ d`. -/
lemma ChargesSmallBallsLike.exists_ofReal_mul_pow_finrank_le_restrict
    (h : μ.ChargesSmallBallsLike ν) {K U : Set E} (hK : IsCompact K) (hKU : K ⊆ interior U) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ r ∈ Icc 0 R,
      ENNReal.ofReal (c * r ^ finrank ℝ E) ≤ μ.restrict U (closedBall x r) := by
  obtain ⟨R, hR, hRU⟩ := hK.exists_cthickening_subset_open isOpen_interior hKU
  obtain ⟨c, hc, hle⟩ := h.exists_ofReal_mul_pow_finrank_le hK.isBounded R
  refine ⟨c, hc, R, hR, fun x hx r hr ↦ (hle x hx r hr).trans_eq ?_⟩
  exact (restrict_eq_self μ (((closedBall_subset_closedBall hr.2).trans
    (closedBall_subset_cthickening hx R)).trans (hRU.trans interior_subset))).symm

/-- On a real normed space of finite dimension `d`, a measure charges small balls as a Haar measure
does if and only if for every bounded set `B` there is `c > 0` such that the closed balls of radius
`r ∈ (0, 1]` centered in `B` have mass at least `c * r ^ d`. In particular the property does not
depend on the choice of the Haar measure. -/
theorem chargesSmallBallsLike_iff_exists_ofReal_mul_pow_finrank_le :
    μ.ChargesSmallBallsLike ν ↔ ∀ ⦃B : Set E⦄, IsBounded B → ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ B, ∀ r ∈ Ioc 0 1, ENNReal.ofReal (c * r ^ finrank ℝ E) ≤ μ (closedBall x r) := by
  refine ⟨fun h B hB ↦ ?_, fun h B hB ↦ ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.exists_ofReal_mul_pow_finrank_le hB 1
    exact ⟨c, hc, fun x hx r hr ↦ hle x hx r (Ioc_subset_Icc_self hr)⟩
  obtain ⟨c, hc, hle⟩ := h hB
  have hV : 0 < ν.real (ball 0 1) := measureReal_ball_pos _ _ one_pos
  refine ⟨(c / ν.real (ball 0 1)).toNNReal, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr x hx
  rw [coe_mul_addHaar_closedBall _ x hr.1.le, Real.coe_toNNReal _ (by positivity),
    div_mul_cancel₀ _ hV.ne']
  exact hle x hx r hr

end NormedSpace

end MeasureTheory.Measure
