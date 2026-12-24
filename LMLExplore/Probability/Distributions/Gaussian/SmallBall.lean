/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Small balls and thin sets of the standard Gaussian law

The standard Gaussian law of a Euclidean space of dimension `d` gives a mass at most
`(√(2 / π) ε) ^ d` to the closed balls of radius `ε`, wherever the centre is. More generally, the
points at distance at most `ε` of an affine subspace of codimension `c` have mass at most
`(√(2 / π) ε) ^ c`. For a line of a space of dimension `d ≥ 2`, this is a bound of order
`ε ^ (d - 1)`. The constant `√(2 / π)` does not depend on the dimension, and the bounds hold for
every real `ε`.

## Main statements

* `ProbabilityTheory.stdGaussian_closedBall_le`: the mass of a closed ball.
* `ProbabilityTheory.stdGaussian_cthickening_le`: the mass of the points close to an affine
  subspace.
* `ProbabilityTheory.stdGaussian_cthickening_line_le`: the mass of the points close to a line.

## Implementation notes

The points at distance at most `ε` of a set are the set `Metric.cthickening ε s`. The orthogonal
projection on the orthogonal complement of the direction sends these points to a ball of radius `ε`,
and the standard Gaussian law to a standard Gaussian law. The bound for balls comes from Tau Ceti's
bound for boxes, `TauCeti.Probability.pi_gaussianReal_forall_abs_sub_le_le`.

Adapted from `EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/StdGaussian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has the bound `ε ^ m`, for `m ≤ d - 1`
and a line through the origin.
-/

public section

open MeasureTheory Metric Module Real
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Small balls of the standard Gaussian law.** The standard Gaussian law of a space of dimension
`d` gives a mass at most `(√(2 / π) * ε) ^ d` to a closed ball of radius `ε`, with any centre. -/
theorem stdGaussian_closedBall_le (x : E) (ε : ℝ) :
    stdGaussian E (closedBall x ε) ≤ ENNReal.ofReal (√(2 / π) * ε) ^ finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hb (y : Fin (finrank ℝ E) → ℝ) (i) : inner ℝ (b i) (∑ j, y j • b j) = y i := by
    simpa [real_inner_comm] using b.orthonormal.inner_right_fintype y i
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet]
  calc Measure.pi (fun _ ↦ gaussianReal 0 1) ((fun y ↦ ∑ i, y i • b i) ⁻¹' closedBall x ε)
      ≤ Measure.pi (fun _ ↦ gaussianReal 0 1) {y | ∀ i, |y i - inner ℝ (b i) x| ≤ ε} := by
        refine measure_mono fun y hy i ↦ ?_
        rw [← hb y i, ← inner_sub_right, ← Real.norm_eq_abs]
        refine (norm_inner_le_norm _ _).trans ?_
        rw [b.norm_eq_one, one_mul, ← dist_eq_norm]
        exact hy
    _ ≤ ENNReal.ofReal (√(2 / π) * ε) ^ finrank ℝ E := by
        simpa using TauCeti.Probability.pi_gaussianReal_forall_abs_sub_le_le (fun _ ↦ 0)
          (fun _ ↦ one_ne_zero) (fun i ↦ inner ℝ (b i) x) fun _ ↦ ε

/-- **Thin sets around an affine subspace.** Let `s` be an affine subspace of a Euclidean space, of
codimension `c`. The points at distance at most `ε` of `s` have mass at most `(√(2 / π) * ε) ^ c`
for the standard Gaussian law. -/
theorem stdGaussian_cthickening_le (s : AffineSubspace ℝ E) (ε : ℝ) :
    stdGaussian E (cthickening ε s) ≤
      ENNReal.ofReal (√(2 / π) * ε) ^ (finrank ℝ E - finrank ℝ s.direction) := by
  obtain rfl | ⟨p, hp⟩ := s.eq_bot_or_nonempty
  · simp
  wlog hε : 0 ≤ ε
  · have h := this s (max 0 ε) p hp (le_max_left _ _)
    have hmax : ENNReal.ofReal (max 0 ε) = ENNReal.ofReal ε := by simp [ENNReal.ofReal_max]
    rwa [cthickening_max_zero, ENNReal.ofReal_mul (sqrt_nonneg _), hmax,
      ← ENNReal.ofReal_mul (sqrt_nonneg _)] at h
  set K := s.directionᗮ
  have hK : finrank ℝ E - finrank ℝ s.direction = finrank ℝ K := by
    rw [← s.direction.finrank_add_finrank_orthogonal, Nat.add_sub_cancel_left]
  -- The orthogonal projection on `K` is constant on `s`, and does not increase the distances
  have hsub : cthickening ε (s : Set E) ⊆
      K.orthogonalProjectionOnto ⁻¹' closedBall (K.orthogonalProjectionOnto p) ε := by
    refine fun x hx ↦ (edist_le_ofReal hε).1 (le_trans (le_infEDist.2 fun y hy ↦ ?_) hx)
    have hyp : K.orthogonalProjectionOnto p = K.orthogonalProjectionOnto y := by
      rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact s.direction.le_orthogonal_orthogonal (s.vsub_mem_direction hp hy)
    rw [hyp]
    simpa using K.lipschitzWith_orthogonalProjectionOnto x y
  calc stdGaussian E (cthickening ε s)
      ≤ (stdGaussian E).map K.orthogonalProjectionOnto
          (closedBall (K.orthogonalProjectionOnto p) ε) := by
        rw [Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet]
        exact measure_mono hsub
    _ ≤ ENNReal.ofReal (√(2 / π) * ε) ^ finrank ℝ K := by
        rw [K.map_orthogonalProjectionOnto_stdGaussian]
        exact stdGaussian_closedBall_le _ ε
    _ = _ := by rw [hK]

/-- **Thin sets around a line.** The points at distance at most `ε` of a line of a Euclidean space
of dimension `d` have mass at most `(√(2 / π) * ε) ^ (d - 1)` for the standard Gaussian law. -/
theorem stdGaussian_cthickening_line_le {p q : E} (hpq : p ≠ q) (ε : ℝ) :
    stdGaussian E (cthickening ε line[ℝ, p, q]) ≤
      ENNReal.ofReal (√(2 / π) * ε) ^ (finrank ℝ E - 1) := by
  have h : finrank ℝ line[ℝ, p, q].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hpq)]
  simpa only [h] using stdGaussian_cthickening_le line[ℝ, p, q] ε

end ProbabilityTheory
