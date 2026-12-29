/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Continuous linear maps and the operator norm

A real continuous linear functional `f` satisfies `f x ≤ ‖f‖ * ‖x‖`, the form of the operator
norm bound `ContinuousLinearMap.le_opNorm` that pairs a loss or a dual vector with a
displacement in online learning and convex analysis. The bound is sharp on every sphere: the
supremum of `f` on the sphere of radius `r ≥ 0` about `0` is `r * ‖f‖`, the dual norm of `f`
seen from the primal side, and in a nontrivial proper space, such as a nontrivial
finite-dimensional one, it is attained, as used in [Ora]. This is the form in which the dual norm
enters the lower bounds of online linear optimization.

For finitely many continuous linear maps `f i` with the same codomain, the sum `∑ i, f i (x i)` is
bounded by `∑ i, ‖f i‖` times the supremum norm of the vector `x`.

## Main statements

* `ContinuousLinearMap.norm_sum_apply_le`: `‖∑ i, f i (x i)‖ ≤ (∑ i, ‖f i‖) * ‖x‖` for continuous
  linear maps `f i` on the coordinates of a finite product.
* `ContinuousLinearMap.apply_le_opNorm_mul_norm`: `f x ≤ ‖f‖ * ‖x‖` for `f : E →L[ℝ] ℝ`, and
  `ContinuousLinearMap.max_apply_zero_le_opNorm_mul_norm`: the same bound for the positive part.
* `ContinuousLinearMap.apply_sub_apply_le_of_opNorm_le_of_norm_sub_le`: if `‖f‖ ≤ G` and
  `‖x - x'‖ ≤ D`, then `f x - f x' ≤ G * D`.
* `ContinuousLinearMap.apply_sub_le_apply_sub_one_sub_smul_add_smul_add`: replacing `u` by the
  mixture `(1 - γ) • u + γ • c`, with `γ ≥ 0`, changes `f (a - u)` by at most
  `γ * ‖f‖ * ‖c - u‖`.
* `ContinuousLinearMap.sSup_image_sphere_eq_mul_norm`: the supremum of `f` on the sphere of
  radius `r ≥ 0` about `0` is `r * ‖f‖`.
* `ContinuousLinearMap.isGreatest_image_sphere`: in a nontrivial proper (for instance
  finite-dimensional) space, this supremum is a maximum.
* `ContinuousLinearMap.exists_lt_apply_of_lt_opNorm_real`: every `r < ‖f‖` is exceeded by some
  value `f x` with `‖x‖ < 1`, without absolute values.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10.
-/

public section

open Metric Set

namespace ContinuousLinearMap

section Pi

variable {ι 𝕜 𝕜₂ F : Type*} {E : ι → Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜₂ F]

/-- A sum of continuous linear maps of the coordinates of a finite product is bounded by the sum of
their operator norms times the supremum norm: `‖∑ i, f i (x i)‖ ≤ (∑ i, ‖f i‖) * ‖x‖`. -/
theorem norm_sum_apply_le (f : (i : ι) → E i →SL[σ] F) (x : (i : ι) → E i) :
    ‖∑ i, f i (x i)‖ ≤ (∑ i, ‖f i‖) * ‖x‖ := by
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ ↦ (f i).le_opNorm_of_le (norm_le_pi_norm x i)

end Pi

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real continuous linear functional is bounded above by its operator norm times the norm of
its argument: `f x ≤ ‖f‖ * ‖x‖`. -/
theorem apply_le_opNorm_mul_norm (f : E →L[ℝ] ℝ) (x : E) : f x ≤ ‖f‖ * ‖x‖ :=
  (Real.le_norm_self _).trans (f.le_opNorm x)

/-- The positive part of a real continuous linear functional is bounded by its operator norm times
the norm of its argument: `max (f x) 0 ≤ ‖f‖ * ‖x‖`. -/
theorem max_apply_zero_le_opNorm_mul_norm (f : E →L[ℝ] ℝ) (x : E) : max (f x) 0 ≤ ‖f‖ * ‖x‖ :=
  max_le (f.apply_le_opNorm_mul_norm x) (by positivity)

/-- The values of a real continuous linear functional of operator norm at most `G` at two points at
distance at most `D` differ by at most `G * D`. -/
theorem apply_sub_apply_le_of_opNorm_le_of_norm_sub_le {f : E →L[ℝ] ℝ} {x x' : E} {G D : ℝ}
    (hf : ‖f‖ ≤ G) (hx : ‖x - x'‖ ≤ D) : f x - f x' ≤ G * D := by
  rw [← map_sub]
  exact (Real.le_norm_self _).trans (f.le_of_opNorm_le_of_le hf hx)

/-- **Mixing a comparator costs little against a linear loss.** For a real continuous linear
functional `f` and `γ ≥ 0`, replacing `u` by the mixture `(1 - γ) • u + γ • c` changes `f (a - u)`
by at most `γ * ‖f‖ * ‖c - u‖`:
`f (a - u) ≤ f (a - ((1 - γ) • u + γ • c)) + γ * ‖f‖ * ‖c - u‖`. -/
theorem apply_sub_le_apply_sub_one_sub_smul_add_smul_add (f : E →L[ℝ] ℝ) (a u c : E) {γ : ℝ}
    (hγ : 0 ≤ γ) : f (a - u) ≤ f (a - ((1 - γ) • u + γ • c)) + γ * ‖f‖ * ‖c - u‖ := by
  have h_split : a - u = (a - ((1 - γ) • u + γ • c)) + γ • (c - u) := by module
  rw [h_split, map_add, map_smul, smul_eq_mul, mul_assoc]
  gcongr
  exact f.apply_le_opNorm_mul_norm _

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

/-- Every real `r < ‖f‖` is exceeded by a value of the real continuous linear functional `f` on
the open unit ball: this is `ContinuousLinearMap.exists_lt_apply_of_lt_opNorm` without the absolute
value, using `f (-x) = -f x`. -/
theorem exists_lt_apply_of_lt_opNorm_real (f : E →L[ℝ] ℝ) (hr : r < ‖f‖) :
    ∃ x : E, ‖x‖ < 1 ∧ r < f x := by
  obtain ⟨x, hx1, hrx⟩ := f.exists_lt_apply_of_lt_opNorm hr
  rw [Real.norm_eq_abs] at hrx
  rcases abs_choice (f x) with h | h
  · exact ⟨x, hx1, h ▸ hrx⟩
  · exact ⟨-x, by rwa [norm_neg], by rwa [map_neg, ← h]⟩

/-- **The dual norm on a sphere.** The supremum of a real continuous linear functional `f` on the
sphere of radius `r ≥ 0` about `0` is `r * ‖f‖`. -/
theorem sSup_image_sphere_eq_mul_norm (f : E →L[ℝ] ℝ) (hr : 0 ≤ r) :
    sSup (f '' sphere 0 r) = r * ‖f‖ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [sphere_eq_empty_of_subsingleton hr.ne', opNorm_subsingleton]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ((NormedSpace.sphere_nonempty.2 hr.le).image f) ?_ fun c hc ↦ ?_
  · rintro - ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    simpa [hx, mul_comm] using f.apply_le_opNorm_mul_norm x
  -- A unit vector `x` has `c / r < |f x|`, by Mathlib's supremum of `|f|` on the unit sphere;
  -- `r • x` or `-(r • x)` then has `c < f`.
  rw [← div_lt_iff₀' hr, ← f.sSup_sphere_eq_norm] at hc
  obtain ⟨-, ⟨x, hx, rfl⟩, hxc⟩ :=
    exists_lt_of_lt_csSup ((NormedSpace.sphere_nonempty.2 zero_le_one).image _) hc
  rw [mem_sphere_zero_iff_norm] at hx
  rw [div_lt_iff₀' hr] at hxc
  simp only [Real.norm_eq_abs] at hxc
  rcases le_total 0 (f x) with hfx | hfx
  · refine ⟨f (r • x), mem_image_of_mem f ?_, ?_⟩
    · simp [norm_smul, hx, abs_of_pos hr]
    · simpa [abs_of_nonneg hfx] using hxc
  · refine ⟨f (-(r • x)), mem_image_of_mem f ?_, ?_⟩
    · simp [norm_smul, hx, abs_of_pos hr]
    · simpa [abs_of_nonpos hfx] using hxc

/-- **The dual norm is attained on spheres in proper spaces.** In a
nontrivial proper (for instance finite-dimensional) real normed space, a real continuous linear
functional `f` attains its supremum `r * ‖f‖` on the sphere of radius `r ≥ 0` about `0`. -/
theorem isGreatest_image_sphere [ProperSpace E] [Nontrivial E] (f : E →L[ℝ] ℝ)
    (hr : 0 ≤ r) : IsGreatest (f '' sphere 0 r) (r * ‖f‖) := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hr) f.continuous.continuousOn
  have h : IsGreatest (f '' sphere 0 r) (f x) :=
    ⟨mem_image_of_mem f hx, forall_mem_image.2 fun _ hy ↦ hmax hy⟩
  rwa [← f.sSup_image_sphere_eq_mul_norm hr, h.csSup_eq]

end ContinuousLinearMap
