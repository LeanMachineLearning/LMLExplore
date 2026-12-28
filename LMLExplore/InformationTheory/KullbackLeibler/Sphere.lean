/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import LMLExplore.Analysis.InnerProductSpace.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Finite
import LMLExplore.InformationTheory.KullbackLeibler.WithDensity
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Measure.Singletons
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# The sphere of the relative entropy

Let `Q` be a probability measure of full support on a finite type `𝓨`. This file describes the
probability measures `P` with `KL(Q, P) = κ`, for `κ > 0`, and shows that, in the coordinates of
their log-densities, they form a set that is strictly convex, with the quadratic lower and upper
bounds displayed below. Differentiability is not studied.

The functions `𝓨 → ℝ` with mean zero under `Q` are a subspace of `L²(Q)`, of dimension one less than
the number of points. Coordinates on this space are given by a function `ζ` from `𝓨` to an inner
product space `E` (`IsCenteredCoord Q ζ`): the function with the coordinate `z : E` is
`y ↦ ⟪z, ζ y⟫`, and its norm in `L²(Q)` is `‖z‖`. A law `P` with `KL(Q, P) = κ` has two such
coordinates: `z`, from its density `dP/dQ = 1 + ⟪z, ζ⟫`, and `w`, from its log-density
`log (dP/dQ) = ⟪w, ζ⟫ - κ`.

For every `u ≠ 0` there is exactly one law of the sphere whose density has a coordinate `z` that is
a positive multiple of `u`, and `klSphereCoord ζ κ u` is the coordinate `w` of its log-density. The
main result is that, for unit vectors `u` and `v` and constants `0 < c ≤ C` that depend on `Q`,
`ζ` and `κ` only,
`c * ‖u - v‖ ^ 2 ≤ ⟪u, klSphereCoord ζ κ u - klSphereCoord ζ κ v⟫ ≤ C * ‖u - v‖ ^ 2`.
Every point of the sphere is `klSphereCoord ζ κ v` for a unit vector `v`, so the lower bound says
that the point in the direction `u` is the only one that maximizes the linear function `⟪u, ·⟫` on
the sphere: this is the strict convexity.

For independent observations `Y i`, the log-likelihood ratio between the laws of the directions `u`
and `v` is `⟪S, klSphereCoord ζ κ u - klSphereCoord ζ κ v⟫` with `S = ∑ i, ζ (Y i)`: the law of the
sphere with the largest likelihood is the one in the direction of `S`, and the other laws lose a
multiple of `‖S‖` times the square of the distance to this direction.

## Main definitions

* `InformationTheory.IsCenteredCoord Q ζ`: the function `ζ : 𝓨 → E` gives isometric coordinates on
  the functions with mean zero under `Q`.
* `InformationTheory.klSphereCoord ζ κ u`: the coordinate of the log-density of the law of the
  sphere of radius `κ` in the direction `u`.
* `InformationTheory.klSphereLaw Q ζ κ u`: this law; `InformationTheory.klSphereLaw_def` gives its
  density and `InformationTheory.measureReal_klSphereLaw_singleton` its masses.

## Main statements

In all these statements, `Q` is a probability measure on a finite type, and `κ > 0`. It has full
support: this is a hypothesis of the first statement, and the existence of coordinates implies it in
the others (`InformationTheory.IsCenteredCoord.measure_singleton_ne_zero`).

* `InformationTheory.exists_isCenteredCoord`: coordinates exist in every inner product space of
  dimension `Nat.card 𝓨 - 1`.
* `InformationTheory.IsCenteredCoord.exists_exp_inner_klSphereCoord_sub_eq`,
  `InformationTheory.IsCenteredCoord.klSphereCoord_eq`: the sphere has one law, and only one, in
  every direction.
* `InformationTheory.IsCenteredCoord.injOn_klSphereCoord`,
  `InformationTheory.IsCenteredCoord.injOn_klSphereLaw`: distinct unit vectors give distinct laws.
* `InformationTheory.IsCenteredCoord.isProbabilityMeasure_and_klDiv_eq_iff`: the probability
  measures `P` with `KL(Q, P) = κ` are the laws `klSphereLaw Q ζ κ u`, for the unit vectors `u`.
* `InformationTheory.IsCenteredCoord.exists_mul_sq_norm_sub_le_inner`,
  `InformationTheory.IsCenteredCoord.exists_inner_le_mul_sq_norm_sub`: the lower and the upper bound
  above.
* `InformationTheory.IsCenteredCoord.exists_lipschitzOnWith_klSphereCoord`: the coordinate of the
  log-density is a Lipschitz function of the direction.

## Implementation notes

The bounds come from the identity `KL(P, P') = ⟪z, w - w'⟫` for two laws of the sphere, with the
coordinates `z` of the density of `P` and `w`, `w'` of the log-densities of `P` and `P'`.

This file is adapted from `EValuesResearch/Results/Atlas/SphereCoordinates.lean` and
`EValuesResearch/Results/Atlas/SphereLaws.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, where `𝓨` has three points and the coordinates are complex numbers.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

variable {𝓨 E : Type*} {m𝓨 : MeasurableSpace 𝓨} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Coordinates on the functions with mean zero -/

/-- The function `ζ` from `𝓨` to an inner product space `E` gives **isometric coordinates on the
functions with mean zero** under `Q`: the map `z ↦ (y ↦ ⟪z, ζ y⟫)` is a bijection of `E` onto the
functions with mean zero, and it is isometric for the inner product of `L²(Q)`. -/
structure IsCenteredCoord (Q : Measure 𝓨) (ζ : 𝓨 → E) : Prop where
  /-- The function with the coordinate `z` has mean zero. -/
  integral_inner (z : E) : ∫ y, ⟪z, ζ y⟫ ∂Q = 0
  /-- The mean of the product of two functions is the inner product of their coordinates. -/
  integral_inner_mul_inner (z w : E) : ∫ y, ⟪z, ζ y⟫ * ⟪w, ζ y⟫ ∂Q = ⟪z, w⟫
  /-- Every function with mean zero has a coordinate. -/
  exists_eq_inner (f : 𝓨 → ℝ) (hf : ∫ y, f y ∂Q = 0) : ∃ w, ∀ y, f y = ⟪w, ζ y⟫

namespace IsCenteredCoord

variable {Q : Measure 𝓨} {ζ : 𝓨 → E}

/-- The norm of a coordinate is the norm of the function in `L²(Q)`. -/
lemma integral_inner_sq (h : IsCenteredCoord Q ζ) (z : E) : ∫ y, ⟪z, ζ y⟫ ^ 2 ∂Q = ‖z‖ ^ 2 := by
  simp_rw [pow_two ⟪z, ζ _⟫]
  rw [h.integral_inner_mul_inner, real_inner_self_eq_norm_sq]

/-- Two functions with mean zero that are equal have the same coordinate. -/
lemma eq_of_forall_inner_eq (h : IsCenteredCoord Q ζ) {z w : E}
    (hzw : ∀ y, ⟪z, ζ y⟫ = ⟪w, ζ y⟫) : z = w := by
  have h1 := h.integral_inner_sq (z - w)
  simp only [inner_sub_left, hzw, sub_self, zero_pow two_ne_zero, integral_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.symm))

/-- The function `ζ` has mean zero. -/
lemma integral_eq_zero (h : IsCenteredCoord Q ζ) : ∫ y, ζ y ∂Q = 0 := by
  by_cases hE : CompleteSpace E
  · by_cases hζ : Integrable ζ Q
    · exact integral_eq_zero_of_forall_integral_inner_eq_zero ℝ ζ hζ h.integral_inner
    · exact integral_undef hζ
  · exact integral_of_not_completeSpace hE

/-- A measure that has isometric coordinates on the functions with mean zero charges every point.
The singletons need not be measurable. -/
lemma measure_singleton_ne_zero (h : IsCenteredCoord Q ζ) (y : 𝓨) : Q {y} ≠ 0 := by
  intro h0
  -- the indicator of a point of mass zero has mean zero and norm zero, so its coordinate is zero
  have h1 : ({y} : Set 𝓨).indicator (1 : 𝓨 → ℝ) =ᵐ[Q] 0 := indicator_meas_zero h0
  obtain ⟨w, hw⟩ := h.exists_eq_inner _ ((integral_congr_ae h1).trans (integral_zero _ _))
  have h2 : ‖w‖ ^ 2 = 0 := by
    rw [← h.integral_inner_sq w]
    refine integral_eq_zero_of_ae (h1.mono fun x hx ↦ ?_)
    simp [← hw x, hx]
  have h3 := hw y
  rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2), inner_zero_left] at h3
  simp at h3

end IsCenteredCoord

/-- **Existence of coordinates.** For a law `Q` of full support on a finite type with `d + 1`
points, the functions with mean zero have isometric coordinates in every inner product space of
dimension `d`. -/
theorem exists_isCenteredCoord [Finite 𝓨] [MeasurableSingletonClass 𝓨] [FiniteDimensional ℝ E]
    {Q : Measure 𝓨} [IsProbabilityMeasure Q] (hQ : ∀ y, Q {y} ≠ 0)
    (hE : Module.finrank ℝ E + 1 = Nat.card 𝓨) : ∃ ζ : 𝓨 → E, IsCenteredCoord Q ζ := by
  classical
  have := Fintype.ofFinite 𝓨
  let s (y : 𝓨) : ℝ := √(Q.real {y})
  have hs (y : 𝓨) : 0 < s y :=
    sqrt_pos.2 (ENNReal.toReal_pos (hQ y) (measure_ne_top _ _))
  have hss (y : 𝓨) : Q.real {y} = s y * s y := (mul_self_sqrt measureReal_nonneg).symm
  let v : EuclideanSpace ℝ 𝓨 := WithLp.toLp 2 s
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hv : v ≠ 0 := fun h ↦ (hs y₀).ne' (congrArg (fun x : EuclideanSpace ℝ 𝓨 ↦ x y₀) h)
  -- `E` is isometric to the orthogonal of the function `√Q`
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ 𝓨) = Module.finrank ℝ E + 1) :=
    ⟨by rw [finrank_euclideanSpace, ← Nat.card_eq_fintype_card, hE]⟩
  obtain ⟨φ⟩ : Nonempty (E ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :=
    TauCeti.nonempty_linearIsometryEquiv_iff_finrank_eq.2
      (Submodule.finrank_orthogonal_span_singleton hv).symm
  let ζ (y : 𝓨) : E :=
    φ.symm ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto (EuclideanSpace.single y (s y)⁻¹))
  have hζ (z : E) (y : 𝓨) : ⟪z, ζ y⟫ = (φ z : EuclideanSpace ℝ 𝓨) y / s y := by
    rw [← φ.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, EuclideanSpace.inner_single_right]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨ζ, fun z ↦ ?_, fun z w ↦ ?_, fun f hf ↦ ?_⟩
  · have h1 : ⟪v, (φ z : EuclideanSpace ℝ 𝓨)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (φ z).property
    rw [integral_fintype .of_finite, ← h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have := (hs y).ne'
    simp only [hζ, hss, smul_eq_mul, RCLike.inner_apply, conj_trivial, v]
    field_simp
  · rw [integral_fintype .of_finite, ← φ.inner_map_map, Submodule.coe_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have := (hs y).ne'
    simp only [hζ, hss, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    field_simp
  · let g : EuclideanSpace ℝ 𝓨 := WithLp.toLp 2 fun y ↦ s y * f y
    have hg : g ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, ← hf,
        integral_fintype .of_finite]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [hss, smul_eq_mul, RCLike.inner_apply, conj_trivial, g, v]
      ring
    refine ⟨φ.symm ⟨g, hg⟩, fun y ↦ ?_⟩
    rw [hζ, LinearIsometryEquiv.apply_symm_apply]
    exact (mul_div_cancel_left₀ _ (hs y).ne').symm

/-! ### The point of the sphere in a direction -/

/-- On a finite type, along every nonzero function `e` with mean zero under a law `Q` of full
support, and for every `κ > 0`, some `1 + r * e` with `r > 0` is the density of a law `P` with
`KL(Q, P) = κ`: it is positive and `∫ log (1 + r * e) ∂Q = - κ`. -/
lemma exists_integral_log_one_add_mul_eq [Finite 𝓨] [MeasurableSingletonClass 𝓨] {Q : Measure 𝓨}
    [IsProbabilityMeasure Q] (hQ : ∀ y, Q {y} ≠ 0) {e : 𝓨 → ℝ} (he : ∫ y, e y ∂Q = 0)
    (he0 : e ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r, 0 < r ∧ (∀ y, 0 < 1 + r * e y) ∧ ∫ y, log (1 + r * e y) ∂Q = -κ := by
  have := Fintype.ofFinite 𝓨
  have := nonempty_of_isProbabilityMeasure Q
  have hq (y : 𝓨) : 0 < Q.real {y} := ENNReal.toReal_pos (hQ y) (measure_ne_top _ _)
  -- the smallest value of `e` is negative
  obtain ⟨y₀, hy₀⟩ := Finite.exists_min e
  have hneg : e y₀ < 0 := by
    by_contra! hcon
    have h1 := (integral_eq_zero_iff_of_nonneg (fun y ↦ hcon.trans (hy₀ y)) .of_finite).1 he
    exact he0 (funext fun y ↦ ae_iff_of_countable.1 h1 y (hQ y))
  -- `g r` is the exponential of the integral of `log (1 + r * e)`, and it vanishes at `a`
  let a := (-e y₀)⁻¹
  have ha : 0 < a := inv_pos.2 (neg_pos.2 hneg)
  let g (r : ℝ) : ℝ := ∏ y, (1 + r * e y) ^ Q.real {y}
  have hg : Continuous g := continuous_finsetProd _ fun y _ ↦
    (by fun_prop : Continuous fun r ↦ 1 + r * e y).rpow_const fun _ ↦ .inr (hq y).le
  have hg0 : g 0 = 1 := by simp [g]
  have hga : g a = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ y₀) ?_
    have h1 : 1 + a * e y₀ = 0 := by
      have := hneg.ne
      simp only [a]
      field_simp
      ring
    rw [h1, zero_rpow (hq y₀).ne']
  obtain ⟨r, hr, hrκ⟩ := intermediate_value_Icc' ha.le hg.continuousOn
    (show exp (-κ) ∈ Icc (g a) (g 0) from
      ⟨hga.trans_le (exp_pos _).le, (exp_le_one_iff.2 (by linarith)).trans_eq hg0.symm⟩)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (exp_lt_one_iff.2 (neg_lt_zero.2 hκ)).ne (hrκ.symm.trans hg0)
  have hnonneg (y : 𝓨) : 0 ≤ 1 + r * e y := by
    have h1 : a * -e y₀ = 1 := inv_mul_cancel₀ (neg_pos.2 hneg).ne'
    nlinarith [mul_le_mul_of_nonneg_right hr.2 (neg_pos.2 hneg).le,
      mul_le_mul_of_nonneg_left (hy₀ y) hr.1]
  have hpos (y : 𝓨) : 0 < 1 + r * e y := by
    refine (hnonneg y).lt_of_ne' fun h0 ↦ (exp_pos (-κ)).ne' (hrκ.symm.trans ?_)
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by rw [h0, zero_rpow (hq y).ne'])
  refine ⟨r, hr.1.lt_of_ne' hr0, hpos, ?_⟩
  rw [integral_fintype .of_finite, ← log_exp (-κ), ← hrκ,
    log_prod fun y _ ↦ (rpow_pos_of_pos (hpos y) _).ne']
  exact Finset.sum_congr rfl fun y _ ↦ (log_rpow (hpos y) _).symm

/-- The vectors `z` and `w` are the two coordinates of one law of the sphere of radius `κ`: its
density is `1 + ⟪z, ζ⟫`, and the logarithm of its density is `⟪w, ζ⟫ - κ`. -/
private def IsSpherePoint (ζ : 𝓨 → E) (κ : ℝ) (z w : E) : Prop :=
  ∀ y, exp (⟪w, ζ y⟫ - κ) = 1 + ⟪z, ζ y⟫

namespace IsSpherePoint

variable {Q : Measure 𝓨} {ζ : 𝓨 → E} {κ : ℝ} {z w z' w' : E}

private lemma pos (hzw : IsSpherePoint ζ κ z w) (y : 𝓨) : 0 < 1 + ⟪z, ζ y⟫ :=
  (exp_pos _).trans_eq (hzw y)

private lemma log_eq (hzw : IsSpherePoint ζ κ z w) (y : 𝓨) :
    log (1 + ⟪z, ζ y⟫) = ⟪w, ζ y⟫ - κ := by
  rw [← hzw y, log_exp]

private lemma integral_sq_sub (h : IsCenteredCoord Q ζ) (z z' : E) :
    ∫ y, ((1 + ⟪z, ζ y⟫) - (1 + ⟪z', ζ y⟫)) ^ 2 ∂Q = ‖z - z'‖ ^ 2 := by
  simp only [← h.integral_inner_sq, inner_sub_left, add_sub_add_left_eq_sub]

variable [Finite 𝓨] [MeasurableSingletonClass 𝓨] [IsProbabilityMeasure Q]

/-- The densities of the laws of the sphere are at most the inverse of the smallest mass. -/
private lemma le_inv (h : IsCenteredCoord Q ζ) (hzw : IsSpherePoint ζ κ z w) {q : ℝ} (hq0 : 0 < q)
    (hq : ∀ y, q ≤ Q.real {y}) (y : 𝓨) : 1 + ⟪z, ζ y⟫ ≤ q⁻¹ := by
  have h1 := (mul_le_mul_of_nonneg_right (hq y) (hzw.pos y).le).trans
    (measureReal_singleton_mul_le_integral .of_finite (ae_of_all _ fun y ↦ (hzw.pos y).le) y)
  rw [integral_add (integrable_const _) .of_finite, h.integral_inner] at h1
  rw [← one_div, le_div_iff₀' hq0]
  simpa using h1

/-- The densities of the laws of the sphere are bounded away from `0`. -/
private lemma exp_le (h : IsCenteredCoord Q ζ) (hzw : IsSpherePoint ζ κ z w) {q : ℝ} (hq0 : 0 < q)
    (hq : ∀ y, q ≤ Q.real {y}) (y : 𝓨) : exp (-(κ / q + 1)) ≤ 1 + ⟪z, ζ y⟫ := by
  have h1 (y : 𝓨) : 0 ≤ ⟪z, ζ y⟫ - log (1 + ⟪z, ζ y⟫) := by
    linarith [log_le_sub_one_of_pos (hzw.pos y)]
  have h2 := (mul_le_mul_of_nonneg_right (hq y) (h1 y)).trans
    (measureReal_singleton_mul_le_integral .of_finite (ae_of_all _ h1) y)
  simp_rw [hzw.log_eq] at h2
  rw [integral_sub .of_finite .of_finite, integral_sub .of_finite (integrable_const _),
    h.integral_inner, h.integral_inner, ← hzw.log_eq, ← le_div_iff₀' hq0] at h2
  simp only [integral_const, probReal_univ, one_smul, zero_sub, neg_neg] at h2
  rw [← le_log_iff_exp_le (hzw.pos y)]
  linarith [hzw.pos y]

/-- The relative entropy between two laws of the sphere is `⟪z, w - w'⟫`. -/
private lemma integral_eq_inner (h : IsCenteredCoord Q ζ) (hzw : IsSpherePoint ζ κ z w)
    (hzw' : IsSpherePoint ζ κ z' w') :
    ∫ y, ((1 + ⟪z, ζ y⟫) * (log (1 + ⟪z, ζ y⟫) - log (1 + ⟪z', ζ y⟫)) - ⟪z - z', ζ y⟫) ∂Q =
      ⟪z, w - w'⟫ := by
  have h1 (y : 𝓨) : (1 + ⟪z, ζ y⟫) * (log (1 + ⟪z, ζ y⟫) - log (1 + ⟪z', ζ y⟫)) - ⟪z - z', ζ y⟫ =
      ⟪z, ζ y⟫ * ⟪w - w', ζ y⟫ + ⟪w - w' - (z - z'), ζ y⟫ := by
    simp only [hzw.log_eq, hzw'.log_eq, inner_sub_left]
    ring
  simp_rw [h1]
  rw [integral_add .of_finite .of_finite, h.integral_inner_mul_inner, h.integral_inner, add_zero]

/-- The relative entropy between two laws of the sphere is at least a multiple of the square of the
distance between their densities. -/
private lemma sq_norm_sub_le (h : IsCenteredCoord Q ζ) (hzw : IsSpherePoint ζ κ z w)
    (hzw' : IsSpherePoint ζ κ z' w') {B : ℝ} (hB : ∀ y, 1 + ⟪z, ζ y⟫ ≤ B)
    (hB' : ∀ y, 1 + ⟪z', ζ y⟫ ≤ B) : ‖z - z'‖ ^ 2 ≤ 4 * B * ⟪z, w - w'⟫ := by
  rw [← integral_eq_inner h hzw hzw', ← integral_sq_sub h, ← integral_const_mul]
  refine integral_mono .of_finite .of_finite fun y ↦ ?_
  have ha := (hzw.pos y).le
  have hb := (hzw'.pos y).le
  have h1 := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub (hzw'.pos y) ha
  have h2 : (√(1 + ⟪z, ζ y⟫) + √(1 + ⟪z', ζ y⟫)) ^ 2 ≤ 4 * B := by
    nlinarith [sq_nonneg (√(1 + ⟪z, ζ y⟫) - √(1 + ⟪z', ζ y⟫)), sq_sqrt ha, sq_sqrt hb, hB y, hB' y]
  calc ((1 + ⟪z, ζ y⟫) - (1 + ⟪z', ζ y⟫)) ^ 2
      = (√(1 + ⟪z, ζ y⟫) + √(1 + ⟪z', ζ y⟫)) ^ 2 * (√(1 + ⟪z, ζ y⟫) - √(1 + ⟪z', ζ y⟫)) ^ 2 := by
        rw [← mul_pow, ← sq_sub_sq, sq_sqrt ha, sq_sqrt hb]
    _ ≤ 4 * B * _ := mul_le_mul h2 h1 (sq_nonneg _) ((sq_nonneg _).trans h2)
    _ = _ := by rw [inner_sub_left]; ring

/-- The logarithms of the densities are a Lipschitz function of the densities. -/
private lemma mul_norm_sub_le (h : IsCenteredCoord Q ζ) (hzw : IsSpherePoint ζ κ z w)
    (hzw' : IsSpherePoint ζ κ z' w') {m : ℝ} (hm0 : 0 < m) (hm : ∀ y, m ≤ 1 + ⟪z, ζ y⟫)
    (hm' : ∀ y, m ≤ 1 + ⟪z', ζ y⟫) : m * ‖w - w'‖ ≤ ‖z - z'‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, ← h.integral_inner_sq (w - w'), ← integral_sq_sub h, ← integral_const_mul]
  refine integral_mono .of_finite .of_finite fun y ↦ ?_
  have h1 := Real.mul_sq_log_sub_log_le_sub_mul_log_sub_log (hzw.pos y) (hzw'.pos y) (hm y) (hm' y)
  simp only [hzw.log_eq, hzw'.log_eq, inner_sub_left] at h1 ⊢
  nlinarith [sq_nonneg (m * (⟪w, ζ y⟫ - ⟪w', ζ y⟫) - (⟪z, ζ y⟫ - ⟪z', ζ y⟫))]

/-- The coordinate of the density of a law of the sphere is bounded. -/
private lemma norm_le (h : IsCenteredCoord Q ζ) (hzw : IsSpherePoint ζ κ z w) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ y, 1 + ⟪z, ζ y⟫ ≤ B) : ‖z‖ ≤ B + 1 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← h.integral_inner_sq z]
  refine (integral_mono .of_finite (integrable_const ((B + 1) ^ 2)) fun y ↦ ?_).trans (by simp)
  have := hzw.pos y
  have := hB y
  exact sq_le_sq' (by linarith) (by linarith)

/-- The coordinate of the density of a law of the sphere is bounded away from `0`. -/
private lemma mul_le_sq_norm (h : IsCenteredCoord Q ζ) (hzw : IsSpherePoint ζ κ z w) {m : ℝ}
    (hm : ∀ y, m ≤ 1 + ⟪z, ζ y⟫) : m * κ ≤ ‖z‖ ^ 2 := by
  have h1 : ∫ y, (⟪z, ζ y⟫ - log (1 + ⟪z, ζ y⟫)) ∂Q = κ := by
    simp_rw [hzw.log_eq]
    rw [integral_sub .of_finite .of_finite, integral_sub .of_finite (integrable_const _),
      h.integral_inner, h.integral_inner]
    simp
  rw [← h1, ← h.integral_inner_sq z, ← integral_const_mul]
  refine integral_mono .of_finite .of_finite fun y ↦ ?_
  have h2 := TauCeti.mul_log_sub_mul_log_sub_le_sq_div (hzw.pos y) zero_le_one
  rw [le_div_iff₀ (hzw.pos y)] at h2
  have h3 := log_le_sub_one_of_pos (hzw.pos y)
  simp only [log_one] at h2
  nlinarith [hm y]

end IsSpherePoint

/-- The coordinate `w` of the log-density of the law of the sphere of radius `κ` in the direction
`u`: the vector `w` such that, for some `r > 0`, `exp (⟪w, ζ y⟫ - κ) = 1 + r * ⟪u, ζ y⟫` for every
`y`. If `ζ` gives coordinates for a probability measure on a finite type and `κ > 0`, then there is
exactly one such `w` for each `u ≠ 0`. The value is `0` if there is no such `w`, in particular for
`u = 0` under these hypotheses (`IsCenteredCoord.klSphereCoord_zero`). -/
noncomputable def klSphereCoord (ζ : 𝓨 → E) (κ : ℝ) (u : E) : E :=
  open Classical in
  if h : ∃ w, ∃ r, 0 < r ∧ ∀ y, exp (⟪w, ζ y⟫ - κ) = 1 + r * ⟪u, ζ y⟫ then h.choose else 0

private lemma klSphereCoord_spec {ζ : 𝓨 → E} {κ : ℝ} {u : E}
    (h : ∃ w, ∃ r, 0 < r ∧ ∀ y, exp (⟪w, ζ y⟫ - κ) = 1 + r * ⟪u, ζ y⟫) :
    ∃ r, 0 < r ∧ ∀ y, exp (⟪klSphereCoord ζ κ u, ζ y⟫ - κ) = 1 + r * ⟪u, ζ y⟫ := by
  rw [klSphereCoord, dite_eq_left h]
  exact h.choose_spec

/-- The point of the sphere depends only on the direction of `u`. -/
lemma klSphereCoord_smul (ζ : 𝓨 → E) (κ : ℝ) {t : ℝ} (ht : 0 < t) (u : E) :
    klSphereCoord ζ κ (t • u) = klSphereCoord ζ κ u := by
  have h1 (w : E) : (∃ r, 0 < r ∧ ∀ y, exp (⟪w, ζ y⟫ - κ) = 1 + r * ⟪t • u, ζ y⟫) ↔
      ∃ r, 0 < r ∧ ∀ y, exp (⟪w, ζ y⟫ - κ) = 1 + r * ⟪u, ζ y⟫ := by
    simp only [real_inner_smul_left, ← mul_assoc]
    refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨r * t, mul_pos hr ht, h⟩, fun ⟨r, hr, h⟩ ↦ ⟨r / t, div_pos hr ht, ?_⟩⟩
    rwa [div_mul_cancel₀ _ ht.ne']
  classical
  rw [klSphereCoord, klSphereCoord]
  exact congrArg (fun p : E → Prop ↦ if h : ∃ w, p w then h.choose else 0)
    (funext fun w ↦ propext (h1 w))

namespace IsCenteredCoord

/-- The coordinate in the direction `0` is `0`. -/
lemma klSphereCoord_zero {Q : Measure 𝓨} [IsProbabilityMeasure Q] {ζ : 𝓨 → E}
    (h : IsCenteredCoord Q ζ) (κ : ℝ) : klSphereCoord ζ κ 0 = 0 := by
  by_cases hex : ∃ w, ∃ r, 0 < r ∧ ∀ y, exp (⟪w, ζ y⟫ - κ) = 1 + r * ⟪(0 : E), ζ y⟫
  · obtain ⟨r, -, h1⟩ := klSphereCoord_spec hex
    -- the function with the coordinate `klSphereCoord ζ κ 0` is the constant `κ`, so `κ = 0`
    have h2 (y : 𝓨) : ⟪klSphereCoord ζ κ 0, ζ y⟫ = κ := by
      have := h1 y
      rwa [inner_zero_left, mul_zero, add_zero, exp_eq_one_iff, sub_eq_zero] at this
    have hκ : κ = 0 := by simpa [h2] using h.integral_inner (klSphereCoord ζ κ 0)
    exact h.eq_of_forall_inner_eq fun y ↦ by rw [h2, hκ, inner_zero_left]
  · rw [klSphereCoord, dite_eq_right hex]

variable [Finite 𝓨] [MeasurableSingletonClass 𝓨] {Q : Measure 𝓨} [IsProbabilityMeasure Q]
  {ζ : 𝓨 → E} {κ : ℝ} {u v w : E}

/-- **The sphere has a law in every direction**: for `u ≠ 0` and `κ > 0`, the function
`exp (⟪klSphereCoord ζ κ u, ζ⟫ - κ)`, the density of the law of the sphere of radius `κ` in the
direction `u`, is equal to `1 + r * ⟪u, ζ⟫` for some `r > 0`. -/
theorem exists_exp_inner_klSphereCoord_sub_eq (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) (hu : u ≠ 0) :
    ∃ r, 0 < r ∧ ∀ y, exp (⟪klSphereCoord ζ κ u, ζ y⟫ - κ) = 1 + r * ⟪u, ζ y⟫ := by
  have he0 : (fun y ↦ ⟪u, ζ y⟫) ≠ 0 := fun h0 ↦
    hu (h.eq_of_forall_inner_eq fun y ↦ by rw [inner_zero_left]; exact congrFun h0 y)
  obtain ⟨r, hr, hpos, hlog⟩ :=
    exists_integral_log_one_add_mul_eq h.measure_singleton_ne_zero (h.integral_inner u) he0 hκ
  obtain ⟨w, hw⟩ := h.exists_eq_inner (fun y ↦ log (1 + r * ⟪u, ζ y⟫) + κ) (by
    rw [integral_add .of_finite (integrable_const _), hlog]
    simp)
  exact klSphereCoord_spec
    ⟨w, r, hr, fun y ↦ by rw [← hw y, add_sub_cancel_right, exp_log (hpos y)]⟩

private lemma exists_isSpherePoint (h : IsCenteredCoord Q ζ) (hκ : 0 < κ)
    (hu : u ≠ 0) : ∃ r : ℝ, 0 < r ∧ IsSpherePoint ζ κ (r • u) (klSphereCoord ζ κ u) := by
  obtain ⟨r, hr, h1⟩ := h.exists_exp_inner_klSphereCoord_sub_eq hκ hu
  exact ⟨r, hr, fun y ↦ by rw [h1 y, real_inner_smul_left]⟩

/-- **The sphere has only one law in each direction**: if `1 + r * ⟪u, ζ⟫` with `r > 0` is the
density of a law of the sphere, then `klSphereCoord ζ κ u` is the coordinate of its logarithm. -/
theorem klSphereCoord_eq (h : IsCenteredCoord Q ζ) {r : ℝ} (hr : 0 < r)
    (hw : ∀ y, exp (⟪w, ζ y⟫ - κ) = 1 + r * ⟪u, ζ y⟫) : klSphereCoord ζ κ u = w := by
  obtain ⟨q, hq0, hq⟩ :=
    exists_pos_forall_le_measureReal_singleton h.measure_singleton_ne_zero
  have hzw : IsSpherePoint ζ κ (r • u) w := fun y ↦ by rw [hw y, real_inner_smul_left]
  obtain ⟨r', hr', hw'⟩ := klSphereCoord_spec ⟨w, r, hr, hw⟩
  have hzw' : IsSpherePoint ζ κ (r' • u) (klSphereCoord ζ κ u) := fun y ↦ by
    rw [hw' y, real_inner_smul_left]
  -- the relative entropies between the two laws have opposite signs, up to positive factors
  have h1 := hzw.sq_norm_sub_le h hzw' (hzw.le_inv h hq0 hq) (hzw'.le_inv h hq0 hq)
  have h2 := hzw'.sq_norm_sub_le h hzw (hzw'.le_inv h hq0 hq) (hzw.le_inv h hq0 hq)
  rw [real_inner_smul_left, ← mul_assoc] at h1 h2
  rw [norm_sub_rev, ← neg_sub w, inner_neg_right] at h2
  have h3 : ‖r • u - r' • u‖ ^ 2 ≤ 0 := by
    rcases le_total ⟪u, w - klSphereCoord ζ κ u⟫ 0 with h0 | h0
    · exact h1.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
    · exact h2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.2 h0))
  have h4 : r • u = r' • u :=
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h3.antisymm (sq_nonneg _))))
  refine h.eq_of_forall_inner_eq fun y ↦ ?_
  have h5 := hzw.log_eq y
  rw [h4, hzw'.log_eq] at h5
  exact sub_left_injective h5

/-- The density of the point of the sphere in the direction `u` has mean one. -/
lemma integral_exp_inner_klSphereCoord_sub (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) (hu : u ≠ 0) :
    ∫ y, exp (⟪klSphereCoord ζ κ u, ζ y⟫ - κ) ∂Q = 1 := by
  obtain ⟨r, -, h1⟩ := h.exists_exp_inner_klSphereCoord_sub_eq hκ hu
  simp_rw [h1]
  rw [integral_add (integrable_const _) .of_finite, integral_const_mul, h.integral_inner]
  simp

/-- **Every law of the sphere is in some direction**: if `exp (⟪w, ζ⟫ - κ)` is the density of a
probability measure, then `w` is the coordinate `klSphereCoord ζ κ u` for a unit vector `u`. -/
theorem exists_norm_eq_one_klSphereCoord_eq (h : IsCenteredCoord Q ζ) (hκ : 0 < κ)
    (hw : ∫ y, exp (⟪w, ζ y⟫ - κ) ∂Q = 1) :
    ∃ u, ‖u‖ = 1 ∧ klSphereCoord ζ κ u = w := by
  obtain ⟨q, hq0, hq⟩ :=
    exists_pos_forall_le_measureReal_singleton h.measure_singleton_ne_zero
  obtain ⟨z, hz⟩ := h.exists_eq_inner (fun y ↦ exp (⟪w, ζ y⟫ - κ) - 1) (by
    rw [integral_sub .of_finite (integrable_const _), hw]
    simp)
  have hzw : IsSpherePoint ζ κ z w := fun y ↦ by rw [← hz y]; ring
  have hz0 : 0 < ‖z‖ := by
    refine (norm_nonneg z).lt_of_ne' fun h0 ↦ ?_
    have h1 := hzw.mul_le_sq_norm h (hzw.exp_le h hq0 hq)
    rw [h0, zero_pow two_ne_zero] at h1
    exact h1.not_gt (by positivity)
  refine ⟨‖z‖⁻¹ • z, norm_smul_inv_norm (norm_pos_iff.1 hz0), ?_⟩
  refine h.klSphereCoord_eq hz0 fun y ↦ ?_
  rw [hzw y, real_inner_smul_left, mul_inv_cancel_left₀ hz0.ne']

/-! ### Quadratic bounds and regularity in the direction -/

/-- Bounds that hold for all the points of the sphere. -/
private lemma exists_uniform_bounds (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    ∃ m B r₀ R : ℝ, 0 < m ∧ 0 < B ∧ 0 < r₀ ∧ ∀ u, ‖u‖ = 1 → ∃ r, r₀ ≤ r ∧ r ≤ R ∧
      IsSpherePoint ζ κ (r • u) (klSphereCoord ζ κ u) ∧ (∀ y, m ≤ 1 + ⟪r • u, ζ y⟫) ∧
      ∀ y, 1 + ⟪r • u, ζ y⟫ ≤ B := by
  obtain ⟨q, hq0, hq⟩ :=
    exists_pos_forall_le_measureReal_singleton h.measure_singleton_ne_zero
  refine ⟨exp (-(κ / q + 1)), q⁻¹, √(exp (-(κ / q + 1)) * κ), q⁻¹ + 1, exp_pos _, by positivity,
    by positivity, fun u hu ↦ ?_⟩
  obtain ⟨r, hr, hzw⟩ := h.exists_isSpherePoint hκ (norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero))
  have hru : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, norm_of_nonneg hr.le]
  refine ⟨r, ?_, ?_, hzw, hzw.exp_le h hq0 hq, hzw.le_inv h hq0 hq⟩
  · have h1 := hzw.mul_le_sq_norm h (hzw.exp_le h hq0 hq)
    rw [hru] at h1
    exact sqrt_le_iff.2 ⟨hr.le, h1⟩
  · exact hru.symm.trans_le (hzw.norm_le h (by positivity) (hzw.le_inv h hq0 hq))

/-- The coordinates of the densities, and so those of their logarithms, are a Lipschitz function of
the direction. -/
private lemma mul_norm_smul_sub_le {a : E} {m B R r s : ℝ} (hB : 0 < B) (hr0 : 0 < r) (hr : r ≤ R)
    (hs0 : 0 < s) (hs : s ≤ R) (h1 : ‖r • u - s • v‖ ^ 2 ≤ 4 * B * ⟪r • u, a⟫)
    (h2 : ‖r • u - s • v‖ ^ 2 ≤ 4 * B * ⟪s • v, -a⟫) (h3 : m * ‖a‖ ≤ ‖r • u - s • v‖) :
    m * ‖r • u - s • v‖ ≤ 2 * B * R * ‖u - v‖ := by
  have hR : 0 < R := hr0.trans_le hr
  set x := ‖r • u - s • v‖ with hx
  have key {t : ℝ} {b c : E} (ht0 : 0 < t) (ht : t ≤ R) (h : x ^ 2 ≤ 4 * B * ⟪t • b, c⟫) :
      x ^ 2 ≤ 4 * B * R * ⟪b, c⟫ := by
    rw [real_inner_smul_left, ← mul_assoc] at h
    have h0 : 0 ≤ ⟪b, c⟫ := nonneg_of_mul_nonneg_right ((sq_nonneg x).trans h) (by positivity)
    exact h.trans (by gcongr)
  rcases (norm_nonneg (r • u - s • v)).eq_or_lt' with h0 | h0
  · rw [hx, h0, mul_zero]
    positivity
  have h4 : 2 * x ^ 2 ≤ 4 * B * R * (‖u - v‖ * ‖a‖) := by
    calc 2 * x ^ 2 ≤ 4 * B * R * ⟪u, a⟫ + 4 * B * R * ⟪v, -a⟫ := by
          linarith [key hr0 hr h1, key hs0 hs h2]
      _ = 4 * B * R * ⟪u - v, a⟫ := by rw [inner_neg_right, inner_sub_left]; ring
      _ ≤ _ := by gcongr; exact real_inner_le_norm _ _
  refine le_of_mul_le_mul_right ?_ h0
  rcases le_total m 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm h0.le) h0.le).trans
      (by positivity)
  · calc m * x * x = m * (2 * x ^ 2) / 2 := by ring
      _ ≤ m * (4 * B * R * (‖u - v‖ * ‖a‖)) / 2 := by gcongr
      _ = 2 * B * R * ‖u - v‖ * (m * ‖a‖) := by ring
      _ ≤ _ := by gcongr

/-- **The sphere of the relative entropy is strictly convex in the coordinates of the
log-densities**: for some `c > 0` and all unit vectors `u` and `v`, the point in the direction `u`
exceeds the point in the direction `v`, in the direction `u`, by at least `c * ‖u - v‖ ^ 2`. Every
point of the sphere is the point in the direction of some unit vector
(`exists_norm_eq_one_klSphereCoord_eq`), so the point in the direction `u` is the only one that is
the furthest in this direction. -/
theorem exists_mul_sq_norm_sub_le_inner (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    ∃ c, 0 < c ∧ ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      c * ‖u - v‖ ^ 2 ≤ ⟪u, klSphereCoord ζ κ u - klSphereCoord ζ κ v⟫ := by
  obtain ⟨m, B, r₀, R, -, hB, hr₀, H⟩ := h.exists_uniform_bounds hκ
  refine ⟨r₀ ^ 2 / (4 * B * max R 1), by positivity, fun u v hu hv ↦ ?_⟩
  obtain ⟨r, hr1, hr2, hzw, -, hr3⟩ := H u hu
  obtain ⟨s, hs1, -, hzw', -, hs3⟩ := H v hv
  have h1 := hzw.sq_norm_sub_le h hzw' hr3 hs3
  have h2 := (pow_le_pow_left₀ (by positivity)
    (LMLExplore.mul_norm_sub_le_norm_smul_sub_smul hr1 hs1 (hu.trans hv.symm)) 2).trans h1
  rw [mul_pow, real_inner_smul_left, ← mul_assoc] at h2
  have hr : 0 < r := hr₀.trans_le hr1
  have h3 : 0 ≤ ⟪u, klSphereCoord ζ κ u - klSphereCoord ζ κ v⟫ :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) h2) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  refine h2.trans ?_
  gcongr
  exact hr2.trans (le_max_left _ _)

/-- Distinct unit vectors give points of the sphere with distinct coordinates. -/
theorem injOn_klSphereCoord (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    InjOn (klSphereCoord ζ κ) (Metric.sphere 0 1) := by
  intro u hu v hv huv
  obtain ⟨c, hc, h1⟩ := h.exists_mul_sq_norm_sub_le_inner hκ
  have h2 := h1 u v (mem_sphere_zero_iff_norm.1 hu) (mem_sphere_zero_iff_norm.1 hv)
  rw [huv, sub_self, inner_zero_right] at h2
  have h3 := (nonpos_of_mul_nonpos_right h2 hc).antisymm (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

/-- The coordinate of the log-density of the point of the sphere in a direction is a Lipschitz
function of the direction. -/
theorem exists_lipschitzOnWith_klSphereCoord (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    ∃ K, LipschitzOnWith K (klSphereCoord ζ κ) (Metric.sphere 0 1) := by
  obtain ⟨m, B, r₀, R, hm, hB, hr₀, H⟩ := h.exists_uniform_bounds hκ
  refine ⟨(2 * B * R / m ^ 2).toNNReal, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm] at hu hv
  obtain ⟨r, hr1, hr2, hzw, hr3, hr4⟩ := H u hu
  obtain ⟨s, hs1, hs2, hzw', hs3, hs4⟩ := H v hv
  have h1 := hzw.sq_norm_sub_le h hzw' hr4 hs4
  have h2 := hzw'.sq_norm_sub_le h hzw hs4 hr4
  rw [norm_sub_rev, ← neg_sub (klSphereCoord ζ κ u)] at h2
  have h3 := hzw.mul_norm_sub_le h hzw' hm hr3 hs3
  have h4 := mul_norm_smul_sub_le hB (hr₀.trans_le hr1) hr2 (hr₀.trans_le hs1) hs2 h1 h2 h3
  have hR : 0 < R := hr₀.trans_le (hr1.trans hr2)
  rw [coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div,
    le_div_iff₀' (by positivity), pow_two, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h3 hm.le).trans h4

/-- **Quadratic upper bound on the sphere of the relative entropy, in the coordinates of the
log-densities**: for some `C` and all unit vectors `u` and `v`, the point in the direction `u`
exceeds the point in the direction `v`, in the direction `u`, by at most `C * ‖u - v‖ ^ 2`. -/
theorem exists_inner_le_mul_sq_norm_sub (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    ∃ C, ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      ⟪u, klSphereCoord ζ κ u - klSphereCoord ζ κ v⟫ ≤ C * ‖u - v‖ ^ 2 := by
  obtain ⟨c, hc, h1⟩ := h.exists_mul_sq_norm_sub_le_inner hκ
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith_klSphereCoord hκ
  refine ⟨K, fun u v hu hv ↦ ?_⟩
  have h2 : 0 ≤ ⟪v, klSphereCoord ζ κ v - klSphereCoord ζ κ u⟫ :=
    le_trans (by positivity) (h1 v u hv hu)
  calc ⟪u, klSphereCoord ζ κ u - klSphereCoord ζ κ v⟫
      ≤ ⟪u - v, klSphereCoord ζ κ u - klSphereCoord ζ κ v⟫ := by
        rw [inner_sub_left, ← neg_sub (klSphereCoord ζ κ v), inner_neg_right v]
        linarith
    _ ≤ ‖u - v‖ * ‖klSphereCoord ζ κ u - klSphereCoord ζ κ v‖ := real_inner_le_norm _ _
    _ ≤ ‖u - v‖ * (K * ‖u - v‖) := by
        gcongr
        simpa only [dist_eq_norm] using hK.dist_le_mul u (mem_sphere_zero_iff_norm.2 hu) v
          (mem_sphere_zero_iff_norm.2 hv)
    _ = K * ‖u - v‖ ^ 2 := by ring

/-- The coordinates of the log-densities of the points of the sphere are bounded. -/
lemma isBounded_range_klSphereCoord (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    Bornology.IsBounded (range (klSphereCoord ζ κ)) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith_klSphereCoord hκ
  have h1 : Bornology.IsBounded (klSphereCoord ζ κ '' Metric.sphere 0 1) := by
    refine Metric.isBounded_iff.2 ⟨K * (1 + 1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    refine (hK.dist_le_mul u hu v hv).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    exact (dist_triangle_right u v 0).trans_eq (by rw [hu, hv])
  refine (h1.insert (klSphereCoord ζ κ 0)).subset ?_
  rintro _ ⟨u, rfl⟩
  rcases eq_or_ne u 0 with rfl | hu
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu), ?_⟩
    exact klSphereCoord_smul ζ κ (inv_pos.2 (norm_pos_iff.2 hu)) u

/-- The coordinate of the log-density is a continuous function of the direction, away from `0`. -/
lemma continuousOn_klSphereCoord (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    ContinuousOn (klSphereCoord ζ κ) {0}ᶜ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith_klSphereCoord hκ
  have h1 : ContinuousOn (fun u : E ↦ ‖u‖⁻¹ • u) {0}ᶜ :=
    (continuousOn_id.norm.inv₀ fun u hu ↦ norm_ne_zero_iff.2 hu).smul continuousOn_id
  refine (hK.continuousOn.comp h1 fun u hu ↦ ?_).congr fun u hu ↦ ?_
  · exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)
  · exact (klSphereCoord_smul ζ κ (inv_pos.2 (norm_pos_iff.2 hu)) u).symm

/-- The coordinate of the log-density is a measurable function of the direction. -/
lemma measurable_klSphereCoord [MeasurableSpace E] [BorelSpace E] (h : IsCenteredCoord Q ζ)
    (hκ : 0 < κ) : Measurable (klSphereCoord ζ κ) :=
  measurable_of_continuousOn_compl_singleton 0 (h.continuousOn_klSphereCoord hκ)

end IsCenteredCoord

/-! ### The laws of the sphere -/

/-- The law of the sphere of radius `κ` for the relative entropy from `Q`, in the direction `u` for
the coordinates `ζ`: its density with respect to `Q` is `exp (⟪klSphereCoord ζ κ u, ζ⟫ - κ)`. -/
noncomputable def klSphereLaw (Q : Measure 𝓨) (ζ : 𝓨 → E) (κ : ℝ) (u : E) : Measure 𝓨 :=
  Q.withDensity fun y ↦ ENNReal.ofReal (exp (⟪klSphereCoord ζ κ u, ζ y⟫ - κ))

lemma klSphereLaw_def (Q : Measure 𝓨) (ζ : 𝓨 → E) (κ : ℝ) (u : E) :
    klSphereLaw Q ζ κ u =
      Q.withDensity fun y ↦ ENNReal.ofReal (exp (⟪klSphereCoord ζ κ u, ζ y⟫ - κ)) := (rfl)

/-- The mass of a point under the law of the sphere in the direction `u`. -/
lemma measureReal_klSphereLaw_singleton [MeasurableSingletonClass 𝓨] (Q : Measure 𝓨) (ζ : 𝓨 → E)
    (κ : ℝ) (u : E) (y : 𝓨) :
    (klSphereLaw Q ζ κ u).real {y} = Q.real {y} * exp (⟪klSphereCoord ζ κ u, ζ y⟫ - κ) := by
  rw [klSphereLaw, measureReal_def, withDensity_apply _ (measurableSet_singleton y),
    lintegral_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm,
    measureReal_def]

/-- The law of the sphere depends only on the direction of `u`. -/
lemma klSphereLaw_smul (Q : Measure 𝓨) (ζ : 𝓨 → E) (κ : ℝ) {t : ℝ} (ht : 0 < t) (u : E) :
    klSphereLaw Q ζ κ (t • u) = klSphereLaw Q ζ κ u := by
  rw [klSphereLaw, klSphereCoord_smul ζ κ ht, klSphereLaw]

namespace IsCenteredCoord

variable [Finite 𝓨] [MeasurableSingletonClass 𝓨] {Q : Measure 𝓨} [IsProbabilityMeasure Q]
  {ζ : 𝓨 → E} {κ : ℝ} {u : E}

/-- The laws of the sphere are probability measures. -/
lemma isProbabilityMeasure_klSphereLaw (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) (hu : u ≠ 0) :
    IsProbabilityMeasure (klSphereLaw Q ζ κ u) := by
  refine ⟨?_⟩
  rw [klSphereLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun _ ↦ (exp_pos _).le),
    h.integral_exp_inner_klSphereCoord_sub hκ hu, ENNReal.ofReal_one]

/-- The laws of the sphere are at relative entropy `κ` from `Q`. -/
theorem klDiv_klSphereLaw (h : IsCenteredCoord Q ζ) (hκ : 0 < κ)
    (hu : u ≠ 0) : klDiv Q (klSphereLaw Q ζ κ u) = ENNReal.ofReal κ := by
  have := h.isProbabilityMeasure_klSphereLaw hκ hu
  have h1 := coe_klDiv_withDensity_exp_right_self_of_measure_eq (Q := Q)
    (f := fun y ↦ ⟪klSphereCoord ζ κ u, ζ y⟫ - κ) .of_finite
    (measure_univ.trans (measure_univ (μ := klSphereLaw Q ζ κ u)).symm)
  rw [integral_sub .of_finite (integrable_const _), h.integral_inner, integral_const, probReal_univ,
    one_smul, zero_sub, neg_neg] at h1
  refine EReal.coe_ennreal_injective (h1.trans ?_)
  rw [EReal.coe_ennreal_ofReal, max_eq_left hκ.le]

/-- Distinct unit vectors give distinct laws of the sphere. -/
theorem injOn_klSphereLaw (h : IsCenteredCoord Q ζ) (hκ : 0 < κ) :
    InjOn (klSphereLaw Q ζ κ) (Metric.sphere 0 1) := by
  intro u hu v hv huv
  refine h.injOn_klSphereCoord hκ hu hv (h.eq_of_forall_inner_eq fun y ↦ ?_)
  have h1 := congrArg (fun P : Measure 𝓨 ↦ P.real {y}) huv
  simp only [measureReal_klSphereLaw_singleton] at h1
  have h2 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 (h.measure_singleton_ne_zero y)
  exact sub_left_injective (exp_injective (mul_left_cancel₀ h2 h1))

/-- **The laws at relative entropy `κ > 0` from a law `Q` of full support** on a finite type are the
laws `klSphereLaw Q ζ κ u`, for the unit vectors `u`. -/
theorem isProbabilityMeasure_and_klDiv_eq_iff (h : IsCenteredCoord Q ζ) (hκ : 0 < κ)
    {P : Measure 𝓨} :
    IsProbabilityMeasure P ∧ klDiv Q P = ENNReal.ofReal κ ↔
      ∃ u, ‖u‖ = 1 ∧ klSphereLaw Q ζ κ u = P := by
  constructor
  swap
  · rintro ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
    exact ⟨h.isProbabilityMeasure_klSphereLaw hκ hu0, h.klDiv_klSphereLaw hκ hu0⟩
  rintro ⟨hP, hPκ⟩
  have := Fintype.ofFinite 𝓨
  have hac : Q ≪ P := (klDiv_ne_top_iff.1 (hPκ.trans_ne ENNReal.ofReal_ne_top)).1
  have hq (y : 𝓨) : 0 < Q.real {y} :=
    ENNReal.toReal_pos (h.measure_singleton_ne_zero y) (measure_ne_top _ _)
  have hp (y : 𝓨) : 0 < P.real {y} :=
    ENNReal.toReal_pos (fun h0 ↦ h.measure_singleton_ne_zero y (hac h0)) (measure_ne_top _ _)
  -- the coordinate `w` of the log-density
  have h1 : ∫ y, (κ - log (Q.real {y} / P.real {y})) ∂Q = 0 := by
    rw [integral_sub (integrable_const _) .of_finite,
      LMLExplore.integral_log_measureReal_div_eq_toReal_klDiv hac, hPκ, ENNReal.toReal_ofReal hκ.le]
    simp
  obtain ⟨w, hw⟩ := h.exists_eq_inner _ h1
  have h2 (y : 𝓨) : exp (⟪w, ζ y⟫ - κ) = P.real {y} / Q.real {y} := by
    rw [← hw y, sub_sub_cancel_left, ← log_inv, inv_div, exp_log (div_pos (hp y) (hq y))]
  obtain ⟨u, hu, rfl⟩ := h.exists_norm_eq_one_klSphereCoord_eq hκ (w := w) (by
    rw [integral_fintype .of_finite]
    simp [h2, mul_div_cancel₀ _ (hq _).ne'])
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  have := h.isProbabilityMeasure_klSphereLaw hκ hu0
  refine ⟨u, hu, Measure.ext_of_measureReal_singleton fun y ↦ ?_⟩
  rw [measureReal_klSphereLaw_singleton, h2, mul_div_cancel₀ _ (hq y).ne']

end IsCenteredCoord

end InformationTheory
