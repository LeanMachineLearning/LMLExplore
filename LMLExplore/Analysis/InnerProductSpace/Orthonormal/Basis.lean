/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Norm and coordinates in an orthonormal basis, and their exponentials

Mathlib's `OrthonormalBasis.norm_le_card_mul_iSup_norm_inner` bounds the norm of a vector by `√n`
times the largest norm of its `n` coordinates in an orthonormal basis. The same holds for a finite
family of vectors, with the maximum of their norms and all their coordinates.

The exponential `exp (c ‖y‖)` of a multiple of the norm of a vector of a finite-dimensional real
inner product space is bounded by a sum of exponentials of its coordinates `⟪b i, y⟫` in an
orthonormal basis `b`. This reduces the control of the exponential moments `exp (c ‖T‖)` of a
vector statistic `T` to the real exponential moments of its coordinates. It follows from Mathlib's
`OrthonormalBasis.norm_le_card_mul_iSup_norm_inner`. In the same way, if `⟪l, x⟫ - ψ l → -∞` along
a filter for every `x`, then `ψ` grows faster than every multiple of the norm: finitely many
vectors `x` control `exp (R ‖l‖)`.

## Main statements

* `OrthonormalBasis.pi_norm_le_sqrt_card_mul_norm_inner`: the maximum of the norms of finitely many
  vectors is at most `√d` times the largest norm of their coordinates, with `d` the number of
  coordinates in total.
* `OrthonormalBasis.exists_div_sqrt_card_lt_norm_inner`: a vector of norm larger than `r ≥ 0` has a
  coordinate of norm larger than `r / √n`, for `n` coordinates.
* `OrthonormalBasis.exp_mul_norm_le`: for `c : ℝ`, with `n` the cardinality of the index type,
  `exp (c ‖y‖) ≤ 1 + ∑ i, (exp (c √n ⟪b i, y⟫) + exp (-(c √n ⟪b i, y⟫)))`.
* `LMLExplore.tendsto_mul_norm_sub_atBot`: in finite dimension, if `⟪l, x⟫ - ψ l → -∞` along a
  filter for every `x`, then `R ‖l‖ - ψ l → -∞` along it for every real `R`.
-/

public section

open Real

open scoped RealInnerProductSpace

namespace OrthonormalBasis

/-- For a finite family `x` of vectors of inner product spaces `E a`, with `d` coordinates in total
in the finite orthonormal bases `b a`, the maximum of the norms of the vectors `x a` is at most `√d`
times the maximum of the norms of all the coordinates `⟪b a i, x a⟫`. -/
lemma pi_norm_le_sqrt_card_mul_norm_inner {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] {ι : α → Type*}
    [∀ a, Fintype (ι a)] {E : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace 𝕜 (E a)] (b : (a : α) → OrthonormalBasis (ι a) 𝕜 (E a))
    (x : (a : α) → E a) :
    ‖x‖ ≤ √(∑ a, Fintype.card (ι a) : ℕ) *
      ‖fun j : (a : α) × ι a ↦ inner 𝕜 (b j.1 j.2) (x j.1)‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
  refine ((b a).norm_le_card_mul_iSup_norm_inner (x a)).trans ?_
  gcongr
  · exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · exact Finset.single_le_sum (f := fun a ↦ Fintype.card (ι a)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ a)
  · exact Real.iSup_le (fun i ↦ norm_le_pi_norm
      (fun j : (a : α) × ι a ↦ inner 𝕜 (b j.1 j.2) (x j.1)) ⟨a, i⟩) (norm_nonneg _)

/-- If the norm of a vector `x` is larger than `r ≥ 0`, then one of its `n` coordinates `⟪b i, x⟫`
in an orthonormal basis `b` has a norm larger than `r / √n`. -/
lemma exists_div_sqrt_card_lt_norm_inner {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b : OrthonormalBasis ι 𝕜 E) {x : E} {r : ℝ}
    (hr : 0 ≤ r) (hx : r < ‖x‖) : ∃ i, r / √(Fintype.card ι) < ‖inner 𝕜 (b i) x‖ := by
  by_contra! h
  refine hx.not_ge ((b.norm_le_card_mul_iSup_norm_inner x).trans ?_)
  calc √(Fintype.card ι) * ⨆ i, ‖inner 𝕜 (b i) x‖
  _ ≤ √(Fintype.card ι) * (r / √(Fintype.card ι)) := by
    gcongr
    exact Real.iSup_le h (by positivity)
  _ ≤ r := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right hr (div_self_le_one _)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exponential of a multiple `c ‖y‖` of the norm of a vector is at most
`1 + ∑ i, (exp (c √n ⟪b i, y⟫) + exp (-(c √n ⟪b i, y⟫)))`, where `n` is the cardinality of the
index type of the orthonormal basis `b`. -/
lemma exp_mul_norm_le (b : OrthonormalBasis ι ℝ E) (c : ℝ) (y : E) :
    exp (c * ‖y‖) ≤ 1 + ∑ i, (exp (c * √(Fintype.card ι) * ⟪b i, y⟫) +
      exp (-(c * √(Fintype.card ι) * ⟪b i, y⟫))) := by
  rcases lt_or_ge c 0 with hc | hc
  · -- For `c < 0`, the left side is at most `1`.
    calc exp (c * ‖y‖) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le (by simp))
    _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by positivity)
  have h_norm := b.norm_le_card_mul_iSup_norm_inner y
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Fintype.card_eq_zero, CharP.cast_eq_zero, sqrt_zero, zero_mul, norm_le_zero_iff]
      at h_norm
    simp [h_norm]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ ‖⟪b i, y⟫‖)
  rw [← hi, norm_eq_abs] at h_norm
  calc exp (c * ‖y‖) ≤ exp |c * √(Fintype.card ι) * ⟪b i, y⟫| := by
        rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
        gcongr
  _ ≤ exp (c * √(Fintype.card ι) * ⟪b i, y⟫) + exp (-(c * √(Fintype.card ι) * ⟪b i, y⟫)) :=
        exp_abs_le _
  _ ≤ ∑ j, (exp (c * √(Fintype.card ι) * ⟪b j, y⟫) +
        exp (-(c * √(Fintype.card ι) * ⟪b j, y⟫))) :=
        Finset.single_le_sum (f := fun j ↦ exp (c * √(Fintype.card ι) * ⟪b j, y⟫) +
          exp (-(c * √(Fintype.card ι) * ⟪b j, y⟫))) (fun j _ ↦ by positivity) (Finset.mem_univ i)
  _ ≤ _ := le_add_of_nonneg_left zero_le_one

end OrthonormalBasis

namespace LMLExplore

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `⟪l, x⟫ - ψ l → -∞` along a filter for every vector `x` of a finite-dimensional real inner
product space, then `R ‖l‖ - ψ l → -∞` along that filter for every real `R`: `ψ` grows faster
than every multiple of the norm. -/
theorem tendsto_mul_norm_sub_atBot [FiniteDimensional ℝ E] {F : Filter E} {ψ : E → ℝ}
    (h : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) F atBot) (R : ℝ) :
    Tendsto (fun l ↦ R * ‖l‖ - ψ l) F atBot := by
  set b := stdOrthonormalBasis ℝ E
  set c := R * √(Fintype.card (Fin (Module.finrank ℝ E)))
  have he (x : E) : Tendsto (fun l ↦ exp (⟪l, x⟫ - ψ l)) F (𝓝 0) :=
    tendsto_exp_comp_nhds_zero.2 (h x)
  have hlim : Tendsto (fun l ↦ exp (⟪l, 0⟫ - ψ l) +
      ∑ i, (exp (⟪l, c • b i⟫ - ψ l) + exp (⟪l, -(c • b i)⟫ - ψ l))) F (𝓝 0) := by
    simpa using (he 0).add (tendsto_finsetSum Finset.univ fun i _ ↦
      (he (c • b i)).add (he (-(c • b i))))
  -- `exp (R ‖l‖) ≤ 1 + ∑ i, (exp (c ⟪b i, l⟫) + exp (-(c ⟪b i, l⟫)))`, times `exp (-ψ l)`
  refine tendsto_exp_comp_nhds_zero.1 (squeeze_zero (fun _ ↦ (exp_pos _).le) (fun l ↦ ?_) hlim)
  calc exp (R * ‖l‖ - ψ l) = exp (R * ‖l‖) * exp (-ψ l) := by rw [sub_eq_add_neg, exp_add]
    _ ≤ (1 + ∑ i, (exp (c * ⟪b i, l⟫) + exp (-(c * ⟪b i, l⟫)))) * exp (-ψ l) :=
        mul_le_mul_of_nonneg_right (b.exp_mul_norm_le R l) (exp_pos _).le
    _ = _ := by
        simp only [add_mul, one_mul, Finset.sum_mul, ← exp_add, inner_zero_right,
          inner_neg_right, real_inner_smul_right, real_inner_comm l, sub_eq_add_neg, zero_add]

end LMLExplore
