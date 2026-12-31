/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.InnerProductSpace.DesignOperator
public import LMLExplore.Probability.Martingale.Freedman
import LMLExplore.Analysis.InnerProductSpace.EllipticalPotential
import LMLExplore.Analysis.PSeries
import LMLExplore.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Bernstein self-normalized bound for vector-valued martingales

Let `𝓕` be a filtration on a probability space, `x` a sequence of features in a
finite-dimensional real inner product space `E` with `x t` `𝓕 t`-measurable (predictable), and
`η` a real noise with `η t` `𝓕 (t + 1)`-measurable, `E[η t | 𝓕 t] = 0`,
`E[η t ^ 2 | 𝓕 t] ≤ σ²` and `|η t| ≤ R` almost surely. Let `S_t = ∑_{s < t} η s • x s` and, for a
positive definite regularizer `V₀`, `V_t = designOp V₀ x t = V₀ + ∑_{s < t} x s ⊗ x s`.

If `D` is a monotone deterministic sequence with `log (det V_t / det V₀) ≤ D t` almost surely, then
with probability at least `1 - δ`, for all `t` simultaneously,
`‖S_t‖_{V_t⁻¹} ≤ 8 σ √(D t * log (4 t² / δ)) + 4 R log (4 t² / δ)`.
For the ridge regularizer `V₀ = λ • 1` and features bounded by `L`, one can take
`D t = d log (1 + t L² / (λ d))`, where `d` is the dimension of `E`: this is [ZGS21, Theorem 4.1].

A noise bounded by `R` is conditionally `R²`-sub-Gaussian, and the self-normalized bound of
`LMLExplore.Probability.Martingale.SelfNormalized.Basic` then gives a radius of order `R √(D t)`.
Here the dimension only multiplies the conditional standard deviation `σ`, which can be much smaller
than `R`. This is what variance-aware least squares needs, for instance to learn the transitions of
a linear mixture Markov decision process at the minimax rate.

## Main definitions

* `LMLExplore.bernsteinRadius σ R D δ t`: the radius
  `8 σ √(D log (4 t² / δ)) + 4 R log (4 t² / δ)`.

## Main statements

* `LMLExplore.measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_le`: the Bernstein
  self-normalized bound for a positive definite regularizer `V₀`, as an upper bound on the
  probability of the bad event, and
  `LMLExplore.le_measureReal_forall_sqrt_inner_ringInverse_designOp_le_bernsteinRadius` the same,
  as a lower bound on the probability of the good event.
* `LMLExplore.measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_smul_one_le`,
  `LMLExplore.le_measureReal_forall_sqrt_inner_ringInverse_designOp_smul_one_le_bernsteinRadius`:
  the case of the ridge regularizer `λ • 1` and bounded features [ZGS21, Theorem 4.1].

## Implementation notes

The proof follows that of [ZGS21, Theorem 4.1]. The rank-one update of `V_t⁻¹` bounds
`‖S_t‖²_{V_t⁻¹}` by `∑_{s < t} η s * w s + ∑_{s < t} η s ^ 2 * u s`, with the predictable weights
`w s = 2 ⟪x s, V_s⁻¹ S_s⟫ / (1 + ‖x s‖²_{V_s⁻¹})` and `u s = ‖x s‖²_{V_{s+1}⁻¹}`
(`LMLExplore.inner_ringInverse_designOp_sum_smul_le`). At a fixed time `t`, Freedman's inequality
bounds both sums, the first one with the weights `w s` replaced by `0` when `‖S_s‖_{V_s⁻¹}` exceeds
the radius at time `t`. A union bound over `t ≥ 1` with probabilities `δ / (2 t²)`, applied at the
first time at which the radius is exceeded, removes this truncation.

The constants `8` and `4` are those of the source. The proof leaves some room in them.

## References

* [ZGS21] D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly minimax optimal reinforcement learning for
  linear mixture Markov decision processes*, COLT 2021, arXiv:2012.08507, Theorem 4.1.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Module
open scoped ENNReal InnerProductSpace

namespace LMLExplore

/-! ### The radius -/

section Radius

variable {σ R D D' δ : ℝ} {s t : ℕ}

/-- The radius `8 σ √(D log (4 t² / δ)) + 4 R log (4 t² / δ)` of the Bernstein self-normalized
bound [ZGS21, Theorem 4.1] after `t` rounds, at the confidence level `δ`, for a noise bounded by `R`
with conditional second moments at most `σ²`. The number `D` is a bound on the log-determinant
ratio `log (det V_t / det V₀)` of the design operators. -/
noncomputable def bernsteinRadius (σ R D δ : ℝ) (t : ℕ) : ℝ :=
  8 * σ * √(D * log (4 * t ^ 2 / δ)) + 4 * R * log (4 * t ^ 2 / δ)

theorem bernsteinRadius_def (σ R D δ : ℝ) (t : ℕ) :
    bernsteinRadius σ R D δ t =
      8 * σ * √(D * log (4 * t ^ 2 / δ)) + 4 * R * log (4 * t ^ 2 / δ) := (rfl)

@[simp]
theorem bernsteinRadius_zero (σ R D δ : ℝ) : bernsteinRadius σ R D δ 0 = 0 := by
  simp [bernsteinRadius_def]

/-- For `0 < δ ≤ 1` and `t ≠ 0`, the logarithmic factor of the radius is at least `1`. -/
private lemma one_le_log_four_mul_sq_div (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : t ≠ 0) :
    1 ≤ log (4 * t ^ 2 / δ) := by
  have ht : (1 : ℝ) ≤ t := mod_cast Nat.one_le_iff_ne_zero.2 ht
  rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]
  nlinarith [exp_one_lt_d9, exp_pos 1]

/-- The radius is nonnegative for `σ, R ≥ 0` and `0 < δ ≤ 1`. -/
theorem bernsteinRadius_nonneg (hσ : 0 ≤ σ) (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (D : ℝ)
    (t : ℕ) : 0 ≤ bernsteinRadius σ R D δ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have := one_le_log_four_mul_sq_div hδ hδ1 ht
    rw [bernsteinRadius_def]
    positivity

/-- The radius is monotone in the number of rounds `t` and in the bound `D ≥ 0`, for `σ, R ≥ 0`
and `0 < δ ≤ 1`. -/
@[gcongr]
theorem bernsteinRadius_le_bernsteinRadius (hσ : 0 ≤ σ) (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hst : s ≤ t) (hD : 0 ≤ D) (hDD' : D ≤ D') :
    bernsteinRadius σ R D δ s ≤ bernsteinRadius σ R D' δ t := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using bernsteinRadius_nonneg hσ hR hδ hδ1 D' t
  · have hs0 : (0 : ℝ) < s := mod_cast Nat.pos_of_ne_zero hs
    have := one_le_log_four_mul_sq_div hδ hδ1 hs
    have := hD.trans hDD'
    simp only [bernsteinRadius_def]
    gcongr

/-- The choice of the constants of `bernsteinRadius`: with `B = 8 σ √(D x) + 4 R x` and `x ≥ 1`, the
levels of Freedman's inequality for the two sums add up to at most `B²`. -/
private lemma sqrt_add_add_le_sq {x B : ℝ} (hσ : 0 ≤ σ) (hR : 0 ≤ R) (hD : 0 ≤ D) (hx : 1 ≤ x)
    (hB : B = 8 * σ * √(D * x) + 4 * R * x) :
    √(2 * (σ ^ 2 * (4 * B ^ 2 * D)) * x) + R * B * x / 3 +
      (σ ^ 2 * D + √(2 * (R ^ 2 * (σ ^ 2 * D)) * x) + R ^ 2 * x / 3) ≤ B ^ 2 := by
  have hsq : √(D * x) ^ 2 = D * x := sq_sqrt (by positivity)
  obtain ⟨g, hg⟩ : ∃ g, g = σ * √(D * x) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = R * x := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hg2 : g ^ 2 = σ ^ 2 * D * x := by rw [hg, mul_pow, hsq]; ring
  have hBgr : B = 8 * g + 4 * r := by rw [hB, hg, hr]; ring
  have hB0 : 0 ≤ B := by rw [hBgr]; positivity
  have hRr : R ≤ r := by rw [hr]; exact le_mul_of_one_le_right hR hx
  -- the five terms, in terms of `g`, `r` and `B`
  have h₁ : √(2 * (σ ^ 2 * (4 * B ^ 2 * D)) * x) ≤ 3 * (B * g) := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (B * g)]
  have h₂ : R * B * x / 3 = B * r / 3 := by rw [hr]; ring
  have h₃ : σ ^ 2 * D ≤ g ^ 2 := by rw [hg2]; exact le_mul_of_one_le_right (by positivity) hx
  have h₄ : √(2 * (R ^ 2 * (σ ^ 2 * D)) * x) ≤ 2 * (r * g) := by
    rw [sqrt_le_left (by positivity)]
    have : R ^ 2 * g ^ 2 ≤ r ^ 2 * g ^ 2 := by gcongr
    nlinarith [sq_nonneg (r * g)]
  have h₅ : R ^ 2 * x / 3 ≤ r ^ 2 := by
    have : R * r ≤ r * r := by gcongr
    have : R ^ 2 * x = R * r := by rw [hr]; ring
    nlinarith
  rw [h₂]
  subst hBgr
  nlinarith [mul_nonneg hg0 hr0, sq_nonneg g, sq_nonneg r]

end Radius

/-! ### The self-normalized bound -/

/-- The weights `2 p / (1 + u)` of the first sum are controlled by the elliptical potential: if
`p² ≤ u q` with `q ≤ B²`, their squares are at most `B²` and at most `4 B² (u / (1 + u))`. -/
private lemma sq_two_mul_div_one_add_le {p u q B : ℝ} (hu : 0 ≤ u) (hp : p ^ 2 ≤ u * q)
    (hq : q ≤ B ^ 2) :
    (2 * p / (1 + u)) ^ 2 ≤ B ^ 2 ∧ (2 * p / (1 + u)) ^ 2 ≤ 4 * B ^ 2 * (u / (1 + u)) := by
  have hpB : p ^ 2 ≤ u * B ^ 2 := hp.trans (by gcongr)
  rw [div_pow, div_le_iff₀ (by positivity)]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (1 - u))]
  · rw [div_le_iff₀ (by positivity)]
    have : 4 * B ^ 2 * (u / (1 + u)) * (1 + u) ^ 2 = 4 * (u * B ^ 2) * (1 + u) := by field_simp
    rw [this]
    nlinarith [mul_nonneg hu (mul_nonneg hu (sq_nonneg B))]

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {𝓕 : Filtration ℕ mΩ} {x : ℕ → Ω → E} {η : ℕ → Ω → ℝ} {V₀ : E →L[ℝ] E}
  {σ R δ : ℝ}

/-- The sum `S_t = ∑_{s < t} η s • x s` is `𝓕 t`-measurable. -/
private lemma measurable_sum_smul (hx : ∀ t, Measurable[𝓕 t] (x t))
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t)) (t : ℕ) :
    Measurable[𝓕 t] fun ω ↦ ∑ s ∈ range t, η s ω • x s ω :=
  Finset.measurable_fun_sum _ fun s hs ↦
    ((hη s).mono (𝓕.mono (mem_range.1 hs)) le_rfl).smul
      ((hx s).mono (𝓕.mono (mem_range.1 hs).le) le_rfl)

/-- The first sum at a fixed time `t`: with probability at least `1 - exp (-L)`, either some
`‖S_s‖²_{V_s⁻¹}` with `s < t` exceeds `B²`, or the sum of the terms linear in the noise is less than
`√(2 σ² (4 B² D) L) + R B L / 3`. -/
private lemma measure_sqrt_add_le_sum_mul_two_mul_div_le
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_mean : ∀ t, P[η t | 𝓕 t] =ᵐ[P] 0)
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) {t : ℕ} {D B : ℝ}
    (hdet : ∀ᵐ ω ∂P, log (LinearMap.det (designOp V₀ (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
      LinearMap.det (V₀ : E →ₗ[ℝ] E)) ≤ D) (hR : 0 < R) (hB : 0 < B) (L : ℝ) :
    P {ω | (∀ s < t, ⟪∑ i ∈ range s, η i ω • x i ω, Ring.inverse (designOp V₀ (fun i ↦ x i ω) s)
          (∑ i ∈ range s, η i ω • x i ω)⟫_ℝ ≤ B ^ 2) ∧
        √(2 * (σ ^ 2 * (4 * B ^ 2 * D)) * L) + R * B * L / 3 ≤ ∑ s ∈ range t, η s ω *
          (2 * ⟪x s ω, Ring.inverse (designOp V₀ (fun i ↦ x i ω) s)
              (∑ i ∈ range s, η i ω • x i ω)⟫_ℝ /
            (1 + ⟪x s ω, Ring.inverse (designOp V₀ (fun i ↦ x i ω) s) (x s ω)⟫_ℝ))} ≤
      ENNReal.ofReal (exp (-L)) := by
  set S : ℕ → Ω → E := fun s ω ↦ ∑ i ∈ range s, η i ω • x i ω
  set W : ℕ → Ω → E →L[ℝ] E := fun s ω ↦ Ring.inverse (designOp V₀ (fun i ↦ x i ω) s)
  -- the truncated weights
  set w : ℕ → Ω → ℝ := fun s ω ↦ if ⟪S s ω, W s ω (S s ω)⟫_ℝ ≤ B ^ 2 then
    2 * ⟪x s ω, W s ω (S s ω)⟫_ℝ / (1 + ⟪x s ω, W s ω (x s ω)⟫_ℝ) else 0 with hw
  have hwm (s : ℕ) : Measurable[𝓕 s] (w s) := by
    have hxs : ∀ i < s, Measurable[𝓕 s] (x i) := fun i hi ↦ (hx i).mono (𝓕.mono hi.le) le_rfl
    have hS : Measurable[𝓕 s] (S s) := measurable_sum_smul hx hη s
    exact Measurable.ite
      (measurableSet_le (measurable_inner_ringInverse_designOp_of_forall_lt hxs V₀ hS hS)
        measurable_const)
      (((measurable_inner_ringInverse_designOp_of_forall_lt hxs V₀ (hx s) hS).const_mul 2).div
        ((measurable_inner_ringInverse_designOp_of_forall_lt hxs V₀ (hx s) (hx s)).const_add 1))
      measurable_const
  have hwB (s : ℕ) (ω : Ω) : w s ω ^ 2 ≤ B ^ 2 ∧
      w s ω ^ 2 ≤ 4 * B ^ 2 * ⟪x s ω, W (s + 1) ω (x s ω)⟫_ℝ := by
    have hpos := (isPositive_designOp hV₀ (fun i ↦ x i ω) s).ringInverse
    simp only [hw, W, inner_ringInverse_designOp_succ hV₀ hV₀u (fun i ↦ x i ω) s]
    split_ifs with h
    · exact sq_two_mul_div_one_add_le (hpos.inner_nonneg_right _) (hpos.sq_inner_apply_le _ _) h
    · have h₁ : 0 ≤ ⟪x s ω, Ring.inverse (designOp V₀ (fun i ↦ x i ω) s) (x s ω)⟫_ℝ :=
        hpos.inner_nonneg_right _
      rw [zero_pow two_ne_zero]
      exact ⟨sq_nonneg B, mul_nonneg (by positivity) (div_nonneg h₁ (by linarith))⟩
  refine (measure_mono_ae ?_).trans (measure_exists_sqrt_add_le_sum_mul_and_sum_sq_le_le
    (v := 4 * B ^ 2 * D) (L := L) (mul_pos hR hB) hη h_mean h_var h_bdd hwm
    fun s ↦ ae_of_all _ fun ω ↦ abs_le_of_sq_le_sq (hwB s ω).1 hB.le)
  filter_upwards [hdet] with ω hD ⟨hs, h⟩
  refine ⟨t, h.trans_eq (sum_congr rfl fun s hst ↦ ?_), ?_⟩
  · simp only [hw, S, W, hs s (mem_range.1 hst), ite_true]
  · refine (sum_le_sum fun s _ ↦ (hwB s ω).2).trans ?_
    rw [← mul_sum]
    gcongr
    exact (sum_inner_ringInverse_designOp_succ_le_log_det hV₀ hV₀u (fun i ↦ x i ω) t).trans hD

/-- The second sum at a fixed time `t`: with probability at least `1 - exp (-L)`, the sum of the
terms quadratic in the noise is less than `σ² D + √(2 R² σ² D L) + R² L / 3`. -/
private lemma measure_add_sqrt_add_le_sum_sq_mul_le
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) {t : ℕ} {D : ℝ}
    (hdet : ∀ᵐ ω ∂P, log (LinearMap.det (designOp V₀ (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
      LinearMap.det (V₀ : E →ₗ[ℝ] E)) ≤ D) (hR : 0 < R) (L : ℝ) :
    P {ω | σ ^ 2 * D + √(2 * (R ^ 2 * (σ ^ 2 * D)) * L) + R ^ 2 * L / 3 ≤ ∑ s ∈ range t,
        η s ω ^ 2 * ⟪x s ω, Ring.inverse (designOp V₀ (fun i ↦ x i ω) (s + 1)) (x s ω)⟫_ℝ} ≤
      ENNReal.ofReal (exp (-L)) := by
  set u : ℕ → Ω → ℝ := fun s ω ↦
    ⟪x s ω, Ring.inverse (designOp V₀ (fun i ↦ x i ω) (s + 1)) (x s ω)⟫_ℝ
  have hu (s : ℕ) (ω : Ω) : u s ω ∈ Set.Icc 0 1 :=
    ⟨(isPositive_designOp hV₀ (fun i ↦ x i ω) (s + 1)).ringInverse.inner_nonneg_right _,
      inner_ringInverse_designOp_succ_le_one hV₀ hV₀u (fun i ↦ x i ω) s⟩
  have hum (s : ℕ) : Measurable[𝓕 s] (u s) :=
    measurable_inner_ringInverse_designOp_of_forall_lt
      (fun i hi ↦ (hx i).mono (𝓕.mono (Nat.lt_succ_iff.1 hi)) le_rfl) V₀ (hx s) (hx s)
  have hZm (s : ℕ) : Measurable[𝓕 (s + 1)] ((fun ω ↦ η s ω ^ 2) * u s) :=
    ((hη s).pow_const 2).mul ((hum s).mono (𝓕.mono s.le_succ) le_rfl)
  have hη2 (s : ℕ) : ∀ᵐ ω ∂P, η s ω ^ 2 ≤ R ^ 2 :=
    (h_bdd s).mono fun ω hω ↦ sq_le_sq' (abs_le.1 hω).1 (abs_le.1 hω).2
  have hη2i (s : ℕ) : Integrable (fun ω ↦ η s ω ^ 2) P :=
    .of_bound (((hη s).pow_const 2).mono (𝓕.le _) le_rfl).aestronglyMeasurable (R ^ 2)
      ((hη2 s).mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hZ0 (s : ℕ) (ω : Ω) : 0 ≤ ((fun ω ↦ η s ω ^ 2) * u s) ω :=
    mul_nonneg (sq_nonneg _) (hu s ω).1
  have hZb (s : ℕ) : ∀ᵐ ω ∂P, ((fun ω ↦ η s ω ^ 2) * u s) ω ≤ R ^ 2 :=
    (hη2 s).mono fun ω hω ↦ (mul_le_of_le_one_right (sq_nonneg _) (hu s ω).2).trans hω
  -- the conditional means are at most `σ² u s`
  have hZc (s : ℕ) : ∀ᵐ ω ∂P, P[(fun ω ↦ η s ω ^ 2) * u s | 𝓕 s] ω ≤ σ ^ 2 * u s ω := by
    have hint : Integrable ((fun ω ↦ η s ω ^ 2) * u s) P :=
      .of_bound ((hZm s).mono (𝓕.le _) le_rfl).aestronglyMeasurable (R ^ 2)
        ((hZb s).mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (hZ0 s ω)])
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (hum s).stronglyMeasurable hint
      (hη2i s), h_var s] with ω h₁ h₂
    rw [h₁]
    exact mul_le_mul_of_nonneg_right h₂ (hu s ω).1
  refine (measure_mono_ae ?_).trans (measure_exists_add_sqrt_add_le_sum_and_sum_condExp_le_le
    (v := σ ^ 2 * D) (L := L) (pow_pos hR 2) hZm (fun s ↦ ae_of_all _ (hZ0 s)) hZb)
  filter_upwards [hdet, ae_all_iff.2 hZc] with ω hD hc h
  refine ⟨t, h, (sum_le_sum fun s _ ↦ hc s).trans ?_⟩
  rw [← mul_sum]
  gcongr
  exact (sum_inner_ringInverse_designOp_succ_le_log_det hV₀ hV₀u (fun i ↦ x i ω) t).trans hD

/-- The probabilities of the union bound: `∑_{t ≥ 1} 2 (δ / (4 t²)) ≤ δ`. -/
private lemma tsum_two_mul_ofReal_exp_neg_log_le (hδ : 0 < δ) :
    ∑' n : ℕ, 2 * ENNReal.ofReal (exp (-log (4 * ((n + 1 : ℕ) : ℝ) ^ 2 / δ))) ≤
      ENNReal.ofReal δ := by
  have hterm (n : ℕ) : 2 * ENNReal.ofReal (exp (-log (4 * ((n + 1 : ℕ) : ℝ) ^ 2 / δ))) =
      ENNReal.ofReal (δ / 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [← log_inv, exp_log (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    field_simp
    ring
  simp_rw [hterm]
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := sum_range_inv_sq_le (n + 1)
  rw [sum_range_succ'] at h
  have hπ : π ^ 2 ≤ 12 := by nlinarith [pi_lt_d2, pi_pos]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
    add_zero] at h
  nlinarith

/-- If `√(q t)` exceeds the monotone nonnegative radius `β t` for some `t`, with `q 0 ≤ 0`, then it
does so for a first time `n + 1`, before which `q` is at most `β (n + 1) ^ 2`. -/
private lemma exists_sq_lt_and_forall_le_sq {β q : ℕ → ℝ} (hβ : Monotone β) (hβ0 : ∀ t, 0 ≤ β t)
    (hq : q 0 ≤ 0) (h : ∃ t, β t < √(q t)) :
    ∃ n, β (n + 1) ^ 2 < q (n + 1) ∧ ∀ s < n + 1, q s ≤ β (n + 1) ^ 2 := by
  classical
  have ht := Nat.find_spec h
  have hlt (s : ℕ) (hs : s < Nat.find h) : √(q s) ≤ β s := not_lt.1 (Nat.find_min h hs)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
    rw [h0, sqrt_eq_zero_of_nonpos hq] at ht
    exact ht.not_ge (hβ0 0)
  rw [hn] at ht hlt
  exact ⟨n, (lt_sqrt (hβ0 _)).1 ht,
    fun s hs ↦ (sqrt_le_left (hβ0 _)).1 ((hlt s hs).trans (hβ hs.le))⟩

/-- **The Bernstein self-normalized bound** [ZGS21, Theorem 4.1], for a positive definite
regularizer `V₀`: let the features `x` be predictable and let the noise `η` satisfy
`E[η t | 𝓕 t] = 0`, `E[η t ^ 2 | 𝓕 t] ≤ σ²` and `|η t| ≤ R` almost surely, with `σ ≥ 0`. If `D` is
monotone and `log (det V_t / det V₀) ≤ D t` almost surely, where `V_t = designOp V₀ x t`, then for
`δ > 0` the probability that for some `t`,
`8 σ √(D t * log (4 t² / δ)) + 4 R log (4 t² / δ) < ‖S_t‖_{V_t⁻¹}` is at most `δ`, where
`S_t = ∑_{s < t} η s • x s`. -/
theorem measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_le
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_mean : ∀ t, P[η t | 𝓕 t] =ᵐ[P] 0)
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hσ : 0 ≤ σ) (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀)
    {D : ℕ → ℝ} (hD : Monotone D)
    (hdet : ∀ t, ∀ᵐ ω ∂P, log (LinearMap.det (designOp V₀ (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
      LinearMap.det (V₀ : E →ₗ[ℝ] E)) ≤ D t) (hδ : 0 < δ) :
    P {ω | ∃ t, bernsteinRadius σ R (D t) δ t <
      √⟪∑ s ∈ range t, η s ω • x s ω, Ring.inverse (designOp V₀ (fun s ↦ x s ω) t)
        (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ} ≤ ENNReal.ofReal δ := by
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 hδ1.le)
  have hR : 0 ≤ R := by
    obtain ⟨ω, hω⟩ := (h_bdd 0).exists
    exact (abs_nonneg _).trans hω
  have hD0 (t : ℕ) : 0 ≤ D t := by
    obtain ⟨ω, hω⟩ := (hdet 0).exists
    have h₀ : LinearMap.det (V₀ : E →ₗ[ℝ] E) ≠ 0 := by
      simpa using (det_designOp_pos hV₀ hV₀u (fun s ↦ x s ω) 0).ne'
    rw [designOp_zero, div_self h₀, log_one] at hω
    exact hω.trans (hD t.zero_le)
  have hβ0 (t : ℕ) : 0 ≤ bernsteinRadius σ R (D t) δ t := bernsteinRadius_nonneg hσ hR hδ hδ1 _ t
  rcases hR.eq_or_lt with rfl | hR
  · -- if `R = 0`, the noise vanishes almost surely
    refine (measure_mono_null_ae ?_ (measure_empty (μ := P))).trans_le zero_le
    filter_upwards [ae_all_iff.2 h_bdd] with ω hω ⟨t, ht⟩
    have h0 (s : ℕ) : η s ω = 0 := abs_nonpos_iff.1 (hω s)
    simp only [h0, zero_smul, sum_const_zero, map_zero, inner_zero_right, sqrt_zero] at ht
    exact absurd ht (hβ0 t).not_gt
  have hx1 (n : ℕ) := one_le_log_four_mul_sq_div hδ hδ1 n.succ_ne_zero
  have hβpos (n : ℕ) : 0 < bernsteinRadius σ R (D (n + 1)) δ (n + 1) := by
    have := hx1 n
    rw [bernsteinRadius_def]
    positivity
  -- the bad events at time `n + 1`, for the two sums
  have hE₁ (n : ℕ) := measure_sqrt_add_le_sum_mul_two_mul_div_le hx hη h_mean h_var h_bdd hV₀ hV₀u
    (hdet (n + 1)) hR (hβpos n) (log (4 * ((n + 1 : ℕ) : ℝ) ^ 2 / δ))
  have hE₂ (n : ℕ) := measure_add_sqrt_add_le_sum_sq_mul_le hx hη h_var h_bdd hV₀ hV₀u
    (hdet (n + 1)) hR (log (4 * ((n + 1 : ℕ) : ℝ) ^ 2 / δ))
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_iUnion_le _).trans ((tsum_le_tsum
    fun n ↦ ((measure_union_le _ _).trans (add_le_add (hE₁ n) (hE₂ n))).trans_eq
      (two_mul _).symm).trans (tsum_two_mul_ofReal_exp_neg_log_le hδ)))
  -- at the first time at which the radius is exceeded, one of the two bad events happens
  obtain ⟨n, hn, hprev⟩ := exists_sq_lt_and_forall_le_sq (fun s t hst ↦
    bernsteinRadius_le_bernsteinRadius hσ hR.le hδ hδ1 hst (hD0 s) (hD hst)) hβ0 (by simp) hω
  refine Set.mem_iUnion.2 ⟨n, ?_⟩
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hnot
  linarith [hnot.1 hprev, hnot.2,
    inner_ringInverse_designOp_sum_smul_le hV₀ hV₀u (fun s ↦ x s ω) (fun s ↦ η s ω) (n + 1),
    sqrt_add_add_le_sq hσ hR.le (hD0 (n + 1)) (hx1 n) (bernsteinRadius_def σ R _ δ (n + 1))]

/-- **The Bernstein self-normalized bound** [ZGS21, Theorem 4.1], for a positive definite
regularizer `V₀`, good-event form: under the assumptions of
`measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_le`, with probability at least
`1 - δ`, for all `t`,
`‖S_t‖_{V_t⁻¹} ≤ 8 σ √(D t * log (4 t² / δ)) + 4 R log (4 t² / δ)`. -/
theorem le_measureReal_forall_sqrt_inner_ringInverse_designOp_le_bernsteinRadius
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_mean : ∀ t, P[η t | 𝓕 t] =ᵐ[P] 0)
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hσ : 0 ≤ σ) (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀)
    {D : ℕ → ℝ} (hD : Monotone D)
    (hdet : ∀ t, ∀ᵐ ω ∂P, log (LinearMap.det (designOp V₀ (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
      LinearMap.det (V₀ : E →ₗ[ℝ] E)) ≤ D t) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t, √⟪∑ s ∈ range t, η s ω • x s ω,
      Ring.inverse (designOp V₀ (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ ≤
        bernsteinRadius σ R (D t) δ t} := by
  refine one_sub_le_measureReal_of_measure_compl_le hδ.le ((measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_le hx hη h_mean h_var h_bdd
      hσ hV₀ hV₀u hD hdet hδ))
  simpa using hω

/-- For `λ ≥ 0`, the bound `d log (1 + t L² / (λ d))` on the log-determinant is monotone in `t`. -/
private lemma monotone_mul_log_one_add_div {lam : ℝ} (hlam : 0 ≤ lam) (L : ℝ) (d : ℕ) :
    Monotone fun t : ℕ ↦ d * log (1 + t * L ^ 2 / (lam * d)) := fun s t hst ↦ by
  dsimp only
  gcongr

/-- **The Bernstein self-normalized bound** [ZGS21, Theorem 4.1]: let the features `x` be
predictable with `‖x t‖ ≤ L` almost surely, and let the noise `η` satisfy `E[η t | 𝓕 t] = 0`,
`E[η t ^ 2 | 𝓕 t] ≤ σ²` and `|η t| ≤ R` almost surely, with `σ ≥ 0`. For `λ > 0` and `δ > 0`, the
probability that for some `t`,
`8 σ √(d log (1 + t L² / (λ d)) * log (4 t² / δ)) + 4 R log (4 t² / δ) < ‖S_t‖_{V_t⁻¹}` is at most
`δ`, where `S_t = ∑_{s < t} η s • x s`, `V_t = designOp (λ • 1) x t` and `d` is the dimension of
`E`. -/
theorem measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_smul_one_le
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_mean : ∀ t, P[η t | 𝓕 t] =ᵐ[P] 0)
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hσ : 0 ≤ σ) {L lam : ℝ}
    (hL : ∀ t, ∀ᵐ ω ∂P, ‖x t ω‖ ≤ L) (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | ∃ t : ℕ, bernsteinRadius σ R
        (finrank ℝ E * log (1 + t * L ^ 2 / (lam * finrank ℝ E))) δ t <
      √⟪∑ s ∈ range t, η s ω • x s ω, Ring.inverse (designOp (lam • 1) (fun s ↦ x s ω) t)
        (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ} ≤ ENNReal.ofReal δ := by
  refine measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_le hx hη h_mean h_var
    h_bdd hσ (ContinuousLinearMap.isPositive_smul_one hlam.le)
    (ContinuousLinearMap.isUnit_smul_one hlam.ne') (monotone_mul_log_one_add_div hlam.le L _)
    (fun t ↦ ?_) hδ
  filter_upwards [ae_all_iff.2 hL] with ω hω
  simpa only [ContinuousLinearMap.det_smul_one] using
    log_det_designOp_div_pow_le hlam (fun s ↦ x s ω) fun s _ ↦ hω s

/-- **The Bernstein self-normalized bound** [ZGS21, Theorem 4.1], good-event form: under the
assumptions of `measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_smul_one_le`, with
probability at least `1 - δ`, for all `t`, `‖S_t‖_{V_t⁻¹}` is at most
`8 σ √(d log (1 + t L² / (λ d)) * log (4 t² / δ)) + 4 R log (4 t² / δ)`. -/
theorem le_measureReal_forall_sqrt_inner_ringInverse_designOp_smul_one_le_bernsteinRadius
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_mean : ∀ t, P[η t | 𝓕 t] =ᵐ[P] 0)
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hσ : 0 ≤ σ) {L lam : ℝ}
    (hL : ∀ t, ∀ᵐ ω ∂P, ‖x t ω‖ ≤ L) (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ, √⟪∑ s ∈ range t, η s ω • x s ω,
      Ring.inverse (designOp (lam • 1) (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ ≤
        bernsteinRadius σ R (finrank ℝ E * log (1 + t * L ^ 2 / (lam * finrank ℝ E))) δ t} := by
  refine one_sub_le_measureReal_of_measure_compl_le hδ.le ((measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_smul_one_le hx hη h_mean
      h_var h_bdd hσ hL hlam hδ))
  simpa using hω

end LMLExplore
