/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.InnerProductSpace.Ridge
public import LMLExplore.Probability.Martingale.SelfNormalized.Basic
public import LMLExplore.Probability.Martingale.SelfNormalized.Bernstein
import LMLExplore.MeasureTheory.Measure.Real

/-!
# Confidence ellipsoids for ridge regression

Let `𝓕` be a filtration on a measurable space, `x` a sequence of features in a
finite-dimensional real inner product space `E` with `x t` `𝓕 t`-measurable (predictable), and
`η` a real noise with `η t` `𝓕 (t + 1)`-measurable and conditionally `σ²`-sub-Gaussian given
`𝓕 t`. The responses follow the linear model `y t = ⟪θ, x t⟫ + η t` for an unknown `θ : E`.
For `λ > 0`, let `V_t = designOp (λ • 1) x t` and `θ̂_t = ridgeEstimate λ x y t`.

With probability at least `1 - δ`, for all `t` simultaneously, `θ` lies in the ellipsoid
centered at the ridge estimate
`‖θ̂_t - θ‖_{V_t} < √λ ‖θ‖ + √(2σ² log (1 / δ) + σ² log (det V_t / λ ^ d))`,
where `‖v‖_V = √⟪v, V v⟫` and `d` is the dimension of `E` [LS, Theorem 20.5]. If moreover
`‖x t‖ ≤ L` for all `t`, the log-determinant is at most `d log (1 + t L² / (λ d))`. These are the
confidence sets of optimistic algorithms for linear bandits.

If the noise is instead bounded by `R`, with `E[η t | 𝓕 t] = 0` and `E[η t ^ 2 | 𝓕 t] ≤ σ²`, then
with probability at least `1 - δ`, for all `t` simultaneously, `‖θ̂_t - θ‖_{V_t}` is at most
`√λ ‖θ‖ + 8 σ √(d log (1 + t L² / (λ d)) * log (4 t² / δ)) + 4 R log (4 t² / δ)`
[ZGS21, Theorem 4.1]: the dimension only multiplies the conditional standard deviation `σ` of the
noise. These are the confidence sets of variance-aware algorithms for linear bandits and linear
mixture Markov decision processes.

The bound combines the deterministic estimate
`‖θ̂_t - θ‖_{V_t} ≤ √λ ‖θ‖ + ‖∑_{s < t} η s • x s‖_{V_t⁻¹}`
(`LMLExplore.sqrt_inner_ridgeEstimate_sub_le`) with the self-normalized bound for
vector-valued martingales with the ridge regularizer
(`LMLExplore.measure_exists_inner_ringInverse_designOp_smul_one_ge_le`), or with its Bernstein form
(`LMLExplore.measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_smul_one_le`).

## Main statements

* `LMLExplore.measure_exists_sqrt_inner_ridgeEstimate_sub_ge_le`: the probability that the
  confidence ellipsoid fails to contain `θ` at some time is at most `δ` [LS, Theorem 20.5].
* `LMLExplore.le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_lt`: the same, as a lower bound
  on the probability of the good event.
* `LMLExplore.le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_lt_of_norm_le`: the good event
  with the radius `√λ ‖θ‖ + √(2σ² log (1 / δ) + σ² d log (1 + t L² / (λ d)))`, for features
  bounded by `L` [LS, Theorem 20.5 and (20.9)], and
  `LMLExplore.measure_exists_sqrt_inner_ridgeEstimate_sub_ge_le_of_norm_le` the bound on the
  probability that it fails.
* `LMLExplore.measure_exists_sqrt_mul_norm_add_bernsteinRadius_lt_sqrt_inner_ridgeEstimate_sub_le`
  and `LMLExplore.le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_le_add_bernsteinRadius`: the
  two forms of the statement for a bounded noise with conditional second moments at most `σ²`
  [ZGS21, Theorem 4.1].

## References

* [AYPS] Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, *Improved algorithms for linear stochastic
  bandits*, NeurIPS 2011, Theorem 2.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Theorem 20.5 and equation (20.9).
* [ZGS21] D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly minimax optimal reinforcement learning for
  linear mixture Markov decision processes*, COLT 2021, arXiv:2012.08507, Theorem 4.1.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Module
open scoped ENNReal NNReal InnerProductSpace

namespace LMLExplore

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  {𝓕 : Filtration ℕ mΩ} {x : ℕ → Ω → E} {η y : ℕ → Ω → ℝ} {σ2 : ℝ≥0} {lam δ : ℝ}

/-- **Confidence ellipsoids for ridge regression** [LS, Theorem 20.5]: for predictable features
`x`, a conditionally `σ²`-sub-Gaussian noise `η` with `σ² ≠ 0`, responses
`y t = ⟪θ, x t⟫ + η t`, `λ > 0` and `δ > 0`, the probability that for some `t`,
`√λ ‖θ‖ + √(2σ² log (1 / δ) + σ² log (det V_t / λ ^ d)) ≤ ‖θ̂_t - θ‖_{V_t}` is at most `δ`, where
`V_t = designOp (λ • 1) x t` and `θ̂_t = ridgeEstimate λ x y t`. -/
theorem measure_exists_sqrt_inner_ridgeEstimate_sub_ge_le
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, IsCondSubgaussian (𝓕 t) (η t) σ2 P) (hσ : σ2 ≠ 0) (θ : E)
    (hy : ∀ t ω, y t ω = ⟪θ, x t ω⟫_ℝ + η t ω) (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | ∃ t, √lam * ‖θ‖ + √(2 * σ2 * log (1 / δ) +
        σ2 * log (LinearMap.det (designOp (lam • 1) (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
          lam ^ finrank ℝ E)) ≤
      √⟪ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ,
        designOp (lam • 1) (fun s ↦ x s ω) t
          (ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ)⟫_ℝ} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_inner_ringInverse_designOp_smul_one_ge_le hx hη hsub hσ hlam hδ)
  obtain ⟨t, ht⟩ := hω
  refine ⟨t, ?_⟩
  have h := ht.trans (sqrt_inner_ridgeEstimate_sub_le hlam (fun s ↦ x s ω) θ t (hy · ω))
  rwa [add_le_add_iff_left, Real.sqrt_le_sqrt_iff
    ((isPositive_designOp_smul_one hlam.le _ t).ringInverse.inner_nonneg_right _)] at h

/-- **Confidence ellipsoids for ridge regression** [LS, Theorem 20.5], good-event form: under
the assumptions of `measure_exists_sqrt_inner_ridgeEstimate_sub_ge_le`, with probability at least
`1 - δ`, for all `t`,
`‖θ̂_t - θ‖_{V_t} < √λ ‖θ‖ + √(2σ² log (1 / δ) + σ² log (det V_t / λ ^ d))`. -/
theorem le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_lt
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, IsCondSubgaussian (𝓕 t) (η t) σ2 P) (hσ : σ2 ≠ 0) (θ : E)
    (hy : ∀ t ω, y t ω = ⟪θ, x t ω⟫_ℝ + η t ω) (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t,
      √⟪ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ,
        designOp (lam • 1) (fun s ↦ x s ω) t
          (ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ)⟫_ℝ <
      √lam * ‖θ‖ + √(2 * σ2 * log (1 / δ) +
        σ2 * log (LinearMap.det (designOp (lam • 1) (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
          lam ^ finrank ℝ E))} := by
  refine (le_measureReal_forall_inner_ringInverse_designOp_smul_one_lt hx hη hsub hσ hlam
    hδ).trans (measureReal_mono fun ω hω t ↦ ?_)
  refine (sqrt_inner_ridgeEstimate_sub_le hlam (fun s ↦ x s ω) θ t (hy · ω)).trans_lt ?_
  rw [add_lt_add_iff_left]
  exact Real.sqrt_lt_sqrt
    ((isPositive_designOp_smul_one hlam.le _ t).ringInverse.inner_nonneg_right _) (hω t)

omit [MeasurableSpace E] [BorelSpace E] in
/-- For vectors bounded by `L`, the radius `√λ ‖θ‖ + √(2σ² log (1 / δ) + σ² log (det V_t / λ ^ d))`
of the confidence ellipsoids is at most `√λ ‖θ‖ + √(2σ² log (1 / δ) + σ² d log (1 + t L² / (λ d)))`
[LS, (20.9)]. -/
private lemma radius_le_of_norm_le {x : ℕ → E} {θ : E} {t : ℕ} {L : ℝ} (hlam : 0 < lam)
    (hL : ∀ s < t, ‖x s‖ ≤ L) :
    √lam * ‖θ‖ + √(2 * σ2 * log (1 / δ) +
        σ2 * log (LinearMap.det (designOp (lam • 1) x t : E →ₗ[ℝ] E) / lam ^ finrank ℝ E)) ≤
      √lam * ‖θ‖ + √(2 * σ2 * log (1 / δ) +
        σ2 * finrank ℝ E * log (1 + t * L ^ 2 / (lam * finrank ℝ E))) := by
  gcongr _ + √(_ + ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_det_designOp_div_pow_le hlam x hL) σ2.val_nonneg

/-- **Confidence ellipsoids for ridge regression with bounded features**
[LS, Theorem 20.5 and (20.9)]: under the assumptions of
`le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_lt`, if moreover `‖x t‖ ≤ L` for all `t`,
then with probability at least `1 - δ`, for all `t`,
`‖θ̂_t - θ‖_{V_t} < √λ ‖θ‖ + √(2σ² log (1 / δ) + σ² d log (1 + t L² / (λ d)))`. -/
theorem le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_lt_of_norm_le
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, IsCondSubgaussian (𝓕 t) (η t) σ2 P) (hσ : σ2 ≠ 0) (θ : E)
    (hy : ∀ t ω, y t ω = ⟪θ, x t ω⟫_ℝ + η t ω) {L : ℝ} (hL : ∀ t ω, ‖x t ω‖ ≤ L)
    (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t,
      √⟪ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ,
        designOp (lam • 1) (fun s ↦ x s ω) t
          (ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ)⟫_ℝ <
      √lam * ‖θ‖ + √(2 * σ2 * log (1 / δ) +
        σ2 * finrank ℝ E * log (1 + t * L ^ 2 / (lam * finrank ℝ E)))} :=
  (le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_lt hx hη hsub hσ θ hy hlam hδ).trans
    (measureReal_mono fun ω hω t ↦ (hω t).trans_le
      (radius_le_of_norm_le hlam fun s _ ↦ hL s ω))

/-- **Confidence ellipsoids for ridge regression with bounded features**
[LS, Theorem 20.5 and (20.9)], failure-probability form: under the assumptions of
`measure_exists_sqrt_inner_ridgeEstimate_sub_ge_le`, if moreover `‖x t‖ ≤ L` for all `t`, then
the probability that for some `t`,
`√λ ‖θ‖ + √(2σ² log (1 / δ) + σ² d log (1 + t L² / (λ d))) ≤ ‖θ̂_t - θ‖_{V_t}` is at most `δ`. -/
theorem measure_exists_sqrt_inner_ridgeEstimate_sub_ge_le_of_norm_le
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, IsCondSubgaussian (𝓕 t) (η t) σ2 P) (hσ : σ2 ≠ 0) (θ : E)
    (hy : ∀ t ω, y t ω = ⟪θ, x t ω⟫_ℝ + η t ω) {L : ℝ} (hL : ∀ t ω, ‖x t ω‖ ≤ L)
    (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | ∃ t : ℕ, √lam * ‖θ‖ + √(2 * σ2 * log (1 / δ) +
        σ2 * finrank ℝ E * log (1 + t * L ^ 2 / (lam * finrank ℝ E))) ≤
      √⟪ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ,
        designOp (lam • 1) (fun s ↦ x s ω) t
          (ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ)⟫_ℝ} ≤
      ENNReal.ofReal δ :=
  (measure_mono fun ω ↦ Exists.imp fun _ ↦
    (radius_le_of_norm_le hlam fun s _ ↦ hL s ω).trans).trans
    (measure_exists_sqrt_inner_ridgeEstimate_sub_ge_le hx hη hsub hσ θ hy hlam hδ)

/-- **Bernstein confidence ellipsoids for ridge regression** [ZGS21, Theorem 4.1]: let the features
`x` be predictable with `‖x t‖ ≤ L` almost surely, let the noise `η` satisfy `E[η t | 𝓕 t] = 0`,
`E[η t ^ 2 | 𝓕 t] ≤ σ²` and `|η t| ≤ R` almost surely, with `σ ≥ 0`, and let
`y t = ⟪θ, x t⟫ + η t`. For `λ > 0` and `δ > 0`, the probability that for some `t`,
`‖θ̂_t - θ‖_{V_t}` is greater than
`√λ ‖θ‖ + 8 σ √(d log (1 + t L² / (λ d)) * log (4 t² / δ)) + 4 R log (4 t² / δ)` is at most `δ`,
where `V_t = designOp (λ • 1) x t` and `θ̂_t = ridgeEstimate λ x y t`. -/
theorem measure_exists_sqrt_mul_norm_add_bernsteinRadius_lt_sqrt_inner_ridgeEstimate_sub_le
    {σ R L : ℝ} (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_mean : ∀ t, P[η t | 𝓕 t] =ᵐ[P] 0)
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hσ : 0 ≤ σ) (θ : E)
    (hy : ∀ t ω, y t ω = ⟪θ, x t ω⟫_ℝ + η t ω) (hL : ∀ t, ∀ᵐ ω ∂P, ‖x t ω‖ ≤ L)
    (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | ∃ t : ℕ, √lam * ‖θ‖ + bernsteinRadius σ R
        (finrank ℝ E * log (1 + t * L ^ 2 / (lam * finrank ℝ E))) δ t <
      √⟪ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ,
        designOp (lam • 1) (fun s ↦ x s ω) t
          (ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ)⟫_ℝ} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_bernsteinRadius_lt_sqrt_inner_ringInverse_designOp_smul_one_le hx hη h_mean
      h_var h_bdd hσ hL hlam hδ)
  obtain ⟨t, ht⟩ := hω
  exact ⟨t, lt_of_add_lt_add_left
    (ht.trans_le (sqrt_inner_ridgeEstimate_sub_le hlam (fun s ↦ x s ω) θ t (hy · ω)))⟩

/-- **Bernstein confidence ellipsoids for ridge regression** [ZGS21, Theorem 4.1], good-event form:
under the assumptions of
`measure_exists_sqrt_mul_norm_add_bernsteinRadius_lt_sqrt_inner_ridgeEstimate_sub_le`, with
probability at least `1 - δ`, for all `t`, `‖θ̂_t - θ‖_{V_t}` is at most
`√λ ‖θ‖ + 8 σ √(d log (1 + t L² / (λ d)) * log (4 t² / δ)) + 4 R log (4 t² / δ)`. -/
theorem le_measureReal_forall_sqrt_inner_ridgeEstimate_sub_le_add_bernsteinRadius
    {σ R L : ℝ} (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (h_mean : ∀ t, P[η t | 𝓕 t] =ᵐ[P] 0)
    (h_var : ∀ t, P[fun ω ↦ η t ω ^ 2 | 𝓕 t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ t, ∀ᵐ ω ∂P, |η t ω| ≤ R) (hσ : 0 ≤ σ) (θ : E)
    (hy : ∀ t ω, y t ω = ⟪θ, x t ω⟫_ℝ + η t ω) (hL : ∀ t, ∀ᵐ ω ∂P, ‖x t ω‖ ≤ L)
    (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      √⟪ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ,
        designOp (lam • 1) (fun s ↦ x s ω) t
          (ridgeEstimate lam (fun s ↦ x s ω) (fun s ↦ y s ω) t - θ)⟫_ℝ ≤
      √lam * ‖θ‖ + bernsteinRadius σ R
        (finrank ℝ E * log (1 + t * L ^ 2 / (lam * finrank ℝ E))) δ t} := by
  refine one_sub_le_measureReal_of_measure_compl_le hδ.le ((measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_sqrt_mul_norm_add_bernsteinRadius_lt_sqrt_inner_ridgeEstimate_sub_le hx hη
      h_mean h_var h_bdd hσ θ hy hL hlam hδ))
  simpa using hω

end LMLExplore
