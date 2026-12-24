/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import LMLExplore.Analysis.Calculus.LineDeriv.Basic
import LMLExplore.Probability.Distributions.Gaussian.Regression
import LMLExplore.Probability.Distributions.Gaussian.Tail

/-!
# Gaussian integration by parts

For a standard Gaussian vector `Z` of a Euclidean space and a vector `a`,
`E[⟪a, Z⟫ f(Z)] = E[∂_a f(Z)]`. This file proves this formula, also called Stein's identity, for a
Gaussian law `P` on a separable Banach space. The scalar product with `a` is then a continuous
linear form `L`, and the direction of the derivative is the vector `h` that represents the
covariances with `L`: `M h = cov[L, M]` for every continuous linear form `M`. The formula is
`∫ x, (L x - P[L]) • f x ∂P = ∫ x, ∂_h f x ∂P`, where the values of `f` are in a normed space and
the variance of `L` can be zero.

The functions are absolutely continuous on almost every line of direction `h`, in the sense that
their increments on the line are the integrals of a function `f'`. Two special cases are the
functions with a derivative in the direction `h` at every point, and the locally Lipschitz real
functions. The derivatives need not be continuous.

## Main statements

* `ProbabilityTheory.integral_sub_smul_eq_smul_integral_gaussianReal_of_integral_eq_sub`: the
  formula `E[(X - m) g(X)] = v E[g'(X)]` for `X` of law `N(m, v)` and a primitive `g` of `g'`.
* `ProbabilityTheory.IsGaussian.integral_sub_smul_eq_integral_of_ae_integral_eq_sub`: the formula
  for a Gaussian law on a Banach space and a function with increments `∫ f'` on almost every line.
* `ProbabilityTheory.IsGaussian.integral_sub_smul_eq_integral_lineDeriv` and
  `ProbabilityTheory.IsGaussian.integral_sub_mul_eq_integral_lineDeriv_of_locallyLipschitz`: the
  formula for functions with a derivative in the direction `h`, and for locally Lipschitz real
  functions.
* `ProbabilityTheory.integral_inner_smul_stdGaussian` and
  `ProbabilityTheory.integral_inner_mul_stdGaussian_of_locallyLipschitz`: the same two results for
  the standard Gaussian law of a Euclidean space, in the direction of any vector `a`. With
  `ProbabilityTheory.covariance_innerSL_stdGaussian`, the result for functions that are absolutely
  continuous on almost every line also applies to this law.

## Implementation notes

Tau Ceti's `TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal` is the
formula on the real line for a function that is differentiable at every point. The result here for
the real line applies to absolutely continuous functions. It exchanges the integrals in `x` and `s`
of `|x - m| • g' s` over the pairs with `s` between `m` and `x`. The result on a Banach space
integrates the result on the real line over the lines of direction `h`.

The reduction to the real line, with
`ProbabilityTheory.IsGaussian.exists_measurePreserving_add_smul`, is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/StdGaussian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the law is standard, the direction is a
unit vector and the functions are real and differentiable.
-/

public section

open MeasureTheory Real Set
open scoped NNReal Interval

namespace ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `x ↦ x - m` is integrable for the law `N(m, v)`. -/
private lemma integrable_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ x - m) (gaussianReal m v) :=
  ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const _)

/-- The mean of `x ↦ x - m` for the law `N(m, v)` is zero. -/
private lemma integral_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x - m ∂gaussianReal m v = 0 := by
  simpa [average_eq_integral] using integral_sub_average (gaussianReal m v) id

/-- For the law `N(m, v)` with density `φ`, the integral of `|x - m|` over the points `x` such that
`s` is between `m` and `x` is `v φ(s)`. -/
private lemma integral_indicator_abs_sub_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ) :
    ∫ x, {x | s ∈ Ι m x}.indicator (fun x ↦ |x - m|) x ∂gaussianReal m v =
      v * gaussianPDFReal m v s := by
  have hint := LMLExplore.integrable_sub_mul_gaussianPDFReal m v
  have hIoi := LMLExplore.integral_Ioi_sub_mul_gaussianPDFReal m v s
  have hT {T : Set ℝ} (hT : MeasurableSet T) :
      ∫ x, T.indicator (fun x ↦ |x - m|) x ∂gaussianReal m v
        = ∫ x in T, |x - m| * gaussianPDFReal m v x := by
    rw [integral_gaussianReal_eq_integral_smul hv, ← integral_indicator hT]
    congr with x
    by_cases hx : x ∈ T <;> simp [hx, mul_comm]
  rcases lt_or_ge m s with hs | hs
  · have hset : {x | s ∈ Ι m x} = Ici s := by ext x; simp [mem_uIoc, hs, hs.not_ge]
    rw [hset, hT measurableSet_Ici, integral_Ici_eq_integral_Ioi, ← hIoi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [abs_of_pos (sub_pos.2 (hs.trans hx))]
  · have hset : {x | s ∈ Ι m x} = Iio s := by ext x; simp [mem_uIoc, hs, hs.not_gt]
    have htot : ∫ x, (x - m) * gaussianPDFReal m v x = 0 := by
      simpa [integral_gaussianReal_eq_integral_smul hv, mul_comm] using
        integral_sub_gaussianReal m v
    have hIic := intervalIntegral.integral_Iic_add_Ioi (b := s) hint.integrableOn hint.integrableOn
    rw [htot, hIoi] at hIic
    rw [← neg_eq_of_add_eq_zero_right hIic, hset, hT measurableSet_Iio,
      ← integral_Iic_eq_integral_Iio, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    simp only [abs_of_nonpos (sub_nonpos.2 (hx.trans hs)), neg_mul]

/-- For the law `N(m, v)` and a function `g'` integrable for this law, the function
`(x, s) ↦ |x - m| • g' s` is integrable on the set of the pairs `(x, s)` such that `s` is between
`m` and `x`, for the product of `N(m, v)` and of the Lebesgue measure. -/
private lemma integrable_indicator_abs_sub_smul (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {g' : ℝ → F}
    (hg' : Integrable g' (gaussianReal m v)) :
    Integrable (fun p : ℝ × ℝ ↦ {x | p.2 ∈ Ι m x}.indicator (fun x ↦ |x - m|) p.1 • g' p.2)
      ((gaussianReal m v).prod volume) := by
  have hkm : Measurable fun p : ℝ × ℝ ↦ {x | p.2 ∈ Ι m x}.indicator (fun x ↦ |x - m|) p.1 := by
    have h : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ι m p.1} := by
      simp only [mem_uIoc]
      measurability
    exact Measurable.indicator (f := fun p : ℝ × ℝ ↦ |p.1 - m|) (by fun_prop) h
  refine (integrable_prod_iff' ?_).2 ⟨ae_of_all _ fun s ↦ ?_, ?_⟩
  · exact hkm.aestronglyMeasurable.smul
      (hg'.aestronglyMeasurable.mono_ac (gaussianReal_absolutelyContinuous' m hv)).comp_snd
  · refine Integrable.smul_const ((integrable_sub_gaussianReal m v).mono
      (hkm.comp measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)) (g' s)
    simpa using norm_indicator_le_norm_self (fun x ↦ |x - m|) x
  · have hk0 (x s : ℝ) : 0 ≤ {x | s ∈ Ι m x}.indicator (fun x ↦ |x - m|) x :=
      indicator_nonneg (fun x _ ↦ abs_nonneg _) x
    simp_rw [norm_smul, Real.norm_of_nonneg (hk0 _ _), integral_mul_const,
      integral_indicator_abs_sub_gaussianReal m hv, mul_assoc]
    exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      hv).1 hg'.norm).const_mul _

/-- **Gaussian integration by parts on the line**, for absolutely continuous functions. Let `g` be a
primitive of a function `g'` that is integrable for the law `N(m, v)`: the integral of `g'` between
two points is the difference of the values of `g`. Then `E[(X - m) g(X)] = v E[g'(X)]` for a
variable `X` of law `N(m, v)`. -/
theorem integral_sub_smul_eq_smul_integral_gaussianReal_of_integral_eq_sub {m : ℝ} {v : ℝ≥0}
    {g g' : ℝ → F} (hg : ∀ s t, ∫ x in s..t, g' x = g t - g s)
    (hg' : Integrable g' (gaussianReal m v)) :
    ∫ x, (x - m) • g x ∂gaussianReal m v = (v : ℝ) • ∫ x, g' x ∂gaussianReal m v := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- the function `(x, s) ↦ k x s • g' s` is integrated in the two orders
  let k (x s : ℝ) : ℝ := {x | s ∈ Ι m x}.indicator (fun x ↦ |x - m|) x
  have hprod : Integrable (Function.uncurry fun x s ↦ k x s • g' s)
      ((gaussianReal m v).prod volume) := integrable_indicator_abs_sub_smul m hv hg'
  -- Step 1: the integral in `s`
  have hs (x : ℝ) : ∫ s, k x s • g' s = (x - m) • (g x - g m) := by
    have h (s : ℝ) : k x s • g' s = (Ι m x).indicator (fun s ↦ |x - m| • g' s) s := by
      by_cases h : s ∈ Ι m x <;> simp [k, h]
    simp_rw [h]
    rw [integral_indicator measurableSet_uIoc, integral_smul, ← hg,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_smul]
    congr 1
    split_ifs with hx
    · rw [abs_of_nonneg (sub_nonneg.2 hx), mul_one]
    · rw [abs_of_neg (sub_neg.2 (not_le.1 hx)), mul_neg_one]
  -- Step 2: the constant `g m` does not contribute
  have hm : ∫ x, (x - m) • g x ∂gaussianReal m v
      = ∫ x, (x - m) • (g x - g m) ∂gaussianReal m v := by
    have h : Integrable (fun x ↦ (x - m) • (g x - g m)) (gaussianReal m v) := by
      simpa only [Function.uncurry_apply_pair, hs] using hprod.integral_prod_left
    have h0 := integral_add h ((integrable_sub_gaussianReal m v).smul_const (g m))
    rw [integral_smul_const, integral_sub_gaussianReal, zero_smul, add_zero] at h0
    simpa [← smul_add] using h0
  -- Step 3: the integral in `x`
  calc ∫ x, (x - m) • g x ∂gaussianReal m v
      = ∫ x, (∫ s, k x s • g' s) ∂gaussianReal m v := by simp_rw [hm, hs]
    _ = ∫ s, ∫ x, k x s • g' s ∂gaussianReal m v := integral_integral_swap hprod
    _ = ∫ s, (v : ℝ) • gaussianPDFReal m v s • g' s := by
        simp_rw [integral_smul_const, k, integral_indicator_abs_sub_gaussianReal m hv, mul_smul]
    _ = (v : ℝ) • ∫ x, g' x ∂gaussianReal m v := by
        rw [integral_smul, integral_gaussianReal_eq_integral_smul hv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Suppose that `f'` is integrable on the bounded intervals of the line `y + ℝ h`. If the integrals
of `f'` along this line from a point `y + t₀ • h` are the increments of `f`, then the integral
between any two points of the line is the increment of `f`. -/
private lemma intervalIntegral_add_smul_eq_sub {f f' : E → F} {y h : E}
    (hf' : LocallyIntegrable fun r : ℝ ↦ f' (y + r • h)) (t₀ : ℝ)
    (hf : (∀ a b, IntervalIntegrable (fun r : ℝ ↦ f' (y + t₀ • h + r • h)) volume a b) →
      ∀ t : ℝ, ∫ r in (0)..t, f' (y + t₀ • h + r • h) = f (y + t₀ • h + t • h) - f (y + t₀ • h))
    (s t : ℝ) :
    ∫ r in s..t, f' (y + r • h) = f (y + t • h) - f (y + s • h) := by
  have h1 (r : ℝ) : y + t₀ • h + (r - t₀) • h = y + r • h := by module
  have h2 (a b : ℝ) : IntervalIntegrable (fun r : ℝ ↦ f' (y + t₀ • h + r • h)) volume a b := by
    have h3 := (hf'.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (a := a + t₀) (b := b + t₀)
    simpa [add_smul, add_assoc, add_comm] using h3.comp_add_right t₀
  have h3 := intervalIntegral.integral_interval_sub_left (h2 0 (t - t₀)) (h2 0 (s - t₀))
  rw [hf h2, hf h2, h1, h1, sub_sub_sub_cancel_right] at h3
  rw [h3, ← intervalIntegral.integral_comp_sub_right]
  simp_rw [h1]

namespace IsGaussian

variable [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure E} [IsGaussian P] {L : StrongDual ℝ E} {h : E}

/-- **Gaussian integration by parts**, for functions that are absolutely continuous on almost every
line of direction `h`. Let `L` be a continuous linear form and `h` the vector such that `M h` is the
covariance of `L` and `M` for the Gaussian law `P`, for all the continuous linear forms `M`. Suppose
that, for almost every `x` such that `f'` is integrable on the bounded intervals of the line
`x + ℝ h`, the integrals of `f'` along this line from `x` are the increments of `f`. If `f'` and
`(L - P[L]) • f` are integrable, then the integral of `(L - P[L]) • f` is the integral of `f'`. -/
theorem integral_sub_smul_eq_integral_of_ae_integral_eq_sub
    (hh : ∀ M : StrongDual ℝ E, M h = cov[L, M; P]) {f f' : E → F}
    (hf : ∀ᵐ x ∂P, (∀ a b, IntervalIntegrable (fun r : ℝ ↦ f' (x + r • h)) volume a b) →
      ∀ t : ℝ, ∫ r in (0)..t, f' (x + r • h) = f (x + t • h) - f x)
    (hfi : Integrable (fun x ↦ (L x - P[L]) • f x) P) (hf'i : Integrable f' P) :
    ∫ x, (L x - P[L]) • f x ∂P = ∫ x, f' x ∂P := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  by_cases hL : Var[L; P] = 0
  · -- `L` is almost surely constant, `h = 0` and `f' = 0` almost surely
    have hh0 := eq_zero_of_variance_eq_zero hh hL
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_integral_of_variance_eq_zero (memLp_dual P L 2 (by simp)) hL, hf]
      with x hx hfx
    simpa [hx, hh0, eq_comm] using hfx (by simp [hh0]) 1
  obtain ⟨ν, hν, hνL, hψ⟩ := exists_measurePreserving_add_smul hh
  have hLh : L h = Var[L; P] := by rw [hh, covariance_self (by fun_prop)]
  have hv : Var[L; P].toNNReal⁻¹ ≠ 0 := by simpa using (variance_nonneg L P).lt_of_ne' hL
  set γ := gaussianReal 0 Var[L; P].toNNReal⁻¹
  -- Step 1: the integrals for `P` as iterated integrals
  have key {G : E → F} (hG : Integrable G P) :
      ∫ x, G x ∂P = ∫ y, ∫ t, G (y + t • h) ∂γ ∂ν := by
    rw [← hψ.map_eq, integral_map hψ.aemeasurable (by rw [hψ.map_eq]; exact hG.1),
      integral_prod_symm (fun p : ℝ × E ↦ G (p.2 + p.1 • h)) (hψ.integrable_comp_of_integrable hG)]
  rw [key hfi, key hf'i]
  -- Step 2: the integration by parts on almost every line
  obtain ⟨t₀, ht₀⟩ := (Measure.ae_ae_of_ae_prod (hψ.quasiMeasurePreserving.ae hf)).exists
  refine integral_congr_ae ?_
  filter_upwards [hνL, (hψ.integrable_comp_of_integrable hf'i).prod_left_ae, ht₀] with y hyL hyi hy
  have h1 := integral_sub_smul_eq_smul_integral_gaussianReal_of_integral_eq_sub
    (intervalIntegral_add_smul_eq_sub (hyi.locallyIntegrable_of_gaussianReal hv) t₀ hy) hyi
  have h2 (t : ℝ) : (L (y + t • h) - P[L]) • f (y + t • h)
      = Var[L; P] • (t - 0) • f (y + t • h) := by
    simp [hyL, hLh, smul_smul, mul_comm]
  simp_rw [h2, integral_smul]
  rw [h1, smul_smul, NNReal.coe_inv, Real.coe_toNNReal _ (variance_nonneg _ _),
    mul_inv_cancel₀ hL, one_smul]

/-- **Gaussian integration by parts** for differentiable functions. Let `L` be a continuous linear
form and `h` the vector such that `M h` is the covariance of `L` and `M` for the Gaussian law `P`,
for all the continuous linear forms `M`. If `f` is differentiable in the direction `h` at every
point, and `(L - P[L]) • f` and the derivative of `f` in the direction `h` are integrable, then
they have the same integral. -/
theorem integral_sub_smul_eq_integral_lineDeriv (hh : ∀ M : StrongDual ℝ E, M h = cov[L, M; P])
    {f : E → F} (hf : ∀ x, LineDifferentiableAt ℝ f x h)
    (hfi : Integrable (fun x ↦ (L x - P[L]) • f x) P)
    (hf'i : Integrable (fun x ↦ lineDeriv ℝ f x h) P) :
    ∫ x, (L x - P[L]) • f x ∂P = ∫ x, lineDeriv ℝ f x h ∂P := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  refine integral_sub_smul_eq_integral_of_ae_integral_eq_sub hh (ae_of_all _ fun x hx t ↦ ?_)
    hfi hf'i
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
    LMLExplore.hasLineDerivAt_add_smul_iff.1 (hf (x + s • h)).hasLineDerivAt) (hx 0 t)

/-- **Gaussian integration by parts** for locally Lipschitz real functions. Let `L` be a continuous
linear form and `h` the vector such that `M h` is the covariance of `L` and `M` for the Gaussian law
`P`, for all the continuous linear forms `M`. If `f` is locally Lipschitz, and `(L - P[L]) * f` and
the derivative of `f` in the direction `h` are integrable, then they have the same integral. -/
theorem integral_sub_mul_eq_integral_lineDeriv_of_locallyLipschitz
    (hh : ∀ M : StrongDual ℝ E, M h = cov[L, M; P]) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hfi : Integrable (fun x ↦ (L x - P[L]) * f x) P)
    (hf'i : Integrable (fun x ↦ lineDeriv ℝ f x h) P) :
    ∫ x, (L x - P[L]) * f x ∂P = ∫ x, lineDeriv ℝ f x h ∂P := by
  refine integral_sub_smul_eq_integral_of_ae_integral_eq_sub hh (ae_of_all _ fun x _ t ↦ ?_)
    hfi hf'i
  have hg : LocallyLipschitz fun s : ℝ ↦ f (x + s • h) :=
    hf.comp (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop))
  obtain ⟨K, hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := 0) (b := t))
  simpa [LMLExplore.lineDeriv_add_smul] using
    hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub

end IsGaussian

section StdGaussian

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For the standard Gaussian law of a Euclidean space, the covariance of `⟪a, ·⟫` and of a linear
form `M` is `M a`: the vector `a` represents the covariances with `⟪a, ·⟫`. -/
theorem covariance_innerSL_stdGaussian (a : E) (M : StrongDual ℝ E) :
    cov[innerSL ℝ a, M; stdGaussian E] = M a := by
  obtain ⟨b, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective M
  have h := covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := stdGaussian E)) a b
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, h]
  congr with x

/-- **Integration by parts for a standard Gaussian vector `Z`** in the direction of any vector `a`:
`E[⟪a, Z⟫ f(Z)] = E[∂_a f(Z)]`. The function `f` is differentiable in the direction `a` at every
point, and the two sides are integrable. -/
theorem integral_inner_smul_stdGaussian {a : E} {f : E → F}
    (hf : ∀ x, LineDifferentiableAt ℝ f x a)
    (hfi : Integrable (fun x ↦ ⟪a, x⟫ • f x) (stdGaussian E))
    (hf'i : Integrable (fun x ↦ lineDeriv ℝ f x a) (stdGaussian E)) :
    ∫ x, ⟪a, x⟫ • f x ∂stdGaussian E = ∫ x, lineDeriv ℝ f x a ∂stdGaussian E := by
  have h := IsGaussian.integral_sub_smul_eq_integral_lineDeriv
    (fun M ↦ (covariance_innerSL_stdGaussian a M).symm) hf
  rw [integral_strongDual_stdGaussian] at h
  simpa using h (by simpa using hfi) hf'i

/-- **Integration by parts for a standard Gaussian vector `Z`** in the direction of any vector `a`,
for locally Lipschitz real functions: `E[⟪a, Z⟫ f(Z)] = E[∂_a f(Z)]` if the two sides are
integrable. -/
theorem integral_inner_mul_stdGaussian_of_locallyLipschitz {a : E} {f : E → ℝ}
    (hf : LocallyLipschitz f) (hfi : Integrable (fun x ↦ ⟪a, x⟫ * f x) (stdGaussian E))
    (hf'i : Integrable (fun x ↦ lineDeriv ℝ f x a) (stdGaussian E)) :
    ∫ x, ⟪a, x⟫ * f x ∂stdGaussian E = ∫ x, lineDeriv ℝ f x a ∂stdGaussian E := by
  have h := IsGaussian.integral_sub_mul_eq_integral_lineDeriv_of_locallyLipschitz
    (fun M ↦ (covariance_innerSL_stdGaussian a M).symm) hf
  rw [integral_strongDual_stdGaussian] at h
  simpa using h (by simpa using hfi) hf'i

end StdGaussian

end ProbabilityTheory
