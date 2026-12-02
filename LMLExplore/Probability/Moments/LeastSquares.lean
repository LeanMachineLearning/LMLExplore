/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Algebra.Order.Ring.Abs
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.MeasureTheory.Measure.Real
import LMLExplore.MeasureTheory.Function.ConditionalExpectation.SetIntegral
import LMLExplore.Probability.Moments.Bernstein
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Real.Sqrt

/-!
# Least squares over a finite class

Let `(X t, Y t)`, `t ∈ s`, be independent pairs of a covariate `X t` with law `ν` and a response
`Y t ∈ [0, B]`, with the same regression function `f⋆`: the conditional expectation of `Y t`
given `X t` is `f⋆ (X t)`. Let `f i`, for `i` in a finite type `ι`, be a class of functions with
values in `[0, B]`, and `f (k ω)` a least-squares fit, which minimizes the empirical squared loss
`∑ t ∈ s, (f i (X t) - Y t) ^ 2` over the class. Its excess risk is the squared distance
`‖f (k ω) - f⋆‖²_{2, ν} = ∫ x, (f (k ω) x - f⋆ x) ^ 2 ∂ν` to the regression function, and with
probability at least `1 - δ`,
`‖f (k ω) - f⋆‖²_{2, ν} ≤ 3 ‖f i - f⋆‖²_{2, ν} + 20 B ^ 2 log (2 |ι| / δ) / |s|` for every `i`,
that is, at most `3 ε_approx + 20 B ^ 2 log (2 |ι| / δ) / |s|` with the approximation error
`ε_approx = min_i ‖f i - f⋆‖²_{2, ν}` of the class [AJKS, Lemma A.11]. This is the fast rate
`1 / |s|` of least squares, against the rate `1 / √|s|` of a uniform deviation bound.

The excess loss `z i t = (f i (X t) - Y t) ^ 2 - (f⋆ (X t) - Y t) ^ 2` of the function `f i` on
the sample `t` has mean `u i = ‖f i - f⋆‖²_{2, ν}`, because the residual `Y t - f⋆ (X t)` is
orthogonal to the functions of `X t`, and second moment at most `4 B ^ 2 u i`: its variance is
small where its mean is. Bernstein's inequality
(`ProbabilityTheory.iIndepFun.measureReal_sqrt_add_le_abs_sum_le_of_abs_le`) therefore bounds the
deviation of `∑ t ∈ s, z i t` from `|s| u i` by `√(8 B ^ 2 u i |s| L) + 2 B ^ 2 L / 3`, with
`L = log (2 |ι| / δ)`, for all `i` at once by a union bound. The fit has the smallest empirical
excess loss, and solving the resulting inequality for its excess risk gives the bound.

The statement requires no boundedness of `f⋆` beyond the one it inherits from `Y t`, and covers
every least-squares fit, measurable or not. The sample is indexed by a `Finset` of any index
type: the `n` i.i.d. tuples of `Measure.pi` are the case of `Finset.univ` in `Fin n`.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_exists_three_mul_integral_sq_sub_add_lt_le`:
  [AJKS, Lemma A.11] the excess risk of a least-squares fit over a finite class exceeds
  `3 ‖f i - f⋆‖²_{2, ν} + 20 B ^ 2 log (2 |ι| / δ) / |s|` for some `i` with probability at most
  `δ`.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, working draft of 27 June 2026, Lemma A.11.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {μ : Measure Ω}
  {ν : Measure 𝓧} {X : Ω → 𝓧} {Y : Ω → ℝ} {g fstar : 𝓧 → ℝ} {B : ℝ}

/-! ### Pointwise bounds -/

/-- For `a, b, y ∈ [0, B]`, the difference of squares `(a - y) ^ 2 - (b - y) ^ 2` lies in
`[-B ^ 2, B ^ 2]`. -/
private lemma sq_sub_sub_sq_sub_mem_Icc {a b y : ℝ} (ha : a ∈ Set.Icc 0 B) (hb : b ∈ Set.Icc 0 B)
    (hy : y ∈ Set.Icc 0 B) : (a - y) ^ 2 - (b - y) ^ 2 ∈ Set.Icc (-B ^ 2) (B ^ 2) := by
  have h1 := sq_sub_mem_Icc_of_mem_Icc ha hy
  have h2 := sq_sub_mem_Icc_of_mem_Icc hb hy
  rw [sub_zero] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- For `a, b, y ∈ [0, B]`, the product `(a - b) * (y - b)` lies in `[-B ^ 2, B ^ 2]`. -/
private lemma mul_sub_mem_Icc {a b y : ℝ} (ha : a ∈ Set.Icc 0 B) (hb : b ∈ Set.Icc 0 B)
    (hy : y ∈ Set.Icc 0 B) : (a - b) * (y - b) ∈ Set.Icc (-B ^ 2) (B ^ 2) := by
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hy.1, hy.2]

/-- For `a, b, y ∈ [0, B]`, the square of `(a - y) ^ 2 - (b - y) ^ 2` is at most
`4 B ^ 2 (a - b) ^ 2`. -/
private lemma sq_sub_sub_sq_sub_sq_le {a b y : ℝ} (ha : a ∈ Set.Icc 0 B) (hb : b ∈ Set.Icc 0 B)
    (hy : y ∈ Set.Icc 0 B) : ((a - y) ^ 2 - (b - y) ^ 2) ^ 2 ≤ 4 * B ^ 2 * (a - b) ^ 2 := by
  -- `((a - y) ^ 2 - (b - y) ^ 2) ^ 2 = (a - b) ^ 2 (a + b - 2 y) ^ 2`, and `|a + b - 2 y| ≤ 2 B`.
  have h : (a + b - 2 * y) ^ 2 ≤ (2 * B) ^ 2 :=
    sq_le_sq' (by linarith [ha.1, hb.1, hy.2]) (by linarith [ha.2, hb.2, hy.1])
  calc ((a - y) ^ 2 - (b - y) ^ 2) ^ 2 = (a - b) ^ 2 * (a + b - 2 * y) ^ 2 := by ring
    _ ≤ (a - b) ^ 2 * (2 * B) ^ 2 := by gcongr
    _ = 4 * B ^ 2 * (a - b) ^ 2 := by ring

/-- If `Z i` and `Z k` deviate from `n u i` and `n u k` by less than
`√(8 B ^ 2 u n L) + 2 B ^ 2 L / 3`, at `u = u i` and `u = u k` respectively, with `n > 0`,
`L ≥ 0` and `u i, u k ≥ 0`, and `Z k ≤ Z i`, then `u k ≤ 3 u i + 20 B ^ 2 L / n`. -/
private lemma le_three_mul_add_of_sub_lt_sqrt_add {ui uk Zi Zk n L : ℝ} (hui : 0 ≤ ui)
    (huk : 0 ≤ uk) (hn : 0 < n) (hL : 0 ≤ L)
    (hi : Zi - n * ui < √(2 * (4 * B ^ 2 * ui * n) * L) + 2 * B ^ 2 * L / 3)
    (hk : -(√(2 * (4 * B ^ 2 * uk * n) * L) + 2 * B ^ 2 * L / 3) < Zk - n * uk)
    (hZ : Zk ≤ Zi) : uk ≤ 3 * ui + 20 * B ^ 2 * L / n := by
  -- `√(8 B ^ 2 L * n v) ≤ (8 B ^ 2 L + n v) / 2`
  have hamgm (v : ℝ) (hv : 0 ≤ v) :
      √(2 * (4 * B ^ 2 * v * n) * L) ≤ (8 * B ^ 2 * L + n * v) / 2 := by
    rw [show 2 * (4 * B ^ 2 * v * n) * L = 8 * B ^ 2 * L * (n * v) by ring]
    exact sqrt_mul_le_half_add (by positivity) (by positivity)
  rw [← sub_le_iff_le_add', le_div_iff₀ hn]
  linarith [hamgm ui hui, hamgm uk huk, mul_nonneg (sq_nonneg B) hL]

/-! ### One sample -/

/-- A regression function of a response with values in `[0, B]` takes values in `[0, B]` along
the covariate, almost surely. -/
private lemma ae_mem_Icc_comp_of_condExp_ae_eq [IsFiniteMeasure μ] (hX : Measurable X)
    (hY : AEMeasurable Y μ) (hYB : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc 0 B)
    (hreg : μ[Y | m𝓧.comap X] =ᵐ[μ] fstar ∘ X) : ∀ᵐ ω ∂μ, fstar (X ω) ∈ Set.Icc 0 B := by
  filter_upwards [(convex_Icc 0 B).condExp_mem hX.comap_le (Integrable.of_mem_Icc 0 B hY hYB)
    isClosed_Icc hYB, hreg] with ω h h'
  rwa [h'] at h

/-- The squared distance to the regression function, written along the covariate. -/
private lemma integral_sq_sub_eq (hX : Measurable X) (hν : μ.map X = ν) (hg : Measurable g)
    (hfstar : Measurable fstar) :
    ∫ x, (g x - fstar x) ^ 2 ∂ν = ∫ ω, (g (X ω) - fstar (X ω)) ^ 2 ∂μ := by
  rw [← hν, integral_map hX.aemeasurable (by fun_prop)]

/-- The squared difference of two functions with values in `[0, B]` along the covariate lies in
`[0, B ^ 2]`, almost surely. -/
private lemma ae_sq_sub_mem_Icc (hgB : ∀ x, g x ∈ Set.Icc 0 B)
    (hc : ∀ᵐ ω ∂μ, fstar (X ω) ∈ Set.Icc 0 B) :
    ∀ᵐ ω ∂μ, (g (X ω) - fstar (X ω)) ^ 2 ∈ Set.Icc 0 (B ^ 2) := by
  filter_upwards [hc] with ω hω
  simpa using sq_sub_mem_Icc_of_mem_Icc (hgB (X ω)) hω

/-- The squared distance between two functions with values in `[0, B]` along the covariate is at
most `B ^ 2`. -/
private lemma integral_sq_sub_le [IsProbabilityMeasure μ] (hX : Measurable X) (hν : μ.map X = ν)
    (hg : Measurable g) (hgB : ∀ x, g x ∈ Set.Icc 0 B) (hfstar : Measurable fstar)
    (hc : ∀ᵐ ω ∂μ, fstar (X ω) ∈ Set.Icc 0 B) :
    ∫ x, (g x - fstar x) ^ 2 ∂ν ≤ B ^ 2 := by
  rw [integral_sq_sub_eq hX hν hg hfstar]
  exact (integral_mem_Icc_of_ae_mem_Icc (by fun_prop) (ae_sq_sub_mem_Icc hgB hc)).2

/-- The excess squared loss of `g` over the regression function has mean the squared distance
`∫ x, (g x - f⋆ x) ^ 2 ∂ν`: the residual `Y - f⋆ X` is orthogonal to the functions of `X`. -/
private lemma integral_sq_sub_sub_sq_sub [IsFiniteMeasure μ] (hX : Measurable X)
    (hν : μ.map X = ν) (hY : AEMeasurable Y μ) (hYB : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc 0 B)
    (hfstar : Measurable fstar) (hreg : μ[Y | m𝓧.comap X] =ᵐ[μ] fstar ∘ X) (hg : Measurable g)
    (hgB : ∀ x, g x ∈ Set.Icc 0 B) :
    ∫ ω, ((g (X ω) - Y ω) ^ 2 - (fstar (X ω) - Y ω) ^ 2) ∂μ = ∫ x, (g x - fstar x) ^ 2 ∂ν := by
  have hm : m𝓧.comap X ≤ mΩ := hX.comap_le
  have hc := ae_mem_Icc_comp_of_condExp_ae_eq hX hY hYB hreg
  have hYi : Integrable Y μ := .of_mem_Icc 0 B hY hYB
  have hci : Integrable (fun ω ↦ fstar (X ω)) μ := .of_mem_Icc 0 B (by fun_prop) hc
  have hgc : Integrable (fun ω ↦ (g (X ω) - fstar (X ω)) ^ 2) μ :=
    .of_mem_Icc 0 (B ^ 2) (by fun_prop) (ae_sq_sub_mem_Icc hgB hc)
  have hprod : Integrable (fun ω ↦ (g (X ω) - fstar (X ω)) * (Y ω - fstar (X ω))) μ := by
    refine .of_mem_Icc (-B ^ 2) (B ^ 2) (by fun_prop) ?_
    filter_upwards [hc, hYB] with ω hω hYω
    exact mul_sub_mem_Icc (hgB (X ω)) hω hYω
  -- The residual has zero integral over every set of the σ-algebra of the covariate.
  have hres : ∫ ω, (g (X ω) - fstar (X ω)) * (Y ω - fstar (X ω)) ∂μ = 0 := by
    refine LMLExplore.integral_mul_eq_zero_of_forall_setIntegral_eq_zero hm (hYi.sub hci)
      (fun A hA ↦ ?_) ((hg.sub hfstar).comp (comap_measurable X)).aestronglyMeasurable hprod
    rw [integral_sub hYi.integrableOn hci.integrableOn, ← setIntegral_condExp hm hYi hA,
      setIntegral_congr_ae (hm A hA) (hreg.mono fun ω h _ ↦ h), sub_eq_zero, Function.comp_def]
  calc ∫ ω, ((g (X ω) - Y ω) ^ 2 - (fstar (X ω) - Y ω) ^ 2) ∂μ
      = ∫ ω, ((g (X ω) - fstar (X ω)) ^ 2
          - 2 * ((g (X ω) - fstar (X ω)) * (Y ω - fstar (X ω)))) ∂μ :=
        integral_congr_ae (.of_forall fun ω ↦ by ring)
    _ = ∫ x, (g x - fstar x) ^ 2 ∂ν := by
        rw [integral_sub hgc (hprod.const_mul 2), integral_const_mul, hres, mul_zero, sub_zero,
          integral_sq_sub_eq hX hν hg hfstar]

/-- The excess squared loss of `g` over the regression function has second moment at most
`4 B ^ 2` times its mean `∫ x, (g x - f⋆ x) ^ 2 ∂ν`. -/
private lemma integral_sq_sub_sub_sq_sub_sq_le [IsFiniteMeasure μ] (hX : Measurable X)
    (hν : μ.map X = ν) (hY : AEMeasurable Y μ) (hYB : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc 0 B)
    (hfstar : Measurable fstar) (hc : ∀ᵐ ω ∂μ, fstar (X ω) ∈ Set.Icc 0 B) (hg : Measurable g)
    (hgB : ∀ x, g x ∈ Set.Icc 0 B) :
    ∫ ω, ((g (X ω) - Y ω) ^ 2 - (fstar (X ω) - Y ω) ^ 2) ^ 2 ∂μ ≤
      4 * B ^ 2 * ∫ x, (g x - fstar x) ^ 2 ∂ν := by
  have h := ae_sq_sub_mem_Icc hgB hc
  rw [integral_sq_sub_eq hX hν hg hfstar, ← integral_const_mul]
  have hle : ∀ᵐ ω ∂μ, ((g (X ω) - Y ω) ^ 2 - (fstar (X ω) - Y ω) ^ 2) ^ 2 ≤
      4 * B ^ 2 * (g (X ω) - fstar (X ω)) ^ 2 := by
    filter_upwards [hc, hYB] with ω hω hYω
    exact sq_sub_sub_sq_sub_sq_le (hgB (X ω)) hω hYω
  refine integral_mono_ae ?_ ((Integrable.of_mem_Icc 0 (B ^ 2) (by fun_prop) h).const_mul _) hle
  refine .of_mem_Icc 0 (4 * B ^ 2 * B ^ 2) (by fun_prop) ?_
  filter_upwards [hle, h] with ω h1 h2
  exact ⟨sq_nonneg _, h1.trans (mul_le_mul_of_nonneg_left h2.2 (by positivity))⟩

/-- **Bernstein's inequality for the excess losses** of a function `g` with values in `[0, B]`,
for `B ≠ 0`, over independent samples: the sum of the excess losses
`(g (X t) - Y t) ^ 2 - (f⋆ (X t) - Y t) ^ 2`, `t ∈ s`, deviates from `|s| u`, with
`u = ∫ x, (g x - f⋆ x) ^ 2 ∂ν` their mean, by at least `√(8 B ^ 2 u |s| L) + 2 B ^ 2 L / 3` with
probability at most `2 exp (-L)`. -/
private lemma measureReal_sqrt_add_le_abs_sum_sq_sub_sub_sq_sub_le {τ : Type*} {X : τ → Ω → 𝓧}
    {Y : τ → Ω → ℝ} {s : Finset τ} (h_indep : iIndepFun (fun t ω ↦ (X t ω, Y t ω)) μ)
    (hX : ∀ t ∈ s, Measurable (X t)) (hν : ∀ t ∈ s, μ.map (X t) = ν)
    (hY : ∀ t ∈ s, AEMeasurable (Y t) μ) (hYB : ∀ t ∈ s, ∀ᵐ ω ∂μ, Y t ω ∈ Set.Icc 0 B)
    (hfstar : Measurable fstar) (hreg : ∀ t ∈ s, μ[Y t | m𝓧.comap (X t)] =ᵐ[μ] fstar ∘ X t)
    (hg : Measurable g) (hgB : ∀ x, g x ∈ Set.Icc 0 B) (hB : 0 < B ^ 2) (L : ℝ) :
    μ.real {ω | √(2 * (4 * B ^ 2 * (∫ x, (g x - fstar x) ^ 2 ∂ν) * #s) * L) + 2 * B ^ 2 * L / 3 ≤
      |∑ t ∈ s, ((g (X t ω) - Y t ω) ^ 2 - (fstar (X t ω) - Y t ω) ^ 2 -
        ∫ x, (g x - fstar x) ^ 2 ∂ν)|} ≤ 2 * exp (-L) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set u := ∫ x, (g x - fstar x) ^ 2 ∂ν
  set z : τ → Ω → ℝ := fun t ω ↦ (g (X t ω) - Y t ω) ^ 2 - (fstar (X t ω) - Y t ω) ^ 2 with hz
  have hc (t) (ht : t ∈ s) := ae_mem_Icc_comp_of_condExp_ae_eq (hX t ht) (hY t ht) (hYB t ht)
    (hreg t ht)
  have hmean (t : τ) (ht : t ∈ s) : ∫ ω, z t ω ∂μ = u :=
    integral_sq_sub_sub_sq_sub (hX t ht) (hν t ht) (hY t ht) (hYB t ht) hfstar (hreg t ht) hg hgB
  have hzm (t : τ) (ht : t ∈ s) : AEMeasurable (z t) μ := by
    have := hX t ht; have := hY t ht; fun_prop
  have hzB (t : τ) (ht : t ∈ s) : ∀ᵐ ω ∂μ, z t ω ∈ Set.Icc (-B ^ 2) (B ^ 2) := by
    filter_upwards [hc t ht, hYB t ht] with ω hω hYω
    exact sq_sub_sub_sq_sub_mem_Icc (hgB (X t ω)) hω hYω
  -- The centred excess losses `z t - u` have mean zero, lie in `[-2 B ^ 2, B ^ 2]` and have
  -- second moments at most `4 B ^ 2 u`.
  refine (h_indep.comp (fun _ p ↦ (g p.1 - p.2) ^ 2 - (fstar p.1 - p.2) ^ 2 - u)
    (fun _ ↦ by fun_prop)).measureReal_sqrt_add_le_abs_sum_le_of_abs_le (b := 2 * B ^ 2)
    (fun t ht ↦ (hzm t ht).sub_const _) (fun t ht ↦ ?_) (by positivity) (fun t ht ↦ ?_) ?_
  · simp only [Function.comp_apply]
    rw [integral_sub (.of_mem_Icc _ _ (hzm t ht) (hzB t ht)) (integrable_const _), hmean t ht]
    simp
  · have huB := integral_sq_sub_le (hX t ht) (hν t ht) hg hgB hfstar (hc t ht)
    have hu0 : 0 ≤ u := integral_nonneg fun _ ↦ sq_nonneg _
    filter_upwards [hzB t ht] with ω hω
    simp only [hz, Set.mem_Icc] at hω
    simp only [Function.comp_apply, abs_le]
    constructor <;> linarith [hω.1, hω.2]
  · refine (sum_le_card_nsmul s _ (4 * B ^ 2 * u) fun t ht ↦ ?_).trans_eq
      (by rw [nsmul_eq_mul]; ring)
    -- The second moment of `z t - u` is the variance of `z t`, at most its second moment.
    have hvar := variance_le_expectation_sq (hzm t ht).aestronglyMeasurable
    rw [variance_eq_integral (hzm t ht), hmean t ht] at hvar
    refine hvar.trans ?_
    simpa [hz] using integral_sq_sub_sub_sq_sub_sq_le (hX t ht) (hν t ht) (hY t ht) (hYB t ht)
      hfstar (hc t ht) hg hgB

/-! ### Least squares over a finite class -/

namespace ProbabilityTheory.iIndepFun

variable {ι τ : Type*} [Fintype ι] {f : ι → 𝓧 → ℝ} {X : τ → Ω → 𝓧} {Y : τ → Ω → ℝ}
  {s : Finset τ} {k : Ω → ι} {δ : ℝ}

/-- **Least squares over a finite class** [AJKS, Lemma A.11]. Let `(X t, Y t)`, `t ∈ s`, be
independent pairs, with `X t` measurable of law `ν` and `Y t ∈ [0, B]` almost surely, whose
conditional expectations `E[Y t | X t]` are `f⋆ (X t)` for a measurable `f⋆`. Let `f i`, for `i` in
a finite type `ι`, be measurable functions with values in `[0, B]`, and `f (k ω)` minimize the
empirical squared loss `∑ t ∈ s, (f i (X t ω) - Y t ω) ^ 2` over `i`. Then for `s` nonempty and
`δ > 0`, the event that some `i` has
`3 ∫ x, (f i x - f⋆ x) ^ 2 ∂ν + 20 B ^ 2 log (2 |ι| / δ) / |s| < ∫ x, (f (k ω) x - f⋆ x) ^ 2 ∂ν`
has probability at most `δ`. -/
theorem measureReal_exists_three_mul_integral_sq_sub_add_lt_le
    (h_indep : iIndepFun (fun t ω ↦ (X t ω, Y t ω)) μ) (hX : ∀ t ∈ s, Measurable (X t))
    (hν : ∀ t ∈ s, μ.map (X t) = ν) (hY : ∀ t ∈ s, AEMeasurable (Y t) μ)
    (hYB : ∀ t ∈ s, ∀ᵐ ω ∂μ, Y t ω ∈ Set.Icc 0 B) (hfstar : Measurable fstar)
    (hreg : ∀ t ∈ s, μ[Y t | m𝓧.comap (X t)] =ᵐ[μ] fstar ∘ X t) (hf : ∀ i, Measurable (f i))
    (hfB : ∀ i x, f i x ∈ Set.Icc 0 B)
    (hk : ∀ ω i, ∑ t ∈ s, (f (k ω) (X t ω) - Y t ω) ^ 2 ≤ ∑ t ∈ s, (f i (X t ω) - Y t ω) ^ 2)
    (hs : s.Nonempty) (hδ : 0 < δ) :
    μ.real {ω | ∃ i, 3 * ∫ x, (f i x - fstar x) ^ 2 ∂ν +
      20 * B ^ 2 * log (2 * Fintype.card ι / δ) / #s < ∫ x, (f (k ω) x - fstar x) ^ 2 ∂ν} ≤ δ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hδ.le]
  obtain ⟨t₀, ht₀⟩ := hs
  have hc := ae_mem_Icc_comp_of_condExp_ae_eq (hX t₀ ht₀) (hY t₀ ht₀) (hYB t₀ ht₀) (hreg t₀ ht₀)
  set u : ι → ℝ := fun i ↦ ∫ x, (f i x - fstar x) ^ 2 ∂ν
  have hu0 (i : ι) : 0 ≤ u i := integral_nonneg fun _ ↦ sq_nonneg _
  have huB (i : ι) : u i ≤ B ^ 2 :=
    integral_sq_sub_le (hX t₀ ht₀) (hν t₀ ht₀) (hf i) (hfB i) hfstar hc
  set K : ℝ := (Fintype.card ι : ℝ)
  have hK : 1 ≤ K := Nat.one_le_cast.2 Fintype.card_pos
  set n : ℝ := (#s : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (card_pos.2 ⟨t₀, ht₀⟩)
  set L := log (2 * K / δ)
  have hL : 0 < L := log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  rcases (sq_nonneg B).lt_or_eq with hB | hB
  swap
  · -- For `B ^ 2 = 0`, every excess risk vanishes.
    have h0 (i : ι) : u i = 0 := le_antisymm (hB ▸ huB i) (hu0 i)
    have hempty : {ω | ∃ i, 3 * u i + 20 * B ^ 2 * L / n < u (k ω)} = ∅ := by
      simp [h0, ← hB]
    rw [hempty, measureReal_empty]
    exact hδ.le
  -- Step 1: Bernstein's inequality for the excess losses of each `f i`, at the level
  -- `2 exp (-L) = δ / K`.
  set z : ι → τ → Ω → ℝ := fun i t ω ↦ (f i (X t ω) - Y t ω) ^ 2 - (fstar (X t ω) - Y t ω) ^ 2
    with hz
  have hdev (i : ι) : μ.real {ω | √(2 * (4 * B ^ 2 * u i * n) * L) + 2 * B ^ 2 * L / 3 ≤
      |∑ t ∈ s, (z i t ω - u i)|} ≤ δ / K :=
    (measureReal_sqrt_add_le_abs_sum_sq_sub_sub_sq_sub_le h_indep hX hν hY hYB hfstar hreg
      (hf i) (hfB i) hB L).trans_eq (by rw [exp_neg, exp_log (by positivity)]; field_simp)
  -- Step 2: off the union of these events, the least-squares fit has excess risk at most
  -- `3 u i + 20 B ^ 2 L / n` for every `i`.
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (LMLExplore.measureReal_iUnion_le_of_le_div_card hδ.le hdev)
  obtain ⟨i, hi⟩ := hω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  by_contra! h
  have hdi := (abs_lt.1 (h i)).2
  have hdk := (abs_lt.1 (h (k ω))).1
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hdi hdk
  have herm : ∑ t ∈ s, z (k ω) t ω ≤ ∑ t ∈ s, z i t ω := by
    simp only [hz, sum_sub_distrib]
    linarith [hk ω i]
  exact (le_three_mul_add_of_sub_lt_sqrt_add (hu0 i) (hu0 _) hn hL.le hdi hdk herm).not_gt hi

end ProbabilityTheory.iIndepFun

end
