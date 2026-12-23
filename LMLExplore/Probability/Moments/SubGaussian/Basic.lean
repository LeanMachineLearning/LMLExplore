/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import LMLExplore.Probability.Moments.MGF.Bound
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.MeasureTheory.Measure.Weighted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sub-Gaussian variables: exponential moments and finitely supported laws

For a `c`-sub-Gaussian variable, `exp (t X - c t ^ 2 / 2)` is integrable with mean at most `1`.
A `c`-sub-Gaussian variable under a probability measure has second moment at most `c`, and a
finitely supported law is `c`-sub-Gaussian as soon as its moment generating function is at most
`exp (c t ^ 2 / 2)`. For `c > 0`, any given point of `ℝ` is charged by such a finitely supported
`c`-sub-Gaussian probability law.

On a standard Borel space with a finite measure, a variable `X` is conditionally `c`-sub-Gaussian
given a sub-σ-algebra `m`, in the sense of Mathlib's `HasCondSubgaussianMGF`, if `exp (t X)` is
integrable for every real `t` and `E[exp (q X) | m] ≤ exp (c q ^ 2 / 2)` almost everywhere for every
rational `q`. `LMLExplore.IsCondSubgaussian`, in
`LMLExplore.Probability.Moments.SubGaussian.Conditional`, is the notion for any measurable space.

## Main statements

* `ProbabilityTheory.HasSubgaussianMGF.integrable_of_sub_const`: if `X - a` is sub-Gaussian under
  a finite measure for a constant `a`, then `X` is integrable.
* `ProbabilityTheory.HasSubgaussianMGF.of_lintegral_le`: if the lower integral of `exp (t X)` is
  at most `exp (c t ^ 2 / 2)` for every `t`, then `X` is `c`-sub-Gaussian.
* `ProbabilityTheory.HasCondSubgaussianMGF.of_ae_trim_condExp_le`: on a standard Borel space with a
  finite measure, if `exp (t * X)` is integrable for every `t` and
  `E[exp (q * X) | m] ≤ exp (c * q ^ 2 / 2)` almost everywhere for every rational `q`, then `X` is
  conditionally `c`-sub-Gaussian given `m`.
* `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sub_le_one`: for a `c`-sub-Gaussian
  variable, `exp (t X - c t ^ 2 / 2)` has mean at most `1`.
* `ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_sub_le_one`: the same for the lower
  integral.
* `ProbabilityTheory.HasSubgaussianMGF.integral_sq_le`: a `c`-sub-Gaussian variable under a
  probability measure has second moment at most `c`.
* `ProbabilityTheory.hasSubgaussianMGF_sum_smul_dirac`: a finitely supported law whose moment
  generating function is at most `exp (c t ^ 2 / 2)` is `c`-sub-Gaussian.
* `ProbabilityTheory.exists_hasSubgaussianMGF_measure_singleton_pos`: every point of `ℝ` is charged
  by a finitely supported `c`-sub-Gaussian probability law, for `c > 0`.

## References

* The criterion for conditional sub-Gaussianity is adapted from the formalization in the LMLPapers
  project (`LMLPapers/LeanMachineLearning/ForMathlib/Probability/Moments/SubGaussian.lean`).
* `hasSubgaussianMGF_sum_smul_dirac` and `exists_hasSubgaussianMGF_measure_singleton_pos` are
  adapted from the Lean proof in `EValuesResearch/Results/SubGaussianCompleteClass.lean` and
  `EValuesResearch/Results/SubGaussianCompleteClassAux.lean` (commit `dd4072f`) of the paper
  project `RemyDegenne/evalues_research`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- If `X - a` is `c`-sub-Gaussian under a finite measure `μ` for a constant `a`, then `X` is
`μ`-integrable. -/
theorem HasSubgaussianMGF.integrable_of_sub_const [IsFiniteMeasure μ] {a : ℝ}
    (h : HasSubgaussianMGF (fun ω ↦ X ω - a) c μ) : Integrable X μ :=
  (h.integrable.add (integrable_const a)).congr
    (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, sub_add_cancel])

/-- If the lower integral of `exp (t X)` is at most `exp (c t ^ 2 / 2)` for every `t`, then `X`
is `c`-sub-Gaussian. -/
theorem HasSubgaussianMGF.of_lintegral_le (hX : AEMeasurable X μ)
    (h : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (c * t ^ 2 / 2))) :
    HasSubgaussianMGF X c μ :=
  LMLExplore.hasMGFBound_iff_hasSubgaussianMGF.1 (LMLExplore.HasMGFBound.of_lintegral_le hX
    fun t _ ↦ h t)

/-- **Conditional sub-Gaussianity from a conditional expectation bound.** If `exp (t * X)` is
integrable for every `t` and, for every rational `q`, `E[exp (q * X) | m] ≤ exp (c * q ^ 2 / 2)`
almost everywhere on `m`, then `X` is conditionally `c`-sub-Gaussian given `m`, on a standard Borel
space with a finite measure. This is the converse of `HasCondSubgaussianMGF.ae_trim_condExp_le`. -/
theorem HasCondSubgaussianMGF.of_ae_trim_condExp_le [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    {hm : m ≤ mΩ} (h_int : ∀ t, Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (h_le : ∀ q : ℚ, μ[fun ω ↦ Real.exp (q * X ω) | m]
      ≤ᵐ[μ.trim hm] fun _ ↦ Real.exp (c * (q : ℝ) ^ 2 / 2)) :
    HasCondSubgaussianMGF m hm X c μ := by
  refine Kernel.HasSubgaussianMGF.of_rat (fun t ↦ ?_) (fun q ↦ ?_)
  · rw [condExpKernel_comp_trim]
    exact h_int t
  filter_upwards [condExp_ae_eq_trim_integral_condExpKernel hm (h_int q), h_le q]
    with ω h_kernel h_bound
  rw [mgf, ← h_kernel]
  exact h_bound

/-- For a `c`-sub-Gaussian variable `X`, `exp (t X - c t ^ 2 / 2)` is integrable for every `t`;
the unconditional version of `HasCondSubgaussianMGF.integrable_exp_mul_sub`. -/
theorem HasSubgaussianMGF.integrable_exp_mul_sub (h : HasSubgaussianMGF X c μ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω - c * t ^ 2 / 2)) μ :=
  (LMLExplore.hasMGFBound_iff_hasSubgaussianMGF.2 h).integrable_exp_mul_sub (Set.mem_univ t)

/-- For a `c`-sub-Gaussian variable `X`, `exp (t X - c t ^ 2 / 2)` has mean at most `1` for every
`t`; the unconditional version of `HasCondSubgaussianMGF.ae_condExp_exp_sub_le_one`. -/
theorem HasSubgaussianMGF.integral_exp_mul_sub_le_one (h : HasSubgaussianMGF X c μ) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω - c * t ^ 2 / 2) ∂μ ≤ 1 :=
  (LMLExplore.hasMGFBound_iff_hasSubgaussianMGF.2 h).integral_exp_mul_sub_le_one (Set.mem_univ t)

/-- For a `c`-sub-Gaussian variable `X`, `exp (t X - c t ^ 2 / 2)` has lower integral at most `1`
for every `t`. -/
theorem HasSubgaussianMGF.lintegral_exp_mul_sub_le_one (h : HasSubgaussianMGF X c μ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω - c * t ^ 2 / 2)) ∂μ ≤ 1 :=
  (LMLExplore.hasMGFBound_iff_lintegral_exp_mul_sub_le_one h.aemeasurable).1
    (LMLExplore.hasMGFBound_iff_hasSubgaussianMGF.2 h) t (Set.mem_univ t)

/-- A `c`-sub-Gaussian variable under a probability measure has second moment at most `c`. -/
theorem HasSubgaussianMGF.integral_sq_le [IsProbabilityMeasure μ] (h : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ c :=
  (LMLExplore.hasMGFBound_iff_hasSubgaussianMGF.2 h).integral_sq_le univ_mem fun ε hε ↦
    .of_forall fun t ↦ by nlinarith [sq_nonneg t]

/-- A finitely supported law `∑ k, w k • δ_{y k}` on `ℝ`, with nonnegative weights, whose moment
generating function is at most `exp (c t ^ 2 / 2)` at every `t` is `c`-sub-Gaussian. -/
theorem hasSubgaussianMGF_sum_smul_dirac {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ k, 0 ≤ w k)
    (y : α → ℝ) (h : ∀ t, ∑ k, w k * Real.exp (t * y k) ≤ Real.exp (c * t ^ 2 / 2)) :
    HasSubgaussianMGF id c (∑ k, ENNReal.ofReal (w k) • Measure.dirac (y k)) where
  integrable_exp_mul t := LMLExplore.integrable_sum_smul_dirac
    (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (t * id x)).stronglyMeasurable w y
  mgf_le t := by
    rw [mgf, LMLExplore.integral_sum_smul_dirac hw
      (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (t * id x)).stronglyMeasurable]
    simpa using h t

/-- For `c > 0`, every point `y` of `ℝ` is charged by a finitely supported `c`-sub-Gaussian
probability law: the law of `y / n` times a sum of `n ≥ y ^ 2 / c` independent uniform signs. -/
theorem exists_hasSubgaussianMGF_measure_singleton_pos (hc : 0 < c) (y : ℝ) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasSubgaussianMGF id c μ ∧
      (∃ s : Finset ℝ, μ (↑s)ᶜ = 0) ∧ 0 < μ {y} := by
  have hc' : (0 : ℝ) < c := hc
  set n : ℕ := ⌈y ^ 2 / c⌉₊ + 1 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hny : y ^ 2 / n ≤ c := by
    rw [div_le_iff₀ hn0, mul_comm, ← div_le_iff₀ hc', hn]
    push_cast
    linarith [Nat.le_ceil (y ^ 2 / c)]
  set a : ℝ := y / n with ha
  set x : (Fin n → Bool) → ℝ := fun σ ↦ a * ∑ i, if σ i then (1 : ℝ) else -1 with hx
  have hw : ∀ σ : Fin n → Bool, 0 ≤ (2 ^ n : ℝ)⁻¹ := fun _ ↦ by positivity
  refine ⟨∑ σ, ENNReal.ofReal (2 ^ n : ℝ)⁻¹ • Measure.dirac (x σ),
    LMLExplore.isProbabilityMeasure_sum_smul_dirac hw ?_ x, hasSubgaussianMGF_sum_smul_dirac hw x
      fun t ↦ ?_, ⟨Finset.univ.image x, LMLExplore.sum_smul_dirac_compl_eq_zero fun σ ↦
        Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩, ?_⟩
  · simp [Finset.card_univ]
  · simp_rw [hx, ← mul_assoc]
    rw [Real.sum_inv_two_pow_mul_exp_mul_sum_sign]
    calc Real.cosh (t * a) ^ n ≤ Real.exp ((t * a) ^ 2 / 2) ^ n := by
          gcongr
          exact Real.cosh_le_exp_half_sq _
      _ = Real.exp (n * ((t * a) ^ 2 / 2)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (c * t ^ 2 / 2) := by
          gcongr
          have h1 : (n : ℝ) * ((t * a) ^ 2 / 2) = t ^ 2 / 2 * (y ^ 2 / n) := by
            rw [ha]; field_simp
          rw [h1]
          nlinarith [sq_nonneg t]
  · have hy : x (fun _ ↦ true) = y := by simp [hx, ha]
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (2 ^ n : ℝ)⁻¹ * Measure.dirac (x fun _ ↦ true) {y} := by
          simp [hy]
      _ ≤ ∑ σ, ENNReal.ofReal (2 ^ n : ℝ)⁻¹ * Measure.dirac (x σ) {y} :=
          Finset.single_le_sum (f := fun σ ↦ ENNReal.ofReal (2 ^ n : ℝ)⁻¹ *
            Measure.dirac (x σ) {y}) (fun _ _ ↦ bot_le) (Finset.mem_univ _)
      _ = _ := by simp

end ProbabilityTheory
