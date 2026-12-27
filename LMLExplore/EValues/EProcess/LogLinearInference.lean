/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.Null.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.Probability.Independence.BoundedVectors
import Statlib.ForMathlib.Probability.ProductMeasure

/-!
# Universal inference for log-linear densities

Let the laws of a null have the densities `x ↦ exp (⟪w, ζ x⟫ - a x)` with respect to a measure `Q`,
for the parameters `w` in a set `K` of a real inner product space. Examples are the Gaussian laws
with the identity covariance and a mean on the unit sphere, with respect to the standard Gaussian
law, and the laws `P` with `KL(Q, P) = κ` on a finite alphabet (`InformationTheory.klSphereLaw`).
The likelihood of `w` for `n` observations is `exp (⟪w, S⟫ - ∑ a (x i))`, where `S = ∑ ζ (x i)`.
Universal inference [WRB20] against the simple alternative `Q` is the inverse of the largest
likelihood on `K`. It is an e-process for the i.i.d. null, for every set `K`.

Its product with the likelihood of a parameter `w₀` is the infimum over `w ∈ K` of
`exp (-⟪w - w₀, S⟫)`. When the excess `sup_{w ∈ K} ⟪u, w - w₀⟫` over `w₀` in the unit direction `u`
is of the order of `‖u - v‖ ^ 2` for some `v`, this product is `exp (-‖S‖ * D)`, with `D` of the
order of the square of the distance between `v` and the direction of `S`. For the null of the laws
at a fixed relative entropy, `v` is the direction of the law with the parameter `w₀`, and the two
bounds on the excess are `InformationTheory.IsCenteredCoord.exists_mul_sq_norm_sub_le_inner` and
`InformationTheory.IsCenteredCoord.exists_inner_le_mul_sq_norm_sub`. Bounds of this form are used in
[EVR26, e-values atlas] for the price of the validity at every stopping time for such nulls.

## Main definitions

* `ProbabilityTheory.logLinearDensity a ζ w`: the density `x ↦ exp (⟪w, ζ x⟫ - a x)`.
* `ProbabilityTheory.logLinearInference a ζ K n`: universal inference for the parameters in `K` and
  the first `n` observations.

## Main statements

* `ProbabilityTheory.isEProcess_logLinearInference`: universal inference is an e-process for the
  i.i.d. null of the laws with the parameters in `K`.
* `ProbabilityTheory.logLinearInference_mul_prod_eq`: the product of universal inference and of the
  likelihood of a parameter.
* `ProbabilityTheory.le_logLinearInference_mul_prod`,
  `ProbabilityTheory.logLinearInference_mul_prod_le`: the lower and the upper bound on this product,
  for an excess of the order of `‖u - v‖ ^ 2`.
* `ProbabilityTheory.logLinearInference_mul_prod_le_of_inner_eq_zero`: the upper bound with the
  component of `S` in a direction orthogonal to `v`.
* `ProbabilityTheory.lintegral_logLinearInference_mul_prod_le`: when the observations have the law
  `Q`, the mean of the product is at most a constant times `n ^ (-1/4) * (log n) ^ (3/4)`.

## Implementation notes

The parameters form a set and not a parametrized family, so that the same definition applies to the
image of a curve or of a sphere, to the two ends of an arc and to a finite set, with no
measurability of a parametrization.

When `Q` and the measure `P` of density `logLinearDensity a ζ w₀` are probability measures, the mean
in `ProbabilityTheory.lintegral_logLinearInference_mul_prod_le` is that of universal inference for
independent observations of law `P`. The theorem is stated for `Q` and needs neither the
measurability of `a` nor that `P` has mass `1`.

This file is adapted from `EValuesResearch/Results/Atlas/CurveInference.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the parameters are on a curve in the
complex plane.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
* [WRB20] L. Wasserman, A. Ramdas and S. Balakrishnan, *Universal inference*, PNAS 117 (2020),
  arXiv:1912.11436.
-/

public section

open MeasureTheory Filtration Finset Real Set
open NormedSpace (normalize)
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {𝓧 E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : 𝓧 → ℝ} {ζ : 𝓧 → E}
  {K L : Set E} {e v w w₀ : E} {c : ℝ}

/-! ### Densities -/

/-- The **log-linear density** `x ↦ exp (⟪w, ζ x⟫ - a x)`, with the parameter `w` in an inner
product space, the statistic `ζ` and the function `a`, which does not depend on `w`. -/
noncomputable def logLinearDensity (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (⟪w, ζ x⟫ - a x))

/-- The value of the log-linear density at `x`. -/
lemma logLinearDensity_apply (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) :
    logLinearDensity a ζ w x = ENNReal.ofReal (exp (⟪w, ζ x⟫ - a x)) := (rfl)

/-- A log-linear density does not vanish. -/
@[simp]
lemma logLinearDensity_ne_zero (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) :
    logLinearDensity a ζ w x ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos _)).ne'

/-- A log-linear density is finite. -/
@[simp]
lemma logLinearDensity_ne_top (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (x : 𝓧) :
    logLinearDensity a ζ w x ≠ ∞ := ENNReal.ofReal_ne_top

/-- **The likelihood of a parameter** `w` depends on the observations through the sums of `ζ` and of
`a` only. -/
lemma prod_logLinearDensity {ι : Type*} (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (w : E) (s : Finset ι)
    (x : ι → 𝓧) : ∏ i ∈ s, logLinearDensity a ζ w (x i) =
      ENNReal.ofReal (exp (⟪w, ∑ i ∈ s, ζ (x i)⟫ - ∑ i ∈ s, a (x i))) := by
  simp only [logLinearDensity_apply]
  rw [← ENNReal.ofReal_exp_sum, sum_sub_distrib, inner_sum]

/-! ### Universal inference -/

/-- **Universal inference** for the log-linear densities with the parameters `w ∈ K`: the infimum
over `w ∈ K` of the inverse of the likelihood `∏ l < n, exp (⟪w, ζ (ω l)⟫ - a (ω l))` of the first
`n` observations. -/
noncomputable def logLinearInference (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (K : Set E) (n : ℕ) (ω : ℕ → 𝓧) :
    ℝ≥0∞ :=
  ⨅ w ∈ K, (∏ l ∈ range n, logLinearDensity a ζ w (ω l))⁻¹

/-- The definition of universal inference, as an infimum over `K`. -/
lemma logLinearInference_def (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (K : Set E) (n : ℕ) (ω : ℕ → 𝓧) :
    logLinearInference a ζ K n ω = ⨅ w ∈ K, (∏ l ∈ range n, logLinearDensity a ζ w (ω l))⁻¹ :=
  (rfl)

/-- Universal inference depends on the observations through the sums of `ζ` and of `a` only. -/
lemma logLinearInference_eq_iInf_exp (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (K : Set E) (n : ℕ) (ω : ℕ → 𝓧) :
    logLinearInference a ζ K n ω = ⨅ w ∈ K, ENNReal.ofReal
      (exp (∑ l ∈ range n, a (ω l) - ⟪w, ∑ l ∈ range n, ζ (ω l)⟫)) := by
  simp only [logLinearInference_def, prod_logLinearDensity, ← ENNReal.ofReal_inv_of_pos (exp_pos _),
    ← exp_neg, neg_sub]

/-- With no observation, universal inference on a nonempty set of parameters is `1`. -/
@[simp]
lemma logLinearInference_zero (hK : K.Nonempty) (ω : ℕ → 𝓧) : logLinearInference a ζ K 0 ω = 1 := by
  simp [logLinearInference_def, biInf_const hK]

/-- Universal inference for one parameter is the inverse of its likelihood. -/
@[simp]
lemma logLinearInference_singleton (w : E) (n : ℕ) (ω : ℕ → 𝓧) :
    logLinearInference a ζ {w} n ω = (∏ l ∈ range n, logLinearDensity a ζ w (ω l))⁻¹ := by
  simp [logLinearInference_def]

/-- Universal inference is antitone in the set of the parameters. -/
@[gcongr]
lemma logLinearInference_anti (hKL : K ⊆ L) (n : ℕ) (ω : ℕ → 𝓧) :
    logLinearInference a ζ L n ω ≤ logLinearInference a ζ K n ω :=
  biInf_mono hKL

/-- **Universal inference at a maximum likelihood parameter.** Let `S` be the sum of `ζ` over the
first `n` observations. If `w ∈ K` maximizes `⟪·, S⟫` on `K`, then universal inference is the
inverse of the likelihood of `w`. -/
lemma logLinearInference_eq_of_isMaxOn {n : ℕ} {ω : ℕ → 𝓧} (hw : w ∈ K)
    (hmax : IsMaxOn (fun w ↦ ⟪w, ∑ l ∈ range n, ζ (ω l)⟫) K w) :
    logLinearInference a ζ K n ω = (∏ l ∈ range n, logLinearDensity a ζ w (ω l))⁻¹ := by
  refine le_antisymm (biInf_le _ hw) (le_iInf₂ fun w' hw' ↦ ENNReal.inv_le_inv.2 ?_)
  rw [prod_logLinearDensity, prod_logLinearDensity]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (sub_le_sub_right (hmax hw') _))

/-! ### Universal inference times a likelihood -/

/-- **Universal inference times a likelihood.** Let `S` be the sum of `ζ` over the first `n`
observations. The product of universal inference and of the likelihood of a parameter `w₀`, in `K`
or not, is the infimum over `w ∈ K` of `exp (-⟪w - w₀, S⟫)`. -/
lemma logLinearInference_mul_prod_eq (a : 𝓧 → ℝ) (ζ : 𝓧 → E) (K : Set E) (w₀ : E) (n : ℕ)
    (ω : ℕ → 𝓧) : logLinearInference a ζ K n ω * ∏ l ∈ range n, logLinearDensity a ζ w₀ (ω l) =
      ⨅ w ∈ K, ENNReal.ofReal (exp (-⟪w - w₀, ∑ l ∈ range n, ζ (ω l)⟫)) := by
  rw [logLinearInference_eq_iInf_exp, prod_logLinearDensity]
  simp_rw [ENNReal.iInf_mul_of_ne (ENNReal.ofReal_pos.2 (exp_pos _)).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, inner_sub_left]
  exact biInf_congr fun w _ ↦ by ring_nf

/-- The product of universal inference and of the likelihood of a parameter of `K` is at most
`1`. -/
lemma logLinearInference_mul_prod_le_one (hw₀ : w₀ ∈ K) (n : ℕ) (ω : ℕ → 𝓧) :
    logLinearInference a ζ K n ω * ∏ l ∈ range n, logLinearDensity a ζ w₀ (ω l) ≤ 1 := by
  rw [logLinearInference_mul_prod_eq]
  exact (biInf_le _ hw₀).trans_eq (by simp)

/-- **Lower bound on universal inference.** Let `v` and `w₀` be two vectors such that
`⟪u, w - w₀⟫ ≤ c * ‖u - v‖ ^ 2` for every unit vector `u` and every `w ∈ K`. Then the product of
universal inference and of the likelihood of `w₀` is at least
`exp (-(c * (‖S‖ * ‖normalize S - v‖ ^ 2)))`, where `S` is the sum of `ζ` over the first `n`
observations and `normalize S = S / ‖S‖`. -/
theorem le_logLinearInference_mul_prod
    (h : ∀ u : E, ‖u‖ = 1 → ∀ w ∈ K, ⟪u, w - w₀⟫ ≤ c * ‖u - v‖ ^ 2) (n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal (exp (-(c * (‖∑ l ∈ range n, ζ (ω l)‖ *
        ‖normalize (∑ l ∈ range n, ζ (ω l)) - v‖ ^ 2)))) ≤
      logLinearInference a ζ K n ω * ∏ l ∈ range n, logLinearDensity a ζ w₀ (ω l) := by
  rw [logLinearInference_mul_prod_eq]
  set S := ∑ l ∈ range n, ζ (ω l)
  refine le_iInf₂ fun w hw ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg ?_))
  rcases eq_or_ne S 0 with hS | hS
  · simp [hS]
  calc ⟪w - w₀, S⟫ = ‖S‖ * ⟪normalize S, w - w₀⟫ := by
        rw [← real_inner_smul_left, NormedSpace.norm_smul_normalize, real_inner_comm]
    _ ≤ ‖S‖ * (c * ‖normalize S - v‖ ^ 2) := by
        gcongr
        exact h _ (NormedSpace.norm_normalize hS) w hw
    _ = c * (‖S‖ * ‖normalize S - v‖ ^ 2) := by ring

/-- **Upper bound on universal inference.** Let `v` and `w₀` be two vectors such that, for every
unit vector `u`, some `w ∈ K` has `c * ‖u - v‖ ^ 2 ≤ ⟪u, w - w₀⟫`, with `K` nonempty. Then the
product of universal inference and of the likelihood of `w₀` is at most
`exp (-(c * (‖S‖ * ‖normalize S - v‖ ^ 2)))`, where `S` is the sum of `ζ` over the first `n`
observations and `normalize S = S / ‖S‖`. -/
theorem logLinearInference_mul_prod_le (hK : K.Nonempty)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ w ∈ K, c * ‖u - v‖ ^ 2 ≤ ⟪u, w - w₀⟫) (n : ℕ) (ω : ℕ → 𝓧) :
    logLinearInference a ζ K n ω * ∏ l ∈ range n, logLinearDensity a ζ w₀ (ω l) ≤
      ENNReal.ofReal (exp (-(c * (‖∑ l ∈ range n, ζ (ω l)‖ *
        ‖normalize (∑ l ∈ range n, ζ (ω l)) - v‖ ^ 2)))) := by
  rw [logLinearInference_mul_prod_eq]
  set S := ∑ l ∈ range n, ζ (ω l)
  rcases eq_or_ne S 0 with hS | hS
  · obtain ⟨w, hw⟩ := hK
    exact (biInf_le _ hw).trans_eq (by simp [hS])
  obtain ⟨w, hw, hw'⟩ := h _ (NormedSpace.norm_normalize hS)
  refine (biInf_le _ hw).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg ?_)))
  calc c * (‖S‖ * ‖normalize S - v‖ ^ 2) = ‖S‖ * (c * ‖normalize S - v‖ ^ 2) := by ring
    _ ≤ ‖S‖ * ⟪normalize S, w - w₀⟫ := by gcongr
    _ = ⟪w - w₀, S⟫ := by
        rw [← real_inner_smul_left, NormedSpace.norm_smul_normalize, real_inner_comm]

/-- **Upper bound on universal inference by an orthogonal component.** Let `v` and `w₀` be two
vectors such that, for every unit vector `u`, some `w ∈ K` has `c * ‖u - v‖ ^ 2 ≤ ⟪u, w - w₀⟫`, with
`K` nonempty and `0 ≤ c`, and let `e` be orthogonal to `v` with `‖e‖ ≤ 1`. Then the product of
universal inference and of the likelihood of `w₀` is at most `exp (-(c * ⟪e, S⟫ ^ 2 / ‖S‖))`, where
`S` is the sum of `ζ` over the first `n` observations. -/
theorem logLinearInference_mul_prod_le_of_inner_eq_zero (hc : 0 ≤ c) (hK : K.Nonempty)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ w ∈ K, c * ‖u - v‖ ^ 2 ≤ ⟪u, w - w₀⟫) (he : ‖e‖ ≤ 1)
    (hev : ⟪e, v⟫ = 0) (n : ℕ) (ω : ℕ → 𝓧) :
    logLinearInference a ζ K n ω * ∏ l ∈ range n, logLinearDensity a ζ w₀ (ω l) ≤
      ENNReal.ofReal
        (exp (-(c * ⟪e, ∑ l ∈ range n, ζ (ω l)⟫ ^ 2 / ‖∑ l ∈ range n, ζ (ω l)‖))) := by
  refine (logLinearInference_mul_prod_le hK h n ω).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg ?_)))
  set S := ∑ l ∈ range n, ζ (ω l)
  rw [mul_div_assoc]
  gcongr
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
  have h1 : ⟪e, S⟫ = ‖S‖ * ⟪e, normalize S - v⟫ := by
    rw [inner_sub_right, hev, sub_zero, ← real_inner_smul_right, NormedSpace.norm_smul_normalize]
  have h2 : ⟪e, normalize S - v⟫ ^ 2 ≤ ‖normalize S - v‖ ^ 2 := sq_le_sq.2 <|
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) he).trans (le_abs_self _))
  calc ⟪e, S⟫ ^ 2 = ‖S‖ ^ 2 * ⟪e, normalize S - v⟫ ^ 2 := by rw [h1, mul_pow]
    _ ≤ ‖S‖ ^ 2 * ‖normalize S - v‖ ^ 2 := by gcongr
    _ = ‖S‖ * ‖normalize S - v‖ ^ 2 * ‖S‖ := by ring

/-! ### Measurability, e-process and mean -/

variable {m𝓧 : MeasurableSpace 𝓧} [MeasurableSpace E]

/-- A log-linear density is measurable when `a` and the statistic `ζ` are. -/
@[fun_prop]
lemma measurable_logLinearDensity [OpensMeasurableSpace E] (ha : Measurable a) (hζ : Measurable ζ)
    (w : E) : Measurable (logLinearDensity a ζ w) := by
  unfold logLinearDensity
  have h : Measurable fun x ↦ ⟪w, ζ x⟫ :=
    (continuous_const.inner continuous_id).measurable.comp hζ
  fun_prop

/-- For measurable `a` and `ζ`, with `ζ` in a separable space, universal inference at the time `n`
is a measurable function of the first `n` observations. The set `K` of the parameters is
arbitrary. -/
lemma measurable_piLT_logLinearInference [BorelSpace E] [SecondCountableTopology E]
    (ha : Measurable a) (hζ : Measurable ζ) (K : Set E) (n : ℕ) :
    Measurable[piLT (X := fun _ : ℕ ↦ 𝓧) n] (logLinearInference a ζ K n) := by
  -- an infimum of continuous functions of the two sums is upper semicontinuous
  have h1 : Measurable fun p : ℝ × E ↦ ⨅ w ∈ K, ENNReal.ofReal (exp (p.1 - ⟪w, p.2⟫)) :=
    (upperSemicontinuous_biInf fun w _ ↦ (ENNReal.continuous_ofReal.comp
      (g := ENNReal.ofReal) (f := fun p : ℝ × E ↦ exp (p.1 - ⟪w, p.2⟫))
      (by fun_prop)).upperSemicontinuous).measurable
  have h2 {l : ℕ} (hl : l ∈ range n) : Measurable[piLT (X := fun _ : ℕ ↦ 𝓧) n]
      fun ω : ℕ → 𝓧 ↦ ω l := measurable_piLT_apply (Finset.mem_range.1 hl)
  have h3 : Measurable[piLT (X := fun _ : ℕ ↦ 𝓧) n]
      fun ω : ℕ → 𝓧 ↦ (∑ l ∈ range n, a (ω l), ∑ l ∈ range n, ζ (ω l)) :=
    Measurable.prodMk (Finset.measurable_fun_sum _ fun l hl ↦ ha.comp (h2 hl))
      (Finset.measurable_fun_sum _ fun l hl ↦ hζ.comp (h2 hl))
  simpa only [Function.comp_def, ← logLinearInference_eq_iInf_exp] using h1.comp h3

/-- For measurable `a` and `ζ`, with `ζ` in a separable space, universal inference is a measurable
function of the sequence of the observations. The set `K` of the parameters is arbitrary. -/
@[fun_prop]
lemma measurable_logLinearInference [BorelSpace E] [SecondCountableTopology E]
    (ha : Measurable a) (hζ : Measurable ζ) (K : Set E) (n : ℕ) :
    Measurable (logLinearInference a ζ K n) :=
  (measurable_piLT_logLinearInference ha hζ K n).mono (piLT.le n) le_rfl

/-- **Universal inference is an e-process.** Let `Q` be a measure of mass at most `1` and let `a`
and `ζ` be measurable, with `ζ` in a separable space. Then universal inference for the parameters in
an arbitrary set `K` is an e-process for the i.i.d. null of the laws with the densities
`exp (⟪w, ζ x⟫ - a x)`, `w ∈ K`, with respect to `Q`. -/
theorem isEProcess_logLinearInference [BorelSpace E] [SecondCountableTopology E]
    {Q : Measure 𝓧} (hQ : Q univ ≤ 1) (ha : Measurable a) (hζ : Measurable ζ) (K : Set E) :
    IsEProcess (logLinearInference a ζ K) (piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull ((fun w ↦ Q.withDensity (logLinearDensity a ζ w)) '' K)) := by
  have hE : Adapted (piLT (X := fun _ : ℕ ↦ 𝓧)) (logLinearInference a ζ K) :=
    measurable_piLT_logLinearInference ha hζ K
  refine isEProcess_iff_forall_singleton.2 ⟨hE, forall_mem_iidNull.2 (forall_mem_image.2 ?_)⟩
  intro w hw
  set P := Q.withDensity (logLinearDensity a ζ w) with hP
  by_cases hPp : IsProbabilityMeasure P
  · have hp := measurable_logLinearDensity ha hζ w
    have he : IsEVar (fun x ↦ (logLinearDensity a ζ w x)⁻¹) {P} := by
      refine ⟨hp.inv, fun P' hP' ↦ ?_⟩
      calc ∫⁻ x, (logLinearDensity a ζ w x)⁻¹ ∂P'
          = ∫⁻ x, (logLinearDensity a ζ w * fun x ↦ (logLinearDensity a ζ w x)⁻¹) x ∂Q := by
            rw [mem_singleton_iff.1 hP', hP]
            exact lintegral_withDensity_eq_lintegral_mul _ hp hp.inv
        _ ≤ 1 := by simpa [ENNReal.mul_inv_cancel, logLinearDensity_ne_zero,
            logLinearDensity_ne_top] using hQ
    have h := he.isEProcess_prod_piLT (by simpa using hPp)
    rw [iidNull_singleton] at h
    refine h.mono hE fun n ω ↦ (biInf_le _ hw).trans_eq ?_
    simp only [Fin.prod_univ_eq_prod_range (fun l ↦ (logLinearDensity a ζ w (ω l))⁻¹)]
    exact ENNReal.prod_inv_distrib fun l _ _ _ _ ↦ .inl (logLinearDensity_ne_zero a ζ w (ω l))
  · rw [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ P) (i := 0) hPp]
    exact .of_lintegral_le_one hE fun τ _ N _ μ hμ ↦ by simp [mem_singleton_iff.1 hμ]

/-- **The mean of universal inference times a likelihood.** Let the observations be independent with
the law `Q`, a probability measure for which `ζ`, measurable and with values in a separable Hilbert
space, is centered and almost surely bounded by `b`. Let `v` and `w₀` be two vectors such that, for
every unit vector `u`, some `w ∈ K` has `c * ‖u - v‖ ^ 2 ≤ ⟪u, w - w₀⟫`, with `0 < c`. Let `e` be
orthogonal to `v`, with `‖e‖ ≤ 1` and with a variance of `⟪e, ζ⟫` at least `σ ^ 2`, where `0 < σ`.
Then, for `n ≥ 3`, the mean of the product of universal inference and of the likelihood of `w₀` is
at most `C * (n ^ (-1/4) * (log n) ^ (3/4))`, with `C = 2 + 6 * (√(b / (2 * c)) + b) / σ`. -/
theorem lintegral_logLinearInference_mul_prod_le [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    {b σ : ℝ} (hζ : Measurable ζ) (hb : ∀ᵐ x ∂Q, ‖ζ x‖ ≤ b) (hmean : ∫ x, ζ x ∂Q = 0)
    (hσ : 0 < σ) (hvar : σ ^ 2 ≤ Var[fun x ↦ ⟪e, ζ x⟫; Q]) (hc : 0 < c)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ w ∈ K, c * ‖u - v‖ ^ 2 ≤ ⟪u, w - w₀⟫) (he : ‖e‖ ≤ 1)
    (hev : ⟪e, v⟫ = 0) {n : ℕ} (hn : 3 ≤ n) :
    ∫⁻ ω, logLinearInference a ζ K n ω * ∏ l ∈ range n, logLinearDensity a ζ w₀ (ω l)
        ∂Measure.infinitePi (fun _ ↦ Q) ≤
      ENNReal.ofReal ((2 + 6 * (√(b / (2 * c)) + b) / σ) *
        ((n : ℝ) ^ (-(1 / 4) : ℝ) * log n ^ (3 / 4 : ℝ))) := by
  set P := Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hmp (l : ℕ) : MeasurePreserving (fun ω : ℕ → 𝓧 ↦ ω l) P Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) l
  -- the variance of `⟪e, ζ⟫` is positive, so that `e ≠ 0`
  have he0 : e ≠ 0 := by
    rintro rfl
    simp only [inner_zero_left] at hvar
    exact (pow_pos hσ 2).not_ge (hvar.trans_eq (variance_zero Q))
  have hK : K.Nonempty :=
    have ⟨w, hw, _⟩ := h _ (NormedSpace.norm_normalize he0)
    ⟨w, hw⟩
  have hind : iIndepFun (fun (l : ℕ) (ω : ℕ → 𝓧) ↦ ζ (ω l)) P := iIndepFun_infinitePi fun _ ↦ hζ
  have key := (hind.precomp (g := ((↑) : range n → ℕ))
    Subtype.val_injective).integral_exp_neg_mul_sq_inner_div_norm_sum_le (s := range n)
    (X := fun (l : ℕ) (ω : ℕ → 𝓧) ↦ ζ (ω l))
    (fun l _ ↦ (hζ.comp (measurable_pi_apply l)).aemeasurable)
    (fun l _ ↦ (hmp l).quasiMeasurePreserving.ae hb)
    (fun l _ ↦ (integral_comp_eval_infinitePi hζ.aestronglyMeasurable).trans hmean)
    (by simpa using hn) he hσ (by
      have hin : AEMeasurable (fun x ↦ ⟪e, ζ x⟫) Q := by fun_prop
      simp only [fun l ↦ (hmp l).variance_fun_comp hin, sum_const, nsmul_eq_mul, card_range]
      gcongr) hc
  rw [card_range] at key
  refine (lintegral_mono fun ω ↦
    logLinearInference_mul_prod_le_of_inner_eq_zero hc.le hK h he hev n ω).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  · exact ENNReal.ofReal_le_ofReal key
  · refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun ω ↦ ?_)
    rw [norm_eq_abs, abs_exp]
    exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

end ProbabilityTheory
