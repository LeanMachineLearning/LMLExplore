/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MixtureEstimate.LocalLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import LMLExplore.Analysis.Convex.Quasiconvex
import LMLExplore.Probability.CentralLimitTheorem.Basic
import LMLExplore.Topology.Order.Basic

/-!
# The mixture estimates of a mean and the empirical mean

Let `π` be a finite measure carried by `[-1, 1]`, and consider the mixture estimates of the mean of
observations in `[0, 1]` with the mixing measure `π` (`ProbabilityTheory.IsMixtureEstimate`).
Suppose that `π` is regularly varying at `0`: for a function `R` that is regularly varying of index
`β > 0` at `0⁺`, the masses of `(0, ε]` and `[-ε, 0)` are equivalent to `p R(ε)` and
`(1 - p) R(ε)`. This file proves that the mixture estimates `t n` differ from the empirical mean
`m n` by `z √(V / n)`, up to `o(1 / √n)`, where `V > 0` is the limit of the empirical variance and
`z = z(p, β)` is the minimizer of the function `Ψ = ProbabilityTheory.mixtureWealthLimit p β`
[EVR26, Note 65, Theorem 3.2]. This number exists for `0 < p < 1`, and has the sign of `p - 1 / 2`.
For `p = 1` and for `p = 0`, the difference is much larger than `1 / √n`.

It follows that the mixture estimates are equivalent to the empirical mean at the order `1 / √n` if
and only if `p = 1 / 2`. For i.i.d. observations of mean `θ` and variance `σ² > 0`, the law of
`√n (t n - θ)` tends to the Gaussian law of mean `σ z(p, β)` and variance `σ²`. So the mixture
estimate is efficient, in the sense of [WR26, Section 4.1], when `p = 1 / 2`.

## Main statements

In the first four statements, `x` is a sequence in `[0, 1]` whose empirical variance tends to
`V > 0`, and `t n` is a mixture estimate for all large `n`.

* `ProbabilityTheory.tendsto_sqrt_mul_sub_empiricalMean_of_isMixtureEstimate`: if `z` minimizes
  `Ψ`, then `√n (t n - m n)` tends to `√V z`.
* `ProbabilityTheory.tendsto_sqrt_mul_sub_empiricalMean_atTop_of_isMixtureEstimate`,
  `ProbabilityTheory.tendsto_sqrt_mul_sub_empiricalMean_atBot_of_isMixtureEstimate`: the limit is
  `+∞` for `p = 1` and `-∞` for `p = 0`.
* `ProbabilityTheory.tendsto_sqrt_mul_sub_empiricalMean_zero_iff_of_isMixtureEstimate`: the limit is
  `0` if and only if `p = 1 / 2`.
* `ProbabilityTheory.tendstoInDistribution_sqrt_mul_sub_integral_of_isMixtureEstimate`: the limit
  law for independent observations with the same law on `[0, 1]`.

## Implementation notes

If `Ψ(a) < Ψ(b)`, then for large `n` the wealth is smaller against `m n + a √(V / n)` than against
`m n + b √(V / n)`. The wealth is a convex function of the mean that `t n` minimizes, so
`m n + b √(V / n)` is not between `m n + a √(V / n)` and `t n`. No uniform convergence of the wealth
is needed.

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/Efficiency.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [WR26] H. Wang and A. Ramdas, *M-estimation with e-statistics*, arXiv:2605.30485.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

variable {π : Measure ℝ} [IsFiniteMeasure π] {R : ℝ → ℝ} {β p z : ℝ}

section Sequence

variable {x t : ℕ → ℝ} {V : ℝ}

/-- If `Ψ(a) < Ψ(b)` for the limit `Ψ` of the wealth, then for large `n`, the number `b` is not
between `a` and the difference between the mixture estimate and the empirical mean, in units of
`√(V / n)`. -/
private lemma eventually_notMem_uIcc_div_sqrt (h : π.IsRegularlyVaryingAtZero R β p) (hβ : 0 < β)
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hx : ∀ i, x i ∈ Icc 0 1) (hV : 0 < V)
    (hxV : Tendsto (empiricalCentralMoment x 2) atTop (𝓝 V))
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) {a b : ℝ}
    (hab : mixtureWealthLimit p β a < mixtureWealthLimit p β b) :
    ∀ᶠ n : ℕ in atTop, b ∉ uIcc a ((t n - empiricalMean x n) / √(V / n)) := by
  have h0 : Tendsto (fun n : ℕ ↦ empiricalMean x n + a * √(V / n) - empiricalMean x n) atTop
      (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat V).sqrt).const_mul a
  filter_upwards [eventually_mixtureBetWealth_lt_of_mixtureWealthLimit_lt h hβ hπ hx hV hxV hab,
    eventually_mem_Ioo_of_tendsto_sub_empiricalMean hx hV hxV h0, ht, eventually_ne_atTop 0]
    with n hlt ha htn hn hb
  have hd : 0 < √(V / n) := by positivity
  have ha' := Ioo_subset_Icc_self ha
  refine (convexOn_mixtureBetWealth hπ fun i _ ↦ hx i).quasiconvexOn.notMem_uIcc_of_apply_lt ha'
    htn.mem_Icc hlt ((htn.mixtureBetWealth_le ha').trans_lt hlt) ?_
  have hmono : Monotone fun y ↦ empiricalMean x n + y * √(V / n) :=
    (monotone_id.mul_const hd.le).const_add _
  have h1 := hmono.image_uIcc_subset (mem_image_of_mem _ hb)
  rwa [div_mul_cancel₀ _ hd.ne', add_sub_cancel] at h1

/-- The change of units, from `√(V / n)` to `1 / √n`. -/
private lemma sqrt_mul_eq_sqrt_mul_div_sqrt (hV : 0 < V) (y : ℝ) (n : ℕ) :
    √n * y = √V * (y / √(V / n)) := by
  rw [Real.sqrt_div hV.le, div_div_eq_mul_div, mul_div_cancel₀ _ (Real.sqrt_pos.2 hV).ne', mul_comm]

/-- **The difference between the mixture estimates and the empirical mean** [EVR26, Note 65,
Theorem 3.2]. Let `π` be a finite mixing measure carried by `[-1, 1]`, regularly varying at `0` with
the scale function `R`, the index `β > 0` and the proportion `p` on the positive side, and let `z`
be a minimizer of `mixtureWealthLimit p β`: there is one if `0 < p < 1`
(`ProbabilityTheory.existsUnique_isMinOn_mixtureWealthLimit`). Let `x` be a sequence in `[0, 1]`
whose empirical variance tends to `V > 0`, and let `t n` be a mixture estimate for all large `n`.
Then `√n * (t n - empiricalMean x n)` tends to `√V * z`. -/
theorem tendsto_sqrt_mul_sub_empiricalMean_of_isMixtureEstimate
    (h : π.IsRegularlyVaryingAtZero R β p) (hβ : 0 < β) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1)
    (hz : IsMinOn (mixtureWealthLimit p β) univ z) (hx : ∀ i, x i ∈ Icc 0 1) (hV : 0 < V)
    (hxV : Tendsto (empiricalCentralMoment x 2) atTop (𝓝 V))
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) :
    Tendsto (fun n : ℕ ↦ √n * (t n - empiricalMean x n)) atTop (𝓝 (√V * z)) := by
  simp_rw [sqrt_mul_eq_sqrt_mul_div_sqrt hV]
  refine (LMLExplore.tendsto_nhds_of_forall_ne_eventually_notMem_uIcc fun c hc ↦
    eventually_notMem_uIcc_div_sqrt h hβ hπ hx hV hxV ht ?_).const_mul _
  -- the minimizer is unique
  refine (hz (mem_univ c)).lt_of_ne fun heq ↦ hc ?_
  exact (strictConvexOn_mixtureWealthLimit h.mem_Icc hβ).eq_of_isMinOn
    (fun y _ ↦ heq.symm.trans_le (hz (mem_univ y))) hz (mem_univ c) (mem_univ z)

/-- **The mixture estimates for a mixing measure on the positive side** [EVR26, Note 65,
Theorem 3.2, case `p = 1`]. Let `π` be a finite mixing measure carried by `[-1, 1]`, regularly
varying at `0` with an index `β > 0` and the proportion `1` on the positive side. Along a sequence
in `[0, 1]` whose empirical variance tends to `V > 0`, the mixture estimates are above the empirical
mean, at a distance much larger than `1 / √n`: `√n * (t n - empiricalMean x n)` tends to `+∞`. -/
theorem tendsto_sqrt_mul_sub_empiricalMean_atTop_of_isMixtureEstimate
    (h : π.IsRegularlyVaryingAtZero R β 1) (hβ : 0 < β) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1)
    (hx : ∀ i, x i ∈ Icc 0 1) (hV : 0 < V) (hxV : Tendsto (empiricalCentralMoment x 2) atTop (𝓝 V))
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) :
    Tendsto (fun n : ℕ ↦ √n * (t n - empiricalMean x n)) atTop atTop := by
  simp_rw [sqrt_mul_eq_sqrt_mul_div_sqrt hV]
  refine (tendsto_atTop.2 fun b ↦ ?_).const_mul_atTop (Real.sqrt_pos.2 hV)
  filter_upwards [eventually_notMem_uIcc_div_sqrt h hβ hπ hx hV hxV ht
    (strictAnti_mixtureWealthLimit_one hβ (lt_add_one b))] with n hn
  exact (not_le.1 fun hle ↦ hn (mem_uIcc_of_ge hle (lt_add_one b).le)).le

/-- **The mixture estimates for a mixing measure on the negative side** [EVR26, Note 65,
Theorem 3.2, case `p = 0`]. Let `π` be a finite mixing measure carried by `[-1, 1]`, regularly
varying at `0` with an index `β > 0` and the proportion `0` on the positive side. Along a sequence
in `[0, 1]` whose empirical variance tends to `V > 0`, the mixture estimates are below the empirical
mean, at a distance much larger than `1 / √n`: `√n * (t n - empiricalMean x n)` tends to `-∞`. -/
theorem tendsto_sqrt_mul_sub_empiricalMean_atBot_of_isMixtureEstimate
    (h : π.IsRegularlyVaryingAtZero R β 0) (hβ : 0 < β) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1)
    (hx : ∀ i, x i ∈ Icc 0 1) (hV : 0 < V) (hxV : Tendsto (empiricalCentralMoment x 2) atTop (𝓝 V))
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) :
    Tendsto (fun n : ℕ ↦ √n * (t n - empiricalMean x n)) atTop atBot := by
  simp_rw [sqrt_mul_eq_sqrt_mul_div_sqrt hV]
  refine (tendsto_atBot.2 fun b ↦ ?_).const_mul_atBot (Real.sqrt_pos.2 hV)
  filter_upwards [eventually_notMem_uIcc_div_sqrt h hβ hπ hx hV hxV ht
    (strictMono_mixtureWealthLimit_zero hβ (sub_one_lt b))] with n hn
  exact (not_le.1 fun hle ↦ hn (mem_uIcc_of_le (sub_one_lt b).le hle)).le

/-- **The mixture estimates are equivalent to the empirical mean if and only if the mixing measure
is balanced at `0`** [EVR26, Note 65, Theorem 3.2]. Let `π` be a finite mixing measure carried by
`[-1, 1]`, regularly varying at `0` with an index `β > 0` and the proportion `p` on the positive
side. Let `x` be a sequence in `[0, 1]` whose empirical variance tends to `V > 0`, and let `t n` be
a mixture estimate for all large `n`. Then `√n * (t n - empiricalMean x n)` tends to `0` if and only
if `p = 1 / 2`. -/
theorem tendsto_sqrt_mul_sub_empiricalMean_zero_iff_of_isMixtureEstimate
    (h : π.IsRegularlyVaryingAtZero R β p) (hβ : 0 < β) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1)
    (hx : ∀ i, x i ∈ Icc 0 1) (hV : 0 < V) (hxV : Tendsto (empiricalCentralMoment x 2) atTop (𝓝 V))
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) :
    Tendsto (fun n : ℕ ↦ √n * (t n - empiricalMean x n)) atTop (𝓝 0) ↔ p = 1 / 2 := by
  have hp := h.mem_Icc
  rcases hp.1.eq_or_lt with rfl | hp0
  · have h1 := tendsto_sqrt_mul_sub_empiricalMean_atBot_of_isMixtureEstimate h hβ hπ hx hV hxV ht
    exact iff_of_false (not_tendsto_nhds_of_tendsto_atBot h1 0) (by norm_num)
  rcases hp.2.eq_or_lt with rfl | hp1
  · have h1 := tendsto_sqrt_mul_sub_empiricalMean_atTop_of_isMixtureEstimate h hβ hπ hx hV hxV ht
    exact iff_of_false (not_tendsto_nhds_of_tendsto_atTop h1 0) (by norm_num)
  obtain ⟨z, hz, -⟩ := existsUnique_isMinOn_mixtureWealthLimit ⟨hp0, hp1⟩ hβ
  have hlim := tendsto_sqrt_mul_sub_empiricalMean_of_isMixtureEstimate h hβ hπ hz hx hV hxV ht
  -- the limit is `√V * z`, and `z` has the sign of `p - 1 / 2`
  have hz0 : z = 0 ↔ p = 1 / 2 := by
    rw [← sign_eq_zero_iff, sign_eq_sign_sub_half_of_isMinOn_mixtureWealthLimit hp hβ hz,
      sign_eq_zero_iff, sub_eq_zero]
  rw [← hz0]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simpa [h0] using hlim⟩
  exact (mul_eq_zero.1 (tendsto_nhds_unique hlim h0)).resolve_left (Real.sqrt_pos.2 hV).ne'

end Sequence

/-- **The limit law of the mixture estimates** [EVR26, Note 65, Theorem 3.2]. Let `π` be a finite
mixing measure carried by `[-1, 1]`, regularly varying at `0` with the scale function `R`, the index
`β > 0` and the proportion `p` on the positive side, and let `z` be a minimizer of
`mixtureWealthLimit p β`. Let the observations `X i` be independent with the same law, carried by
`[0, 1]`, with a nonzero variance `σ²`, and let `T n` be random variables such that almost surely,
`T n` is a mixture estimate for all large `n`. Then `√n * (T n - E[X 0])` converges in distribution
to the Gaussian law of mean `σ * z` and variance `σ²`. If `p = 1 / 2`, then `z = 0`
(`ProbabilityTheory.sign_eq_sign_sub_half_of_isMinOn_mixtureWealthLimit`), and this is the limit law
of the empirical mean. -/
theorem tendstoInDistribution_sqrt_mul_sub_integral_of_isMixtureEstimate
    (h : π.IsRegularlyVaryingAtZero R β p) (hβ : 0 < β) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1)
    (hz : IsMinOn (mixtureWealthLimit p β) univ z) {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X T : ℕ → Ω → ℝ} (hX : ∀ᵐ ω ∂P, X 0 ω ∈ Icc 0 1)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hvar : Var[X 0; P] ≠ 0)
    (hT : ∀ n, AEMeasurable (T n) P)
    (hTmin : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsMixtureEstimate π (X · ω) n (T n ω)) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal (√Var[X 0; P] * z) Var[X 0; P].toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (T n ω - P[X 0])) atTop Y (fun _ ↦ P) P' := by
  have hXm (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have hX2 : MemLp (X 0) 2 P := memLp_of_bounded hX (hXm 0).aestronglyMeasurable 2
  have hX' : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc 0 1 := ae_all_iff.2 fun i ↦
    (hident i).symm.ae_snd (p := fun y ↦ y ∈ Icc 0 1) measurableSet_Icc hX
  refine hindep.tendstoInDistribution_sqrt_mul_sub_integral hident hX2 hT
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_) hY
  · exact (((hT n).sub (aemeasurable_empiricalMean hXm n)).const_mul _).aestronglyMeasurable
  filter_upwards [hX', ae_tendsto_empiricalCentralMoment hX2 (fun _ _ hij ↦ hindep.indepFun hij)
    hident, hTmin] with ω h1 h2 h3
  rw [centralMoment_two_eq_variance (hXm 0)] at h2
  exact tendsto_sqrt_mul_sub_empiricalMean_of_isMixtureEstimate h hβ hπ hz h1
    ((variance_nonneg _ _).lt_of_ne' hvar) h2 h3

end ProbabilityTheory
