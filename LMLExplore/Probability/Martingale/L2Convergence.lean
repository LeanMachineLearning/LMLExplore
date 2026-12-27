/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Martingale.Basic
import LMLExplore.MeasureTheory.Function.ConditionalExpectation.SetIntegral
import LMLExplore.MeasureTheory.Function.L2Space.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Convergence of martingales bounded in `L²`

A real submartingale bounded in `Lᵖ` for some `p ≥ 1` is bounded in `L¹`, hence converges almost
surely. The square-integrable increments `ζ t` of a martingale with values in a Hilbert space,
measurable for `ℱ (t + 1)` with `E[ζ t | ℱ t] = 0`, are orthogonal in `L²`, so the second moment of
`∑ t < T, ζ t` is the sum of the second moments.
Together, these give the almost sure convergence of the martingale transform `∑ t, α t * ξ t` of
a martingale difference `ξ` with bounded conditional second moment by adapted weights `α` with
bounded `∑ t, α t ^ 2`: this is the noise of a stochastic approximation.

## Main statements

* `MeasureTheory.Submartingale.exists_ae_tendsto_of_bdd_eLpNorm`: a submartingale bounded in `Lᵖ`,
  `1 ≤ p`, converges almost surely.
* `LMLExplore.martingale_sum_range_of_condExp_eq_zero`: the partial sums of integrable martingale
  increments with values in a Banach space are a martingale.
* `LMLExplore.pairwise_integral_inner_eq_zero_of_condExp_eq_zero`: square-integrable martingale
  increments with values in a Hilbert space are pairwise orthogonal in `L²`.
* `LMLExplore.integral_norm_sq_sum_range_of_condExp_eq_zero`,
  `LMLExplore.lintegral_enorm_sq_sum_range_of_condExp_eq_zero`: the second moment of a sum of
  square-integrable martingale increments is the sum of their second moments.
* `LMLExplore.measure_exists_le_enorm_sum_range_le_of_condExp_eq_zero`: *Kolmogorov's maximal
  inequality*: the norm of one of the first `n` partial sums of martingale increments is at least
  `x` with probability at most the sum of the second moments of these increments, divided by `x²`.
* `LMLExplore.ae_exists_tendsto_sum_mul_of_condExp_eq_zero`: the weighted noise
  `∑ t, α t * ξ t` of a stochastic approximation converges almost surely, when `ξ` is a
  martingale difference with bounded conditional second moment.

## Implementation notes

The conditional second moment of the noise is the conditional expectation `condLExp` of
`‖ξ t‖ₑ ^ 2`, so that no square integrability needs to be assumed: it follows from the bound.

Kolmogorov's maximal inequality is Tau Ceti's Doob inequality for Banach-valued martingales,
`MeasureTheory.Martingale.rpow_mul_measure_le_iSup_eNorm_le_setLIntegral`, combined with the
orthogonality of the increments. It assumes no square integrability either.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

namespace MeasureTheory

/-- **Martingale convergence in `Lᵖ` form.** A real submartingale bounded in `Lᵖ` for some
`p ≥ 1` converges almost surely, on a finite measure space. -/
theorem Submartingale.exists_ae_tendsto_of_bdd_eLpNorm [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hf : Submartingale f ℱ P) {p : ℝ≥0∞} (hp : 1 ≤ p) (hbdd : ⨆ n, eLpNorm (f n) p P < ∞) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n ↦ f n ω) atTop (𝓝 c) := by
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · simp
    · have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
      simpa using inv_le_one_of_one_le₀ h1
  refine hf.exists_ae_tendsto_of_bdd ((iSup_le fun n ↦ ?_).trans_lt
    (ENNReal.mul_lt_top hbdd (ENNReal.rpow_lt_top_of_nonneg hexp (measure_ne_top P Set.univ))))
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hf.integrable n).aestronglyMeasurable).trans
    (mul_le_mul_left (le_iSup (fun n ↦ eLpNorm (f n) p P) n) _)

end MeasureTheory

namespace LMLExplore

section Orthogonality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ζ : ℕ → Ω → E}

omit [InnerProductSpace ℝ E] in
/-- **The partial sums of martingale increments are a martingale.** Let `ζ t`, with values in a
Banach space, be strongly measurable for `ℱ (t + 1)` and integrable, with `E[ζ t | ℱ t] = 0`, under
a finite measure. Then the sums `∑ t < m, ζ t` are a martingale. -/
theorem martingale_sum_range_of_condExp_eq_zero [NormedSpace ℝ E] [IsFiniteMeasure P]
    (hζ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ζ t)) (hζ_int : ∀ t, Integrable (ζ t) P)
    (hζ_mean : ∀ t, P[ζ t | ℱ t] =ᵐ[P] 0) :
    Martingale (fun m ω ↦ ∑ t ∈ range m, ζ t ω) ℱ P := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun m ↦ ?_) (fun m ↦ ?_) fun m ↦ ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
      (hζ t).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 ht)))
  · exact integrable_finsetSum _ fun t _ ↦ hζ_int t
  · refine (condExp_congr_ae (.of_forall fun ω ↦ ?_)).trans (hζ_mean m)
    simp [sum_range_succ]

/-- **Martingale increments are orthogonal.** Let `ζ t`, with values in a real Hilbert space, be
almost everywhere strongly measurable for `ℱ (t + 1)`, square integrable, with `E[ζ t | ℱ t] = 0`,
under a finite measure. Then `E⟪ζ i, ζ j⟫ = 0` for `i ≠ j`. -/
theorem pairwise_integral_inner_eq_zero_of_condExp_eq_zero [IsFiniteMeasure P]
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) (hζ2 : ∀ t, MemLp (ζ t) 2 P)
    (hζ_mean : ∀ t, P[ζ t | ℱ t] =ᵐ[P] 0) :
    Pairwise fun i j ↦ ∫ ω, ⟪ζ i ω, ζ j ω⟫ ∂P = 0 := by
  have horth {i j : ℕ} (hij : i < j) : ∫ ω, ⟪ζ i ω, ζ j ω⟫ ∂P = 0 :=
    integral_bilin_eq_zero_of_condExp_ae_eq_zero (innerSL ℝ) (ℱ.le j)
      ((hζ i).mono (ℱ.mono hij)) ((hζ2 i).integrable_inner (hζ2 j))
      ((hζ2 j).integrable one_le_two) (hζ_mean j)
  intro i j hij
  rcases hij.lt_or_gt with h | h
  · exact horth h
  · simpa only [real_inner_comm] using horth h

/-- **The second moment of a sum of martingale increments.** Let `ζ t`, with values in a real
Hilbert space, be almost everywhere strongly measurable for `ℱ (t + 1)`, square integrable, with
`E[ζ t | ℱ t] = 0`, under a finite measure. Then
`E[‖∑ t < T, ζ t‖ ^ 2] = ∑ t < T, E[‖ζ t‖ ^ 2]`. -/
theorem integral_norm_sq_sum_range_of_condExp_eq_zero [IsFiniteMeasure P]
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) (hζ2 : ∀ t, MemLp (ζ t) 2 P)
    (hζ_mean : ∀ t, P[ζ t | ℱ t] =ᵐ[P] 0) (T : ℕ) :
    ∫ ω, ‖∑ t ∈ range T, ζ t ω‖ ^ 2 ∂P = ∑ t ∈ range T, ∫ ω, ‖ζ t ω‖ ^ 2 ∂P :=
  TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (fun i _ j _ ↦ (hζ2 i).integrable_inner (hζ2 j))
    ((pairwise_integral_inner_eq_zero_of_condExp_eq_zero hζ hζ2 hζ_mean).set_pairwise _)

/-- The second moment of a sum of martingale increments, as a lower integral. Let `ζ t`, with values
in a real Hilbert space, be almost everywhere strongly measurable for `ℱ (t + 1)`, square
integrable, with `E[ζ t | ℱ t] = 0`, under a finite measure. Then
`E[‖∑ t < T, ζ t‖ ^ 2] = ∑ t < T, E[‖ζ t‖ ^ 2]`. -/
theorem lintegral_enorm_sq_sum_range_of_condExp_eq_zero [IsFiniteMeasure P]
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) (hζ2 : ∀ t, MemLp (ζ t) 2 P)
    (hζ_mean : ∀ t, P[ζ t | ℱ t] =ᵐ[P] 0) (T : ℕ) :
    ∫⁻ ω, ‖∑ t ∈ range T, ζ t ω‖ₑ ^ 2 ∂P = ∑ t ∈ range T, ∫⁻ ω, ‖ζ t ω‖ₑ ^ 2 ∂P := by
  have hS : MemLp (fun ω ↦ ∑ t ∈ range T, ζ t ω) 2 P := memLp_finsetSum _ fun t _ ↦ hζ2 t
  have h := integral_norm_sq_sum_range_of_condExp_eq_zero hζ hζ2 hζ_mean T
  simp only [hS.aestronglyMeasurable.integral_norm_sq_eq_toReal_lintegral_enorm_sq,
    (hζ2 _).aestronglyMeasurable.integral_norm_sq_eq_toReal_lintegral_enorm_sq] at h
  rwa [← ENNReal.toReal_sum fun t _ ↦ (hζ2 t).lintegral_enorm_sq_ne_top,
    ENNReal.toReal_eq_toReal_iff' hS.lintegral_enorm_sq_ne_top
      (ENNReal.sum_ne_top.2 fun t _ ↦ (hζ2 t).lintegral_enorm_sq_ne_top)] at h

/-- **Kolmogorov's maximal inequality for martingale increments.** Under a finite measure `P`, let
`ζ t`, with values in a real Hilbert space, be almost everywhere strongly measurable for
`ℱ (t + 1)`, with `E[ζ t | ℱ t] = 0`. Then for `x ≠ 0`,
`P (∃ m ≤ n, x ≤ ‖∑ t < m, ζ t‖) ≤ (∑ t < n, E[‖ζ t‖ ^ 2]) / x ^ 2`. The right-hand side is `∞`
if one of the first `n` increments is not square integrable. -/
theorem measure_exists_le_enorm_sum_range_le_of_condExp_eq_zero [IsFiniteMeasure P]
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) (hζ_mean : ∀ t, P[ζ t | ℱ t] =ᵐ[P] 0)
    (n : ℕ) {x : ℝ≥0∞} (hx : x ≠ 0) :
    P {ω | ∃ m ≤ n, x ≤ ‖∑ t ∈ range m, ζ t ω‖ₑ} ≤
      (∑ t ∈ range n, ∫⁻ ω, ‖ζ t ω‖ₑ ^ 2 ∂P) / x ^ 2 := by
  rcases eq_or_ne x ∞ with rfl | hx_top
  · simp
  by_cases hfin : ∑ t ∈ range n, ∫⁻ ω, ‖ζ t ω‖ₑ ^ 2 ∂P = ∞
  · rw [hfin, ENNReal.top_div_of_ne_top (ENNReal.pow_ne_top hx_top)]
    exact le_top
  -- strongly measurable versions of the first `n` increments, which are square integrable
  set ξ : ℕ → Ω → E := fun t ↦ if t < n then (hζ t).mk else 0
  have hξ (t : ℕ) : StronglyMeasurable[ℱ (t + 1)] (ξ t) := by
    by_cases ht : t < n
    · simpa only [ξ, ht, ite_true] using (hζ t).stronglyMeasurable_mk
    · simpa only [ξ, ht, ite_false] using stronglyMeasurable_zero
  have hξζ (t : ℕ) (ht : t < n) : ξ t =ᵐ[P] ζ t := by
    simpa only [ξ, ht, ite_true] using (hζ t).ae_eq_mk.symm
  have hξ2 (t : ℕ) : MemLp (ξ t) 2 P := by
    by_cases ht : t < n
    · refine MemLp.ae_eq (hξζ t ht).symm (((hζ t).mono (ℱ.le _)
        ).memLp_two_iff_lintegral_enorm_sq_lt_top.2 ?_)
      exact (ENNReal.sum_ne_top.1 hfin t (mem_range.2 ht)).lt_top
    · simp [ξ, ht]
  have hξ_mean (t : ℕ) : P[ξ t | ℱ t] =ᵐ[P] 0 := by
    by_cases ht : t < n
    · exact (condExp_congr_ae (hξζ t ht)).trans (hζ_mean t)
    · simpa only [ξ, ht, ite_false] using .of_eq condExp_zero
  have hsq : ∫⁻ ω, ‖∑ t ∈ range n, ξ t ω‖ₑ ^ 2 ∂P = ∑ t ∈ range n, ∫⁻ ω, ‖ζ t ω‖ₑ ^ 2 ∂P :=
    (lintegral_enorm_sq_sum_range_of_condExp_eq_zero (fun t ↦ (hξ t).aestronglyMeasurable) hξ2
      hξ_mean n).trans (sum_congr rfl fun t ht ↦ lintegral_congr_ae
        ((hξζ t (mem_range.1 ht)).mono fun ω hω ↦ by simp only [hω]))
  -- Doob's inequality for the martingale of their partial sums
  have hM := martingale_sum_range_of_condExp_eq_zero hξ
    (fun t ↦ (hξ2 t).integrable one_le_two) hξ_mean
  have h := (hM.rpow_mul_measure_le_iSup_eNorm_le_setLIntegral (T := n)
    (.of_forall fun ω t _ ↦ continuous_of_discreteTopology.continuousWithinAt) x.toNNReal
    one_le_two).trans (setLIntegral_le_lintegral _ _)
  simp only [ENNReal.coe_toNNReal hx_top, ENNReal.rpow_ofNat, hsq] at h
  rw [ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero 2 hx)) (.inl (ENNReal.pow_ne_top hx_top)),
    mul_comm]
  refine le_trans ?_ h
  gcongr 1
  refine measure_mono_ae ?_
  filter_upwards [(ae_ball_iff (range n).countable_toSet).2 fun t ht ↦
    hξζ t (mem_range.1 ht)] with ω hω
  rintro ⟨m, hm, hxm⟩
  refine hxm.trans (le_iSup₂_of_le m hm (le_of_eq ?_))
  rw [sum_congr rfl fun t ht ↦ (hω t (range_mono hm ht)).symm]

end Orthogonality

/-- **The noise of a stochastic approximation converges.** Let `α t` be measurable for `ℱ t`,
with `∑ t < T, α t ^ 2 ≤ C` almost surely for every `T`. Let `ξ t` be measurable for `ℱ (t + 1)`,
with `E[ξ t | ℱ t] = 0` and `E[ξ t ^ 2 | ℱ t] ≤ K`, the latter in the sense of `condLExp`. Then the
partial sums of `α t * ξ t` converge almost surely: they form a martingale bounded in `L²`. -/
theorem ae_exists_tendsto_sum_mul_of_condExp_eq_zero [IsFiniteMeasure P] {α ξ : ℕ → Ω → ℝ}
    {K : ℝ≥0} {C : ℝ} (hα : Adapted ℱ α) (hξ : ∀ t, Measurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_var : ∀ t, P⁻[fun ω ↦ ‖ξ t ω‖ₑ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ K)
    (hα_sq : ∀ᵐ ω ∂P, ∀ T, ∑ t ∈ range T, α t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂P, ∃ s, Tendsto (fun T ↦ ∑ t ∈ range T, α t ω * ξ t ω) atTop (𝓝 s) := by
  have hαm (t : ℕ) : Measurable (α t) := (hα t).mono (ℱ.le t) le_rfl
  have hξm (t : ℕ) : Measurable (ξ t) := (hξ t).mono (ℱ.le _) le_rfl
  -- second moments of the steps and of the noise
  have hα_lint (T : ℕ) :
      ∫⁻ ω, ∑ t ∈ range T, ‖α t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C * P Set.univ := by
    rw [← lintegral_const]
    refine lintegral_mono_ae (hα_sq.mono fun ω hω ↦ ?_)
    simp_rw [Real.enorm_sq_eq_ofReal_sq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal (hω T)
  have hα_lt (t : ℕ) : ∫⁻ ω, ‖α t ω‖ₑ ^ 2 ∂P < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) ((hα_lint (t + 1)).trans_lt (by finiteness))
    exact single_le_sum (f := fun t ↦ ‖α t ω‖ₑ ^ 2) (fun _ _ ↦ bot_le) (self_mem_range_succ t)
  have hζ_lint (t : ℕ) :
      ∫⁻ ω, ‖α t ω * ξ t ω‖ₑ ^ 2 ∂P ≤ K * ∫⁻ ω, ‖α t ω‖ₑ ^ 2 ∂P := by
    simp_rw [eNorm_mul, mul_pow]
    have hG : Measurable[ℱ t] fun ω ↦ ‖α t ω‖ₑ ^ 2 := (measurable_eNorm.pow_const 2).comp (hα t)
    have hZ : AEMeasurable (fun ω ↦ ‖ξ t ω‖ₑ ^ 2) P := ((hξm t).eNorm.pow_const 2).aemeasurable
    rw [← TauCeti.MeasureTheory.lintegral_mul_condLExp (ℱ.le t) hZ hG,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_mono_ae ((hξ_var t).mono fun ω hω ↦ by
      rw [mul_comm (K : ℝ≥0∞)]
      exact mul_le_mul_right hω _)
  have hξ_lt (t : ℕ) : ∫⁻ ω, ‖ξ t ω‖ₑ ^ 2 ∂P < ∞ := by
    rw [← lintegral_condLExp (ℱ.le t)]
    exact (lintegral_mono_ae (hξ_var t)).trans_lt
      (by simpa using ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P Set.univ))
  -- the martingale transform `S T = ∑ t < T, α t ξ t`
  set ζ : ℕ → Ω → ℝ := fun t ↦ α t * ξ t
  set S : ℕ → Ω → ℝ := fun T ω ↦ ∑ t ∈ range T, ζ t ω
  have hζm (t : ℕ) : Measurable[ℱ (t + 1)] (ζ t) :=
    ((hα t).mono (ℱ.mono t.le_succ) le_rfl).mul (hξ t)
  have hζ2 (t : ℕ) : MemLp (ζ t) 2 P :=
    ((hαm t).mul (hξm t)).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2
      ((hζ_lint t).trans_lt (by finiteness [hα_lt t]))
  have hξ2 (t : ℕ) : MemLp (ξ t) 2 P :=
    (hξm t).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (hξ_lt t)
  have hSm (T : ℕ) : Measurable[ℱ T] (S T) :=
    Finset.measurable_sum _ fun t ht ↦ (hζm t).mono (ℱ.mono (mem_range.1 ht)) le_rfl
  have hS2 (T : ℕ) : MemLp (S T) 2 P := memLp_finsetSum _ fun t _ ↦ hζ2 t
  have hζ_mean (T : ℕ) : P[ζ T | ℱ T] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hα T).stronglyMeasurable
      ((hζ2 T).integrable one_le_two) ((hξ2 T).integrable one_le_two), hξ_mean T] with ω h1 h2
    simp [ζ, h1, h2]
  -- the second moments of the martingale are bounded
  have hbdd (T : ℕ) : ∫⁻ ω, ‖S T ω‖ₑ ^ 2 ∂P ≤ K * (ENNReal.ofReal C * P Set.univ) := by
    have hsq : ∫ ω, S T ω ^ 2 ∂P = ∑ t ∈ range T, ∫ ω, ζ t ω ^ 2 ∂P := by
      simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_sum_range_of_condExp_eq_zero
        (fun t ↦ (hζm t).aestronglyMeasurable) hζ2 hζ_mean T
    simp_rw [Real.enorm_sq_eq_ofReal_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hS2 T).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _), hsq,
      ENNReal.ofReal_sum_of_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    calc ∑ t ∈ range T, ENNReal.ofReal (∫ ω, ζ t ω ^ 2 ∂P)
        = ∑ t ∈ range T, ∫⁻ ω, ‖ζ t ω‖ₑ ^ 2 ∂P := by
          refine sum_congr rfl fun t _ ↦ ?_
          simp_rw [Real.enorm_sq_eq_ofReal_sq]
          exact ofReal_integral_eq_lintegral_ofReal (hζ2 t).integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ ∑ t ∈ range T, K * ∫⁻ ω, ‖α t ω‖ₑ ^ 2 ∂P := sum_le_sum fun t _ ↦ hζ_lint t
      _ = K * ∫⁻ ω, ∑ t ∈ range T, ‖α t ω‖ₑ ^ 2 ∂P := by
          rw [← mul_sum, lintegral_finsetSum _ fun t _ ↦ (hαm t).eNorm.pow_const 2]
      _ ≤ K * (ENNReal.ofReal C * P Set.univ) := mul_le_mul_right (hα_lint T) _
  have hL2 : ⨆ T, eLpNorm (S T) 2 P < ∞ := by
    refine (iSup_le fun T ↦ ?_).trans_lt (ENNReal.rpow_lt_top_of_nonneg (y := 1 / 2)
      (by norm_num) (by finiteness : K * (ENNReal.ofReal C * P Set.univ) ≠ ∞))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hS2 T).aestronglyMeasurable, ENNReal.toReal_ofNat]
    simp_rw [ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow (hbdd T) (by norm_num)
  have hmart : Martingale S ℱ P :=
    martingale_of_condExp_sub_eq_zero_nat (fun T ↦ (hSm T).stronglyMeasurable)
      (fun T ↦ (hS2 T).integrable one_le_two) fun T ↦ by
        have h : S (T + 1) - S T = ζ T := by
          ext ω
          simp [S, sum_range_succ]
        rw [h]
        exact hζ_mean T
  exact hmart.submartingale.exists_ae_tendsto_of_bdd_eLpNorm one_le_two hL2

end LMLExplore
