/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import LMLExplore.Algebra.Order.Field.Basic

/-!
# Convergence for the `Lᵖ` distance of functions outside `Lᵖ`

Mathlib's `MeasureTheory.Lp.instCompleteSpace` says that `Lᵖ(μ)` is complete for `1 ≤ p`. This file
extends it to sequences of functions whose differences are in `Lᵖ`, though the functions themselves
need not be: a sequence that is Cauchy for `eLpNorm (f m - f n) p μ` converges for it. The
logarithms of the densities of a sequence of measures are such functions: Larsson, Ramdas and Ruf
show that they are Cauchy in `L¹(Q)` along a sequence of vanishing description gain, and identify
their limit with the logarithm of the density of the reverse information projection
[LRR25, proof of Corollary 4.10].

Their argument bounds `∫ min (|u|, u²) dμ` rather than `∫ |u| dμ`, for `u` the difference of two
log-densities. Under a finite measure the two tend to `0` together: `|u| ≤ η + min (|u|, u²) / η`
for every `η ∈ (0, 1]`.

## Main statements

* `MeasureTheory.exists_stronglyMeasurable_tendsto_eLpNorm_sub_of_cauchy`: for `1 ≤ p` and a
  complete normed group `E`, a sequence of almost everywhere strongly measurable functions with
  `eLpNorm (f m - f n) p μ → 0` as `m, n → ∞` has a strongly measurable limit `g` with
  `eLpNorm (f n - g) p μ → 0`.
* `MeasureTheory.tendsto_eLpNorm_one_of_tendsto_lintegral_min_abs_sq`: under a finite measure,
  almost everywhere strongly measurable real functions `g i` with
  `∫⁻ min (|g i|, (g i)²) dμ → 0` tend to `0` in `L¹(μ)`.

## Implementation notes

The differences `f (n + N) - f N`, for an `N` from which the distances are finite, are in `Lᵖ`,
and Cauchy there; their limit in `Lᵖ`, plus `f N`, is the limit of `f`. Adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `42b67fac04b5`, which states it for real
functions and `p = 1`. `tendsto_eLpNorm_one_of_tendsto_lintegral_min_abs_sq` is adapted from the
Cauchy step of `tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr` in the same file, at
commit `d4a60a9b6c32`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {α E : Type*} {m : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α} [NormedAddCommGroup E]

/-- **Completeness for the `Lᵖ` distance**: for `1 ≤ p` and a complete normed group `E`, a
sequence of almost everywhere strongly measurable functions `f n : α → E` that is Cauchy for
`eLpNorm (f m - f n) p μ` converges for it to a strongly measurable function. The functions need
not be in `Lᵖ(μ)`. -/
theorem exists_stronglyMeasurable_tendsto_eLpNorm_sub_of_cauchy [CompleteSpace E] [Fact (1 ≤ p)]
    {f : ℕ → α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n : ℕ × ℕ ↦ eLpNorm (f n.1 - f n.2) p μ) atTop (𝓝 0)) :
    ∃ g : α → E, StronglyMeasurable g ∧ Tendsto (fun n ↦ eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  -- Step 1: from some `N` on, the differences `F n = f (n + N) - f N` are in `Lᵖ`.
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp (h.eventually (gt_mem_nhds zero_lt_one))
  set F : ℕ → α → E := fun n ↦ f (n + N) - f N with hF_def
  have hF (n : ℕ) : MemLp (F n) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((hN (n + N) N (by omega) le_rfl).trans ENNReal.one_lt_top)
  -- Step 2: they are Cauchy in `Lᵖ`, which is complete.
  have h_sub (k l : ℕ) : F k - F l = f (k + N) - f (l + N) := by
    simp only [hF_def, sub_sub_sub_cancel_right]
  have hG : CauchySeq fun n ↦ (hF n).toLp (F n) := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have hshift : Tendsto (fun n : ℕ × ℕ ↦ (n.1 + N, n.2 + N)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact ((tendsto_add_atTop_nat N).comp tendsto_fst).prodMk
        ((tendsto_add_atTop_nat N).comp tendsto_snd)
    refine (h.comp hshift).congr fun n ↦ ?_
    rw [Function.comp_apply, ← h_sub]
    exact eLpNorm_congr_ae (((hF _).coeFn_toLp).sub (hF _).coeFn_toLp).symm
  -- Step 3: the limit `G` of `F` in `Lᵖ`, plus `f N`, is the limit of `f`.
  obtain ⟨G, hG_lim⟩ := cauchySeq_tendsto_of_complete hG
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG_lim
  have hG_meas := Lp.aestronglyMeasurable G
  refine ⟨hG_meas.mk _ + (hf N).mk _,
    hG_meas.stronglyMeasurable_mk.add (hf N).stronglyMeasurable_mk, ?_⟩
  rw [← tendsto_add_atTop_iff_nat N]
  refine hG_lim.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [(hF n).coeFn_toLp, hG_meas.ae_eq_mk, (hf N).ae_eq_mk] with x h1 h2 h3
  rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply, h1, h2, ← h3]
  simp only [hF_def, Pi.sub_apply]
  abel

/-- Under a finite measure, almost everywhere strongly measurable real functions `g i` with
`∫⁻ min (|g i|, (g i)²) dμ → 0` along a filter tend to `0` in `L¹(μ)`. -/
theorem tendsto_eLpNorm_one_of_tendsto_lintegral_min_abs_sq [IsFiniteMeasure μ] {ι : Type*}
    {l : Filter ι} {g : ι → α → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (h : Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (min |g i x| (g i x ^ 2)) ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (g i) 1 μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  -- with `η ∈ (0, 1]` and `η μ(univ) ≤ r / 2`, the bound `|u| ≤ η + min (|u|, u²) / η` gives
  -- `∫ |g i| ≤ r` once `∫ min (|g i|, (g i)²) ≤ η r / 2`
  set c := (μ Set.univ).toReal with hc
  set η : ℝ := min 1 (r / (2 * (c + 1))) with hη_def
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hηc : η * c ≤ r / 2 := by
    have : η * (2 * (c + 1)) ≤ r := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
  have hηr : 0 < η * (r / 2) := by positivity
  filter_upwards [h.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hηr))] with i hi
  calc eLpNorm (g i) 1 μ = ∫⁻ x, ENNReal.ofReal |g i x| ∂μ := by
        simp_rw [eLpNorm_one_eq_lintegral_eNorm (hg i), Real.eNorm_eq_ofReal_abs]
  _ ≤ ∫⁻ x, (ENNReal.ofReal η +
        ENNReal.ofReal η⁻¹ * ENNReal.ofReal (min |g i x| (g i x ^ 2))) ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη.le (by positivity),
      ← div_eq_inv_mul]
    exact ENNReal.ofReal_le_ofReal (LMLExplore.abs_le_add_min_abs_sq_div hη (min_le_left _ _) _)
  _ = ENNReal.ofReal η * μ Set.univ +
        ENNReal.ofReal η⁻¹ * ∫⁻ x, ENNReal.ofReal (min |g i x| (g i x ^ 2)) ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  _ ≤ ENNReal.ofReal η * ENNReal.ofReal c + ENNReal.ofReal η⁻¹ * ENNReal.ofReal (η * (r / 2)) := by
    rw [hc, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    gcongr
  _ = ENNReal.ofReal (η * c + r / 2) := by
    rw [← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hη.le),
      ← ENNReal.ofReal_add (mul_nonneg hη.le ENNReal.toReal_nonneg) (by positivity),
      inv_mul_cancel_left₀ hη.ne']
  _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
  _ ≤ ε := hrε.le

end MeasureTheory
