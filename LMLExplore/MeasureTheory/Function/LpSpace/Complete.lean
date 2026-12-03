/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Completeness for the `Lᵖ` distance of functions outside `Lᵖ`

Mathlib's `MeasureTheory.Lp.instCompleteSpace` says that `Lᵖ(μ)` is complete for `1 ≤ p`. This file
extends it to sequences of functions whose differences are in `Lᵖ`, though the functions themselves
need not be: a sequence that is Cauchy for `eLpNorm (f m - f n) p μ` converges for it. The
logarithms of the densities of a sequence of measures are such functions: Larsson, Ramdas and Ruf
show that they are Cauchy in `L¹(Q)` along a sequence of vanishing description gain, and identify
their limit with the logarithm of the density of the reverse information projection
[LRR25, proof of Corollary 4.10].

## Main statements

* `MeasureTheory.exists_stronglyMeasurable_tendsto_eLpNorm_sub_of_cauchy`: for `1 ≤ p` and a
  complete normed group `E`, a sequence of almost everywhere strongly measurable functions with
  `eLpNorm (f m - f n) p μ → 0` as `m, n → ∞` has a strongly measurable limit `g` with
  `eLpNorm (f n - g) p μ → 0`.

## Implementation notes

The differences `f (n + N) - f N`, for an `N` from which the distances are finite, are in `Lᵖ`,
and Cauchy there; their limit in `Lᵖ`, plus `f N`, is the limit of `f`. Adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `42b67fac04b5`, which states it for real
functions and `p = 1`.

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
    memLp_iff.2 ((hN (n + N) N (by omega) le_rfl).trans ENNReal.one_lt_top)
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

end MeasureTheory
