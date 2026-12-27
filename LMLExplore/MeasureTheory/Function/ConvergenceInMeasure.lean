/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence in measure along a filter, and approximation by simple functions

Mathlib characterizes convergence in measure of a sequence by subsequences
(`MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff`): under a finite measure, a sequence
converges in measure exactly when every subsequence has a further subsequence that converges almost
everywhere. This file extends the criterion to families indexed by a countably generated filter,
such as `𝓝[>] 1` for a family indexed by a real parameter, through the sequences that tend to the
filter. It is the tool to pass convergence in measure through continuous operations: along an
almost everywhere convergent subsequence, the operation is applied pointwise.

Mathlib's `MeasureTheory.TendstoInMeasure` is for functions on one measure space. For functions
`X i` on spaces that change along a filter, such as a triangular array, the convergence in measure
to a constant `x` is written with the measures of the events `{δ ≤ dist (X i ω) x}`. It holds for
vectors with finitely many coordinates when it holds for each coordinate, and it is preserved by
maps that converge at the constant.

Under a finite measure, the simple functions that approximate a bounded function almost everywhere
converge to it in measure. So a bounded function is close to a simple function with the same bound,
outside a set of small mass.

## Main statements

* `MeasureTheory.tendstoInMeasure_iff_forall_seq_tendstoInMeasure`: convergence in measure along a
  countably generated filter is convergence in measure along every sequence that tends to it.
* `MeasureTheory.tendstoInMeasure_of_forall_seq_exists_subseq_tendsto_ae`: under a finite measure,
  a family that is eventually almost everywhere strongly measurable converges in measure when
  every sequence of indices tending to the filter has a subsequence along which the family
  converges almost everywhere.
* `MeasureTheory.tendsto_measure_le_dist_pi`: on spaces that change along a filter, vectors with
  finitely many coordinates converge in measure to a constant if each coordinate does.
* `MeasureTheory.tendsto_measure_le_dist_comp`: on such spaces, if `X i` converges in measure to
  a constant `x` and `g i z → y` as `i` tends to the filter and `z → x`, then `g i (X i)` converges
  in measure to `y`.
* `MeasureTheory.AEStronglyMeasurable.exists_simpleFunc_measureReal_lt`: under a finite measure, an
  almost everywhere strongly measurable function bounded by `C ≥ 0` almost everywhere is at distance
  less than `ε` of a simple function bounded by `C`, outside a set of mass less than `δ`, for all
  positive `ε` and `δ`.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι}
  {f : ι → α → E} {g : α → E}

/-- Convergence in measure along a countably generated filter is convergence in measure along
every sequence of indices that tends to the filter. -/
theorem tendstoInMeasure_iff_forall_seq_tendstoInMeasure [EDist E] [l.IsCountablyGenerated] :
    TendstoInMeasure μ f l g ↔
      ∀ u : ℕ → ι, Tendsto u atTop l → TendstoInMeasure μ (fun n ↦ f (u n)) atTop g :=
  ⟨fun h _ hu ↦ h.comp hu,
    fun h ε hε ↦ tendsto_iff_seq_tendsto.2 fun u hu ↦ h u hu ε hε⟩

/-- **Convergence in measure from almost everywhere convergent subsequences.** Under a finite
measure, a family indexed by a countably generated filter, almost everywhere strongly measurable
for indices eventually in the filter, converges in measure to `g` when every sequence of indices
tending to the filter has a subsequence along which the family converges to `g` almost
everywhere. -/
theorem tendstoInMeasure_of_forall_seq_exists_subseq_tendsto_ae [PseudoEMetricSpace E]
    [IsFiniteMeasure μ] [l.IsCountablyGenerated]
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : ∀ u : ℕ → ι, Tendsto u atTop l → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (u (ns n)) x) atTop (𝓝 (g x))) :
    TendstoInMeasure μ f l g := by
  refine tendstoInMeasure_iff_forall_seq_tendstoInMeasure.2 fun u hu ↦ ?_
  -- shift the sequence so that every one of its terms is almost everywhere strongly measurable
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hf)
  have hv : TendstoInMeasure μ (fun n ↦ f (u (n + N))) atTop g := by
    refine (exists_seq_tendstoInMeasure_atTop_iff fun n ↦ hN _ (Nat.le_add_left N n)).2
      fun ns hns ↦ ?_
    exact h _ ((hu.comp (tendsto_add_atTop_nat N)).comp hns.tendsto_atTop)
  exact fun ε hε ↦ (tendsto_add_atTop_iff_nat N).1 (hv ε hε)

/-- **Convergence in measure to a constant, coordinate by coordinate**, for vectors `X i` with
finitely many coordinates, defined on spaces that may depend on `i`: if the measure of
`{δ ≤ dist (X i ω k) (x k)}` tends to `0` for every coordinate `k` and every `δ > 0`, the measure of
`{δ ≤ dist (X i ω) x}` tends to `0` for every `δ > 0`. -/
lemma tendsto_measure_le_dist_pi {κ : Type*} [Fintype κ] {F : κ → Type*}
    [∀ k, PseudoMetricSpace (F k)] {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ∀ k, F k} {x : ∀ k, F k}
    (hX : ∀ k, ∀ δ > 0, Tendsto (fun i ↦ P i {ω | δ ≤ dist (X i ω k) (x k)}) l (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun i ↦ P i {ω | δ ≤ dist (X i ω) x}) l (𝓝 0) := by
  have hsum : Tendsto (fun i ↦ ∑ k, P i {ω | δ ≤ dist (X i ω k) (x k)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hX k δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le Finset.univ _)
  by_contra hcon
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
    not_le] at hcon
  exact absurd ((dist_pi_lt_iff hδ).2 hcon) (not_lt.2 hω)

/-- **The continuous mapping theorem for convergence in measure to a constant**, for `X i`
defined on spaces that may depend on `i`, and maps `g i` that may depend on `i` too: if the measure
of `{δ ≤ dist (X i ω) x}` tends to `0` for every `δ > 0`, and `g i z` tends to `y` as `i` tends to
the filter and `z` tends to `x`, the measure of `{δ ≤ dist (g i (X i ω)) y}` tends to `0` for every
`δ > 0`. For one map `g`, continuous at `x`, the limit is `y = g x`. -/
lemma tendsto_measure_le_dist_comp {F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E} {x : E}
    (hX : ∀ δ > 0, Tendsto (fun i ↦ P i {ω | δ ≤ dist (X i ω) x}) l (𝓝 0)) {g : ι → E → F} {y : F}
    (hg : Tendsto (fun p : ι × E ↦ g p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 y)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P i {ω | δ ≤ dist (g i (X i ω)) y}) l (𝓝 0) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 hg δ hδ)
  obtain ⟨η, hη, hηq⟩ := Metric.eventually_nhds_iff.1 hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX η hη)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hp] with i hi
  refine measure_mono fun ω hω ↦ ?_
  by_contra hcon
  exact absurd (hpq hi (hηq (not_le.1 hcon))) (not_lt.2 hω)

/-- Under a finite measure, an almost everywhere strongly measurable function bounded by `C ≥ 0`
almost everywhere is at distance less than `ε` of a simple function bounded by `C`, outside a set of
mass less than `δ`, for all positive `ε` and `δ`. -/
theorem AEStronglyMeasurable.exists_simpleFunc_measureReal_lt [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsFiniteMeasure μ] (hg : AEStronglyMeasurable g μ) {C ε δ : ℝ} (hC : 0 ≤ C)
    (hgC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ s : SimpleFunc α E, (∀ x, ‖s x‖ ≤ C) ∧ μ.real {x | ε ≤ ‖g x - s x‖} < δ := by
  have hm := hg.stronglyMeasurable_mk
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ hm.approxBounded C n x) atTop (𝓝 (g x)) := by
    have hmC : ∀ᵐ x ∂μ, ‖hg.mk g x‖ ≤ C := by
      filter_upwards [hg.ae_eq_mk, hgC] with x hx hxC using hx ▸ hxC
    filter_upwards [hg.ae_eq_mk, hm.tendsto_approxBounded_ae hmC] with x hx h
    rwa [hx]
  have h := tendstoInMeasure_iff_measureReal_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (hm.approxBounded C n).stronglyMeasurable.aestronglyMeasurable) hlim) ε hε
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hδ)).exists
  exact ⟨hm.approxBounded C n, hm.norm_approxBounded_le hC n, by simpa only [norm_sub_rev] using hn⟩

end MeasureTheory
