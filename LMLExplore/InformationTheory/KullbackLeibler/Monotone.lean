/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Measure.CompleteLattice
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# The relative entropy along an increasing sequence of reference measures

The relative entropy `klIntegral μ ν` decreases when the finite measure `ν` increases
(`ProbabilityTheory.klIntegral_anti_right`). Along an increasing sequence of measures `νs n` that
converges to a finite measure `ν` on every measurable set, `klIntegral μ (νs n)` converges to
`klIntegral μ ν` once one of its terms is finite. The limit measure is the supremum of the sequence
in the lattice of measures, and an example is the sum of a series of measures, limit of its partial
sums.

The measure `μ` is s-finite in all the statements.

Some term must be finite: if `μ` is a probability measure on `ℕ` that charges every point and
`νs n` is its restriction to `{k | k < n}`, then `klIntegral μ (νs n) = ⊤` for every `n`, and
`klIntegral μ μ = 0`.

The limit `ν` may also be only σ-finite, but then `klIntegral μ ν` must be assumed to be finite.
Indeed `klIntegral` is never `⊥`: it is `⊤` as soon as the log-likelihood ratio is not integrable,
even if its integral is `-∞`. For the same `μ`, let `νs n` give the mass `exp (1 / μ {k}) * μ {k}`
to the points `k < n` and the mass `μ {k}` to the others. Then `klIntegral μ (νs n) = -n` tends to
`⊥`, while `klIntegral μ ν = ⊤` for the limit `ν`, which is σ-finite. For a finite `ν`, the negative
part of the log-likelihood ratio is always integrable.

## Main statements

* `ProbabilityTheory.tendsto_klIntegral_of_monotone_of_ne_top`: the convergence for a σ-finite
  limit `ν` with `klIntegral μ ν ≠ ⊤`.
* `ProbabilityTheory.tendsto_klIntegral_of_monotone`: the convergence for a finite limit.
* `ProbabilityTheory.tendsto_klIntegral_iSup_of_monotone`: the convergence to
  `klIntegral μ (⨆ n, νs n)`, for a finite supremum.
* `ProbabilityTheory.tendsto_klIntegral_sum_range`: the convergence along the partial sums of a
  series of measures `νs i` to `klIntegral μ (Measure.sum νs)`, for a finite sum.

## Implementation notes

`ProbabilityTheory.tendsto_klIntegral_of_monotone` is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Monotone.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where `μ` is finite and the first term of the
sequence is the finite one. The proof there applies the monotone convergence theorem to the
logarithms of the ratios of the densities of `νs n` and of `νs 0`; the proof here applies it to the
log-likelihood ratios `llr μ (νs n)`, which decrease to `llr μ ν`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {νs : ℕ → Measure Ω}

/-- **The relative entropy along an increasing sequence of measures with a σ-finite limit.** Let
`μ` be an s-finite measure and `νs n` an increasing sequence of measures that converges on every
measurable set to a σ-finite measure `ν`. If `klIntegral μ (νs n) ≠ ⊤` for some `n` and
`klIntegral μ ν ≠ ⊤`, then `klIntegral μ (νs n)` tends to `klIntegral μ ν`. For a finite `ν`, the
last hypothesis is not needed: see `ProbabilityTheory.tendsto_klIntegral_of_monotone`. -/
theorem tendsto_klIntegral_of_monotone_of_ne_top [SFinite μ] [SigmaFinite ν] (hνs : Monotone νs)
    (hν : ∀ s, MeasurableSet s → Tendsto (fun n ↦ νs n s) atTop (𝓝 (ν s)))
    (h_ex : ∃ n, klIntegral μ (νs n) ≠ ⊤) (h : klIntegral μ ν ≠ ⊤) :
    Tendsto (fun n ↦ klIntegral μ (νs n)) atTop (𝓝 (klIntegral μ ν)) := by
  obtain ⟨N, hN⟩ := h_ex
  have hle (n : ℕ) : νs n ≤ ν := Measure.le_of_monotone_of_tendsto hνs hν n
  have (n : ℕ) : SigmaFinite (νs n) := Measure.sigmaFinite_of_le ν (hle n)
  have hNle (n : ℕ) : νs N ≤ νs (n + N) := hνs (Nat.le_add_left N n)
  have hμN : μ ≪ νs N := absolutelyContinuous_of_klIntegral_ne_top hN
  have hμn (n : ℕ) : μ ≪ νs (n + N) := hμN.trans (hNle n).absolutelyContinuous
  have hμν : μ ≪ ν := absolutelyContinuous_of_klIntegral_ne_top h
  -- from the index `N` on, the log-likelihood ratios are between two integrable functions
  have h_int : Integrable (llr μ ν) μ := integrable_llr_of_klIntegral_ne_top h
  have h_int_n (n : ℕ) : Integrable (llr μ (νs (n + N))) μ :=
    integrable_of_le_of_le (measurable_llr _ _).aestronglyMeasurable
      (llr_anti_right (hμn n) (hle _)) (llr_anti_right hμN (hNle n)) h_int
      (integrable_llr_of_klIntegral_ne_top hN)
  rw [← tendsto_add_atTop_iff_nat N, klIntegral_of_ac_of_integrable hμν h_int]
  simp only [klIntegral_of_ac_of_integrable (hμn _) (h_int_n _)]
  refine (continuous_coe_real_ereal.tendsto _).comp
    (integral_tendsto_of_tendsto_of_antitone h_int_n h_int ?_ ?_)
  · filter_upwards [ae_all_iff.2 fun n ↦ llr_anti_right (hμn n)
      (hνs (Nat.add_le_add_right n.le_succ N))] with x hx using antitone_nat_of_succ_le hx
  · filter_upwards [hμν.ae_le (Measure.tendsto_rnDeriv_right_of_monotone (μ := μ) hνs hν),
      Measure.rnDeriv_pos hμν, ae_all_iff.2 fun n ↦
        (hμn n).ae_le (Measure.rnDeriv_anti_right (μ := μ) (hle (n + N)))] with x hx h0 h_anti
    simp only [llr_def]
    rcases eq_or_ne (μ.rnDeriv ν x) ∞ with h_top | h_top
    · -- all the densities are infinite, and all the log-likelihood ratios are `0`
      have h_top_n (n : ℕ) : μ.rnDeriv (νs (n + N)) x = ∞ :=
        top_unique (h_top.symm.trans_le (h_anti n))
      simp [h_top, h_top_n]
    · exact ((ENNReal.tendsto_toReal h_top).comp (hx.comp (tendsto_add_atTop_nat N))).log
        (ENNReal.toReal_ne_zero.2 ⟨h0.ne', h_top⟩)

/-- **The relative entropy along an increasing sequence of measures.** Let `μ` be an s-finite
measure and `νs n` an increasing sequence of measures that converges on every measurable set to a
finite measure `ν`. If `klIntegral μ (νs n) ≠ ⊤` for some `n`, then `klIntegral μ (νs n)` tends to
`klIntegral μ ν`. -/
theorem tendsto_klIntegral_of_monotone [SFinite μ] [IsFiniteMeasure ν] (hνs : Monotone νs)
    (hν : ∀ s, MeasurableSet s → Tendsto (fun n ↦ νs n s) atTop (𝓝 (ν s)))
    (h_ex : ∃ n, klIntegral μ (νs n) ≠ ⊤) :
    Tendsto (fun n ↦ klIntegral μ (νs n)) atTop (𝓝 (klIntegral μ ν)) := by
  refine tendsto_klIntegral_of_monotone_of_ne_top hνs hν h_ex ?_
  obtain ⟨N, hN⟩ := h_ex
  exact ne_top_of_le_ne_top hN
    (klIntegral_anti_right (Measure.le_of_monotone_of_tendsto hνs hν N))

/-- **The relative entropy to the supremum of an increasing sequence of measures.** For an s-finite
measure `μ` and an increasing sequence of measures `νs n` with a finite supremum, if
`klIntegral μ (νs n) ≠ ⊤` for some `n`, then `klIntegral μ (νs n)` tends to
`klIntegral μ (⨆ n, νs n)`. -/
theorem tendsto_klIntegral_iSup_of_monotone [SFinite μ] [IsFiniteMeasure (⨆ n, νs n)]
    (hνs : Monotone νs) (h_ex : ∃ n, klIntegral μ (νs n) ≠ ⊤) :
    Tendsto (fun n ↦ klIntegral μ (νs n)) atTop (𝓝 (klIntegral μ (⨆ n, νs n))) := by
  refine tendsto_klIntegral_of_monotone hνs (fun s hs ↦ ?_) h_ex
  rw [Measure.iSup_apply_of_directed hνs.directed_le hs]
  exact tendsto_atTop_iSup fun m n hmn ↦ hνs hmn s

/-- **The relative entropy to the sum of a series of measures.** For an s-finite measure `μ` and
measures `νs i`, `i ∈ ℕ`, with a finite sum, if `klIntegral μ (∑ i ∈ range n, νs i) ≠ ⊤` for some
`n`, then `klIntegral μ (∑ i ∈ range n, νs i)` tends to `klIntegral μ (Measure.sum νs)`. -/
theorem tendsto_klIntegral_sum_range [SFinite μ] [IsFiniteMeasure (Measure.sum νs)]
    (h_ex : ∃ n, klIntegral μ (∑ i ∈ Finset.range n, νs i) ≠ ⊤) :
    Tendsto (fun n ↦ klIntegral μ (∑ i ∈ Finset.range n, νs i)) atTop
      (𝓝 (klIntegral μ (Measure.sum νs))) := by
  refine tendsto_klIntegral_of_monotone (monotone_nat_of_le_succ fun n ↦ ?_) (fun s hs ↦ ?_) h_ex
  · rw [Finset.sum_range_succ]
    exact Measure.le_add_right le_rfl
  · simpa [Measure.sum_apply _ hs] using ENNReal.tendsto_nat_tsum fun i ↦ νs i s

end ProbabilityTheory
