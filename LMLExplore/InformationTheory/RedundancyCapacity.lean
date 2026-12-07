/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.Divergence.MutualInformation.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Mixture

/-!
# The redundancy–capacity theorem

A Markov kernel `κ : Kernel Θ 𝓨` is a channel, or a parametric model, and a probability measure
`W` on `Θ` is a prior, with Bayes marginal `κ ∘ₘ W`. The capacity of `κ` on a set `s` of
parameters is the largest mutual information `mutualInfo (W ⊗ₘ κ)` over the priors `W` carried by
`s`; the minimax redundancy is the smallest worst-case relative entropy
`⨅ ξ, ⨆ θ ∈ s, klDiv (κ θ) ξ` from the `κ θ` to a measure `ξ` of mass at most one, the regret of
coding, or of betting, with `ξ` against an unknown member of the model. The redundancy–capacity
theorem says that the two agree when a prior attains the capacity and every `κ θ` with `θ ∈ s` is
at finite relative entropy from its Bayes marginal, and that this Bayes marginal then attains the
minimax redundancy.

The bridge is the compensation identity: the average relative entropy from the `κ θ` to `ξ` is the
mutual information plus the relative entropy from `κ ∘ₘ W` to `ξ` (Statlib's
`ProbabilityTheory.klDiv_compProd_prod_eq_mutualInfo_add`, with the conditional divergence written
as an integral). It gives the maximin bound `mutualInfo (W ⊗ₘ κ) ≤ ⨆ θ ∈ s, klDiv (κ θ) ξ` for
every prior and every `ξ`. Conversely, at a prior `W` attaining the capacity, moving `W` a little
towards a point mass `δ θ₀` and comparing with the compensation identity at `ξ = κ ∘ₘ W` shows that
`klDiv (κ θ₀) (κ ∘ₘ W)` is at most the capacity, since the relative entropy from the perturbed Bayes
marginal to `κ ∘ₘ W` is `o(ε)` (`InformationTheory.tendsto_klDiv_mixture_div`): it does not
contribute at first order. This needs no minimax theorem.

Throughout, `Θ` is countable or `𝓨` is countably generated
(`MeasurableSpace.CountableOrCountablyGenerated Θ 𝓨`), so that the relative entropy between
measures on `Θ × 𝓨` built from kernels is the average of the relative entropies of the kernels
(Statlib's `ProbabilityTheory.condKL_eq_lintegral`).

## Main statements

* `ProbabilityTheory.mutualInfo_compProd_eq_lintegral_klDiv`: the mutual information is the average
  relative entropy to the Bayes marginal, `∫⁻ θ, klDiv (κ θ) (κ ∘ₘ W) ∂W`.
* `ProbabilityTheory.lintegral_klDiv_eq_mutualInfo_add`: the compensation identity
  `∫⁻ θ, klDiv (κ θ) ξ ∂W = mutualInfo (W ⊗ₘ κ) + klDiv (κ ∘ₘ W) ξ`.
* `ProbabilityTheory.mutualInfo_compProd_le_iSup_klDiv`: the maximin bound.
* `ProbabilityTheory.klDiv_comp_le_mutualInfo_add_klDiv_mixture_div`: the perturbation inequality,
  at a prior attaining the capacity, `klDiv (κ θ₀) (κ ∘ₘ W)` is at most the capacity plus `1 / ε`
  times the relative entropy from `(1 - ε) • (κ ∘ₘ W) + ε • κ θ₀` to `κ ∘ₘ W`, for `θ₀ ∈ s` and
  `ε ∈ (0, 1]`.
* `ProbabilityTheory.klDiv_comp_le_mutualInfo_of_forall_mutualInfo_le`: at a prior attaining the
  capacity, every `κ θ₀` with `θ₀ ∈ s` at finite relative entropy from the Bayes marginal is at
  relative entropy at most the capacity from it.
* `ProbabilityTheory.iSup_klDiv_comp_eq_mutualInfo`: the worst-case relative entropy to the Bayes
  marginal of a prior attaining the capacity is the capacity.
* `ProbabilityTheory.iInf_iSup_klDiv_eq_mutualInfo`: the redundancy–capacity theorem.

## References

* [CT06] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  §13.1, Theorem 13.1.1.
-/

public section

open MeasureTheory Filter Topology InformationTheory Set MeasurableSpace
open scoped ENNReal

namespace ProbabilityTheory

variable {Θ 𝓨 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨}
  [CountableOrCountablyGenerated Θ 𝓨] {κ : Kernel Θ 𝓨} [IsMarkovKernel κ]

/-- The mutual information of a finite measure `W` and a Markov kernel `κ` is the average, under
`W`, of the relative entropy from `κ θ` to the Bayes marginal `κ ∘ₘ W`. -/
theorem mutualInfo_compProd_eq_lintegral_klDiv (W : Measure Θ) [IsFiniteMeasure W] :
    mutualInfo (W ⊗ₘ κ) = ∫⁻ θ, klDiv (κ θ) (κ ∘ₘ W) ∂W := by
  rw [mutualInfo_compProd_eq_condKL, condKL_eq_lintegral]
  simp only [Kernel.const_apply]

/-- **The compensation identity.** For a probability measure `W`, a Markov kernel `κ` and a
finite measure `ξ`, the average relative entropy from `κ θ` to `ξ` is the mutual information of `W`
and `κ` plus the relative entropy from the Bayes marginal `κ ∘ₘ W` to `ξ`. In particular `κ ∘ₘ W`
minimizes the average relative entropy over the finite measures `ξ`. -/
theorem lintegral_klDiv_eq_mutualInfo_add (W : Measure Θ) [IsProbabilityMeasure W]
    (ξ : Measure 𝓨) [IsFiniteMeasure ξ] :
    ∫⁻ θ, klDiv (κ θ) ξ ∂W = mutualInfo (W ⊗ₘ κ) + klDiv (κ ∘ₘ W) ξ := by
  have := condKL_eq_lintegral (κ := κ) (η := Kernel.const Θ ξ) (μ := W)
  simp only [Kernel.const_apply] at this
  rw [← this, condKL, Measure.compProd_const, klDiv_compProd_prod_eq_mutualInfo_add]

/-- The mutual information of a probability measure `W` carried by `s` and a Markov kernel `κ` is
at most the worst-case relative entropy `⨆ θ ∈ s, klDiv (κ θ) ξ` from the `κ θ` to any finite
measure `ξ`. -/
theorem mutualInfo_compProd_le_iSup_klDiv {s : Set Θ} {W : Measure Θ} [IsProbabilityMeasure W]
    (hW : W sᶜ = 0) (ξ : Measure 𝓨) [IsFiniteMeasure ξ] :
    mutualInfo (W ⊗ₘ κ) ≤ ⨆ θ ∈ s, klDiv (κ θ) ξ :=
  calc mutualInfo (W ⊗ₘ κ) ≤ ∫⁻ θ, klDiv (κ θ) ξ ∂W := by
        rw [lintegral_klDiv_eq_mutualInfo_add]
        exact le_self_add
    _ ≤ ∫⁻ _, ⨆ θ ∈ s, klDiv (κ θ) ξ ∂W := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hW] with θ hθ
        exact le_iSup₂ (f := fun θ (_ : θ ∈ s) ↦ klDiv (κ θ) ξ) θ (by simpa using hθ)
    _ = ⨆ θ ∈ s, klDiv (κ θ) ξ := by simp

/-- **The perturbation inequality.** If a probability measure `W` carried by a measurable set `s`
maximizes the mutual information with a Markov kernel `κ` among the probability measures carried
by `s`, then for every `θ₀ ∈ s` and every `ε ∈ (0, 1]`, the relative entropy from `κ θ₀` to the
Bayes marginal `κ ∘ₘ W` is at most the mutual information of `W` and `κ` plus `1 / ε` times the
relative entropy from the mixture `(1 - ε) • (κ ∘ₘ W) + ε • κ θ₀` to `κ ∘ₘ W`. -/
theorem klDiv_comp_le_mutualInfo_add_klDiv_mixture_div {s : Set Θ} (hs : MeasurableSet s)
    {W : Measure Θ} [IsProbabilityMeasure W] (hW : W sᶜ = 0)
    (h_cap : ∀ W' : Measure Θ, IsProbabilityMeasure W' → W' sᶜ = 0 →
      mutualInfo (W' ⊗ₘ κ) ≤ mutualInfo (W ⊗ₘ κ))
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ s) {ε : ℝ≥0∞} (hε₀ : ε ≠ 0) (hε₁ : ε ≤ 1) :
    klDiv (κ θ₀) (κ ∘ₘ W) ≤
      mutualInfo (W ⊗ₘ κ) + klDiv ((1 - ε) • (κ ∘ₘ W) + ε • κ θ₀) (κ ∘ₘ W) / ε := by
  have hεtop : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε₁
  have hmeas : Measurable fun θ ↦ klDiv (κ θ) (κ ∘ₘ W) := by
    simpa using measurable_klDiv κ (Kernel.const Θ (κ ∘ₘ W))
  -- Step 1: the prior `Wε = (1 - ε) W + ε δ_θ₀` is carried by `s`, with Bayes marginal the mixture
  set Wε := (1 - ε) • W + ε • Measure.dirac θ₀
  have : IsProbabilityMeasure Wε := ⟨by simp [Wε, tsub_add_cancel_of_le hε₁]⟩
  have hWε : Wε sᶜ = 0 := by simp [Wε, hW, Measure.dirac_apply' _ hs.compl, hθ₀]
  have hcomp : κ ∘ₘ Wε = (1 - ε) • (κ ∘ₘ W) + ε • κ θ₀ := by
    rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul, Measure.dirac_bind κ.measurable]
  -- Step 2: the compensation identity at `Wε` and `ξ = κ ∘ₘ W`, and the maximality of `W`
  have hid := lintegral_klDiv_eq_mutualInfo_add (κ := κ) Wε (κ ∘ₘ W)
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas, ← mutualInfo_compProd_eq_lintegral_klDiv, hcomp, smul_eq_mul,
    smul_eq_mul] at hid
  set C := mutualInfo (W ⊗ₘ κ)
  set D := klDiv (κ θ₀) (κ ∘ₘ W)
  set K := klDiv ((1 - ε) • (κ ∘ₘ W) + ε • κ θ₀) (κ ∘ₘ W)
  rcases eq_or_ne C ∞ with hC | hC
  · simp [hC]
  have hC' : (1 - ε) * C + ε * C = C := by
    rw [← add_mul, tsub_add_cancel_of_le hε₁, one_mul]
  have hle : (1 - ε) * C + ε * D ≤ (1 - ε) * C + (ε * C + K) := by
    rw [← add_assoc, hC', hid]
    gcongr
    exact h_cap Wε this hWε
  -- Step 3: cancel `(1 - ε) C` and divide by `ε`
  calc D = ε⁻¹ * (ε * D) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hε₀ hεtop, one_mul]
    _ ≤ ε⁻¹ * (ε * C + K) := by
      gcongr
      exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by finiteness) hC)).1 hle
    _ = C + K / ε := by
      rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hε₀ hεtop, one_mul, ENNReal.div_eq_inv_mul]

/-- If a probability measure `W` carried by a measurable set `s` maximizes the mutual information
with a Markov kernel `κ` among the probability measures carried by `s`, then for every `θ₀ ∈ s`
at finite relative entropy from `κ θ₀` to the Bayes marginal `κ ∘ₘ W`, that relative entropy is at
most the mutual information of `W` and `κ`. -/
theorem klDiv_comp_le_mutualInfo_of_forall_mutualInfo_le {s : Set Θ} (hs : MeasurableSet s)
    {W : Measure Θ} [IsProbabilityMeasure W] (hW : W sᶜ = 0)
    (h_cap : ∀ W' : Measure Θ, IsProbabilityMeasure W' → W' sᶜ = 0 →
      mutualInfo (W' ⊗ₘ κ) ≤ mutualInfo (W ⊗ₘ κ))
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ s) (h_fin : klDiv (κ θ₀) (κ ∘ₘ W) ≠ ∞) :
    klDiv (κ θ₀) (κ ∘ₘ W) ≤ mutualInfo (W ⊗ₘ κ) := by
  -- the divergence of the mixture to `κ ∘ₘ W` is `o(ε)`, so the perturbation inequality gives the
  -- bound in the limit `ε → 0⁺`
  have hlim := (tendsto_klDiv_mixture_div h_fin).const_add (mutualInfo (W ⊗ₘ κ))
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ≥0∞)] with ε hε
  exact klDiv_comp_le_mutualInfo_add_klDiv_mixture_div hs hW h_cap hθ₀ hε.1.ne' hε.2.le

/-- If a probability measure `W` carried by a measurable set `s` attains the capacity, the
largest mutual information with a Markov kernel `κ` among the probability measures carried by `s`,
and every `κ θ` with `θ ∈ s` is at finite relative entropy from the Bayes marginal `κ ∘ₘ W`, then
the largest of these relative entropies is the capacity. -/
theorem iSup_klDiv_comp_eq_mutualInfo {s : Set Θ} (hs : MeasurableSet s)
    {W : Measure Θ} [IsProbabilityMeasure W] (hW : W sᶜ = 0)
    (h_cap : ∀ W' : Measure Θ, IsProbabilityMeasure W' → W' sᶜ = 0 →
      mutualInfo (W' ⊗ₘ κ) ≤ mutualInfo (W ⊗ₘ κ))
    (h_fin : ∀ θ ∈ s, klDiv (κ θ) (κ ∘ₘ W) ≠ ∞) :
    ⨆ θ ∈ s, klDiv (κ θ) (κ ∘ₘ W) = mutualInfo (W ⊗ₘ κ) :=
  le_antisymm (iSup₂_le fun _ hθ ↦
      klDiv_comp_le_mutualInfo_of_forall_mutualInfo_le hs hW h_cap hθ (h_fin _ hθ))
    (mutualInfo_compProd_le_iSup_klDiv hW _)

/-- **The redundancy–capacity theorem** [CT06, Theorem 13.1.1]. If a probability measure `W`
carried by a measurable set `s` attains the capacity, the largest mutual information with a Markov
kernel `κ` among the probability measures carried by `s`, and every `κ θ` with `θ ∈ s` is at finite
relative entropy from the Bayes marginal `κ ∘ₘ W`, then the minimax redundancy
`⨅ ξ, ⨆ θ ∈ s, klDiv (κ θ) ξ` over the measures `ξ` of mass at most one is the capacity. The
infimum is attained at `κ ∘ₘ W` (`ProbabilityTheory.iSup_klDiv_comp_eq_mutualInfo`). -/
theorem iInf_iSup_klDiv_eq_mutualInfo {s : Set Θ} (hs : MeasurableSet s)
    {W : Measure Θ} [IsProbabilityMeasure W] (hW : W sᶜ = 0)
    (h_cap : ∀ W' : Measure Θ, IsProbabilityMeasure W' → W' sᶜ = 0 →
      mutualInfo (W' ⊗ₘ κ) ≤ mutualInfo (W ⊗ₘ κ))
    (h_fin : ∀ θ ∈ s, klDiv (κ θ) (κ ∘ₘ W) ≠ ∞) :
    ⨅ (ξ : Measure 𝓨) (_ : ξ univ ≤ 1), ⨆ θ ∈ s, klDiv (κ θ) ξ = mutualInfo (W ⊗ₘ κ) :=
  le_antisymm ((iInf₂_le (κ ∘ₘ W) (by simp)).trans_eq
      (iSup_klDiv_comp_eq_mutualInfo hs hW h_cap h_fin))
    (le_iInf₂ fun ξ hξ ↦
      have : IsFiniteMeasure ξ := ⟨hξ.trans_lt ENNReal.one_lt_top⟩
      mutualInfo_compProd_le_iSup_klDiv hW ξ)

end ProbabilityTheory
