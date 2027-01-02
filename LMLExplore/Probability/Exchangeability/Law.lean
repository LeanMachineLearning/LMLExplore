/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Basic
import TauCeti.Probability.DeFinetti.Barycenter

/-!
# Exchangeable laws: integrals of the coordinates, and bounds from the i.i.d. laws

Under an exchangeable law on `ℕ → α` (Tau Ceti's `TauCeti.Probability.ExchangeableLaw`), every
coordinate has the law of the first one, since swapping the coordinates `0` and `i` preserves the
law. In particular, a function of the coordinate `i` is integrable as soon as the same function of
the coordinate `0` is, and on an event invariant under that swap the two functions have the same
integral.

By de Finetti's theorem, an exchangeable probability law on the sequences of a standard Borel space
is a mixture of laws of i.i.d. sequences. So an upper bound for the probability of a measurable
event that holds for all the i.i.d. sequences holds for all the exchangeable ones.

## Main statements

* `TauCeti.Probability.ExchangeableLaw.integrable_comp_eval`: a function of a coordinate of an
  exchangeable sequence is integrable when the same function of the first coordinate is.
* `TauCeti.Probability.ExchangeableLaw.setIntegral_comp_eval_eq_of_preimage_eq`: on an event
  invariant under the swap of the coordinates `0` and `i`, a function of the coordinate `i` has the
  same integral as the same function of the coordinate `0`.
* `TauCeti.Probability.ExchangeableLaw.measure_le_of_forall_infinitePi_le`: for a standard Borel
  space, if a measurable event has probability at most `c` under the law of every i.i.d. sequence,
  it has probability at most `c` under every exchangeable probability law.

## Implementation notes

The bound from the i.i.d. laws is adapted from a step of
`EValuesResearch/Results/DistributionBands/Width.lean` in `RemyDegenne/evalues_research` at commit
`d64e10e`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {ρ : Measure (ℕ → α)}

/-- Under an exchangeable law, a function of the coordinate `i` is integrable when the same
function of the coordinate `0` is. -/
theorem ExchangeableLaw.integrable_comp_eval (hρ : ExchangeableLaw ρ) {f : α → E}
    (hf : Integrable (fun ω ↦ f (ω 0)) ρ) (i : ℕ) : Integrable (fun ω ↦ f (ω i)) ρ := by
  simpa [Function.comp_def] using
    ((hρ.measurePreserving_permReindex (Equiv.swap 0 i)).integrable_comp
      hf.aestronglyMeasurable).2 hf

/-- Under an exchangeable law, on an event invariant under the swap of the coordinates `0` and `i`,
a function of the coordinate `i` has the same integral as the same function of the coordinate
`0`. -/
theorem ExchangeableLaw.setIntegral_comp_eval_eq_of_preimage_eq [NormedSpace ℝ E]
    (hρ : ExchangeableLaw ρ) (f : α → E) {i : ℕ} {s : Set (ℕ → α)}
    (hs : permReindex (Equiv.swap 0 i) ⁻¹' s = s) :
    ∫ ω in s, f (ω i) ∂ρ = ∫ ω in s, f (ω 0) ∂ρ := by
  have hinv : Function.Involutive (permReindex (α := α) (Equiv.swap 0 i)) := fun ω ↦ by
    ext j
    simp
  have h := (hρ.measurePreserving_permReindex (Equiv.swap 0 i)).setIntegral_preimage_emb
    (MeasurableEquiv.ofInvolutive _ hinv (measurable_reindex _)).measurableEmbedding
    (fun ω ↦ f (ω 0)) s
  rw [hs] at h
  simpa using h

/-- **An upper bound for an exchangeable law from the i.i.d. laws.** On a standard Borel space, if a
measurable event of sequences has probability at most `c` under the law of every i.i.d. sequence, it
has probability at most `c` under every exchangeable probability law. -/
theorem ExchangeableLaw.measure_le_of_forall_infinitePi_le [StandardBorelSpace α]
    [IsProbabilityMeasure ρ] (hρ : ExchangeableLaw ρ) {s : Set (ℕ → α)} (hs : MeasurableSet s)
    {c : ℝ≥0∞}
    (h : ∀ ν : Measure α, IsProbabilityMeasure ν → Measure.infinitePi (fun _ : ℕ ↦ ν) s ≤ c) :
    ρ s ≤ c := by
  obtain ⟨π, hπ, -⟩ := hρ.existsUnique_mixingLaw
  rw [hπ, Measure.deFinettiBarycenter_def,
    Measure.bind_apply hs TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable]
  exact lintegral_le_const (ae_of_all _ fun ν ↦ h ν ν.property)

end TauCeti.Probability
