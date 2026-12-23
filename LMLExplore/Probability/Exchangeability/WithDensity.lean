/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Exchangeability.Basic
import LMLExplore.Probability.Process.PathLaw.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reweighting an exchangeable sequence by a function of its last coordinate and of the others

Let the first `n + 1` coordinates of a process `X` be exchangeable under `μ`, in Tau Ceti's sense
(`TauCeti.Probability.ExchangeableAt`), and let `g` be a nonnegative function of these coordinates
that is symmetric in the first `n` of them. Then the first `n` coordinates are still exchangeable
under the measure of density `g (X 0, …, X n)` with respect to `μ`. The function may treat the last
coordinate apart: an event that compares it with the others tells nothing about their order. This
is the step from `n + 1` to `n` observations in the backward induction that proves the independence
of the conformal p-values of successive observations.

## Main statements

* `TauCeti.Probability.ExchangeableAt.withDensity`: the statement above.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]

/-- If the first `n + 1` coordinates of `X` are exchangeable under `μ` and `g` is a measurable
function of these coordinates invariant under the permutations that fix the last one, then the
first `n` coordinates of `X` are exchangeable under the measure of density `g (X 0, …, X n)` with
respect to `μ`. -/
theorem ExchangeableAt.withDensity {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (h : ExchangeableAt μ X (n + 1)) (hX : ∀ i : Fin (n + 1), AEMeasurable (X i) μ)
    {g : (Fin (n + 1) → α) → ℝ≥0∞} (hg : Measurable g)
    (hg_perm : ∀ σ : Equiv.Perm (Fin (n + 1)), σ (Fin.last n) = Fin.last n →
      ∀ x, g (fun i ↦ x (σ i)) = g x) :
    ExchangeableAt (μ.withDensity fun ω ↦ g fun i ↦ X i ω) X n := by
  intro σ
  have hXn (i : Fin n) : AEMeasurable (X i) μ := hX i.castSucc
  have hac : μ.withDensity (fun ω ↦ g fun i ↦ X i ω) ≪ μ := withDensity_absolutelyContinuous _ _
  ext B hB
  -- `τ` extends `σ` to `Fin (n + 1)` and fixes the last index
  let τ : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquivLast.trans (Equiv.optionCongr σ)).trans finSuccEquivLast.symm
  have hτ (i : Fin n) : τ i.castSucc = (σ i).castSucc := by simp [τ]
  have hτ_last : τ (Fin.last n) = Fin.last n := by simp [τ]
  -- the mass that the reweighted measure gives to an event of the first `n` coordinates
  let Φ : (Fin (n + 1) → α) → ℝ≥0∞ := ((fun x i ↦ x (Fin.castSucc i)) ⁻¹' B).indicator g
  have hΦ : Measurable Φ := hg.indicator (by measurability)
  have hmass (ρ : Equiv.Perm (Fin n)) (ρ' : Equiv.Perm (Fin (n + 1)))
      (hρ : ∀ i, ρ' i.castSucc = (ρ i).castSucc) (hρ_last : ρ' (Fin.last n) = Fin.last n) :
      (μ.withDensity fun ω ↦ g fun i ↦ X i ω) ((fun ω i ↦ X (ρ i) ω) ⁻¹' B) =
        ∫⁻ x, Φ x ∂blockLaw μ X fun i ↦ (ρ' i).val := by
    have hs : NullMeasurableSet ((fun ω i ↦ X (ρ i) ω) ⁻¹' B) μ :=
      (AEMeasurable.of_eval fun i ↦ hXn (ρ i)).nullMeasurable hB
    rw [withDensity_apply₀ _ hs, ← lintegral_indicator₀ hs,
      lintegral_blockLaw (fun i ↦ hX (ρ' i)) hΦ.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : (fun i ↦ X (ρ i) ω) ∈ B <;>
      simp [Φ, Set.indicator, hω, hρ, hg_perm ρ' hρ_last fun i ↦ X i ω]
  rw [blockLaw_apply_of_measurable _ _ _ (fun i ↦ (hXn (σ i)).mono_ac hac) hB, prefixLaw_def,
    blockLaw_apply_of_measurable _ _ _ (fun i ↦ (hXn i).mono_ac hac) hB, hmass σ τ hτ hτ_last,
    h τ]
  exact (hmass 1 1 (fun _ ↦ rfl) rfl).symm

end TauCeti.Probability
