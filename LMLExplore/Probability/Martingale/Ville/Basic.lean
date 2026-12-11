/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.ExactVille

/-!
# Ville's inequality

For a nonnegative supermartingale `f` indexed by `ℕ` and `c > 0`, Ville's inequality bounds the
probability that `f` ever reaches the level `c`: `μ {ω | ∃ n, c ≤ f n ω} ≤ μ[f 0] / c`. Applied to
exponential supermartingales such as `exp (λ S n - λ ^ 2 σ ^ 2 n / 2)`, it gives concentration
bounds that hold simultaneously for all times (confidence sequences), as used for self-normalized
bounds and the confidence sets of optimistic bandit algorithms.

Ville's inequality for real supermartingales is the case of `ENNReal.ofReal ∘ f` in Ville's
inequality for `ℝ≥0∞`-valued supermartingales
(`ProbabilityTheory.IsENNSupermartingale.measure_exists_le_le`), which needs no integrability. Its
finite-horizon form, a corollary, is the supermartingale counterpart of Doob's maximal inequality
`MeasureTheory.maximal_ineq`, which Mathlib states for submartingales: for a nonnegative
supermartingale the bound is in terms of `μ[f 0]` instead of an integral of `f n`.

## Main results

* `MeasureTheory.Supermartingale.measure_exists_le_le`: **Ville's inequality**, for `0 < c`,
  `μ {ω | ∃ n, c ≤ f n ω} ≤ μ[f 0] / c`.
* `MeasureTheory.Supermartingale.maximal_ineq`: for a nonnegative supermartingale `f`,
  `ε * μ {ω | ε ≤ max_{k ≤ n} f k ω} ≤ μ[f 0]`.

## References

* J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars, 1939.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Theorem 3.9.
-/

public section

open Finset
open scoped NNReal ENNReal ProbabilityTheory

namespace MeasureTheory.Supermartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → ℝ}

/-- **Ville's inequality**: if `f` is an almost everywhere nonnegative supermartingale, then for
`0 < c` the probability that `f` ever reaches `c` is at most `μ[f 0] / c`. This is the case of
`ENNReal.ofReal ∘ f` in Ville's inequality for `ℝ≥0∞`-valued supermartingales,
`ProbabilityTheory.IsENNSupermartingale.measure_exists_le_le`. -/
theorem measure_exists_le_le (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) {c : ℝ}
    (hc : 0 < c) :
    μ {ω | ∃ n, c ≤ f n ω} ≤ ENNReal.ofReal (μ[f 0] / c) := by
  have h := (hf.isENNSupermartingale_ofReal hnonneg).measure_exists_le_le (Set.mem_singleton μ)
    (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable 0) (hnonneg 0),
    ← ENNReal.ofReal_div_of_pos hc] at h
  simpa only [ENNReal.ofReal_le_ofReal_iff', hc.not_ge, or_false] using h

/-- **Maximal inequality for nonnegative supermartingales**: if `f` is an almost everywhere
nonnegative supermartingale, then for all `ε : ℝ≥0` and every horizon `n`,
`ε * μ {ε ≤ max_{k ≤ n} f k} ≤ μ[f 0]`. This is the supermartingale counterpart of Doob's
maximal inequality `MeasureTheory.maximal_ineq`. -/
theorem maximal_ineq (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (ε : ℝ≥0)
    (n : ℕ) :
    ε * μ {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ f k ω} ≤
      ENNReal.ofReal (μ[f 0]) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  have hε_pos : (0 : ℝ) < ε := by positivity
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (by simpa)) (.inl ENNReal.coe_ne_top),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos hε_pos]
  -- The finite-horizon event is contained in the event of Ville's inequality.
  refine (measure_mono fun ω hω ↦ ?_).trans (hf.measure_exists_le_le hnonneg hε_pos)
  rw [Set.mem_ofPred_eq, le_sup'_iff] at hω
  obtain ⟨k, -, hk⟩ := hω
  exact ⟨k, hk⟩

end MeasureTheory.Supermartingale
