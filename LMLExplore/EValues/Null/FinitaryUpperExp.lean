/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Polar
public import LMLExplore.MeasureTheory.Constructions.Polish.Semianalytic
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The upper expectation over the finitely supported laws of a null

Let `H` be a set of measures on `𝓧`, the null of one observation. The finitary upper expectation of
a function `g : 𝓧 → ℝ≥0∞` is the largest mean of `g` under the members of `H` carried by a finite
set, `ProbabilityTheory.upperExp {μ ∈ H | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} g`. These means are finite
sums, so that no measurability of `g` is needed.

In a sequential experiment, the largest mean that can be reached in one more round, from each
history `z`, is the finitary upper expectation of a function `y ↦ u (z, y)`. It is not a Borel
function of `z` in general, even for a Borel function `u`. This file shows that it is an upper
semianalytic function of `z` as soon as `u` is upper semianalytic, when the members of `H` with at
most `n` atoms have weights and locations that form an analytic set, for every `n`. Backward
inductions over several rounds thus stay in the class of the upper semianalytic functions. The
continuation envelope of an e-process, whose upper semianalyticity is [Cle26b, Proposition 3], is
the result of such an induction.

## Main statements

* `ProbabilityTheory.upperExp_finSupp_eq_iSup_finset`: in a space with measurable singletons, the
  finitary upper expectation is the supremum of the sums `∑ y ∈ s, p y * g y` over the members
  `∑ y ∈ s, p y • δ y` of `H`.
* `ProbabilityTheory.upperSemianalytic_upperExp_finSupp`: on Polish spaces, the finitary upper
  expectation of an upper semianalytic function that depends on a parameter is an upper semianalytic
  function of the parameter.

## Implementation notes

The hypothesis on `H` is that `{(p, x) | ∑ i, p i • δ (x i) ∈ H}` is analytic in
`(Fin n → ℝ≥0∞) × (Fin n → 𝓧)` for every `n`. On a Polish space `𝓧` it holds for every
measurable set `H` of measures, by `LMLExplore.measurable_sum_smul_dirac`.

[Cle26b, §4] parametrizes the finite trees of laws over all the rounds, with masks for the stopping
times. Here one round is parametrized at a time, with neither trees nor masks.

This file is adapted from
`Clerico2026Sequential/ForLMLExplore/EValues/EProcess/SemiAnalyticEnvelope.lean` in
`RemyDegenne/Clerico2026Sequential` at commit `d77bc2019d5c3e131ab38271fa9e7ad156007832`.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)}

/-- In a space with measurable singletons, the upper expectation of any function `g` over the
finitely supported members of `H` is the supremum of the sums `∑ y ∈ s, p y * g y` over the members
`∑ y ∈ s, p y • δ y` of `H`. -/
theorem upperExp_finSupp_eq_iSup_finset [MeasurableSingletonClass 𝓧] (H : Set (Measure 𝓧))
    (g : 𝓧 → ℝ≥0∞) :
    upperExp {μ ∈ H | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} g =
      ⨆ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞) (_ : ∑ y ∈ s, p y • Measure.dirac y ∈ H),
        ∑ y ∈ s, p y * g y := by
  refine le_antisymm (upperExp_le_iff.2 fun μ ⟨hμ, s, hs⟩ ↦ ?_)
    (iSup₂_le fun s p ↦ iSup_le fun hp ↦ ?_)
  · have h := Measure.ae_mem_finset_iff.1 (mem_ae_iff.2 hs)
    refine le_iSup₂_of_le s (fun y ↦ μ {y}) (le_iSup_of_le (by rwa [← h]) (le_of_eq ?_))
    simp_rw [lintegral_eq_sum_of_measure_compl_eq_zero hs, mul_comm]
  · refine le_of_eq_of_le ?_ (lintegral_le_upperExp ⟨hp, s, ?_⟩)
    · simp [lintegral_finsetSum_measure, lintegral_smul_measure]
    · simp +contextual [Measure.dirac_apply' _ s.measurableSet.compl]

/-- The upper expectation over the finitely supported members of `H` as a supremum over the number
of atoms, and over their weights `q.1` and locations `q.2`. -/
private theorem upperExp_finSupp_eq_iSup_fin [MeasurableSingletonClass 𝓧] (g : 𝓧 → ℝ≥0∞) :
    upperExp {μ ∈ H | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} g =
      ⨆ (n : ℕ) (q ∈ {q : (Fin n → ℝ≥0∞) × (Fin n → 𝓧) |
        ∑ i, q.1 i • Measure.dirac (q.2 i) ∈ H}), ∑ i, q.1 i * g (q.2 i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun n ↦ iSup₂_le fun q hq ↦ ?_)
  · -- enumerate the finite set that carries the measure
    rw [upperExp_finSupp_eq_iSup_finset]
    refine iSup₂_le fun s p ↦ iSup_le fun hp ↦ ?_
    set e := s.equivFin.symm
    rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e] at hp ⊢
    exact le_iSup_of_le s.card (le_iSup₂_of_le (fun i ↦ p (e i), fun i ↦ e i) hp le_rfl)
  · refine le_of_eq_of_le ?_ (lintegral_le_upperExp ⟨hq, Finset.univ.image q.2, ?_⟩)
    · simp [lintegral_finsetSum_measure, lintegral_smul_measure]
    · simp

/-- **The finitary upper expectation preserves upper semianalytic functions**: let `Z` and `𝓧` be
Polish spaces and `H` a set of measures on `𝓧` such that, for every `n`, the weights and locations
of the members of `H` written with `n` atoms form an analytic set. If `u : Z × 𝓧 → ℝ≥0∞` is upper
semianalytic, then so is the function that maps `z` to the largest mean of `y ↦ u (z, y)` under the
finitely supported members of `H`. -/
theorem upperSemianalytic_upperExp_finSupp {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧] {u : Z × 𝓧 → ℝ≥0∞}
    (hH : ∀ n : ℕ, AnalyticSet {q : (Fin n → ℝ≥0∞) × (Fin n → 𝓧) |
      ∑ i, q.1 i • Measure.dirac (q.2 i) ∈ H}) (hu : UpperSemianalytic u) :
    UpperSemianalytic fun z ↦
      upperExp {μ ∈ H | ∃ s : Finset 𝓧, μ (↑s)ᶜ = 0} fun y ↦ u (z, y) := by
  simp_rw [upperExp_finSupp_eq_iSup_fin]
  refine .iSup fun n ↦ UpperSemianalytic.biSup_right
    (f := fun r : Z × ((Fin n → ℝ≥0∞) × (Fin n → 𝓧)) ↦ ∑ i, r.2.1 i * u (r.1, r.2.2 i)) ?_ (hH n)
  borelize Z
  have hterm (i : Fin n) : UpperSemianalytic
      fun r : Z × ((Fin n → ℝ≥0∞) × (Fin n → 𝓧)) ↦ r.2.1 i * u (r.1, r.2.2 i) :=
    UpperSemianalytic.mul_left_ennreal (hu.comp_continuous
      (g := fun r : Z × ((Fin n → ℝ≥0∞) × (Fin n → 𝓧)) ↦ (r.1, r.2.2 i)) (by fun_prop))
      (by fun_prop)
  simpa only [← Finset.sum_fn] using UpperSemianalytic.finsetSum_ennreal fun i _ ↦ hterm i

end ProbabilityTheory
