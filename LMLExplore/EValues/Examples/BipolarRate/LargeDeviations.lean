/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.LargeDeviations
public import LMLExplore.EValues.Examples.BipolarRate.Circle
import LMLExplore.EValues.Examples.BipolarRate.Envelope

/-!
# The coset null: the upper probability of every basic neighbourhood tends to one

For a null `T` of probability measures on `Ω`, a measure `Q` on `Ω`, finitely many bounded
measurable functions `g i` on `Ω` and a tolerance `δ`, `ProbabilityTheory.nbhdUpperProb T Q g δ m`
is the upper probability under the null that the empirical measure of `m` observations lies in
the basic neighbourhood of `Q` given by the `g i` and `δ`. For blocks of observations, the
supremum of its exponents per observation over the block lengths and the basic neighbourhoods is
the bipolar rate
(`ProbabilityTheory.iSup_liminf_log_inv_nbhdUpperProb_sampleNull_div_eq_bipolarRate`).

The blocks cannot be replaced by single observations [EVR26, Note 19]. On the circle
`UnitAddCircle`, at Lebesgue measure `volume`, and for `ε ≤ 1`, take the coset null of the
mixtures `(1 - ε) U + ε volume`, with `U` the uniform law on a finite coset `x₀ + (1 / N) ℤ`.
Every basic neighbourhood of `volume` contains a member of the null
(`ProbabilityTheory.exists_coset_mixture_forall_abs_integral_sub_le`), so the upper probability
under the null that the empirical measure of `m` single observations lies in a given basic
neighbourhood of `volume` tends to one: it does not decay. The bipolar rate is `log (1 / ε)`
(`ProbabilityTheory.bipolarRate_coset_mixtures`), which is positive for `ε < 1`.

## Main statements

* `ProbabilityTheory.tendsto_nbhdUpperProb_coset_mixtures_atTop_nhds_one`: for the coset null,
  the upper probability of every basic neighbourhood of Lebesgue measure tends to one.
* `ProbabilityTheory.bipolarRate_coset_mixtures_pos`: for `ε < 1`, the bipolar rate of the coset
  null at Lebesgue measure is positive.

## Implementation notes

The limit is `ProbabilityTheory.tendsto_nbhdUpperProb_atTop_nhds_one`, applied to a member of the
null in the basic neighbourhood of half the tolerance. The statements and proofs are adapted from
`EValuesResearch/Results/RateGame.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. There the upper probability
is stated for blocks of one observation, on `Fin 1 → UnitAddCircle`; here it is stated on the
circle.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ε : ℝ≥0∞}

/-- **For the coset null, the upper probability of a basic neighbourhood tends to one** [EVR26,
Note 19]. For `ε ≤ 1`, finitely many bounded measurable functions `g i` on the circle and
`δ > 0`, the upper probability, under the null of the mixtures `(1 - ε) U + ε volume` with `U`
uniform on a finite coset `x₀ + (1 / N) ℤ`, that the empirical averages of the `g i` over `m`
observations are within `δ` of their integrals under Lebesgue measure tends to one, although the
bipolar rate of the null at Lebesgue measure is `log (1 / ε)`
(`ProbabilityTheory.bipolarRate_coset_mixtures`). -/
theorem tendsto_nbhdUpperProb_coset_mixtures_atTop_nhds_one (hε : ε ≤ 1) {k : ℕ}
    {g : Fin k → UnitAddCircle → ℝ} (hg : ∀ i, Measurable (g i))
    (hgb : ∀ i, ∃ C, ∀ x, |g i x| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (nbhdUpperProb {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
      (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)}
      volume g δ) atTop (𝓝 1) := by
  obtain ⟨P, hP, hPg⟩ := exists_coset_mixture_forall_abs_integral_sub_le hε hg hgb (half_pos hδ)
  have := isProbabilityMeasure_of_mem_coset_mixtures hε hP
  exact tendsto_nbhdUpperProb_atTop_nhds_one
    (fun _ hP' ↦ (isProbabilityMeasure_of_mem_coset_mixtures hε hP').measure_univ.le) hP hg hgb
    (half_lt_self hδ) hPg

/-- **The bipolar rate of the coset null is positive** [EVR26, Note 19]: for `ε < 1`, the bipolar
rate at Lebesgue measure on the circle of the null of the mixtures `(1 - ε) U + ε volume`, with
`U` uniform on a finite coset `x₀ + (1 / N) ℤ`, is positive. It is `log (1 / ε)`
(`ProbabilityTheory.bipolarRate_coset_mixtures`), infinite for `ε = 0`. -/
theorem bipolarRate_coset_mixtures_pos (hε : ε < 1) :
    0 < bipolarRate volume {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
      (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)} := by
  rwa [bipolarRate_coset_mixtures hε.le, ENNReal.zero_lt_log_iff, ENNReal.one_lt_inv]

end ProbabilityTheory
