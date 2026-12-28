/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Examples.BipolarRate.Circle
import LMLExplore.EValues.Examples.BipolarRate.Envelope
import LMLExplore.MeasureTheory.Group.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Partitions of blocks of a fixed length do not reach the bipolar rate

The bipolar rate of `Q` against the i.i.d. null of a set `S` is the supremum over the block lengths
`n` of the best rate of the finite partitions of the blocks of `n` observations, the quotient by `n`
of `blockPartitionDivergence Q S n`
(`ProbabilityTheory.bipolarRate_eq_iSup_blockPartitionDivergence_div`). This file computes these
best rates for the coset null of `LMLExplore.EValues.Examples.BipolarRate.Circle`, and shows that no
block length is enough: for `0 < ε < 1`, every one of them is less than the bipolar rate.

The coset null is the set of the mixtures `(1 - ε) U + ε volume` on the circle `UnitAddCircle`, with
`U` the uniform law on a finite coset `x₀ + (1 / N) ℤ`. For `ε ≤ 1` and every `n`,

  `blockPartitionDivergence volume S n = log (1 / (ε ^ n + n ε ^ (n - 1) (1 - ε)))`,

so that the best rate of the blocks of `n ≥ 1` observations is
`log (1 / ε) - (1 / n) log (1 + n (1 - ε) / ε)` for `0 < ε`, while the bipolar rate is
`log (1 / ε)`. One observation, `n = 1`, has the rate `0`. For `ε = 0`, two observations are enough:
the divergence is infinite for `n ≥ 2`. For `ε = 1`, the null is `{volume}` and all the rates are
`0`.

* The lower bound (`ProbabilityTheory.log_inv_le_blockPartitionDivergence_coset_mixtures`) is the
  partition in two cells given by the tuples with pairwise irrational differences.
* The upper bound holds for every null that contains the mixtures `(1 - ε) U + ε Q`, at any
  probability measure `Q`, for probability measures `U` that meet every basic neighbourhood of `Q`
  for the topology of the integrals of bounded measurable functions
  (`ProbabilityTheory.blockPartitionDivergence_le_log_inv_of_forall_exists_mixture`). The coset laws
  do, at Lebesgue measure (`ProbabilityTheory.exists_coset_mixture_forall_abs_integral_sub_le`).

## Main statements

* `ProbabilityTheory.blockPartitionDivergence_coset_mixtures`: the value for the coset null.
* `ProbabilityTheory.blockPartitionDivergence_coset_mixtures_div_lt_bipolarRate`: for `0 < ε < 1`,
  the best rate of the partitions of the blocks of `n` observations is less than the bipolar rate,
  for every `n`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/ExplicitEProcesses/Blocks.lean`
and `EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` (commit `6db2ef6`) in the paper
project `RemyDegenne/evalues_research`. The source states the value for `0 < ε ≤ 1` and `n ≥ 1`,
with the real logarithm and the division by `n`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {ε : ℝ≥0∞}

/-- **The best partitions of the blocks of `n` observations against the coset null**
[EVR26, Note 71, Theorem 5]. For `ε ≤ 1` and every `n`, at Lebesgue measure on the circle and
against the null of the mixtures `(1 - ε) U + ε volume`, with `U` uniform on a coset
`x₀ + (1 / N) ℤ`, the largest divergence on the cells of a partition of the blocks of `n`
observations is `log (1 / (ε ^ n + n ε ^ (n - 1) (1 - ε)))`. For `n ≥ 1`, the best rate of these
partitions is this value divided by `n`. It is `0` for `n = 1`. -/
theorem blockPartitionDivergence_coset_mixtures (hε : ε ≤ 1) (n : ℕ) :
    blockPartitionDivergence volume {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
        (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)} n =
      ENNReal.log (ε ^ n + n * ε ^ (n - 1) * (1 - ε))⁻¹ := by
  refine le_antisymm (blockPartitionDivergence_le_log_inv_of_forall_exists_mixture hε
    (𝓤 := {uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
      (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} | (x₀ : UnitAddCircle) (N : ℕ)}) ?_ ?_
    (fun k g hg hgb δ hδ ↦ ?_) n) (log_inv_le_blockPartitionDivergence_coset_mixtures hε n)
  · rintro _ ⟨x₀, N, rfl⟩
    exact isProbabilityMeasure_uniformOn (UnitAddCircle.finite_coset x₀ N) ⟨x₀, by simp⟩
  · rintro _ ⟨x₀, N, rfl⟩
    exact ⟨x₀, N, rfl⟩
  · simpa using exists_coset_mixture_forall_abs_integral_sub_le (ε := 0) zero_le_one hg hgb hδ

/-- **Blocks of a fixed length are not enough**, a part of [EVR26, Note 71, Theorem 5]. For
`0 < ε < 1` and every block length `n`, the best rate of the partitions of the blocks of `n`
observations, at Lebesgue measure on the circle and against the null of the mixtures
`(1 - ε) U + ε volume`, with `U` uniform on a coset `x₀ + (1 / N) ℤ`, is less than the bipolar rate,
which is `log (1 / ε)` (`ProbabilityTheory.bipolarRate_coset_mixtures`). For `n = 0`, the quotient
is `0`. -/
theorem blockPartitionDivergence_coset_mixtures_div_lt_bipolarRate (hε0 : ε ≠ 0) (hε : ε < 1)
    (n : ℕ) :
    blockPartitionDivergence volume {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
        (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)} n / n <
      bipolarRate volume {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
        (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using bipolarRate_coset_mixtures_pos hε
  rw [blockPartitionDivergence_coset_mixtures hε.le, bipolarRate_coset_mixtures hε.le,
    EReal.div_lt_iff (by exact_mod_cast hn) (EReal.natCast_ne_top n), mul_comm (ENNReal.log ε⁻¹),
    ← ENNReal.log_pow, ← ENNReal.inv_pow]
  refine ENNReal.log_strictMono (ENNReal.inv_lt_inv.2 (ENNReal.lt_add_right ?_ ?_))
  · finiteness
  · simp [hε0, hn.ne', tsub_eq_zero_iff_le, hε]

end ProbabilityTheory
