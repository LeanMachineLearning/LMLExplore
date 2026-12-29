/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.ConditionalLaws
public import LMLExplore.Probability.Process.QuantileTree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Algebra.BigOperators.Intervals
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.Probability.Martingale.ConditionalLaws

/-!
# Chaining over the quantiles of the past observations

Let `X` be a sequence of observations in a linear order, adapted to a filtration `ℱ`, with
conditional laws `G` (`ProbabilityTheory.HasCondLaws`) and an arbitrary dependence on the past. For
a set `B` and the observations of index `s ∈ [n, t)`, let `N` be the number of those in `B` and `A`
the sum of their conditional probabilities `G s B`. This file bounds `|N - A|` for the half-lines
`B = {y | y ≤ v}`, uniformly in the time `t ≥ n` and in the point `v`, by a quantity that is
computed from the observations. The times are cut into *epochs*, and the observations of index
`s ≥ n` are those of one epoch. The sum of the bounds of the dyadic epochs `2 ^ m ≤ s < 2 ^ (m + 1)`
gives a bound for all the observations, uniformly in the time `t ≥ 0` and in the point. It is the
half-width, multiplied by `t`, of time-uniform confidence bands for distribution functions under
arbitrary dependence (`LMLExplore/EValues/Confidence/Band/Chaining.lean`).

For one set that is known at the time `n`, the inequality of
`ProbabilityTheory.HasCondLaws.measure_inter_exists_mul_sum_indicator_add_le_mul_add_abs_sub_le`
gives `|N - A| < e(N)` for all the times `t ≥ n`, except with probability at most `2 exp (-ℓ)`, for
the explicit function `e(N) = (lam N + ℓ) / (1 - exp (-lam)) - N`
(`ProbabilityTheory.countDeviationBound`). The half-lines are cut by the tree of the quantiles of
the first `n` observations (`LMLExplore/Probability/Process/QuantileTree.lean`), which is known at
the time `n`: with `v_j` the largest point of the level `j` that is at most `v`, the interval
`(v_r, v]` is the disjoint union of the links `(v_{j-1}, v_j]`, `r < j ≤ J`, and of `(v_J, v]`,
which is a part of a cell of the level `J`. The bound for `v` is the sum of the bounds of its links
and of its cell (`ProbabilityTheory.quantileChainBound`). There are at most `2 ^ (j - 1)` links of
the level `j` and `2 ^ J` cells, so that a union bound over them is a union bound over all the
points `v`.

## Main definitions

* `ProbabilityTheory.countDeviationBound lam ℓ N`: the bound `(lam N + ℓ) / (1 - exp (-lam)) - N`
  for one set.
* `ProbabilityTheory.quantileChainBound x n r J lam ℓ lam' ℓ' t v`: the bound for the levels above
  `r`, with any parameters `lam j` and `ℓ j` for the links of the level `j`, and `lam'` and `ℓ'` for
  the cells.
* `ProbabilityTheory.quantileLinkExponent δ j`, `ProbabilityTheory.quantileCellExponent δ J`: the
  exponents `log (2 ^ j j (j + 1) / δ)` and `log (2 ^ J (J + 1) / δ)`, for which the error
  probabilities of all the links and cells add up to at most `δ`.
* `ProbabilityTheory.epochChainBound x n K r J δ t v`: the bound `quantileChainBound` with these
  exponents, and with the parameters `lam` tuned for an epoch of `K` observations.
* `ProbabilityTheory.dyadicChainBound δ x t v`: the bound for the first `t` observations, `1` plus
  the sum over the epochs `2 ^ m ≤ s < 2 ^ (m + 1)` that begin before `t` of the smaller of
  `epochChainBound`, with the parameter `δ m`, and of the number of observations of the epoch.

## Main statements

In the namespace `ProbabilityTheory.HasCondLaws`, for an event `S` of the past at the time `n`:

* `measure_inter_exists_countDeviationBound_le_abs_sub_le` [EVR26, Note 66, Lemma 1]: the bound for
  one random set that is known at the time `n`, in any measurable space.
  `measure_inter_exists_add_countDeviationBound_le_le` is its upper side, for `A - N`.
* `measure_inter_exists_quantileChainBound_lt_le`: if `2 ^ J` divides `n`, `r ≤ J` and the
  parameters `lam` are positive, then `|N - A| ≤ quantileChainBound` for the intervals `(v_r, v]`,
  for all the times `t ≥ n` and all the points `v`, except with probability at most
  `∑ j ∈ (r, J], 2 ^ j exp (-ℓ j) + 2 ^ J exp (-ℓ')`, conditionally on the past at the time `n`.
* `measure_inter_exists_epochChainBound_lt_le`, a step of the proof of
  [EVR26, Note 66, Proposition 4]: for `K > 0` and `δ > 0`, the same with `epochChainBound`, except
  with probability at most `δ / (r + 1)`.

In the same namespace, with `|N - A|` for the first `t` observations and the half-line below `v`:

* `measure_exists_dyadicChainBound_lt_le` [EVR26, Note 66, Proposition 4]: for positive numbers
  `δ m`, `|N - A| ≤ dyadicChainBound δ` for all the times `t` and all the points `v`, except with
  probability at most `∑' m, δ m`.
* `measure_exists_dyadicChainBound_lt_le_sum`: at one time `t`, the same for all the points, except
  with probability at most the sum of the `δ m` over the epochs that begin before `t`.

There are two deterministic parts. By
`ProbabilityTheory.abs_sum_indicator_sub_sum_measureReal_le_quantileChainBound`, the bound of an
epoch holds at `v` if the bounds of the links of `v` and of its cell do. By
`ProbabilityTheory.abs_sum_indicator_sub_sum_measureReal_le_dyadicChainBound`, the bound for the
first `t` observations holds at `v` if the bounds of the epochs do. The bound `dyadicChainBound`
only depends on the order of the observations and of the point
(`ProbabilityTheory.dyadicChainBound_congr`): it is invariant under strictly increasing maps
(`ProbabilityTheory.dyadicChainBound_comp_strictMono`) and measurable
(`ProbabilityTheory.measurable_dyadicChainBound`).

## Implementation notes

* The number of observations in a set is a sum of indicators, as in
  `LMLExplore/Probability/Martingale/ConditionalLaws.lean`.
* "Conditionally on the past at the time `n`" is stated through the events `S` of `ℱ n`: a bound
  `P (S ∩ E) ≤ c * P S` for all of them. The case `S = Set.univ` is the bound for `P E`.
* For `r = 0`, the interval `(v_r, v]` is the half-line below `v`, by
  `ProbabilityTheory.quantileRemainder_level_zero`.
* The statements are adapted from `EValuesResearch/Results/DistributionBands/Chaining.lean` in
  `RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 66.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal Finset

namespace ProbabilityTheory

/-! ### The bound for one set -/

section CountDeviationBound

variable {lam ℓ N w : ℝ}

/-- The bound `e(N) = (lam N + ℓ) / (1 - exp (-lam)) - N` for the distance between the number `N` of
the observations in a set and the sum of the conditional probabilities of this set [EVR26, Note 66,
Lemma 1]. It is computed from `N`, with a parameter `lam > 0` and an exponent `ℓ`. -/
noncomputable def countDeviationBound (lam ℓ N : ℝ) : ℝ :=
  (lam * N + ℓ) / (1 - exp (-lam)) - N

/-- The value of the bound `countDeviationBound lam ℓ N`. -/
lemma countDeviationBound_def (lam ℓ N : ℝ) :
    countDeviationBound lam ℓ N = (lam * N + ℓ) / (1 - exp (-lam)) - N := (rfl)

/-- For `lam > 0`, `countDeviationBound lam ℓ N ≤ w` if and only if
`lam N + ℓ ≤ (1 - exp (-lam)) (N + w)`. -/
lemma countDeviationBound_le_iff (hlam : 0 < lam) :
    countDeviationBound lam ℓ N ≤ w ↔ lam * N + ℓ ≤ (1 - exp (-lam)) * (N + w) := by
  have h : 0 < 1 - exp (-lam) := by simpa using hlam
  rw [countDeviationBound_def, sub_le_iff_le_add', div_le_iff₀' h]

/-- For `lam > 0`, the bound `countDeviationBound lam ℓ N` is nondecreasing in the number `N` of
observations. -/
lemma monotone_countDeviationBound (hlam : 0 < lam) (ℓ : ℝ) :
    Monotone (countDeviationBound lam ℓ) := by
  intro N N' h
  have h1 : 0 < 1 - exp (-lam) := by simpa using hlam
  rw [countDeviationBound_le_iff hlam, countDeviationBound_def, add_sub_left_comm, mul_add,
    mul_div_cancel₀ _ h1.ne']
  nlinarith [add_one_le_exp (-lam)]

/-- The bound `countDeviationBound lam ℓ N` is nonnegative for `lam > 0`, `ℓ ≥ 0` and `N ≥ 0`. -/
lemma countDeviationBound_nonneg (hlam : 0 < lam) (hℓ : 0 ≤ ℓ) (hN : 0 ≤ N) :
    0 ≤ countDeviationBound lam ℓ N := by
  refine le_trans ?_ (monotone_countDeviationBound hlam ℓ hN)
  rw [countDeviationBound_def, mul_zero, zero_add, sub_zero]
  exact div_nonneg hℓ (by simpa using hlam.le)

/-- For `lam > 0`, `ℓ ≥ 0` and `N ≥ 0`, `countDeviationBound lam ℓ N ≤ lam N + ℓ / lam + ℓ` [EVR26,
Note 66, Lemma 1]. -/
lemma countDeviationBound_le (hlam : 0 < lam) (hℓ : 0 ≤ ℓ) (hN : 0 ≤ N) :
    countDeviationBound lam ℓ N ≤ lam * N + ℓ / lam + ℓ := by
  have h1 : lam ≤ (1 - exp (-lam)) * (1 + lam) := by linarith [exp_sub_one_le_mul_exp (-lam)]
  rw [countDeviationBound_le_iff hlam]
  calc lam * N + ℓ
    _ = lam * (N + ℓ / lam) := by field_simp
    _ ≤ (1 - exp (-lam)) * (1 + lam) * (N + ℓ / lam) := by gcongr
    _ = (1 - exp (-lam)) * (N + (lam * N + ℓ / lam + ℓ)) := by field_simp; ring

end CountDeviationBound

section OneSet

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {P : Measure Ω}
  {X : ℕ → Ω → 𝓧} {G : ℕ → Ω → Measure 𝓧} {ℱ : Filtration ℕ mΩ} {n : ℕ} {B : Ω → Set 𝓧}
  {lam : ℝ} {S : Set Ω}

/-- **The bound for one set** [EVR26, Note 66, Lemma 1]. Let `B` be a random set that is known at
the time `n`. Let `N` be the number of the observations of index `s ∈ [n, t)` in `B`, and let `A` be
the sum of their conditional probabilities to be in `B`. For `lam > 0`, an exponent `ℓ` and an event
`S` of the past `ℱ n`, the probability of `S` and of `|N - A| ≥ countDeviationBound lam ℓ N` for
some `t ≥ n` is at most `2 exp (-ℓ) P S`: this is a bound conditionally on the past at the time `n`.
-/
theorem HasCondLaws.measure_inter_exists_countDeviationBound_le_abs_sub_le
    (h : HasCondLaws X G ℱ P)
    (hB : MeasurableSet[(ℱ n).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B q.1}) (hlam : 0 < lam) (ℓ : ℝ)
    (hS : MeasurableSet[ℱ n] S) :
    P (S ∩ {ω | ∃ t ≥ n,
      countDeviationBound lam ℓ (∑ s ∈ Finset.Ico n t, (B ω).indicator 1 (X s ω)) ≤
        |∑ s ∈ Finset.Ico n t, (B ω).indicator 1 (X s ω) -
          ∑ s ∈ Finset.Ico n t, (G s ω).real (B ω)|}) ≤
      ENNReal.ofReal (2 * exp (-ℓ)) * P S := by
  have key := h.measure_inter_exists_mul_sum_indicator_add_le_mul_add_abs_sub_le
    (B := fun _ ↦ B) (fun k hk ↦ MeasurableSpace.prod_mono (ℱ.mono hk) le_rfl _ hB)
    (ℓ := fun _ ↦ ℓ) measurable_const hS hlam.le
  simp only [countDeviationBound_le_iff hlam]
  rwa [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two] at key

/-- **The upper side of the bound for one set** [EVR26, Note 66, Lemma 1, proof]. Let `B` be a
random set that is known at the time `n`. Let `N` be the number of the observations of index
`s ∈ [n, t)` in `B`, and let `A` be the sum of their conditional probabilities to be in `B`. For
`lam > 0`, an exponent `ℓ` and an event `S` of the past `ℱ n`, the probability of `S` and of
`A ≥ N + countDeviationBound lam ℓ N` for some `t ≥ n` is at most `exp (-ℓ) P S`. -/
theorem HasCondLaws.measure_inter_exists_add_countDeviationBound_le_le (h : HasCondLaws X G ℱ P)
    (hB : MeasurableSet[(ℱ n).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B q.1}) (hlam : 0 < lam) (ℓ : ℝ)
    (hS : MeasurableSet[ℱ n] S) :
    P (S ∩ {ω | ∃ t ≥ n, ∑ s ∈ Finset.Ico n t, (B ω).indicator 1 (X s ω) +
      countDeviationBound lam ℓ (∑ s ∈ Finset.Ico n t, (B ω).indicator 1 (X s ω)) ≤
        ∑ s ∈ Finset.Ico n t, (G s ω).real (B ω)}) ≤ ENNReal.ofReal (exp (-ℓ)) * P S := by
  have key := h.measure_inter_exists_add_mul_sum_le_mul_sum_indicator_le
    (B := fun _ ↦ B) (fun k hk ↦ MeasurableSpace.prod_mono (ℱ.mono hk) le_rfl _ hB)
    (ℓ := fun _ ↦ ℓ) measurable_const hS (-lam)
  rw [setLIntegral_const] at key
  refine (measure_mono ?_).trans key
  rintro ω ⟨hωS, t, ht, hle⟩
  refine ⟨hωS, t, ht, ?_⟩
  rw [← le_sub_iff_add_le', countDeviationBound_le_iff hlam] at hle
  linarith

end OneSet

/-! ### The bound for the points of a tree -/

section Chain

variable {α : Type*} [LinearOrder α] {x : ℕ → α} {n r J t : ℕ} {lam ℓ : ℕ → ℝ} {lam' ℓ' : ℝ} {v : α}

/-- **The bound for the levels above `r`** of the tree of the quantiles of the first `n` terms of
`x`, for the terms of index `s ∈ [n, t)` and the point `v`. Let `v_j` be the largest point of the
level `j` that is at most `v`. The bound is the sum of the bounds
`countDeviationBound (lam j) (ℓ j)` for the links `(v_{j-1}, v_j]` of the levels `r < j ≤ J` that
are not empty, that is, with `v_{j-1} < v_j`, and of `N' + countDeviationBound lam' ℓ' N'` for the
cell of `v` of the level `J`, where `N'` is the number of terms in this cell. -/
noncomputable def quantileChainBound (x : ℕ → α) (n r J : ℕ) (lam ℓ : ℕ → ℝ) (lam' ℓ' : ℝ) (t : ℕ)
    (v : α) : ℝ :=
  ∑ j ∈ Finset.Ico r J with quantileFloor x n j v < quantileFloor x n (j + 1) v,
      countDeviationBound (lam (j + 1)) (ℓ (j + 1)) (∑ s ∈ Finset.Ico n t,
        (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)).indicator 1 (x s)) +
    (∑ s ∈ Finset.Ico n t, (quantileCell x n J (quantileIndex x n J v)).indicator 1 (x s) +
      countDeviationBound lam' ℓ' (∑ s ∈ Finset.Ico n t,
        (quantileCell x n J (quantileIndex x n J v)).indicator 1 (x s)))

/-- The value of the bound `quantileChainBound x n r J lam ℓ lam' ℓ' t v`. -/
lemma quantileChainBound_def (x : ℕ → α) (n r J : ℕ) (lam ℓ : ℕ → ℝ) (lam' ℓ' : ℝ) (t : ℕ) (v : α) :
    quantileChainBound x n r J lam ℓ lam' ℓ' t v =
      ∑ j ∈ Finset.Ico r J with quantileFloor x n j v < quantileFloor x n (j + 1) v,
          countDeviationBound (lam (j + 1)) (ℓ (j + 1)) (∑ s ∈ Finset.Ico n t,
            (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)).indicator 1 (x s)) +
        (∑ s ∈ Finset.Ico n t, (quantileCell x n J (quantileIndex x n J v)).indicator 1 (x s) +
          countDeviationBound lam' ℓ' (∑ s ∈ Finset.Ico n t,
            (quantileCell x n J (quantileIndex x n J v)).indicator 1 (x s))) := (rfl)

variable [TopologicalSpace α] [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- **The bound for a point holds if the bounds of its links and of its cell do**, a step of the
proof of [EVR26, Note 66, Proposition 4]. Let `x` be a sequence and let `ν s` be finite measures.
For a set `B`, let `N` be the number of the `s ∈ [n, t)` with `x s ∈ B` and let
`A = ∑ s ∈ [n, t), ν s B`. Let `2 ^ J` divide `n`, `r ≤ J`, `lam' > 0` and `ℓ' ≥ 0`. If
`|N - A| ≤ countDeviationBound (lam j) (ℓ j) N` for the nonempty links `(v_{j-1}, v_j]` of the
levels `r < j ≤ J` and `A ≤ N + countDeviationBound lam' ℓ' N` for the cell of `v` of the level `J`,
then `|N - A| ≤ quantileChainBound x n r J lam ℓ lam' ℓ' t v` for the interval `(v_r, v]`. -/
lemma abs_sum_indicator_sub_sum_measureReal_le_quantileChainBound {ν : ℕ → Measure α}
    [∀ s, IsFiniteMeasure (ν s)] (hJ : 2 ^ J ∣ n) (hrJ : r ≤ J) (hlam' : 0 < lam') (hℓ' : 0 ≤ ℓ')
    (hlink : ∀ j ∈ Finset.Ico r J, quantileFloor x n j v < quantileFloor x n (j + 1) v →
      |∑ s ∈ Finset.Ico n t,
          (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)).indicator 1 (x s) -
        ∑ s ∈ Finset.Ico n t,
          (ν s).real (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v))| ≤
        countDeviationBound (lam (j + 1)) (ℓ (j + 1)) (∑ s ∈ Finset.Ico n t,
          (quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)).indicator 1 (x s)))
    (hcell : ∑ s ∈ Finset.Ico n t, (ν s).real (quantileCell x n J (quantileIndex x n J v)) ≤
      ∑ s ∈ Finset.Ico n t, (quantileCell x n J (quantileIndex x n J v)).indicator 1 (x s) +
        countDeviationBound lam' ℓ' (∑ s ∈ Finset.Ico n t,
          (quantileCell x n J (quantileIndex x n J v)).indicator 1 (x s))) :
    |∑ s ∈ Finset.Ico n t, (quantileRemainder x n r v).indicator 1 (x s) -
      ∑ s ∈ Finset.Ico n t, (ν s).real (quantileRemainder x n r v)| ≤
      quantileChainBound x n r J lam ℓ lam' ℓ' t v := by
  -- the difference is an additive function of the set
  set N : Set α → ℝ := fun B ↦ ∑ s ∈ Finset.Ico n t, B.indicator 1 (x s) with hN
  set A : Set α → ℝ := fun B ↦ ∑ s ∈ Finset.Ico n t, (ν s).real B with hA
  set L : ℕ → Set α := fun j ↦ quantileLink x n (j + 1) (quantileIndex x n (j + 1) v)
  set C : Set α := quantileCell x n J (quantileIndex x n J v)
  have hsum : N (quantileRemainder x n r v) - A (quantileRemainder x n r v) =
      ∑ j ∈ Finset.Ico r J, (N (L j) - A (L j)) +
        (N (quantileRemainder x n J v) - A (quantileRemainder x n J v)) := by
    simp only [hN, hA, ← Measure.dirac_real_apply,
      measureReal_quantileRemainder_eq_sum_add x hJ hrJ v, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Ico n t) (t := Finset.Ico r J)]
    ring
  have hlinks : ∑ j ∈ Finset.Ico r J, |N (L j) - A (L j)| ≤
      ∑ j ∈ Finset.Ico r J with quantileFloor x n j v < quantileFloor x n (j + 1) v,
        countDeviationBound (lam (j + 1)) (ℓ (j + 1)) (N (L j)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    split_ifs with hv
    · exact hlink j hj hv
    · -- the link is empty
      have hLj : L j = ∅ := not_nonempty_iff_eq_empty.1 <|
        (nonempty_quantileLink_quantileIndex_iff
          ((pow_dvd_pow 2 (Finset.mem_Ico.1 hj).2).trans hJ)).not.2 hv
      simp [hN, hA, hLj]
  have hlast : |N (quantileRemainder x n J v) - A (quantileRemainder x n J v)| ≤
      N C + countDeviationBound lam' ℓ' (N C) := by
    have hsub : quantileRemainder x n J v ⊆ C := quantileRemainder_subset_quantileCell x n J v
    have h0 (B : Set α) (s : ℕ) : 0 ≤ B.indicator (1 : α → ℝ) (x s) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hNC : N (quantileRemainder x n J v) ≤ N C := Finset.sum_le_sum fun s _ ↦
      indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) _
    have hAC : A (quantileRemainder x n J v) ≤ A C := Finset.sum_le_sum fun s _ ↦
      measureReal_mono hsub
    refine abs_sub_le_of_nonneg_of_le (Finset.sum_nonneg fun s _ ↦ h0 _ s) ?_
      (Finset.sum_nonneg fun s _ ↦ measureReal_nonneg) (hAC.trans hcell)
    exact hNC.trans (le_add_of_nonneg_right
      (countDeviationBound_nonneg hlam' hℓ' (Finset.sum_nonneg fun s _ ↦ h0 _ s)))
  rw [hsum, quantileChainBound_def]
  exact (abs_add_le _ _).trans
    (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hlinks) hlast)

/-- If the bound `quantileChainBound` fails at some time `t ≥ n` and some point `v`, then the bound
of one of the `2 ^ (j - 1)` links of odd index of a level `r < j ≤ J`, or of one of the `2 ^ J`
cells of the level `J`, fails at some time `t ≥ n`. This is for `2 ^ J` dividing `n`, `r ≤ J` and
`lam' > 0`. The indices of these sets do not depend on `v`. -/
private lemma exists_link_or_exists_cell_of_quantileChainBound_lt {ν : ℕ → Measure α}
    [∀ s, IsFiniteMeasure (ν s)] (hJ : 2 ^ J ∣ n) (hrJ : r ≤ J) (hlam' : 0 < lam') (ht : n ≤ t)
    (hlt : quantileChainBound x n r J lam ℓ lam' ℓ' t v <
      |∑ s ∈ Finset.Ico n t, (quantileRemainder x n r v).indicator 1 (x s) -
        ∑ s ∈ Finset.Ico n t, (ν s).real (quantileRemainder x n r v)|) :
    (∃ j ∈ Finset.Ico r J, ∃ k ∈ Finset.range (2 ^ j), ∃ t ≥ n,
      countDeviationBound (lam (j + 1)) (ℓ (j + 1)) (∑ s ∈ Finset.Ico n t,
          (quantileLink x n (j + 1) (2 * k + 1)).indicator 1 (x s)) ≤
        |∑ s ∈ Finset.Ico n t, (quantileLink x n (j + 1) (2 * k + 1)).indicator 1 (x s) -
          ∑ s ∈ Finset.Ico n t, (ν s).real (quantileLink x n (j + 1) (2 * k + 1))|) ∨
    ∃ k ∈ Finset.range (2 ^ J), ∃ t ≥ n,
      ∑ s ∈ Finset.Ico n t, (quantileCell x n J k).indicator 1 (x s) +
        countDeviationBound lam' ℓ' (∑ s ∈ Finset.Ico n t,
          (quantileCell x n J k).indicator 1 (x s)) ≤
        ∑ s ∈ Finset.Ico n t, (ν s).real (quantileCell x n J k) := by
  by_contra! ⟨hL, hC⟩
  -- the bound of the first cell holds at the time `n`, where all the sums are `0`
  have hℓ' : 0 ≤ ℓ' := by
    by_contra! hneg
    refine (hC 0 (by simp) n le_rfl).not_ge ?_
    simpa [countDeviationBound_le_iff hlam'] using hneg.le
  refine hlt.not_ge (abs_sum_indicator_sub_sum_measureReal_le_quantileChainBound hJ hrJ hlam' hℓ'
    (fun j hj hv ↦ ?_) (hC _ (Finset.mem_range.2 (quantileIndex_lt x n J v)) t ht).le)
  obtain ⟨k, hk, hi⟩ := exists_eq_two_mul_add_one_of_nonempty_quantileLink
    ((nonempty_quantileLink_quantileIndex_iff
      ((pow_dvd_pow 2 (Finset.mem_Ico.1 hj).2).trans hJ)).2 hv)
  rw [hi]
  exact (hL j hj k (Finset.mem_range.2 hk) t ht).le

variable [SecondCountableTopology α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → α}
  {G : ℕ → Ω → Measure α} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {S : Set Ω}

/-- **Chaining over the quantiles of the past.** Let `X` be an adapted sequence of observations in a
linear order, with conditional laws `G` and an arbitrary dependence on the past. In the tree of the
quantiles of the first `n` observations, let `v_r` be the largest point of the level `r` that is at
most `v`. Let `N` be the number of the observations of index `s ∈ [n, t)` in `(v_r, v]`, and let `A`
be the sum of their conditional probabilities to be in it. Let `2 ^ J` divide `n`, `r ≤ J`,
`lam j > 0` for `r < j ≤ J` and `lam' > 0`. For every event `S` of the past `ℱ n`, the probability
of `S` and of `|N - A| > quantileChainBound (X · ω) n r J lam ℓ lam' ℓ' t v` for some time `t ≥ n`
and some point `v` is at most `(∑ j ∈ (r, J], 2 ^ j exp (-ℓ j) + 2 ^ J exp (-ℓ')) P S`. -/
theorem HasCondLaws.measure_inter_exists_quantileChainBound_lt_le (h : HasCondLaws X G ℱ P)
    (hJ : 2 ^ J ∣ n) (hrJ : r ≤ J) (hlam : ∀ j ∈ Finset.Ico r J, 0 < lam (j + 1))
    (hlam' : 0 < lam') (hS : MeasurableSet[ℱ n] S) :
    P (S ∩ {ω | ∃ t ≥ n, ∃ v, quantileChainBound (X · ω) n r J lam ℓ lam' ℓ' t v <
      |∑ s ∈ Finset.Ico n t, (quantileRemainder (X · ω) n r v).indicator 1 (X s ω) -
        ∑ s ∈ Finset.Ico n t, (G s ω).real (quantileRemainder (X · ω) n r v)|}) ≤
      ENNReal.ofReal (∑ j ∈ Finset.Ico r J, 2 ^ (j + 1) * exp (-ℓ (j + 1)) +
        2 ^ J * exp (-ℓ')) * P S := by
  -- the links and the cells of a given index are known at the time `n`
  have hX (s : ℕ) (hs : s < n) : Measurable[(ℱ n).prod inferInstance] fun q : Ω × α ↦ X s q.1 :=
    ((h.measurable s).mono (ℱ.mono hs) le_rfl).comp measurable_fst
  have hL (j : ℕ) (hj : j ∈ Finset.Ico r J) (k : ℕ) :=
    h.measure_inter_exists_countDeviationBound_le_abs_sub_le
      (B := fun ω ↦ quantileLink (X · ω) n (j + 1) (2 * k + 1))
      (measurableSet_mem_quantileLink hX measurable_snd _ _) (hlam j hj) (ℓ (j + 1)) hS
  have hC (k : ℕ) := h.measure_inter_exists_add_countDeviationBound_le_le
    (B := fun ω ↦ quantileCell (X · ω) n J k)
    (measurableSet_mem_quantileCell hX measurable_snd _ _) hlam' ℓ' hS
  have hpow (m : ℕ) (a : ℝ) :
      ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2 ^ m * a) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two]
    simp
  calc
    _ ≤ ∑ j ∈ Finset.Ico r J, ∑ _k ∈ Finset.range (2 ^ j),
            ENNReal.ofReal (2 * exp (-ℓ (j + 1))) * P S +
          ∑ _k ∈ Finset.range (2 ^ J), ENNReal.ofReal (exp (-ℓ')) * P S := by
      -- the union bound over the links and the cells
      refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add
        ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj ↦
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hL j hj k)))
        ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hC k))))
      filter_upwards [ae_all_iff.2 h.ae_isProbabilityMeasure] with ω hω ⟨hωS, t, ht, v, hlt⟩
      rcases exists_link_or_exists_cell_of_quantileChainBound_lt hJ hrJ hlam' ht hlt with
        ⟨j, hj, k, hk, hfail⟩ | ⟨k, hk, hfail⟩
      · exact .inl (mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨k, hk, hωS, hfail⟩⟩)
      · exact .inr (mem_iUnion₂.2 ⟨k, hk, hωS, hfail⟩)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hpow,
        ← Finset.sum_mul, ← add_mul, ← pow_succ]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]

end Chain

/-! ### The bound for one epoch, with a given error probability -/

section Epoch

variable {δ : ℝ} {j r J : ℕ}

/-- The exponent `log (2 ^ j j (j + 1) / δ)` of the bound of a link of the level `j ≥ 1`, in an
epoch of error probability `δ` [EVR26, Note 66, Section 2]. The bounds of the `2 ^ (j - 1)` links of
the level `j`, which fail with probability at most `2 exp (-ℓ)` each, have the total error
probability `δ / (j (j + 1))`. -/
noncomputable def quantileLinkExponent (δ : ℝ) (j : ℕ) : ℝ := log (2 ^ j * (j * (j + 1)) / δ)

/-- The exponent `log (2 ^ J (J + 1) / δ)` of the bound of a cell of the last level `J`, in an epoch
of error probability `δ` [EVR26, Note 66, Section 2]. The bounds of the `2 ^ J` cells, which fail
with probability at most `exp (-ℓ)` each, have the total error probability `δ / (J + 1)`. -/
noncomputable def quantileCellExponent (δ : ℝ) (J : ℕ) : ℝ := log (2 ^ J * (J + 1) / δ)

/-- The value of the exponent `quantileLinkExponent δ j`. -/
lemma quantileLinkExponent_def (δ : ℝ) (j : ℕ) :
    quantileLinkExponent δ j = log (2 ^ j * (j * (j + 1)) / δ) := (rfl)

/-- The value of the exponent `quantileCellExponent δ J`. -/
lemma quantileCellExponent_def (δ : ℝ) (J : ℕ) :
    quantileCellExponent δ J = log (2 ^ J * (J + 1) / δ) := (rfl)

/-- For `δ > 0` and `j ≠ 0`, `exp (-quantileLinkExponent δ j) = δ / (2 ^ j j (j + 1))`. -/
lemma exp_neg_quantileLinkExponent (hδ : 0 < δ) (hj : j ≠ 0) :
    exp (-quantileLinkExponent δ j) = δ / (2 ^ j * (j * (j + 1))) := by
  rw [quantileLinkExponent_def, ← log_inv, inv_div, exp_log (by positivity)]

/-- For `δ > 0`, `exp (-quantileCellExponent δ J) = δ / (2 ^ J (J + 1))`. -/
lemma exp_neg_quantileCellExponent (hδ : 0 < δ) (J : ℕ) :
    exp (-quantileCellExponent δ J) = δ / (2 ^ J * (J + 1)) := by
  rw [quantileCellExponent_def, ← log_inv, inv_div, exp_log (by positivity)]

/-- The exponent `quantileLinkExponent δ j` is positive for `j ≠ 0` and `0 < δ < j + 1`. -/
lemma quantileLinkExponent_pos (hδ : 0 < δ) (hj : j ≠ 0) (hδj : δ < j + 1) :
    0 < quantileLinkExponent δ j := by
  refine log_pos ((one_lt_div hδ).2 (hδj.trans_le ?_))
  have hj1 : (1 : ℝ) ≤ j := mod_cast Nat.one_le_iff_ne_zero.2 hj
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hj1)

/-- The exponent `quantileCellExponent δ J` is positive for `0 < δ < J + 1`. -/
lemma quantileCellExponent_pos (hδ : 0 < δ) (hδJ : δ < J + 1) : 0 < quantileCellExponent δ J :=
  log_pos ((one_lt_div hδ).2 (hδJ.trans_le
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))))

/-- **The error probabilities of the links and of the cells** of the levels above `r`, for `δ > 0`
and `r ≤ J`: with the exponents `quantileLinkExponent δ` and `quantileCellExponent δ J`, their sum
`∑ j ∈ (r, J], 2 ^ j exp (-ℓ j) + 2 ^ J exp (-ℓ')` is `δ / (r + 1)`. -/
lemma sum_two_pow_mul_exp_neg_quantileLinkExponent_add (hδ : 0 < δ) (hrJ : r ≤ J) :
    ∑ j ∈ Finset.Ico r J, 2 ^ (j + 1) * exp (-quantileLinkExponent δ (j + 1)) +
      2 ^ J * exp (-quantileCellExponent δ J) = δ / (r + 1) := by
  have hterm (j : ℕ) : 2 ^ (j + 1) * exp (-quantileLinkExponent δ (j + 1)) =
      δ * ((j + 1 : ℝ) * (j + 2))⁻¹ := by
    rw [exp_neg_quantileLinkExponent hδ j.succ_ne_zero]
    push_cast
    field_simp
    ring
  simp only [hterm, exp_neg_quantileCellExponent hδ]
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hrJ, LMLExplore.sum_range_inv_add_one_mul_add_two,
    LMLExplore.sum_range_inv_add_one_mul_add_two]
  field_simp
  ring

variable {α : Type*} [LinearOrder α]

/-- **The bound for one epoch** and for the levels above `r` of the tree of the quantiles of the
first `n` terms of `x`, at the time `t` and the point `v`, with the parameter `δ` for the error
probability [EVR26, Note 66, (2)]. It is the bound `quantileChainBound` with the exponents
`ℓ j = quantileLinkExponent δ j` and `ℓ' = quantileCellExponent δ J`, and with the parameters
`lam j = √(2 ℓ j 2 ^ j / K)` and `lam' = √(2 ℓ' 2 ^ J / K)`. These are tuned for an epoch of `K`
observations, of which a proportion of order `2 ^ (-j)` is in a link or in a cell of the level `j`.
-/
noncomputable def epochChainBound (x : ℕ → α) (n : ℕ) (K : ℝ) (r J : ℕ) (δ : ℝ) (t : ℕ) (v : α) :
    ℝ :=
  quantileChainBound x n r J (fun j ↦ √(2 * quantileLinkExponent δ j * 2 ^ j / K))
    (quantileLinkExponent δ) √(2 * quantileCellExponent δ J * 2 ^ J / K) (quantileCellExponent δ J)
    t v

/-- The bound `epochChainBound x n K r J δ t v` is the bound `quantileChainBound` with the
parameters of an epoch of `K` observations and of the error probability `δ`. -/
lemma epochChainBound_def (x : ℕ → α) (n : ℕ) (K : ℝ) (r J : ℕ) (δ : ℝ) (t : ℕ) (v : α) :
    epochChainBound x n K r J δ t v =
      quantileChainBound x n r J (fun j ↦ √(2 * quantileLinkExponent δ j * 2 ^ j / K))
        (quantileLinkExponent δ) √(2 * quantileCellExponent δ J * 2 ^ J / K)
        (quantileCellExponent δ J) t v := (rfl)

/-- **The bound for one epoch**, a step of the proof of [EVR26, Note 66, Proposition 4]. Let `X` be
an adapted sequence of observations in a linear order, with conditional laws `G` and an arbitrary
dependence on the past. In the tree of the quantiles of the first `n` observations, let `v_r` be the
largest point of the level `r` that is at most `v`. Let `N` be the number of the observations of
index `s ∈ [n, t)` in `(v_r, v]`, and let `A` be the sum of their conditional probabilities to be in
it. Let `2 ^ J` divide `n`, `r ≤ J`, `K > 0` and `δ > 0`. For every event `S` of the past `ℱ n`, the
probability of `S` and of `|N - A| > epochChainBound (X · ω) n K r J δ t v` for some time `t ≥ n`
and some point `v` is at most `δ / (r + 1) P S`, hence at most `δ P S`. For `r = 0`, the interval
`(v_r, v]` is the half-line below `v`, by `ProbabilityTheory.quantileRemainder_level_zero`. -/
theorem HasCondLaws.measure_inter_exists_epochChainBound_lt_le [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → α}
    {G : ℕ → Ω → Measure α} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (h : HasCondLaws X G ℱ P)
    {n : ℕ} (hJ : 2 ^ J ∣ n) (hrJ : r ≤ J) {K : ℝ} (hK : 0 < K) (hδ : 0 < δ) {S : Set Ω}
    (hS : MeasurableSet[ℱ n] S) :
    P (S ∩ {ω | ∃ t ≥ n, ∃ v, epochChainBound (X · ω) n K r J δ t v <
      |∑ s ∈ Finset.Ico n t, (quantileRemainder (X · ω) n r v).indicator 1 (X s ω) -
        ∑ s ∈ Finset.Ico n t, (G s ω).real (quantileRemainder (X · ω) n r v)|}) ≤
      ENNReal.ofReal (δ / (r + 1)) * P S := by
  rcases le_or_gt (r + 1 : ℝ) δ with hδr | hδr
  · -- the bound is trivial
    refine (measure_mono inter_subset_left).trans (le_mul_of_one_le_left zero_le ?_)
    exact ENNReal.one_le_ofReal.2 ((one_le_div (by positivity)).2 hδr)
  have hcast {j : ℕ} (hj : r ≤ j) : δ < j + 1 := hδr.trans_le (by gcongr)
  have hlink (j : ℕ) (hj : j ∈ Finset.Ico r J) : 0 < quantileLinkExponent δ (j + 1) :=
    quantileLinkExponent_pos hδ j.succ_ne_zero (hcast ((Finset.mem_Ico.1 hj).1.trans j.le_succ))
  have hcell : 0 < quantileCellExponent δ J := quantileCellExponent_pos hδ (hcast hrJ)
  simp only [epochChainBound_def]
  refine (h.measure_inter_exists_quantileChainBound_lt_le hJ hrJ (fun j hj ↦ ?_) ?_ hS).trans_eq ?_
  · have := hlink j hj
    positivity
  · positivity
  · rw [sum_two_pow_mul_exp_neg_quantileLinkExponent_add hδ hrJ]

end Epoch

/-! ### The bound for all the times

The times are cut into the *dyadic epochs* `2 ^ m ≤ s < 2 ^ (m + 1)`. The bound for the first `t`
observations is the sum of the bounds of the epochs that begin before `t`, and of `1` for the
observation of index `0`. -/

section Dyadic

variable {α : Type*} [LinearOrder α] {δ : ℕ → ℝ} {x : ℕ → α} {t : ℕ} {v : α}

/-- **The bound for all the epochs** [EVR26, Note 66, Section 2]. For the first `t` terms of a
sequence `x` and the half-line below `v`, it is `1` plus a sum over the epochs
`2 ^ m ≤ s < 2 ^ (m + 1)` with `2 ^ m < t`, that is, `m < Nat.clog 2 t`. The term of the epoch `m`
is the smaller of the number of its indices `s < t` and of the bound `epochChainBound`, for the tree
of the quantiles of the first `2 ^ m` terms, with `⌈m / 2⌉` levels, and the parameter `δ m` for the
error probability. -/
noncomputable def dyadicChainBound (δ : ℕ → ℝ) (x : ℕ → α) (t : ℕ) (v : α) : ℝ :=
  1 + ∑ m ∈ Finset.range (Nat.clog 2 t),
    min (#(Finset.Ico (2 ^ m) (min t (2 ^ (m + 1)))) : ℝ)
      (epochChainBound x (2 ^ m) (2 ^ m) 0 ((m + 1) / 2) (δ m) (min t (2 ^ (m + 1))) v)

/-- The value of the bound `dyadicChainBound δ x t v`. -/
lemma dyadicChainBound_def (δ : ℕ → ℝ) (x : ℕ → α) (t : ℕ) (v : α) :
    dyadicChainBound δ x t v = 1 + ∑ m ∈ Finset.range (Nat.clog 2 t),
      min (#(Finset.Ico (2 ^ m) (min t (2 ^ (m + 1)))) : ℝ)
        (epochChainBound x (2 ^ m) (2 ^ m) 0 ((m + 1) / 2) (δ m) (min t (2 ^ (m + 1))) v) := (rfl)

/-- The bound for the first `t` terms is at most `t`, for `t ≠ 0`. -/
lemma dyadicChainBound_le_natCast (δ : ℕ → ℝ) (x : ℕ → α) (ht : t ≠ 0) (v : α) :
    dyadicChainBound δ x t v ≤ t := by
  have h := LMLExplore.sum_range_eq_add_sum_Ico_pow (fun _ ↦ (1 : ℝ)) one_lt_two ht
  simp only [Finset.sum_const, Finset.card_range, nsmul_one] at h
  rw [h, dyadicChainBound_def]
  gcongr
  exact min_le_left _ _

variable [MeasurableSpace α]

/-- **The deterministic part of the chaining over the epochs.** For the first `t` terms of `x` and
probability measures `ν s`, let `N` be the number of the terms that are at most `v` and `A` the sum
of the probabilities `ν s (Iic v)`. If `|N - A| ≤ epochChainBound` in every epoch that begins before
`t`, then `|N - A| ≤ dyadicChainBound δ x t v` for the first `t` terms. -/
lemma abs_sum_indicator_sub_sum_measureReal_le_dyadicChainBound {ν : ℕ → Measure α}
    [∀ s, IsProbabilityMeasure (ν s)]
    (h : ∀ m < Nat.clog 2 t, ∀ u ≥ 2 ^ m,
      |∑ s ∈ Finset.Ico (2 ^ m) u, (Iic v).indicator 1 (x s) -
        ∑ s ∈ Finset.Ico (2 ^ m) u, (ν s).real (Iic v)| ≤
          epochChainBound x (2 ^ m) (2 ^ m) 0 ((m + 1) / 2) (δ m) u v) :
    |∑ s ∈ Finset.range t, (Iic v).indicator 1 (x s) -
      ∑ s ∈ Finset.range t, (ν s).real (Iic v)| ≤ dyadicChainBound δ x t v := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [dyadicChainBound_def]
  -- each term of the difference is at most `1`
  have hone (s : ℕ) : |(Iic v).indicator 1 (x s) - (ν s).real (Iic v)| ≤ 1 := by
    have h0 : 0 ≤ (ν s).real (Iic v) := measureReal_nonneg
    have h1 : (ν s).real (Iic v) ≤ 1 := measureReal_le_one
    rcases indicator_eq_zero_or_self (Iic v) (1 : α → ℝ) (x s) with hx | hx <;>
      rw [hx, abs_le] <;> constructor <;> simp <;> linarith
  rw [← Finset.sum_sub_distrib, dyadicChainBound_def,
    LMLExplore.sum_range_eq_add_sum_Ico_pow _ one_lt_two ht]
  refine (abs_add_le _ _).trans (add_le_add (hone 0) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m hm ↦ le_min ?_ ?_)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [nsmul_one] using Finset.sum_le_card_nsmul _ _ 1 fun s _ ↦ hone s
  · rw [Finset.sum_sub_distrib]
    exact h m (Finset.mem_range.1 hm) _ (le_min
      (Nat.pow_lt_of_lt_clog (Finset.mem_range.1 hm)).le (Nat.pow_le_pow_right two_pos m.le_succ))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → α} {G : ℕ → Ω → Measure α}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- The union bound over the epochs that begin before some time of a set `T`. -/
private lemma measure_exists_dyadicChainBound_lt_le_measure_iUnion (h : HasCondLaws X G ℱ P)
    (δ : ℕ → ℝ) (T : Set ℕ) (M : Set ℕ) (hM : ∀ t ∈ T, ∀ m < Nat.clog 2 t, m ∈ M) :
    P {ω | ∃ t ∈ T, ∃ v, dyadicChainBound δ (X · ω) t v <
      |∑ s ∈ Finset.range t, (Iic v).indicator 1 (X s ω) -
        ∑ s ∈ Finset.range t, (G s ω).real (Iic v)|} ≤
      P (⋃ m ∈ M, {ω | ∃ u ≥ 2 ^ m, ∃ v,
        epochChainBound (X · ω) (2 ^ m) (2 ^ m) 0 ((m + 1) / 2) (δ m) u v <
          |∑ s ∈ Finset.Ico (2 ^ m) u, (Iic v).indicator 1 (X s ω) -
            ∑ s ∈ Finset.Ico (2 ^ m) u, (G s ω).real (Iic v)|}) := by
  refine measure_mono_ae ?_
  filter_upwards [ae_all_iff.2 h.ae_isProbabilityMeasure] with ω hω ⟨t, ht, v, hlt⟩
  by_contra hcon
  refine hlt.not_ge (abs_sum_indicator_sub_sum_measureReal_le_dyadicChainBound fun m hm u hu ↦ ?_)
  exact not_lt.1 fun hu' ↦ hcon (mem_iUnion₂.2 ⟨m, hM t ht m hm, u, hu, v, hu'⟩)

variable [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [OpensMeasurableSpace α]

/-- The bound of one dyadic epoch, for the half-lines. -/
private lemma measure_exists_epochChainBound_lt_le (h : HasCondLaws X G ℱ P) (m : ℕ) {η : ℝ}
    (hη : 0 < η) :
    P {ω | ∃ u ≥ 2 ^ m, ∃ v,
      epochChainBound (X · ω) (2 ^ m) (2 ^ m) 0 ((m + 1) / 2) η u v <
        |∑ s ∈ Finset.Ico (2 ^ m) u, (Iic v).indicator 1 (X s ω) -
          ∑ s ∈ Finset.Ico (2 ^ m) u, (G s ω).real (Iic v)|} ≤ ENNReal.ofReal η := by
  have := h.isProbabilityMeasure
  simpa using h.measure_inter_exists_epochChainBound_lt_le (n := 2 ^ m) (J := (m + 1) / 2)
    (pow_dvd_pow 2 (by lia)) (Nat.zero_le _) (by positivity : (0 : ℝ) < 2 ^ m) hη .univ

/-- **The chaining over all the epochs** [EVR26, Note 66, Proposition 4]. Let `X` be an adapted
sequence of observations in a linear order, with conditional laws `G` and an arbitrary dependence on
the past. For the first `t` observations, let `N` be the number of those that are at most `v` and
`A` the sum of the conditional probabilities of this event. Then `|N - A| ≤ dyadicChainBound δ` for
all the times `t` and all the points `v`, except with probability at most `∑' m, δ m`, for positive
numbers `δ m`. -/
theorem HasCondLaws.measure_exists_dyadicChainBound_lt_le (h : HasCondLaws X G ℱ P)
    (hδ : ∀ m, 0 < δ m) :
    P {ω | ∃ t v, dyadicChainBound δ (X · ω) t v <
      |∑ s ∈ Finset.range t, (Iic v).indicator 1 (X s ω) -
        ∑ s ∈ Finset.range t, (G s ω).real (Iic v)|} ≤ ∑' m, ENNReal.ofReal (δ m) := by
  have h1 := measure_exists_dyadicChainBound_lt_le_measure_iUnion h δ univ univ (by simp)
  simp only [mem_univ, true_and, iUnion_true] at h1
  exact h1.trans ((measure_iUnion_le _).trans
    (tsum_le_tsum fun m ↦ measure_exists_epochChainBound_lt_le h m (hδ m)))

/-- **The chaining over the epochs, at one time** [EVR26, Note 66, Proposition 4]. With the
notation of `ProbabilityTheory.HasCondLaws.measure_exists_dyadicChainBound_lt_le`, at a given time
`t`, the bound `|N - A| ≤ dyadicChainBound δ` holds for all the points `v`, except with probability
at most the sum of the `δ m` over the epochs with `2 ^ m < t`, that is, `m < Nat.clog 2 t`. -/
theorem HasCondLaws.measure_exists_dyadicChainBound_lt_le_sum (h : HasCondLaws X G ℱ P) (t : ℕ)
    (hδ : ∀ m < Nat.clog 2 t, 0 < δ m) :
    P {ω | ∃ v, dyadicChainBound δ (X · ω) t v <
      |∑ s ∈ Finset.range t, (Iic v).indicator 1 (X s ω) -
        ∑ s ∈ Finset.range t, (G s ω).real (Iic v)|} ≤
      ∑ m ∈ Finset.range (Nat.clog 2 t), ENNReal.ofReal (δ m) := by
  have h1 := measure_exists_dyadicChainBound_lt_le_measure_iUnion h δ {t}
    (Finset.range (Nat.clog 2 t)) (by simp)
  simp only [mem_singleton_iff, exists_eq_left, Finset.mem_coe] at h1
  exact h1.trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm ↦
    measure_exists_epochChainBound_lt_le h m (hδ m (Finset.mem_range.1 hm))))

end Dyadic

/-! ### Dependence on the comparisons only

The bounds for the first `t` terms and the point `v` only depend on the order of these terms and of
`v`. So they are invariant under strictly increasing maps, and they are measurable functions of the
first `t` observations. -/

section Congr

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {x : ℕ → α} {y : ℕ → β} {n r J t : ℕ}
  {v : α} {w : β}

/-- The bound `quantileChainBound` is the same for two sequences whose first `t` terms are in the
same order, possibly in two different linear orders, and two points that compare in the same way
with these terms, if `2 ^ J` divides `n` and `n ≤ t`. -/
lemma quantileChainBound_congr (hxy : ∀ i < t, ∀ k < t, x i ≤ x k ↔ y i ≤ y k)
    (hv : ∀ i < t, x i ≤ v ↔ y i ≤ w) (hJ : 2 ^ J ∣ n) (hnt : n ≤ t) (r : ℕ) (lam ℓ : ℕ → ℝ)
    (lam' ℓ' : ℝ) :
    quantileChainBound x n r J lam ℓ lam' ℓ' t v =
      quantileChainBound y n r J lam ℓ lam' ℓ' t w := by
  have hlt (s : ℕ) (hs : s < t) (i : ℕ) (hi : i < n) : x i < x s ↔ y i < y s := by
    rw [← not_le, ← not_le, hxy s hs i (hi.trans_le hnt)]
  have hindex (j : ℕ) : quantileIndex x n j v = quantileIndex y n j w :=
    quantileIndex_congr (fun i hi ↦ hv i (hi.trans_le hnt)) j
  have hlink (j i s : ℕ) (hs : s < t) : x s ∈ quantileLink x n j i ↔ y s ∈ quantileLink y n j i :=
    mem_quantileLink_congr (hlt s hs) j i
  have hcell (i s : ℕ) (hs : s < t) : x s ∈ quantileCell x n J i ↔ y s ∈ quantileCell y n J i :=
    mem_quantileCell_congr (hlt s hs) (fun i hi ↦ hxy i (hi.trans_le hnt) s hs) J i
  have hfloor (j : ℕ) (hj : j ∈ Finset.Ico r J) :
      quantileFloor x n j v < quantileFloor x n (j + 1) v ↔
        quantileFloor y n j w < quantileFloor y n (j + 1) w := by
    have hn : 2 ^ (j + 1) ∣ n := (pow_dvd_pow 2 (Finset.mem_Ico.1 hj).2).trans hJ
    rw [← nonempty_quantileLink_quantileIndex_iff hn, ← nonempty_quantileLink_quantileIndex_iff hn,
      nonempty_quantileLink_iff (quantileIndex_lt _ _ _ _),
      nonempty_quantileLink_iff (quantileIndex_lt _ _ _ _), hindex]
    exact exists_congr fun s ↦ and_congr_right fun hs ↦ hlink _ _ s (hs.trans_le hnt)
  have hsum {A : Set α} {B : Set β} (hAB : ∀ s < t, x s ∈ A ↔ y s ∈ B) :
      ∑ s ∈ Finset.Ico n t, A.indicator (1 : α → ℝ) (x s) =
        ∑ s ∈ Finset.Ico n t, B.indicator (1 : β → ℝ) (y s) :=
    Finset.sum_congr rfl fun s hs ↦ by
      classical
      simp only [indicator_apply, hAB s (Finset.mem_Ico.1 hs).2, Pi.one_apply]
  rw [quantileChainBound_def, quantileChainBound_def, Finset.filter_congr hfloor, hindex J,
    hsum (hcell _)]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hindex, hsum (hlink _ _)]

/-- The bound `dyadicChainBound` is the same for two sequences whose first `t` terms are in the same
order, possibly in two different linear orders, and two points that compare in the same way with
these terms. -/
lemma dyadicChainBound_congr (hxy : ∀ i < t, ∀ k < t, x i ≤ x k ↔ y i ≤ y k)
    (hv : ∀ i < t, x i ≤ v ↔ y i ≤ w) (δ : ℕ → ℝ) :
    dyadicChainBound δ x t v = dyadicChainBound δ y t w := by
  rw [dyadicChainBound_def, dyadicChainBound_def]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmt : 2 ^ m ≤ min t (2 ^ (m + 1)) := le_min
    (Nat.pow_lt_of_lt_clog (Finset.mem_range.1 hm)).le (Nat.pow_le_pow_right two_pos m.le_succ)
  rw [epochChainBound_def, epochChainBound_def, quantileChainBound_congr
    (fun i hi k hk ↦ hxy i (hi.trans_le (min_le_left _ _)) k (hk.trans_le (min_le_left _ _)))
    (fun i hi ↦ hv i (hi.trans_le (min_le_left _ _))) (pow_dvd_pow 2 (by lia)) hmt]

/-- **Invariance**: the bound `dyadicChainBound` is the same for the images of the sequence and of
the point under a strictly increasing map. -/
lemma dyadicChainBound_comp_strictMono {φ : α → β} (hφ : StrictMono φ) (δ : ℕ → ℝ) (x : ℕ → α)
    (t : ℕ) (v : α) : dyadicChainBound δ (φ ∘ x) t (φ v) = dyadicChainBound δ x t v :=
  dyadicChainBound_congr (fun _ _ _ _ ↦ hφ.le_iff_le) (fun _ _ ↦ hφ.le_iff_le) δ

/-- The bound `dyadicChainBound` for `t` measurable observations, at a measurable random point, is
measurable. -/
lemma measurable_dyadicChainBound [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → α} {Y : Ω → α} (hX : ∀ s < t, Measurable (X s))
    (hY : Measurable Y) (δ : ℕ → ℝ) : Measurable fun ω ↦ dyadicChainBound δ (X · ω) t (Y ω) :=
  measurable_of_forall_le_iff (X := fun i : Option (Fin t) ↦ i.elim Y fun s ↦ X s)
    (fun | none => hY | some s => hX s s.isLt) fun _ _ h ↦ dyadicChainBound_congr
      (fun i hi k hk ↦ h (some ⟨i, hi⟩) (some ⟨k, hk⟩)) (fun i hi ↦ h (some ⟨i, hi⟩) none) δ

end Congr

end ProbabilityTheory
