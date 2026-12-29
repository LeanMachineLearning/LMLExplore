/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Exchangeability.Basic
import LMLExplore.Algebra.BigOperators.Fin
import LMLExplore.Algebra.Order.BigOperators.Group.List
import LMLExplore.Dynamics.Ergodic.MeasurePreserving
import TauCeti.Data.List.Rotate
import TauCeti.Probability.Exchangeability.IID

/-!
# The cycle lemma for random walks

Let `X 0, …, X (t - 1)`, `t ≠ 0`, be almost everywhere measurable variables whose joint law is
invariant under the cyclic shift of the coordinates. By the cycle lemma
(`List.exists_forall_sum_take_rotate_nonpos`), if their sum is nonpositive, then one of their `t`
cyclic rotations has all its partial sums nonpositive. The rotations have the same law, so
`P(∑ i < t, X i ≤ 0) ≤ t * P(∀ n ≤ t, ∑ i < n, X i ≤ 0)`. This applies to exchangeable variables,
and so to independent identically distributed ones.

The variables have values in a linearly ordered commutative additive monoid, such as `ℝ` or `EReal`,
with a measurable addition and closed, measurable intervals `(-∞, a]`. The statements are also given
in multiplicative notation, for instance for variables in `ℝ≥0∞`:
`P(∏ i < t, X i ≤ 1) ≤ t * P(∀ n ≤ t, ∏ i < n, X i ≤ 1)`.

## Main statements

* `ProbabilityTheory.measure_prod_le_one_le_mul_measure_partialProd_le_one`,
  `ProbabilityTheory.measure_sum_nonpos_le_mul_measure_partialSum_nonpos`: the bound for a measure
  on `Fin t → M` that is invariant under the cyclic shift.
* `TauCeti.Probability.ExchangeableAt.measure_prod_le_one_le_mul_measure_forall`,
  `TauCeti.Probability.ExchangeableAt.measure_sum_nonpos_le_mul_measure_forall`: the bound for
  exchangeable variables.
* `ProbabilityTheory.iIndepFun.measure_prod_le_one_le_mul_measure_forall`,
  `ProbabilityTheory.iIndepFun.measure_sum_nonpos_le_mul_measure_forall`: the bound for independent
  identically distributed variables.
* `ProbabilityTheory.iIndepFun.measure_prod_le_one_div_le_measure_forall`,
  `ProbabilityTheory.iIndepFun.measure_sum_nonpos_div_le_measure_forall`: for independent
  identically distributed variables and `t ≠ 0`, the lower bounds
  `P(∏ i < t, X i ≤ 1) / t ≤ P(∀ n ≤ t, ∏ i < n, X i ≤ c)` for `1 ≤ c` and
  `P(∑ i < t, X i ≤ 0) / t ≤ P(∀ n ≤ t, ∑ i < n, X i ≤ c)` for `0 ≤ c`.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/Probability/Independence/CycleLemma.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the variables are independent, with values
in `ℝ` or `ℝ≥0∞`. The lower bounds for a threshold `c` are adapted from
`EValuesResearch/Results/ErrorExponent.lean` in the same repository, at the same commit, where they
are stated for `ℝ≥0∞`.
-/

public section

open MeasureTheory TauCeti.Probability

namespace ProbabilityTheory

/-- The set of the sequences of length `t` with all their partial products at most `1` is
measurable. -/
@[to_additive /-- The set of the sequences of length `t` with all their partial sums nonpositive is
measurable. -/]
lemma measurableSet_setOf_forall_partialProd_le_one {M : Type*} [Monoid M] [Preorder M]
    [TopologicalSpace M] [ClosedIicTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableMul₂ M] {t : ℕ} : MeasurableSet {x : Fin t → M | ∀ n, Fin.partialProd x n ≤ 1} := by
  have hmeas (n : Fin (t + 1)) : Measurable fun x : Fin t → M ↦ Fin.partialProd x n := by
    induction n using Fin.induction with
    | zero => simp
    | succ n ih =>
      simp only [Fin.partialProd_succ]
      fun_prop
  rw [Set.ofPred_forall]
  exact .iInter fun n ↦ measurableSet_Iic.preimage (hmeas n)

variable {Ω M : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [CommMonoid M] [LinearOrder M]
  [IsOrderedMonoid M] [TopologicalSpace M] [ClosedIicTopology M] [MeasurableSpace M]
  [OpensMeasurableSpace M] [MeasurableMul₂ M] {t : ℕ}

/-- **The cycle lemma for a measure on sequences of length `t ≠ 0`** that is invariant under the
cyclic shift: the mass of the sequences with a product at most `1` is at most `t` times the mass of
those with all their partial products at most `1`. -/
@[to_additive measure_sum_nonpos_le_mul_measure_partialSum_nonpos
/-- **The cycle lemma for a measure on sequences of length `t ≠ 0`** that is invariant under the
cyclic shift: the mass of the sequences with a nonpositive sum is at most `t` times the mass of
those with all their partial sums nonpositive. -/]
theorem measure_prod_le_one_le_mul_measure_partialProd_le_one {μ : Measure (Fin t → M)}
    (hμ : MeasurePreserving (fun x ↦ x ∘ finRotate t) μ μ) (ht : t ≠ 0) :
    μ {x | ∏ i, x i ≤ 1} ≤ t * μ {x | ∀ n, Fin.partialProd x n ≤ 1} := by
  have hiter (k : ℕ) (x : Fin t → M) :
      (fun x ↦ x ∘ finRotate t)^[k] x = x ∘ ⇑(finRotate t ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => simp [Function.iterate_succ_apply', ih, pow_succ, Function.comp_assoc]
  refine hμ.measure_le_mul_of_forall_exists_iterate_mem
    measurableSet_setOf_forall_partialProd_le_one.nullMeasurableSet fun x hx ↦ ?_
  obtain ⟨k, hk⟩ := List.exists_forall_prod_take_rotate_le_one (l := List.ofFn x)
    (by simpa [List.prod_ofFn] using hx)
  refine ⟨k % t, Nat.mod_lt _ (Nat.pos_of_ne_zero ht), fun n ↦ ?_⟩
  have hrot : (List.ofFn x).rotate (k % t) = (List.ofFn x).rotate k := by
    simpa using (List.ofFn x).rotate_mod k
  rw [hiter, Fin.partialProd, List.ofFn_comp_finRotate_pow, hrot]
  exact hk n

/-- **The cycle lemma for exchangeable variables.** If the first `t ≠ 0` variables are almost
everywhere measurable and exchangeable, their product is at most `1` with probability at most `t`
times the probability that all the partial products up to time `t` are at most `1`. -/
@[to_additive _root_.TauCeti.Probability.ExchangeableAt.measure_sum_nonpos_le_mul_measure_forall
/-- **The cycle lemma for exchangeable variables.** If the first `t ≠ 0` variables are almost
everywhere measurable and exchangeable, their sum is nonpositive with probability at most `t` times
the probability that all the partial sums up to time `t` are nonpositive. -/]
theorem _root_.TauCeti.Probability.ExchangeableAt.measure_prod_le_one_le_mul_measure_forall
    {X : ℕ → Ω → M} (h : ExchangeableAt P X t) (hX : ∀ i : Fin t, AEMeasurable (X i) P)
    (ht : t ≠ 0) :
    P {ω | ∏ i ∈ Finset.range t, X i ω ≤ 1} ≤
      t * P {ω | ∀ n ≤ t, ∏ i ∈ Finset.range n, X i ω ≤ 1} := by
  have hμ : MeasurePreserving (fun x ↦ x ∘ finRotate t) (prefixLaw P X t) (prefixLaw P X t) :=
    ⟨by fun_prop, (map_blockLaw_reindex P Fin.val (finRotate t) hX).trans (h (finRotate t))⟩
  have hs : MeasurableSet {x : Fin t → M | ∏ i, x i ≤ 1} :=
    measurableSet_Iic.preimage (by fun_prop)
  have hbound := measure_prod_le_one_le_mul_measure_partialProd_le_one hμ ht
  rw [prefixLaw_def, blockLaw_apply_of_measurable P X _ hX hs,
    blockLaw_apply_of_measurable P X _ hX measurableSet_setOf_forall_partialProd_le_one] at hbound
  convert hbound using 3
  · simp [Finset.prod_range]
  · ext ω
    simp [Fin.partialProd_eq_prod_range (fun i ↦ X i ω), Fin.forall_iff]

/-- **The cycle lemma for a random product.** For independent identically distributed variables and
`t ≠ 0`, the product of the first `t` is at most `1` with probability at most `t` times the
probability that all the partial products up to time `t` are at most `1`. -/
@[to_additive iIndepFun.measure_sum_nonpos_le_mul_measure_forall
/-- **The cycle lemma for a random walk.** For independent identically distributed variables and
`t ≠ 0`, the sum of the first `t` is nonpositive with probability at most `t` times the probability
that all the partial sums up to time `t` are nonpositive. -/]
theorem iIndepFun.measure_prod_le_one_le_mul_measure_forall {X : ℕ → Ω → M} (hX : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ht : t ≠ 0) :
    P {ω | ∏ i ∈ Finset.range t, X i ω ≤ 1} ≤
      t * P {ω | ∀ n ≤ t, ∏ i ∈ Finset.range n, X i ω ≤ 1} :=
  (Exchangeable.of_iIndepFun_identDistrib hX hident t).measure_prod_le_one_le_mul_measure_forall
    (fun i ↦ (hident i).aemeasurable_fst) ht

/-- For independent identically distributed variables, `t ≠ 0` and a threshold `c ≥ 1`, the
probability that all the partial products up to time `t` are at most `c` is at least the probability
that the product of the first `t` variables is at most `1`, divided by `t`. -/
@[to_additive iIndepFun.measure_sum_nonpos_div_le_measure_forall
/-- For independent identically distributed variables, `t ≠ 0` and a threshold `c ≥ 0`, the
probability that all the partial sums up to time `t` are at most `c` is at least the probability
that the sum of the first `t` variables is nonpositive, divided by `t`. -/]
theorem iIndepFun.measure_prod_le_one_div_le_measure_forall {X : ℕ → Ω → M} (hX : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : M} (hc : 1 ≤ c) (ht : t ≠ 0) :
    P {ω | ∏ i ∈ Finset.range t, X i ω ≤ 1} / t ≤
      P {ω | ∀ n ≤ t, ∏ i ∈ Finset.range n, X i ω ≤ c} := by
  refine ENNReal.div_le_of_le_mul' ((hX.measure_prod_le_one_le_mul_measure_forall hident ht).trans
    ?_)
  gcongr

end ProbabilityTheory
