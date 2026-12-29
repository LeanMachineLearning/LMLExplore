/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.ProductMeasure
import LMLExplore.Probability.ProductMeasure

/-!
# Sequences whose truncations are never orthogonal

Two sequences of real numbers `x` and `y` are never orthogonal if the partial sums
`∑ l < m, x l * y l` of their inner product are not zero, for all `m ≠ 0`. The relation is
symmetric, and a sequence is in relation with itself exactly when its first term is not zero.

Two independent sequences of independent variables, whose first terms have atomless laws, are almost
surely never orthogonal. In contrast, two sequences whose first `m` terms are orthogonal vectors of
`ℝ ^ m`, for some `m ≠ 0`, are not in relation. The relation thus separates classes of sequences
given by orthogonal subspaces of `ℝ ^ m`, without reference to `m` or to the subspaces.

## Main definitions

* `ProbabilityTheory.NeverOrthogonal x y`: all the partial sums of `∑ l, x l * y l`, with at least
  one term, are not zero.

## Main statements

* `ProbabilityTheory.NeverOrthogonal.appendSeq`: a sufficient condition for two sequences that start
  with given tuples of the same length.
* `ProbabilityTheory.ae_forall_add_sum_range_mul_ne_zero`: for a sequence `y` with `y 0 ≠ 0` and
  independent real variables `x i` such that the law of `x 0` is atomless, almost surely no partial
  sum of `∑ l, x l * y l`, with at least one term, is equal to a given real number.
* `ProbabilityTheory.ae_ae_neverOrthogonal_infinitePi`: two independent sequences of independent
  real variables are almost surely never orthogonal, if the laws of their first terms are
  atomless.

## Implementation notes

The tuples of length `n` are compared through the sequences that continue them by zeros
(`MeasureTheory.padSeq 0`), so that no second relation on the tuples is needed.

Adapted from `EValuesResearch/Results/Atlas/HiddenClasses/Letters.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the sequences are Gaussian.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

variable {x y : ℕ → ℝ} {n m : ℕ}

/-- Two real sequences `x` and `y` are **never orthogonal** if, for every `m ≠ 0`, their first `m`
terms are not orthogonal: `∑ l < m, x l * y l ≠ 0`. -/
def NeverOrthogonal (x y : ℕ → ℝ) : Prop := ∀ m, m ≠ 0 → ∑ l ∈ range m, x l * y l ≠ 0

/-- The definition of `ProbabilityTheory.NeverOrthogonal`. -/
lemma neverOrthogonal_iff :
    NeverOrthogonal x y ↔ ∀ m, m ≠ 0 → ∑ l ∈ range m, x l * y l ≠ 0 := Iff.rfl

/-- Being never orthogonal is a symmetric relation. -/
lemma neverOrthogonal_comm : NeverOrthogonal x y ↔ NeverOrthogonal y x := by
  have h (m : ℕ) : ∑ l ∈ range m, x l * y l = ∑ l ∈ range m, y l * x l :=
    sum_congr rfl fun l _ ↦ mul_comm (x l) (y l)
  simp only [neverOrthogonal_iff, h]

alias ⟨NeverOrthogonal.symm, _⟩ := neverOrthogonal_comm

/-- The first term of a sequence that is never orthogonal to another one is not zero. -/
lemma NeverOrthogonal.apply_zero_ne_zero (h : NeverOrthogonal x y) : x 0 ≠ 0 :=
  left_ne_zero_of_mul (by simpa using neverOrthogonal_iff.1 h 1 one_ne_zero)

/-- A sequence is never orthogonal to itself exactly when its first term is not zero. -/
@[simp]
lemma neverOrthogonal_self_iff : NeverOrthogonal x x ↔ x 0 ≠ 0 := by
  refine ⟨NeverOrthogonal.apply_zero_ne_zero, fun h ↦ neverOrthogonal_iff.2 fun m hm ↦ ne_of_gt ?_⟩
  exact sum_pos' (fun l _ ↦ mul_self_nonneg (x l))
    ⟨0, mem_range.2 (Nat.pos_of_ne_zero hm), mul_self_pos.2 h⟩

/-- The pairs of sequences that are never orthogonal form a measurable set. -/
lemma measurableSet_setOf_neverOrthogonal :
    MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | NeverOrthogonal p.1 p.2} := by
  simp only [neverOrthogonal_iff, Set.ofPred_forall]
  exact .iInter fun m ↦ .iInter fun _ ↦
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl

/-- The sequences that are never orthogonal to a given sequence form a measurable set. -/
lemma measurableSet_setOf_neverOrthogonal_left (y : ℕ → ℝ) :
    MeasurableSet {x | NeverOrthogonal x y} :=
  measurableSet_setOf_neverOrthogonal.preimage (f := fun x ↦ (x, y)) measurable_prodMk_right

/-! ### Sequences that start with given tuples -/

/-- The inner product of the first `n + m` terms of two sequences that start with the tuples `v` and
`w` of length `n`. -/
lemma sum_range_add_appendSeq_mul_appendSeq (v w : Fin n → ℝ) (x y : ℕ → ℝ) (m : ℕ) :
    ∑ l ∈ range (n + m), appendSeq v x l * appendSeq w y l =
      v ⬝ᵥ w + ∑ l ∈ range m, x l * y l := by
  rw [sum_range_add, ← Fin.sum_univ_eq_sum_range fun l ↦ appendSeq v x l * appendSeq w y l]
  simp [dotProduct]

/-- The inner product of the first `m ≤ n` terms of two sequences that start with tuples of length
`n` only depends on these tuples. It is written here for the sequences that continue with zeros. -/
lemma sum_range_appendSeq_mul_appendSeq_of_le (v w : Fin n → ℝ) (x y : ℕ → ℝ) (hm : m ≤ n) :
    ∑ l ∈ range m, appendSeq v x l * appendSeq w y l =
      ∑ l ∈ range m, padSeq 0 v l * padSeq 0 w l := by
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' : l < n := (mem_range.1 hl).trans_le hm
  simp only [appendSeq_of_lt _ _ hl', padSeq_of_lt _ _ hl']

/-- **Sequences that start with given tuples.** Suppose that the tuples `v` and `w` of length `n`,
continued by zeros, are never orthogonal, and that no partial sum of the inner product of the next
terms `x` and `y`, with at least one term, is the opposite of the inner product of `v` and `w`. Then
the two sequences are never orthogonal. -/
lemma NeverOrthogonal.appendSeq {v w : Fin n → ℝ} (h : NeverOrthogonal (padSeq 0 v) (padSeq 0 w))
    (hxy : ∀ m, m ≠ 0 → v ⬝ᵥ w + ∑ l ∈ range m, x l * y l ≠ 0) :
    NeverOrthogonal (appendSeq v x) (appendSeq w y) := by
  refine neverOrthogonal_iff.2 fun m hm ↦ ?_
  obtain hmn | ⟨k, rfl⟩ := (le_or_gt m n).imp_right Nat.exists_eq_add_of_lt
  · rw [sum_range_appendSeq_mul_appendSeq_of_le v w x y hmn]
    exact neverOrthogonal_iff.1 h m hm
  · rw [Nat.add_assoc, sum_range_add_appendSeq_mul_appendSeq]
    exact hxy (k + 1) k.succ_ne_zero

/-! ### Independent sequences -/

/-- Let `x i` be independent real variables, such that the law of `x 0` has no atom, and `y` a
sequence with `y 0 ≠ 0`. For every real number `c`, almost surely no partial sum of the inner
product of `x` and `y`, with at least one term, is equal to `-c`. -/
theorem ae_forall_add_sum_range_mul_ne_zero (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (μ 0)] (hy : y 0 ≠ 0) (c : ℝ) :
    ∀ᵐ x ∂Measure.infinitePi μ, ∀ m, m ≠ 0 → c + ∑ l ∈ range m, x l * y l ≠ 0 := by
  simp only [ae_all_iff]
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.2 hm)
  have hset : MeasurableSet {x : ℕ → ℝ | c + ∑ l ∈ range (1 + k), x l * y l ≠ 0} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  have hset' := hset.preimage (measurable_appendSeq 1)
  -- the first term `v 0` of the sequence is independent of the next terms `x`
  rw [← (measurePreserving_appendSeq μ 1).map_eq,
    ae_map_iff (measurable_appendSeq 1).aemeasurable hset]
  refine (Measure.ae_prod_iff_ae_ae hset').2 ((Measure.ae_ae_comm hset').2 (ae_of_all _ fun x ↦ ?_))
  -- for given next terms, the sum is zero for one value of the first term
  filter_upwards [(measurePreserving_eval (fun i : Fin 1 ↦ μ i) 0).quasiMeasurePreserving.ae
    (Measure.ae_ne (μ 0) (-(c + ∑ l ∈ range k, x l * y (1 + l)) / y 0))] with v hv h
  refine hv ((eq_div_iff hy).2 ?_)
  simp only [sum_range_add, sum_range_one, appendSeq_add, appendSeq_of_lt _ _ one_pos,
    Fin.zero_eta] at h
  rw [Function.eval_apply]
  linear_combination h

/-- **Two independent sequences are never orthogonal.** Let `x i` be independent real variables, and
`y i` independent real variables, such that the laws of `x 0` and `y 0` have no atom. For almost
every `y`, almost surely, `x` and `y` are never orthogonal. -/
theorem ae_ae_neverOrthogonal_infinitePi (μ ν : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (μ 0)] [∀ i, IsProbabilityMeasure (ν i)] [NullSingletonClass (ν 0)] :
    ∀ᵐ y ∂Measure.infinitePi ν, ∀ᵐ x ∂Measure.infinitePi μ, NeverOrthogonal x y := by
  filter_upwards [(measurePreserving_eval_infinitePi ν 0).quasiMeasurePreserving.ae
    (Measure.ae_ne (ν 0) 0)] with y hy
  simpa [neverOrthogonal_iff] using ae_forall_add_sum_range_mul_ne_zero μ hy 0

end ProbabilityTheory
